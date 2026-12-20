module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Mean
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Consensus

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

/-- Midpoint iteration in the bounded cube, to any precision. -/
def Gossip (O : C.Obj) : Prop :=
  ∀ {n}, n ≤ iterCap → ∀ {I : NSA.Obj.{0}} [Testable I]
    (a b : ℕˢ → I → I), Legal a → Legal b →
  ∀ {X : I → O.Flag}, Legal X → (∀ i, (X i).Within 0 1) →
  ∀ {ε : G.R}, 0 < ε →
  ∃ Y : ℕˢ → I → O.Flag, Legal Y ∧ (∀ t i, (Y t i).Within 0 1) ∧
    Y 0 = X ∧ ∀ t < n, ∀ i, (Y (t+1) i).d ((Y t (a t i)).mid (Y t (b t i))) ≤ ε

private theorem mesh {ε r : G.R} (p : 0 < ε) (nn : 0 ≤ r) :
    ∃ m : ℤˢ, FitsZ G m ∧ (1 : ℝˢ) ≤ m ∧
      G.res (m:ℝˢ)⁻¹ * r ≤ ε := by
  let x := 1 + r/ε
  let m := hceil x.val
  have a : 1 ≤ x.val := by
    have : 1 ≤ x := by unfold x; exact le_add_of_nonneg_right (by positivity)
    rtrop only [this]
  have u := le_hceil x.val
  have t : (1:ℝˢ) ≤ m := a.trans u
  have mm : G.Mod m := by
    have : (m:ℝˢ) ≤ x.val+1 := by unfold m; standardize; exact (Int.ceil_lt_add_one _).le
    rtrop only [this,t]
  refine ⟨m,⟨by exact_mod_cast (zero_le_one.trans t),mm⟩,t,?_⟩
  have l : x ≤ G.res m := by unfold m at *; rtrop only [mm,u]
  have b : 0 < G.res m := by rtrop only [mm,t]
  rw [Scale.res_inv mm (by trop only [t]), inv_mul_le_iff₀ b]
  exact (div_le_iff₀ p).mp ((show r/ε ≤ x by unfold x; linarith).trans l)

private theorem scale_mid (X Y : O.Flag) {c : ℝˢ} (p : 0 < c) (mc : G.Mod c) :
    (X.mid Y).scale c mc = (X.scale c mc).mid (Y.scale c mc) := by
  rw [Flag.mid, Flag.mid, ← Flag.scale_add]
  apply HX.Obj.Flag.ext; intro
  rw [Flag.cut_scale p, Flag.cut_scale (by norm_num), Flag.cut_scale (by norm_num),
    Flag.cut_scale p]; ring_nf

include v in
theorem Vertical.gossip (coarse : ledgerD ≤ G) (idc : V.IDC iterCap) :
    Gossip O := by
  intro n nc I _ a b la lb X lx bx ε p
  have cast : 0 ≤ (n:ℝˢ) ∧ (n:ℝˢ) ≤ iterCap := ⟨by standardize; simp, by exact_mod_cast nc⟩
  have mn : G.Mod n := by trop only [cast,iter_mod,coarse]
  let s := O.dim.sqrt
  have nn : 0 ≤ s := O.dim.sqrt_props.1
  let r := (1 + 4 * G.res n) * s
  have : 0 ≤ G.res n := by rtrop only [cast,mn]
  have rr : 0 ≤ r := by unfold r; positivity
  obtain ⟨m,mx,mp,money⟩ := mesh p (add_nonneg rr nn)
  let c := (m:ℝˢ)⁻¹
  have cm : G.Mod c := by unfold c; trop only [mp]
  have pm : (0:ℝˢ) < m := zero_lt_one.trans_le mp
  have cp : 0 < c := inv_pos.mpr pm
  have q : 0 ≤ G.res c := by rtrop only [cm,cp]
  let W i := (X i).scale m mx.mod
  have lw : Legal W := by legal
  have wb i : (W i).zfloor.ZOn 0 (0+m) := by
    rw [zero_add]
    apply Flag.zOn_zfloor
    simpa [max_eq_left pm.le] using (bx i).scale m mx.mod
  have := Coins.testable nc
  obtain ⟨Y,ly,by',y0,step⟩ := v.ensemble idc nc mn mx (by push_cast; trop) la lb (by legal) wb
  obtain ⟨σ,lσ,h⟩ := consensus mn nn Y ly y0 step
  let Z t i := Y t i (σ t i)
  let U t i := if t = 0 then W i else Z t i
  have dzu t i : (Z t i).d (U t i) ≤ s := by
    unfold U; split
    · next e =>
        subst t; unfold Z; rw [y0]
        exact le_of_sq_le_sq ((W i).zfloor_bound.trans
          (by unfold s; rw [O.dim.sqrt_props.2]; exact le_max_left ..)) nn
    · simpa
  have lz : Legal Z := by legal
  have lu : Legal U := by legal
  refine ⟨fun t i => (U t i).scale c cm, by legal,fun t i => ?_, ?_,fun t k i => ?_⟩
  · have bu : (U t i).Within 0 m := by
      unfold U; split
      · simpa [max_eq_left pm.le] using (bx i).scale m mx.mod
      · simpa using (by' t i (σ t i)).within
    simpa [max_eq_left cp.le, show c * m = 1 from inv_mul_cancel₀ pm.ne']
      using bu.scale c cm
  · funext i; dsimp only
    rw [show U 0 i = W i by simp [U]]
    apply HX.Obj.Flag.ext; intro
    unfold W; rw [Flag.cut_scale cp,Flag.cut_scale pm]
    congr 1; unfold c; field_simp
  · have u1 : U (t+1) i = Z (t+1) i := ite_eq_right (by standardize; omega)
    dsimp only
    rw [← scale_mid _ _ cp,u1,Flag.d_scale,max_eq_left q]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ q) money
    exact (Flag.d_triangle _ ((Z t (a t i)).mid (Z t (b t i))) _).trans
      (add_le_add (h t k i) ((mid_dist ..).trans
        (by linarith only [dzu t (a t i),dzu t (b t i)])))

theorem Equipped.gossip {P : Recipient E} (h : Equipped O P)
    {W : C.Obj} (w : Stack O W) : Gossip W := by
  obtain ⟨_,v,g,_⟩ := h.focus w
  exact v.gossip h.coarse g

end OAI.NumberTheory.RankCircuits.XTR
