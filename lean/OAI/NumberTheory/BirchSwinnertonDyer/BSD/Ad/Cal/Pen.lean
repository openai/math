module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Chorus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Opposed.Opposed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Wire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.NodeFacts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Dew
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.ShearCost

/-!
# Monodromy and auxiliary shear for Hodge fields

Monodromy follows from node isotropy. For shear by bounded auxiliary
Hodge columns, the matrix in the auxiliary frame has support entirely
on weight zero; thus we need only a uniform center-node shear estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

open H.Row _root_.Filter Filter Topology World Door Sample Common.TruncPath Macro

lemma fixedInk : FixedInk := by
  intro _ _ _ _ _ _ hx _ hg
  exact hx.turn_repeat hg

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
    (b : Batch L t a)
    {S : World} {A : ℤ → S.Pad Span.core (Fin 2)}

lemma printPad_eq (h : ∀ i, (A (b.w i)).Node) (u : Position b)
    {g} (hg : VHS.Ortho b.w b.BC (b.F u) g) :
    printPad b A u = (Pad.multi (fun i => A (b.w i))).turn g :=
  Pad.turn_eq h (fun _ _ => congrArg A) (b.ortho _) hg

lemma printPad_deck (h : ∀ i, (A (b.w i)).Node) (γ) (u : Position b) :
    printPad b A (γ • u) = (printPad b A u).turn (b.MC γ) := by
  have unit : IsUnit (b.MC γ) := ((Group.isUnit γ).map b.M).map (VHS.extendMat ℂ)
  have hg := (b.ortho u).push unit (b.invariant γ)
  rw [← b.equivariant] at hg
  rw [printPad_eq b h _ hg, Pad.turn_mul _ unit (b.unit_g u)]
  rfl

lemma copy_deck (h : ∀ i, (A (b.w i)).Node) (T : Tile) (γ) (u : Position b) :
    copy T (printPad b A (γ • u)) = deck b T γ ◂ₛ copy T (printPad b A u) := by
  rw [printPad_deck b h, Pad.turn, copy_act T (deck_fits b T γ), deck_map]

private lemma shear_copy {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tile) (f : Matrix ι ι ℤ) (x y : S.Pad Span.core (ι × Fin 2)) :
    dist (writeShear T f ◂ₛ (copy T x ⊗ₛ copy T y)) (copy T x ⊗ₛ copy T y) ≤
      y.wireCost (f.map (Int.castRingHom ℂ)) x := by
  let B : (ι × Fin 2) ⊕ (ι × Fin 2) → Band := fun _ => T.B
  have h := FitsBands.shear (b:=B) (send_pass f T.B)
  let d : (T.mail ι × T.mail ι) ≃ Labels B := (Labels.bundle B).toEquiv
  let e := d.trans h.map.toEquiv
  have co : (writeShear T f).trans e = d := by
    ext z : 1
    rw [writeShear,←send_map]
    change Labels.run B B _ (Labels.bundle B (z.1,(z.2 - _ : T.mail ι))) = _
    rw [Labels.run_shear]
    exact congrArg d (Prod.ext rfl (sub_add_cancel _ _))
  rw [←Sky.dist_perm e,←Sky.perm_trans,co, Sky.perm_trans]
  rw [Pad.wireCost,Pad.shearCost]
  refine Eq.trans_le ?_ (dist_copy_le T _ _)
  rw [copy_act T h,copy_ten]
  rfl

variable {b}

private def feeBound (b : Batch L t a) (C : ℝ) :=
  ∑ _j : b.I, ∑ i, 2 * ∑ k, ‖(b.g (aux b))⁻¹ i k‖ * C

private lemma wire_fee (h : (A 0).SPD (A 0) 2)
    {C : ℝ} {f : Matrix b.I b.I ℤ} (hf : Nib b C f) :
    (Pad.multi (fun _ : b.I => A 0)).wireCost (f.map (Int.castRingHom ℂ))
      (printPad b A (aux b)) ≤ feeBound b C := by
  rw [←Pad.turn_one (Pad.multi _),printPad]
  refine (Pad.wireCost_turn_multi _ _ _ isUnit_one (b.unit_g _)).trans ?_
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  rw [mul_one]
  refine le_trans (b:=2 * ‖((b.g (aux b))⁻¹ * f.map (Int.castRingHom ℂ)) i j‖) ?_ ?_
  · by_cases hw : b.w i = 0
    · rw [hw]
      exact h _
    · have zero : ((b.g (aux b))⁻¹ * f.map (Int.castRingHom ℂ)) i j = 0 :=
        (b.ortho _).mem_pure.mp ((b.opposed _).pure_real_zero (by funext; simp)
          (hf.flag j)) i hw
      rw [zero]
      simp [rMul_zero]
  · rw [Matrix.mul_apply]
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    gcongr
    simpa using hf.bound k j

variable (b) {v : Ultrafilter ℕ} {m : ℕ → ℕ} {hm : Tendsto m v atTop} {ω : ℕ → Draw spine}
    {N : ℤ} {C : ℝ} {W : Canvas (dialOf hm ω)}

lemma ghost_write (l r : ℕ) (h : Grid N C W) (D : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in v,
      let T := tiles l r m n
      let x := ghost b T (ω n) (pen W n 0)
      let y := music b l r W n (aux b)
      ∀ f, Nib b D f → dist (writeShear T f ◂ₛ (y ⊗ₛ x)) (y ⊗ₛ x) ≤ ε*T.w := by
  have ht : Tendsto (fun n => ε*(tiles l r m n).w) v atTop :=
    (Real.tendsto_sqrt_atTop.comp (dialOf hm ω).tendsto_r).const_mul_atTop he
  filter_upwards [ht.eventually_ge_atTop (feeBound b D)] with n hn
  intro _ _ _ f hf
  have hd : (pen W n 0).SPD (pen W n 0) 2 :=
    (h.nodes h.zero h.zero n).spd ((W 0 0).loc n)
  exact (shear_copy _ _ _ _).trans ((wire_fee hd hf).trans hn)


/-! ## Disk estimates -/

lemma pen_node (h : Grid N C W) (hw : ∀ i, b.w i ∈ Set.Icc (-N) N) (n) (i) :
    (pen W n (b.w i)).Node :=
  h.nodes (hw i) (neg_weight b hw i) n

private lemma pen_heat (l r : ℕ) (h : Grid N C W)
    (hw : ∀ i, b.w i ∈ Set.Icc (-N) N) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in v, ∀ i j, b.w i = b.w j - 1 →
      Pad.H (pen W n (b.w i), pen W n (b.w j)) ≤
        ε*(tiles l r m n).r/(tiles l r m n).k := by
  simp only [eventually_all]
  intro i j hij
  have ed : (W (b.w i) (-(b.w i))).Edge (W (b.w j) (-(b.w j))) := by
    obtain ⟨-,hj⟩ := hw j
    obtain ⟨hi,-⟩ := hw i
    have ed := h.edge (i:=b.w i) (j:=-(b.w j)) ⟨hi,by omega⟩ ⟨by omega,by omega⟩
    rwa [show -b.w j + 1 = -b.w i by omega,show b.w i + 1 = b.w j by omega] at ed
  filter_upwards [ed.low.eventually (ge_mem_nhds he)] with n hn
  rw [le_div_iff₀ (by exact_mod_cast (tiles l r m n).k_pos),
    ←div_le_iff₀ (tiles l r m n).r_pos]
  exact hn

open RS Metric

/-- Plot estimate: density controlled at scale of grid-edge energy;
speed controlled at scale of grid tameness. -/
def Dots (A : ℤ → S.Pad Span.core (Fin 2)) (D K : ℝ) :=
  ∀ (u : ℂ → Position b) {z : ℂ} {s : ℝ}, 0 < s →
    (∀ p ∈ ball z s, ∀ j, VHS.PlotAt (fun t => u t j) p) →
    let f := printPad b A ∘ u
    NiceAt f z ∧
      (∃ d ≤ D/s^2, HasDensityAt ((Pad.prim _ _ _).mass f) z d) ∧
      LipschitzOnWith (K/s).toNNReal f (closedBall z (s/2))

lemma pen_dots (l r : ℕ) (h : Grid N C W)
    (hw : ∀ i, b.w i ∈ Set.Icc (-N) N) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in v, Dots b (pen W n)
      (ε*(tiles l r m n).r/(tiles l r m n).k)
      (Real.exp ((C+1)*(tiles l r m n).k)) := by
  let T := tiles l r m
  obtain ⟨c,hc,disk⟩ := Pad.point_disk b.w
  have tame : ∀ᶠ n in v, ∀ i j, (pen W n (b.w i)).PairSPD
      (pen W n (b.w j)) (Real.exp (C*(T n).k)) :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
      h.tame (hw i) (neg_weight b hw i) (hw j) (neg_weight b hw j)))
  have kt : Tendsto (fun n => ((T n).k : ℝ)) v atTop :=
    tendsto_natCast_atTop_atTop.comp (Tile.tendsto_k hm)
  filter_upwards [pen_heat b l r h hw (show 0 < ε/c^2 by positivity), tame,
    (Real.tendsto_exp_atTop.comp kt).eventually_ge_atTop (2*c)] with n heat tame kbig
  intro u z s hs hu
  have rk := (tiles l r m n).r_pos
  have node := pen_node b h hw n
  obtain ⟨nice,⟨d,hd,mass⟩,lip⟩ := disk _ node (fun i => (W _ _).loc n)
    (Real.exp_pos _).le (by positivity)
    (fun i j => (tame i j).1) heat (printPad b (pen W n) ∘ u)
    (fun _ _ _ => printPad_eq b node _) hs (fun p hp => b.goodAt (hu p hp))
  refine ⟨nice,⟨d,hd.trans ?_,mass⟩,lip.weaken (Real.toNNReal_le_toNNReal ?_)⟩
  · apply le_of_eq
    field_simp
  · apply div_le_div_of_nonneg_right _ hs.le
    rw [add_mul,one_mul,Real.exp_add]
    have hk : 1 ≤ Real.exp (C*(T n).k) :=
      Real.one_le_exp (mul_nonneg h.bound.le (by positivity))
    exact le_trans (by nlinarith only [hk,hc])
      (mul_le_mul_of_nonneg_left kbig (Real.exp_pos (C*(T n).k)).le)


/-! ## Replacing the shortened arc -/

variable (q : b.J → Quill)

private lemma dots_near (x y : b.J → ℂ)
    {D R : ℝ} (hR : 2 ≤ R) (h : Dots b A D R)
    (high : ∀ j, t.floor + 1 < (x j).im)
    (tiny : ∀ j, R * dist (x j) (y j) ≤ 1) :
    dist (printPad b A (t.mark ∘ y)) (printPad b A (t.mark ∘ x)) ≤ 1 := by
  let f j (z : ℂ) := x j - z * (x j - y j)
  let u (z : ℂ) (j) := t.mark (f j z)
  have rp : 0 < R := by linarith
  have plot (z : ℂ) (hz : z ∈ ball 0 R) j : VHS.PlotAt (fun w => u w j) z := by
    have im : (z * (x j - y j)).im ≤ 1 := by
      refine (Complex.im_le_norm _).trans (le_trans ?_ (tiny j))
      rw [norm_mul,dist_eq_norm]
      gcongr
      exact (mem_ball_zero_iff.mp hz).le
    have H := t.plot (z:=f j z) (by unfold f; rw [Complex.sub_im]; linarith [high j])
    have hol w : AnalyticAt ℂ (f j) w := by unfold f; fun_prop
    exact ⟨((hol z).continuousAt.eventually H.continuous).mono fun w hw =>
      hw.comp (hol w).continuousAt,H.analytic.comp (hol z)⟩
  have m1 : (1 : ℂ) ∈ closedBall 0 (R/2) := by
    rw [mem_closedBall,dist_zero_right,norm_one]
    linarith
  have a := (h u rp plot).2.2.dist_le_mul _ m1 _ (mem_closedBall_self (by positivity))
  simpa [u,f,Function.comp, rp.ne'] using! a

private lemma very_high (hc : 0 < C) :
    ∀ᶠ z in Door.high, ∀ j, t.floor + 1 < ((q j).loc z).im ∧
      ∀ k : ℕ, Real.exp ((C+1)*k) * dist ((q j).loc z) (((q j).short k).loc z) ≤ 1 := by
  apply eventually_all.mpr
  intro j
  filter_upwards [(q j).loc_high.eventually (high_im (t.floor+1)), (q j).short_loc_error,
    high_im (C+1)] with z hz err hi
  refine ⟨hz,fun k => (mul_le_mul_of_nonneg_left (err k) (Real.exp_pos _).le).trans ?_⟩
  rw [←Real.exp_add,Real.exp_le_one_iff]
  nlinarith

lemma music_near (l r : ℕ) (h : Grid N C W)
    (hw : ∀ i, b.w i ∈ Set.Icc (-N) N)
    {c β ε : ℝ} (hc : 0 < c) (hb : 0 < β) (he : 0 < ε) :
    ∀ᶠ n in v, ∀ τ, IsPhase (tiles l r m n) c β τ →
      dist (music b l r W n (port b q (tiles l r m n) τ))
          (music b l r W n (b.points q τ)) ≤ ε*(tiles l r m n).w := by
  let T := tiles l r m
  have ht : Tendsto (fun n => ε*(T n).w) v atTop :=
    (Real.tendsto_sqrt_atTop.comp (dialOf hm ω).tendsto_r).const_mul_atTop he
  filter_upwards [ht.eventually_ge_atTop 1,pen_dots b l r h hw he,
    eventually_phase (tiles:=T) hm hc hb (very_high b q h.bound)] with n ht dots hi
  have hR : 2 ≤ Real.exp ((C+1)*(T n).k) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have k : (1 : ℝ) ≤ (T n).k := by exact_mod_cast (T n).k_pos
    nlinarith [h.bound]
  intro z hz
  exact (dist_copy_le _ _ _).trans ((dots_near b _ _ hR dots
    (fun j => (hi z hz j).1) (fun j => (hi z hz j).2 _)).trans ht)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal
