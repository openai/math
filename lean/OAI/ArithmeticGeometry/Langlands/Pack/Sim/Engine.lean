module

public import OAI.ArithmeticGeometry.Langlands.Pack.Sim.Cube
public import OAI.ArithmeticGeometry.Langlands.Pack.Ground
import OAI.ArithmeticGeometry.Langlands.Pack.Sim.Amplify
import OAI.ArithmeticGeometry.Langlands.Pack.PhaseStock

/-!
# Column models

For a list of slot effects or joint columns, model all columns via a
small workspace, using low-cost integer coefficients. This gives the
upper packing bound, and also interpolation if the workspace vectors
are well-separated.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.Sim

open Real Finset

section
variable {K X I B : Type} [NontriviallyNormedField K] [Fintype I]

/-- Workspace model with log width `h` and accuracy log-depth `D`. -/
structure Model (x : X → K) (z : I → K) (m : X → I → ℤ) (h D : ℝ) : Prop where
  width : ∀ i, Narrow (m i) h
  approx : ∀ i, ‖x i - dot z (m i)‖ ≤ exp (-D)

open Classical in
def block (B : Type) (m : X → I → ℤ) (i : X × B) (j : I × B) : ℤ :=
  if j.2 = i.2 then m i.1 j.1 else 0

variable {x : X → K} {z : I → K} {m : X → I → ℤ} {h D : ℝ}

theorem Model.block_copy (H : Model x z m h D) [Fintype B] (u : B → K)
    (hu : ∀ j, ‖u j‖ ≤ 1) :
    Model (many u x) (many u z) (block B m) h D where
  width i j := by
    rw [block]
    split
    · exact H.width _ _
    · simpa using (exp_pos h).le
  approx := by
    classical
    rintro ⟨i,j⟩
    have e : dot (many u z) (block B m (i,j)) = u j * dot z (m i) := by
      simp [dot_eq,many,block,Fintype.sum_prod_type,mul_sum,mul_left_comm (u j)]
    rw [e,many]
    dsimp
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu j)).trans (H.approx i)

/-- Cover the whole plate by the workspace plate. -/
theorem Model.cover [Fintype X] (H : Model x z m h D)
    {s c prec cost : ℝ} (hc : (Fintype.card X : ℝ) ≤ exp c) (size : 0 ≤ c + (s+h))
    (hp : prec ≤ D - s - c) (hc' : Fintype.card I * (c + (s+h) + 2) ≤ cost) :
    Cover prec cost (plate x s) := by
  refine ⟨sheet z _,(card_sheet _ size).trans (exp_le_exp.mpr hc'),?_⟩
  intro p hp'
  obtain ⟨v,hv,rfl⟩ := mem_plate.mp hp'
  let a j := ∑ i, v i * m i j
  have ha : Narrow a (c + (s+h)) := by
    intro j
    simpa [a,dot_eq] using dot_norm hv
      (x := fun i ↦ (m i j : ℝ)) (fun i ↦ H.width i j) hc
  refine ⟨dot z a,mem_plate.mpr ⟨_,ha,rfl⟩,?_⟩
  have e : dot x v - dot z a = dot (fun i ↦ x i - dot z (m i)) v := by
    simp [dot_eq,a,sum_mul,mul_sum,mul_sub,sum_sub_distrib,mul_assoc]
    exact sum_comm
  rw [dist_eq_norm,e]
  exact (dot_norm hv H.approx hc).trans (exp_le_exp.mpr (by linarith))

variable {b : PhaseBase K}

/-- Attain a residue row of a model. -/
private theorem Model.fire (H : Model x z m h D)
    {C g R budget : ℝ} (net : PhaseNet b C) (hb : GoodPhase b)
    (gp : 1 ≤ g) (hh : h ≤ 30*g) (dim : (Fintype.card I : ℝ) ≤ exp (30*g))
    (girth : Girth z (300*g) R)
    (cost : 360*g*Fintype.card I + R + C ≤ budget)
    (depth : budget + 30*g ≤ D)
    {p : ℕ} [NeZero p] (l : I → ZMod p) :
    ∃ θ : K, ‖θ‖ ≤ exp budget ∧ ∀ i,
      dist (b (θ * x i)) (ZMod.toAddCircle (∑ j, m i j • l j)) ≤ exp (-20*g) := by
  obtain ⟨θ,hθ,e⟩ := net z (ZMod.toAddCircle ∘ l) (30*g) R (by linarith) dim
    (by rw [show 10*(30*g) = 300*g by ring]; exact girth)
  have ht : ‖θ‖ ≤ exp budget :=
    hθ.trans (exp_le_exp.mpr (by linarith))
  refine ⟨θ,ht,fun i ↦ ?_⟩
  have near : dist (b (θ * x i)) (b (θ * dot z (m i))) ≤ exp (-(30*g)) := by
    rw [dist_eq_norm, ← map_sub, ← mul_sub]
    apply (hb.lip _).trans
    rw [norm_mul]
    apply (mul_le_mul ht (H.approx i) (norm_nonneg _) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith
  simp only [map_sum,map_zsmul]
  apply (dist_triangle _ (b (θ * dot z (m i))) _).trans
  apply (add_le_add near (e _ ((H.width i).mono hh))).trans
  exact (pair_le _).trans (exp_le_exp.mpr (by linarith))

/-- Residue code preserves linear tests taking 0 or 1 values. -/
def Rich (L : Type) [Field L] {F : Type} [AddCommGroup F] [Module L F]
    (v : X → F) (p : ℕ) (m : X → I → ℤ) : Prop :=
  ∀ f : F →ₗ[L] L, ∃ l : I → ZMod p, ∀ i,
    (f (v i) = 0 → ∑ j, m i j • l j = 0) ∧
    (f (v i) = 1 → ∑ j, m i j • l j = 1)

variable {L F Y : Type} [Field L] [AddCommGroup F] [Module L F]
    [Fintype X] [Fintype Y] [Fintype B] [Nonempty B] {p : ℕ} [Fact p.Prime]

/-- Simulate watches. -/
private theorem Model.watch {w : X → K} {a : Y → K} {m : Y × X → I → ℤ}
    (H : Model (effects w a) z m h D) {C g η R budget : ℝ}
    (net : PhaseNet b C) (hb : GoodPhase b) {v : Y × X → F}
    (rich : Rich L v p m)
    (gp : 1 ≤ g) (lg : g = log p) (card : Fintype.card Y < p)
    (hh : h ≤ 30*g) (dim : (Fintype.card (I × B) : ℝ) ≤ exp (30*g))
    (u : B → K) (hu : ∀ j, ‖u j‖ ≤ 1)
    (girth : Girth (many u z) (300*g) R)
    (cost : 360*g*Fintype.card (I × B) + R + C ≤ budget)
    (depth : budget + 30*g ≤ D) :
    (seed p g η u w).Watches b L a v budget := by
  classical
  let row : (I × B → ZMod p) →ₗ[ZMod p] (Y × X → B → ZMod p) :=
    { toFun := fun l i k ↦ ∑ j, block B m (i,k) j • l j
      map_add' := by intros; ext; simp [smul_add,sum_add_distrib]
      map_smul' := by
        intro c l
        ext
        simp [mul_sum,zsmul_eq_mul,mul_left_comm c] }
  let rows := LinearMap.range row
  refine ⟨card,rows,?_,?_⟩
  · intro f
    rintro (k : B)
    obtain ⟨l,hl⟩ := rich f
    let r (j : I × B) := if j.2 = k then l j.1 else 0
    have ev (i t) : row r i t = if t = k then ∑ j, m i j • l j else 0 := by
      change ∑ j, _ = _
      by_cases ht : t = k
      · subst t
        simp [Fintype.sum_prod_type,block,r]
      · simp only [Fintype.sum_prod_type,r,ite_eq_right ht]
        simp [block,Ne.symm ht]
    refine ⟨row r, ⟨r,rfl⟩, fun i ↦ ?_⟩
    constructor
    · intro e
      rintro (t : B)
      exact (ev i t).trans (by rw [(hl i).1 e,ite_self]; rfl)
    · intro e
      exact ⟨(ev i k).trans (by rw [ite_eq_left rfl,(hl i).2 e]; rfl),
        fun t ne ↦ (ev i t).trans (ite_eq_right ne)⟩
  · rintro _ ⟨l,rfl⟩
    obtain ⟨θ,hθ,h⟩ := (H.block_copy u hu).fire net hb gp hh dim girth cost depth l
    refine ⟨θ,hθ,fun y x j ↦ ?_⟩
    have e : a y * (seed p g η u w).coef (x,j) = many u (effects w a) ((y,x),j) :=
      mul_left_comm _ _ _
    rw [e, show (seed p g η u w).g = g from lg.symm]
    exact h _

end

open Filter

variable {K X J I Y B : Type} [NontriviallyNormedField K]
  [Fintype X] [Fintype J] [Fintype I] [Fintype Y] [Fintype B]

private theorem large_mul {a : ℝ} (ha : 0 < a) (r : ℝ) :
    ∀ᶠ g in atTop, r ≤ a*g := by
  filter_upwards [eventually_ge_atTop (r/a)] with g hg
  rw [mul_comm]
  exact (div_le_iff₀ ha).mp hg

private def Amplifies (K X J I B : Type) [NontriviallyNormedField K]
    [Fintype X] [Fintype J] [Fintype I] [Fintype B] (A η g : ℝ) : Prop :=
  ∀ (w : X → K) (h : J → X) (z : K), Function.Injective h →
    Girth (plus w h z) (300*g) (A*g) →
    ∀ (t : I → K), Girth t (300*g) (A*g) →
      ∃ u : B → K, (∀ j, ‖u j‖ ≤ exp (-((A+20)*g))) ∧
      let d := (Fintype.card X + η)*(Fintype.card B * g)
      Girth (many u w) (g+1) d ∧
      Girth (many u (plus w h z)) (g+1) (4*d) ∧
      Girth (many u t) (300*g)
        ((302*Fintype.card I + η)*(Fintype.card B*g))

private theorem amplifies [Ground K] {η A : ℝ} (hp : 0 < η) (ap : 0 < A) :
    ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B),
      ∀ᶠ g in atTop, Amplifies K X J I B A η g := by
  obtain ⟨c,_,hs⟩ := shell K
  obtain ⟨n,hn⟩ := exists_nat_gt ((4*A+100)/η)
  have pn : 0 < n := by
    exact_mod_cast (show (0 : ℝ) < n from lt_trans (by positivity) hn)
  let B := Fin n
  have : Nonempty B := ⟨⟨0,pn⟩⟩
  have rich : 4*A+100 ≤ Fintype.card B * η := by
    rw [show Fintype.card B = n from Fintype.card_fin n]
    exact (div_le_iff₀ hp).mp hn.le
  refine ⟨B,inferInstance,inferInstance,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop c,
    large_mul hp (12*Fintype.card X)] with g g1 gc gx
  have gp : 0 < g := by linarith
  let r := (A+26)*g
  obtain ⟨a,hi,lo⟩ := hs _ (exp_pos (-(A+25)*g))
  have ha : exp (-r) ≤ ‖a‖ := by
    rw [← mul_le_mul_iff_left₀ (exp_pos g), ← exp_add,
      show -r + g = -(A+25)*g by unfold r; ring]
    apply lo.trans
    gcongr
    linarith [add_one_le_exp g]
  intro w h z inj joint t gt
  let c₀ : Check K := ⟨X,w,g+1,by linarith⟩
  let c₁ : Check K := ⟨X ⊕ J,plus w h z,g+1,by linarith⟩
  let c₂ : Check K := ⟨I,t,300*g,by linarith⟩
  let f : Option Bool → Check K
    | none => c₀
    | some false => c₁
    | some true => c₂
  have checks : ∀ i, Girth (f i).x (f i).w (A*g) := by
    have sm := joint.mono (show g+1 ≤ 300*g by linarith) le_rfl
    rintro (_|(_|_))
    · exact sm.comp Sum.inl_injective
    · exact sm
    · exact gt
  obtain ⟨u,small,girth⟩ := amplify B (by simp) f checks a ha
  have pay : A*g + r + 8 ≤ η * (Fintype.card B*g) / 2 := by
    unfold r
    linarith only [g1, mul_le_mul_of_nonneg_right rich gp.le]
  have spare := mul_le_mul_of_nonneg_right gx (Nat.cast_nonneg (α := ℝ) (Fintype.card B))
  have slack : 0 ≤ η * (Fintype.card B*g) := by positivity
  refine ⟨u,fun j ↦ (small j).trans ?_,
    (girth none).mono le_rfl ?_, (girth (some false)).mono le_rfl ?_,
    (girth (some true)).mono le_rfl ?_⟩
  · apply (mul_le_mul (show (3:ℝ) ≤ exp (5*g) by linarith [add_one_le_exp (5*g)])
      hi (by positivity) (by positivity)).trans
    rw [← exp_add]; exact le_of_eq (by congr 1; ring)
  · simp only [Check.cost,f,c₀]
    linarith only [pay,spare,slack]
  · simp only [Check.cost,f,c₁,Fintype.card_sum,Nat.cast_add]
    have hj : (Fintype.card J : ℝ) ≤ Fintype.card X := by
      exact_mod_cast Fintype.card_le_of_injective _ inj
    have nn : 0 ≤ Fintype.card X * (Fintype.card B * g) := by positivity
    linarith only [pay,spare,slack,nn, mul_le_mul_of_nonneg_right hj
      (show 0 ≤ Fintype.card B * (g+3) by positivity)]
  · simp only [Check.cost,f,c₂]
    linarith only [pay,slack, mul_le_mul_of_nonneg_right g1
      (show (0 : ℝ) ≤ Fintype.card I * (Fintype.card B : ℝ) by positivity)]

/-- Device responds to modelled columns by a price-based upper bound. -/
def Prices (d : Device K X) (w : X → K) (g μ τ η D : ℝ) : Prop :=
  ∀ z : K, ∀ {S : Type} [Fintype S] (t : S → K) (m : X ⊕ X → S → ℤ),
    (Fintype.card S : ℝ) ≤ 2*Fintype.card X →
    Model (plus w id z) t m (μ*g) (τ*g) →
      d.Friendly (Fintype.card S + η - Fintype.card X) D z

private theorem prices [Nonempty B] {μ τ η D : ℝ}
    (mp : 0 < μ) (ml : μ ≤ 1) (mc : 6*Fintype.card X*μ ≤ η)
    (pay : D*Fintype.card B + 5 ≤ τ) (hp : 0 < η) :
    ∀ᶠ g in atTop, ∀ (p : ℕ) [Fact p.Prime], g = log p →
      ∀ (u : B → K), (∀ j, ‖u j‖ ≤ 1) →
        ∀ (w : X → K), Prices (seed p g η u w) w g μ τ η D := by
  filter_upwards [large_mul mp 5, large_mul mp (Fintype.card ((X ⊕ X) × B)),
    eventually_ge_atTop 1] with g m5 dim g1
  have gp : 0 < g := zero_lt_one.trans_le g1
  intro p _ lg u hu w z S _ t m card H
  apply seed_friendly lg
  apply (H.block_copy u hu).cover (c := μ*g) (by linarith [add_one_le_exp (μ*g)]) (by positivity)
  · linarith only [mul_le_mul_of_nonneg_right pay gp.le, g1,
      mul_le_mul_of_nonneg_right ml gp.le]
  · rw [Fintype.card_prod,Nat.cast_mul,mul_right_comm,mul_comm (Fintype.card B : ℝ) g,
      ← mul_assoc]
    -- Cancel b on both sides.
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have tax : Fintype.card S * (2*(μ*g) + 5) ≤ η*g := calc
      _ ≤ 2*Fintype.card X * (3*(μ*g)) := by
        gcongr
        linarith
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right mc gp.le]
    linarith only [tax,mul_pos hp gp]

/--
A finite simulation engine from approximate column data. Selects
`μ` (allowed coefficient log width) and `τ` (requested accuracy
log depth), as multiples of digit log `g`.

Input: slots, joint lower test, watch columns and model, with
single-copy `Girth` bounds. Output: device with that lower test,
friendly to any scalar with a low price model, and sensor rows
assuming `Rich` for the watch model.
-/
theorem engine [Ground K] [Nonempty X] {b : PhaseBase K} (hb : GoodPhase b)
    {A η : ℝ} (ap : 0 < A) (hp : 0 < η) (G D : ℝ) :
    ∃ μ τ : ℝ, 0 < μ ∧
      ∀ᶠ g in atTop, ∀ (p : ℕ) [Fact p.Prime], g = log p →
        ∀ (w : X → K) (h : J → X) (z : K), Function.Injective h →
          (∀ i, ‖w i‖ ≤ exp (A*g)) →
          Girth (plus w h z) (300*g) (A*g) →
        ∀ (a : Y → K) (t : I → K) (m : Y × X → I → ℤ),
          Girth t (300*g) (A*g) →
          Model (effects w a) t m (μ*g) (τ*g) →
        ∃ d : Device K X, d.Valid η G ∧ d.Lower (Fintype.card J - η) z ∧
          Prices d w g μ τ η D ∧
          ∀ (L : Type) [Field L] {F : Type} [AddCommGroup F] [Module L F]
            (v : Y × X → F), Rich L v p m →
              d.Watches b L a v (2000*(Fintype.card I + η)*d.unit) := by
  obtain ⟨B,_,_,amp⟩ :=
    amplifies (K := K) (X := X) (J := J) (I := I) hp ap
  have x : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have b1 : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos
  let μ := min 1 (η / (6*Fintype.card X))
  have mp : 0 < μ := by unfold μ; positivity
  have ml : μ ≤ 1 := min_le_left ..
  have mc : 6*Fintype.card X*μ ≤ η := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact min_le_right ..
  let τ := max (D*Fintype.card B+5) (2000*(Fintype.card I+η)*Fintype.card B + 30)
  refine ⟨μ,τ,mp,?_⟩
  have pt : D*Fintype.card B+5 ≤ τ := le_max_left ..
  have st : 2000*(Fintype.card I+η)*Fintype.card B + 30 ≤ τ := le_max_right ..
  obtain ⟨C,_,net⟩ := phaseNet hb
  filter_upwards [amp, prices (K := K) (B := B) mp ml mc pt hp,
    eventually_ge_atTop G, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (Fintype.card X * Fintype.card B : ℝ),
    eventually_ge_atTop (Fintype.card Y : ℝ),
    eventually_ge_atTop (Fintype.card (I × B) : ℝ),
    large_mul hp (8*Fintype.card X), large_mul hp C]
    with g amp price big g1 cap num dim slack cg
  intro p hp' lg w h z inj bound joint a t m gt H
  have gp : 0 < g := zero_lt_one.trans_le g1
  obtain ⟨u,small,gw,gj,gs⟩ := amp w h z inj joint t gt
  have hu (j) : ‖u j‖ ≤ 1 :=
    (small j).trans (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  refine ⟨seed p g η u w, seed_valid lg big cap slack (fun i ↦ ?_) gw,
    seed_lower lg inj gj, price p lg u hu w, ?_⟩
  · rw [many,norm_mul]
    apply (mul_le_mul (small _) (bound _) (norm_nonneg _) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith
  intro L _ F _ _ v rich
  rw [seed_unit lg]
  refine H.watch net hb rich g1 lg ?_ ?_ ?_ u hu gs ?_ ?_
  · have eg : exp g = p := by rw [lg,exp_log (by exact_mod_cast hp'.out.pos)]
    have : (Fintype.card Y : ℝ) < p := by linarith [add_one_le_exp g]
    exact_mod_cast this
  · linarith [mul_le_mul_of_nonneg_right ml gp.le]
  · linarith [add_one_le_exp (30*g)]
  · rw [Fintype.card_prod,Nat.cast_mul]
    linarith only [cg, mul_le_mul_of_nonneg_right b1 (mul_pos hp gp).le, mul_pos hp gp,
      show 0 ≤ (Fintype.card I : ℝ) * Fintype.card B * g by positivity]
  · linarith only [mul_le_mul_of_nonneg_right st gp.le]

end OAI.ArithmeticGeometry.Langlands.Pack.Sim
