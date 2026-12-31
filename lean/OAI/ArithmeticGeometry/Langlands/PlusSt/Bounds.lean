module

public import OAI.ArithmeticGeometry.Langlands.PlusSt.Smooth
public import OAI.NumberTheory.Langlands.PeriodMatrix
public import OAI.NumberTheory.Langlands.PeriodGrade
import OAI.NumberTheory.Langlands.BarEval
import OAI.NumberTheory.Langlands.PeriodConstants

/-!
# Filtration bounds for smooth matrices

Transfer Hodge-Tate bounds to pole bounds on periods and coperiods.
The projective-gen step is the strictness in filtered de Rham
comparison (`gen_fil`).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands.PlusSt

open NumberTheory.Langlands

open Filter TensorBase Module
open scoped TensorProduct Topology

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Algebra ℚ_[p] E]
variable {ι G : Type}

theorem bar_fil (x : E ⊗[ℚ_[p]] QpBar p) : bar p E x ∈ fil p E 0 :=
  mem_baseChange.mpr fun L => by rw [coeff_over]; exact BdR.bar_mem_fil _

theorem bar_injective : Function.Injective (bar p E) := over_inj (algebraMap (QpBar p) (BdR p)).injective

variable [PeriodRingFacts] {l : Filter G} {i : G → Gp p}

theorem smooth_lift (hi : 𝓝 1 ≤ l.map i)
    {x : Dr p E} (hx : ∀ᶠ g in l, galDr p E (i g) x = x) :
    ∃ z, bar p E z = x := by
  refine over_lifts _ fun L => BdR.smooth _ (hi (eventually_map.mpr ?_))
  exact hx.mono fun g heq => (coeff_over _ _ _).symm.trans (congrArg (coeff L) heq)

theorem smooth_fil (hi : 𝓝 1 ≤ l.map i)
    {x : Dr p E} (hx : ∀ᶠ g in l, galDr p E (i g) x = x) : x ∈ fil p E 0 := by
  obtain ⟨z, rfl⟩ := smooth_lift hi hx
  exact bar_fil z

theorem matrix_lift (hi : 𝓝 1 ≤ l.map i)
    {M : Matrix ι ι (Dr p E)} (h : ∀ᶠ g in l, M.map (galDr p E (i g)) = M) :
    ∃ P : Matrix ι ι _, P.map (bar p E) = M := by
  have hl (a b : ι) := smooth_lift hi (x := M a b) (h.mono fun _ e => Matrix.ext_iff.mpr e a b)
  choose z hz using hl
  exact ⟨Matrix.of z, Matrix.ext hz⟩

variable [Fintype ι] {ρ : G → Matrix ι ι E}
variable {Y Z : Matrix ι ι (St p E)}

def SmoothDR (l : Filter G) (i : G → Gp p) (ρ : G → Matrix ι ι E) (W : Matrix ι ι (Dr p E)) :=
  ∀ᶠ g in l, (ρ g).map (algebraMap _ _) * W.map (galDr p E (i g)) = W

def CosmoothDR (l : Filter G) (i : G → Gp p) (ρ : G → Matrix ι ι E)
    (T : Matrix ι ι (Dr p E)) :=
  ∀ᶠ g in l, T.map (galDr p E (i g)) = T * (ρ g).map (algebraMap _ _)

variable {W T : Matrix ι ι (Dr p E)}

theorem Smooth.dr [DecidableEq ι] (h : Smooth l i ρ Y) :
    SmoothDR l i ρ (Y.map (st p E)) :=
  h.mono fun _ e => map_period_matrix e (st p E).toRingHom (st p E).commutes (st_gal _)

theorem Cosmooth.dr (h : Cosmooth l i ρ Z) :
    CosmoothDR l i ρ (Z.map (st p E)) := by
  refine h.mono fun g e => ?_
  rw [show (Z.map (st p E)).map (galDr p E (i g)) = (Z.map (gal p E (i g))).map (st p E)
      from Matrix.ext fun _ _ => (st_gal _ _).symm, e, Matrix.map_mul]
  congr 1
  exact Matrix.ext fun _ _ => (st p E).commutes _

omit [PeriodRingFacts] in
theorem SmoothDR.inv [DecidableEq ι] (h : SmoothDR l i ρ W) (ht : W * T = 1) :
    CosmoothDR l i ρ T := by
  refine h.mono fun g e => ?_
  rw [← Matrix.one_mul (T.map _), ← mul_eq_one_comm.mp ht, Matrix.mul_assoc, ← e]
  rw [Matrix.mul_assoc ((ρ g).map _), ← Matrix.map_mul, ht,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

theorem CosmoothDR.lift (h : CosmoothDR l i ρ T) (hi : 𝓝 1 ≤ l.map i) (h' : SmoothDR l i ρ W) :
    ∃ P : Matrix ι ι _, P.map (bar p E) = T * W := by
  refine matrix_lift hi ((h.and h').mono fun g ⟨ht, hw⟩ => ?_)
  rw [Matrix.map_mul, ht, Matrix.mul_assoc, hw]

theorem SmoothDR.bound [DecidableEq ι] {U : Matrix ι ι (Dr p E)}
    (h : SmoothDR l i ρ U) (hi : 𝓝 1 ≤ l.map i)
    (hw : SmoothDR l i ρ W) (hu : IsUnit W) {n : ℤ} (hb : ∀ a b, W a b ∈ fil p E n) :
    ∀ a b, U a b ∈ fil p E n := by
  obtain ⟨S, e⟩ := hu.exists_right_inv
  obtain ⟨P, hP⟩ := (hw.inv e).lift hi h
  rw [← Matrix.one_mul U, ← e, Matrix.mul_assoc, ← hP]
  exact fun a b => Submodule.sum_mem _ fun k _ =>
    (add_zero n) ▸ fil_mul (hb a k) (bar_fil (P k b))

variable [DecidableEq ι] [Group G] {X : FRep E G} {j : G →* Gp p}
variable {b : Basis ι E X}

theorem Smooth.bound (h : Smooth l j (X.toMatrix b) Y)
    (ha : X.DRAdmissible j) (hj : IsOpen (Set.range j)) (hl : 𝓝 1 ≤ l.map j)
    {n : ℤ} (hb : X.DdR j ≤ X.DdRFil j n) :
    ∀ u v, st p E (Y u v) ∈ fil p E n := by
  have := fixedBase.finite hj
  have := Infinite.of_injective (algebraMap ℚ_[p] E) (algebraMap ℚ_[p] E).injective
  obtain ⟨M, hu, he⟩ := FRep.Admissible.matrix ha (BdR.regular hj) b
  refine h.dr.bound hl (W := M) (Eventually.of_forall he) hu fun u v => ?_
  have hv := hb ((X.mem_periods_col_iff (BdR.rep j) b).mpr he v)
  have hf := (PT.mem_fil_coords b).mp hv.2 u
  rwa [LinearEquiv.apply_symm_apply] at hf

theorem CosmoothDR.period (h : CosmoothDR l j (X.toMatrix b) T) (hl : 𝓝 1 ≤ l.map j)
    {y} (hy : y ∈ X.DdR j) (u : ι) :
    T.mulVec (PT.coords b y) u ∈ fil p E 0 := by
  refine smooth_fil hl (h.mono fun g he => ?_)
  let f := (galDr p E (j g)).toRingHom
  refine (f.map_mulVec _ _ _).trans ?_
  change (T.map (galDr p E (j g))).mulVec _ _ = _
  rw [he, ← Matrix.mulVec_mulVec]
  exact congrArg (fun v => T.mulVec v u) ((X.mem_periods_coords_iff _ b).mp hy g)

variable [Sen.TateH0]

/-- Test rows on filtered periods instead of vectors. -/
theorem row_test (b : Basis ι E X)
    (ha : X.DRAdmissible j) (hj : IsOpen (Set.range j)) {n : ℤ} (u : ι)
    (hb : ∀ (m : ℤ) y, y ∈ X.DdRFil j m → T.mulVec (PT.coords b y) u ∈ fil p E (n + m))
    (v : ι) : T u v ∈ fil p E n := by
  let c : ι → Dr p E := Pi.single v 1
  have hc : (PT.coords b).symm c ∈ PT.fil p E X 0 := by
    rw [PT.mem_fil_coords b, LinearEquiv.apply_symm_apply]
    intro i
    by_cases h : i = v
    · simpa [c, h] using (fil_one (p := p) (E := E))
    · simp [c, h]
  rw [show T u v = T.mulVec c u from by simp [c, Matrix.mulVec_single],
    ← (PT.coords b).apply_symm_apply c]
  refine ha.gen_fil hj (C := fun x => T.mulVec (PT.coords b x) u ∈ fil p E n) hc ?_ ?_ ?_
  · simp
  · intro m y hy a h
    rw [show PT.coords b (PT.rmul _ _ _ a y) = ((1 : E) ⊗ₜ[ℚ_[p]] a) • PT.coords b y
      from funext (PT.coords_rmul b a y), Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact fil_anti (by omega : n ≤ 0 - m + (n + m)) (fil_mul (tmul_mem_baseChange _ h) (hb m y hy))
  · intro y z hy hz
    rw [map_add, Matrix.mulVec_add, Pi.add_apply]
    exact Submodule.add_mem _ hy hz

theorem Cosmooth.bound (h : Cosmooth l j (X.toMatrix b) Z)
    (ha : X.DRAdmissible j) (hj : IsOpen (Set.range j)) (hl : 𝓝 1 ≤ l.map j)
    {n : ℤ} (hb : X.DdRFil j (1 - n) = ⊥) :
    ∀ u v, st p E (Z u v) ∈ fil p E n := by
  refine fun u => row_test (T := Z.map (st p E)) b ha hj u fun m y hy => ?_
  by_cases hm : 1 - n ≤ m
  · have h0 : y ∈ X.DdRFil j (1 - n) := ⟨hy.1, PT.fil_anti hm hy.2⟩
    rw [hb, Submodule.mem_bot] at h0
    simp [h0]
  · exact fil_anti (by omega : n + m ≤ 0) (h.dr.period hl hy.1 u)

end OAI.ArithmeticGeometry.Langlands.PlusSt
