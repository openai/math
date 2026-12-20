module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Length
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-!
# Length of an approximate matrix square

Square of finite free ℤ/(ℓ^n)-modules, each row a square matrix.
If both horizontal matrices lift to ℤ_ℓ and are invertible with at
most ⌊n/2⌋ digits loss each, *no lift of the vertical maps is needed*:
the length difference between the double kernel and double cokernel
is still the valuation difference of the two determinants.

Indeed ℓ^n times inverse gives a canonical comparison coker→ker,
compatible with the square. The two inverse losses sum to at most n.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Function

variable {ℓ : ℕ} [Fact ℓ.Prime]

section

open Module Submodule

lemma pow_associated {x : ℤ_[ℓ]} (hx : x ≠ 0) :
    Associated ((ℓ : ℤ_[ℓ]) ^ x.valuation) x :=
  ⟨PadicInt.unitCoeff hx, (mul_comm _ _).trans (PadicInt.unitCoeff_spec hx).symm⟩

lemma card_padQuot {x : ℤ_[ℓ]} (hx : x ≠ 0) :
    Nat.card (ℤ_[ℓ] ⧸ (Ideal.span {x})) = ℓ ^ x.valuation := by
  rw [← Ideal.span_singleton_eq_span_singleton.mpr (pow_associated hx),
    ← PadicInt.ker_toZModPow,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective
      (ZMod.ringHom_surjective _)).toEquiv, Nat.card_zmod]

local notation "R" => ℤ_[ℓ]

-- Adapted SNF argument from OAI.NumberTheory.Transcendence.Modularity.Volume.Growth.length_coker
-- (here proving card directly, bypassing comparison with Module.length)
private lemma card_quot_det {M : Type*}
    [AddCommGroup M] [Module R M] [Free R M] [Module.Finite R M]
    (f : M →ₗ[R] M) (hf : Injective f) :
    Nat.card (M ⧸ LinearMap.range f) = Nat.card (R ⧸ Ideal.span {LinearMap.det f}) := by
  classical
  let e := LinearEquiv.ofInjective f hf
  let h := e.symm.finrank_eq
  let b := Free.chooseBasis R M
  let a := smithNormalFormCoeffs b h
  let u := smithNormalFormTopBasis b h
  let v := (smithNormalFormBotBasis b h).map e.symm
  have ev : f ∘ v = fun i => a i • u i := by
    funext i
    rw [Function.comp_apply, Basis.map_apply]
    change (e (e.symm _) : M) = _
    rw [LinearEquiv.apply_symm_apply]
    exact smithNormalFormBotBasis_def b h i
  have det : LinearMap.det f * u.det v = ∏ i, a i := by
    rw [← u.det_comp, ev, AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one]
  have assoc : Associated (LinearMap.det f) (∏ i, a i) :=
    ⟨(u.isUnit_det v).unit, det⟩
  rw [Nat.card_congr ((LinearMap.range f).quotientEquivPiSpan b h).toEquiv, Nat.card_pi,
    Ideal.span_singleton_eq_span_singleton.mpr assoc]
  generalize (Finset.univ : Finset (Free.ChooseBasisIndex R M)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, card_padQuot one_ne_zero]; simp
  | @insert i s hi ih =>
    have hn j : a j ≠ 0 := smithNormalFormCoeffs_ne_zero b h j
    have hp : ∏ j ∈ s, a j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => hn _
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ih, card_padQuot (hn i), card_padQuot hp,
      card_padQuot (mul_ne_zero (hn i) hp), PadicInt.valuation_mul (hn i) hp, pow_add]

end

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n t : ℕ}

abbrev redMat (n : ℕ) (A : Matrix ι ι ℤ_[ℓ]) :
    (ι → ZMod (ℓ^n)) →+ (ι → ZMod (ℓ^n)) :=
  (A.map (PadicInt.toZModPow n)).toLin'.toAddMonoidHom

section

private def red (n : ℕ) : (ι → ℤ_[ℓ]) →+ (ι → ZMod (ℓ^n)) :=
  AddMonoidHom.pi fun i => (PadicInt.toZModPow n).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)

omit [Fintype ι] [DecidableEq ι] in
private lemma red_surj : Surjective (red (ι := ι) (ℓ := ℓ) n) :=
  Surjective.piMap fun _ => ZMod.ringHom_surjective (PadicInt.toZModPow (p := ℓ) n)

omit [Fintype ι] [DecidableEq ι] in
private lemma red_zero (x : ι → ℤ_[ℓ]) :
    red n x = 0 ↔ ∃ y, x = (ℓ^n) • y := by
  simp only [funext_iff, red, AddMonoidHom.pi_apply, AddMonoidHom.comp_apply,
    Pi.evalAddMonoidHom_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
    Pi.zero_apply, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton,
    nsmul_eq_mul, Nat.cast_pow]
  exact Classical.skolem

private lemma red_mul (A : Matrix ι ι ℤ_[ℓ]) (x : ι → ℤ_[ℓ]) :
    red n (A.toLin' x) = redMat n A (red n x) := by
  exact funext ((PadicInt.toZModPow n).map_mulVec A x)


variable {A B : Matrix ι ι ℤ_[ℓ]}

private lemma lin_id (h : A * B = (ℓ ^ t) • 1) (x) :
    A.toLin' (B.toLin' x) = (ℓ ^ t) • x := by
  rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, h, map_nsmul, Matrix.toLin'_one]
  rfl

private lemma red_id (h : A * B = (ℓ ^ t) • 1) (x) :
    redMat n A (redMat n B x) = (ℓ ^ t) • x := by
  obtain ⟨y,rfl⟩ := red_surj x
  rw [← red_mul, ← red_mul, lin_id h, map_nsmul]

private lemma lin_inj (h : A * B = (ℓ ^ t) • 1) : Injective B.toLin' := by
  intro x y e
  have z : ℓ^t • x = ℓ^t • y := by rw [← lin_id h, ← lin_id h, e]
  exact smul_right_injective _ (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero) z

private lemma exact_lift (h : A * B = (ℓ ^ n) • 1) (h' : B * A = (ℓ ^ n) • 1) (x) :
    redMat n A (red n x) = 0 ↔ x ∈ LinearMap.range B.toLin' := by
  rw [← red_mul, red_zero]
  constructor
  · rintro ⟨y,e⟩
    exact ⟨y, lin_inj h' ((lin_id h y).trans e.symm)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y, lin_id h y⟩

private lemma periodic (h : A * B = (ℓ ^ n) • 1) (h' : B * A = (ℓ ^ n) • 1) :
    (redMat n A).ker = (redMat n B).range := by
  ext x
  constructor
  · obtain ⟨x,rfl⟩ := red_surj x
    intro e
    obtain ⟨y,rfl⟩ := (exact_lift h h' x).mp e
    exact ⟨red n y, (red_mul B y).symm⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := red_surj x
    rw [← red_mul]
    exact (exact_lift h h' _).mpr ⟨y,rfl⟩


private lemma ker_length (h : A * B = (ℓ ^ n) • 1) (h' : B * A = (ℓ ^ n) • 1) :
    len ℓ (redMat n A).ker = A.det.valuation := by
  let f := (redMat n B).comp (red n)
  have hk : f.ker = (LinearMap.range A.toLin').toAddSubgroup :=
    SetLike.ext (exact_lift h' h)
  have hr : f.range = (redMat n B).range := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨red n y,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨y,rfl⟩ := red_surj y
      exact ⟨y,rfl⟩
  have hd : A.det ≠ 0 := by
    rw [← LinearMap.det_toLin', Ne, LinearMap.det_eq_zero_iff_ker_ne_bot]
    exact not_not.mpr (LinearMap.ker_eq_bot.mpr (lin_inj h'))
  rw [periodic h h', ← hr,
    ← len_congr _ (QuotientAddGroup.quotientKerEquivRange f).toEquiv, hk]
  change len ℓ (_ ⧸ LinearMap.range A.toLin') = _
  rw [len, card_quot_det A.toLin' (lin_inj h'), LinearMap.det_toLin', card_padQuot hd]
  simp

end

/-- Invertible with cost at most t digits. -/
def InvCost (A : Matrix ι ι ℤ_[ℓ]) (t : ℕ) : Prop :=
  ∃ B, A * B = (ℓ ^ t) • 1 ∧ B * A = (ℓ ^ t) • 1

section
variable {A : Matrix ι ι ℤ_[ℓ]}

lemma invCost_of_det (hd : A.det ≠ 0) (ht : A.det.valuation ≤ t) : InvCost A t := by
  obtain ⟨a, ha⟩ := (pow_associated hd).symm.dvd.trans (pow_dvd_pow _ ht)
  refine ⟨a • A.adjugate, ?_, ?_⟩
  · rw [mul_smul_comm, Matrix.mul_adjugate, smul_smul, mul_comm, ← ha, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  · rw [smul_mul_assoc, Matrix.adjugate_mul, smul_smul, mul_comm, ← ha, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]


private lemma cost_extend_aux {B : Matrix ι ι ℤ_[ℓ]}
    (h : A * B = (ℓ ^ t) • 1) (h' : B * A = (ℓ ^ t) • 1) (ht : t ≤ n) :
    A * ((ℓ ^ (n-t)) • B) = (ℓ ^ n) • 1 ∧
    ((ℓ ^ (n-t)) • B) * A = (ℓ ^ n) • 1 := by
  rw [mul_smul_comm, smul_mul_assoc, h, h', smul_smul, ← pow_add, Nat.sub_add_cancel ht]
  exact ⟨rfl,rfl⟩

lemma InvCost.of_le (h : InvCost A t) (ht : t ≤ n) : InvCost A n := by
  obtain ⟨_,h₁,h₂⟩ := h
  exact ⟨_, cost_extend_aux h₁ h₂ ht⟩

lemma len_red_ker (h : InvCost A n) : len ℓ (redMat n A).ker = A.det.valuation := by
  obtain ⟨_,h₁,h₂⟩ := h
  exact ker_length h₁ h₂

lemma red_ker_killed (h : InvCost A t) (x) (hx : redMat n A x = 0) :
    ℓ ^ t • x = 0 := by
  obtain ⟨_,_,h₂⟩ := h
  rw [← red_id h₂, hx, map_zero]

private lemma redMat_nsmul (c : ℕ) (x) :
    redMat n (c • A) x = c • redMat n A x := by
  obtain ⟨y,rfl⟩ := red_surj x
  rw [← red_mul, ← red_mul, ← map_nsmul (red n), map_nsmul Matrix.toLin']
  rfl

end

section finite

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

lemma len_map (p : ℕ) [Fact p.Prime] (f : X →+ Y) (H : AddSubgroup X) [Finite H] :
    len p H = len p ↥(H ⊓ f.ker) + len p (H.map f) := by
  let i := AddSubgroup.inclusion (show H ⊓ f.ker ≤ H from inf_le_left)
  have ex : Exact i (f.comp H.subtype) := by
    intro x
    constructor
    · exact fun h => ⟨⟨x.val,x.property,h⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact y.property.2
  rw [len_exact _ ex, len_range_inj _ (AddSubgroup.inclusion_injective _)]
  change _ + len p (f.comp H.subtype).range = _
  rw [AddMonoidHom.range_comp, AddSubgroup.range_subtype]

private lemma square_aux [Finite X] [Finite Y]
    (f : X →+ X) (g : Y →+ Y) (u v : X →+ Y)
    (a : X →+ X) (b : Y →+ Y)
    (ha : f.ker = a.range) (hb : b.ker = g.range)
    (h : ∀ x, u (a x) = b (v x)) :
    len ℓ ↥(f.ker ⊓ u.ker) - len ℓ (Y ⧸ (g.range ⊔ v.range)) =
    len ℓ f.ker - len ℓ g.ker := by
  have eq : (g.range ⊔ v.range).map b = f.ker.map u := by
    rw [AddSubgroup.map_sup, ← hb, show b.ker.map b = ⊥ by simp, bot_sup_eq, ha,
      ← AddMonoidHom.range_comp, ← AddMonoidHom.range_comp]
    congr 1
    exact DFunLike.ext _ _ fun x => (h x).symm
  have s := len_map ℓ b (g.range ⊔ v.range)
  rw [eq,hb,inf_of_le_right le_sup_left] at s
  have := len_subgroup ℓ (g.range ⊔ v.range)
  have := len_ker_add_range ℓ g
  have := len_map ℓ u f.ker
  omega

end finite


/-- The length-difference formula. See `invCost_of_det` for the common special
case where even the determinant valuations are ≤ n/2. -/
theorem len_square (A : Matrix ι ι ℤ_[ℓ]) (B : Matrix κ κ ℤ_[ℓ])
    (u v : (ι → ZMod (ℓ^n)) →+ (κ → ZMod (ℓ^n)))
    (comm : ∀ x, v (redMat n A x) = redMat n B (u x))
    (hA : InvCost A (n/2)) (hB : InvCost B (n/2)) :
    len ℓ ↥((redMat n A).ker ⊓ u.ker) -
      len ℓ ((κ → ZMod (ℓ^n)) ⧸ ((redMat n B).range ⊔ v.range)) =
    (A.det.valuation : ℤ) - B.det.valuation := by
  let t := n/2
  have ht : t ≤ n := Nat.div_le_self _ _
  rw [← len_red_ker (hA.of_le ht), ← len_red_ker (hB.of_le ht)]
  obtain ⟨A',a,a'⟩ := hA
  obtain ⟨B',b,b'⟩ := hB
  obtain ⟨a₁,a₂⟩ := cost_extend_aux a a' ht
  obtain ⟨b₁,b₂⟩ := cost_extend_aux b b' ht
  refine square_aux _ _ _ _ _ _ (periodic a₁ a₂) (periodic b₂ b₁) ?_
  intro x
  have h : ℓ^t • u (redMat n A' x) = ℓ^t • redMat n B' (v x) := by
    rw [← red_id b', ← comm, red_id a, map_nsmul, map_nsmul]
  rw [redMat_nsmul, redMat_nsmul, map_nsmul]
  obtain ⟨d,e⟩ := pow_dvd_pow ℓ (show t ≤ n-t by omega)
  rw [e, mul_comm, mul_smul, h, ← mul_smul]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
