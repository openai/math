module
import OAI.LinearAlgebra.TensorProduct.Induction
public import OAI.NumberTheory.BSD.C02.Model.Exists
import OAI.NumberTheory.BSD.C02.Model.SlotAlgebra
import OAI.NumberTheory.BSD.C02.Model.Cell
import OAI.NumberTheory.BSD.C02.Model.Round
import OAI.NumberTheory.RankCircuits.Spindle.Different
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Construction of the local prism tower

* Invariant descent of coefficients
* Frame construction and invariance of overlap
* Simultaneous prism
* Choosing the tower

This establishes `towerExists`. We import `SlotAlgebra` for its basic lemmas
on maps of coefficient rings as a function of the field.
-/

noncomputable section
set_option autoImplicit false

/-!
## Invariant descent of coefficients

The coefficient ring C(F) in a prism is R tensor O_F. We need that
inside C(K) the invariants under Gal(K/F) are precisely C(F). We
use flatness over ℤ (to preserve the equalizer). Also some lemmas on
field and evaluation compatibility.
-/

namespace OAI.NumberTheory.BSD.C02

open RankCircuits NumberField

variable {F E K : NF}

namespace NF

/-- Action on rings of integers, as a linear map. -/
def integersLinear (f : F →ₐ[ℚ] K) : 𝓞 F →ₗ[ℤ] 𝓞 K :=
  (RingOfIntegers.mapRingHom f.toRingHom).toIntAlgHom.toLinearMap

lemma integersLinear_injective (f : F →ₐ[ℚ] K) : Function.Injective (integersLinear f) :=
  fun _ _ h => Subtype.ext <| f.injective <| congrArg Subtype.val h

lemma fixed_of_galois {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    [Algebra A B] [IsGalois ℚ B] (x : B) (h : ∀ σ : Gal(B/A), σ x = x) :
    x ∈ Set.range (algebraMap A B) := by
  have := IsGalois.tower_top_of_isGalois ℚ A B
  have : Module.Finite A B := Module.Finite.of_restrictScalars_finite ℚ A B
  exact (IsGalois.mem_range_algebraMap_iff_fixed x).mpr h

lemma inclusion_fixed (leF : F ≤ K) (x : K) :
    x ∈ Set.range (inclusion leF) ↔ ∀ σ, res leF σ = 1 → σ x = x := by
  constructor
  · rintro ⟨y, rfl⟩ σ h
    rw [← res_inclusion, h]
    rfl
  · let := (inclusion leF).toAlgebra
    intro h
    change x ∈ Set.range (algebraMap F K)
    apply fixed_of_galois
    intro σ
    apply h (σ.restrictScalars ℚ)
    exact AlgEquiv.ext fun y => (inclusion leF).injective
      ((res_inclusion leF (σ.restrictScalars ℚ) y).trans (σ.commutes y))

lemma integers_fixed (leF : F ≤ K) (x : 𝓞 K) :
    x ∈ Set.range (integersLinear (inclusion leF)) ↔
      ∀ σ, res leF σ = 1 → integersLinear σ.toAlgHom x = x := by
  constructor
  · rintro ⟨y, rfl⟩ σ h
    exact Subtype.ext ((inclusion_fixed leF _).mp ⟨y, rfl⟩ σ h)
  · intro h
    obtain ⟨y, e⟩ := (inclusion_fixed leF (x : K)).mpr fun σ hs => congrArg Subtype.val (h σ hs)
    refine ⟨⟨y, ?_⟩, Subtype.ext e⟩
    apply (isIntegral_algHom_iff ((inclusion leF).restrictScalars ℤ) _).mp
    · exact e.symm ▸ x.property
    · exact (inclusion leF).injective

end NF

open TensorProduct in
set_option backward.isDefEq.respectTransparency false in
/-- Flat tensoring preserves simultaneous equalizers. -/
lemma tensor_invariants
    {A B M ι : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    [Module.Flat ℤ M] [Finite ι]
    (f : A →ₗ[ℤ] B) (g : ι → B →ₗ[ℤ] B)
    (h : ∀ y, y ∈ Set.range f ↔ ∀ i, g i y = y)
    (x : M ⊗[ℤ] B) :
    x ∈ Set.range (f.lTensor M) ↔ ∀ i, (g i).lTensor M x = x := by
  classical
  let := Fintype.ofFinite ι
  let d : B →ₗ[ℤ] ι → B := LinearMap.pi fun i => g i - LinearMap.id
  have e : Function.Exact f d := by
    intro y
    rw [h, funext_iff]
    exact forall_congr' fun _ => sub_eq_zero
  rw [← Module.Flat.lTensor_exact M e x,
    ← (piRight ℤ ℤ M (fun _ : ι => B)).injective.eq_iff, map_zero, funext_iff]
  have t i : piRight ℤ ℤ M (fun _ : ι => B) (d.lTensor M x) i =
      (g i).lTensor M x - x := by
    induction x using TensorProduct.inductionWithZero with
    | zero => rw [map_zero, map_zero, map_zero, sub_self]; rfl
    | add x y a b => rw [map_add, map_add, Pi.add_apply, a, b, map_add, add_sub_add_comm]
    | tmul m y =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, piRight_apply, piRightHom_tmul]
      exact tmul_sub _ _ _
  exact forall_congr' fun i => by rw [t, Pi.zero_apply, sub_eq_zero]

namespace RingPrism

variable {p : Nat.Primes} (P : RingPrism p)

lemma flat : Module.Flat ℤ P.R := by
  let j : WPrism.Shift P.J := ⟨P.J, le_rfl⟩
  have : CharZero P.R := ⟨fun {_ _} e => Nat.cast_injective (R := Cp p) <| by
    simpa only [map_natCast] using congrArg (P.ζ j) e⟩
  infer_instance

open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false in
lemma mapC_lTensor (f : F →ₐ[ℚ] K) :
    ⇑(P.mapC f) = ⇑((NF.integersLinear f).lTensor P.R) := by
  change ⇑(P.coeffMap f) = _
  funext x
  induction x using TensorProduct.inductionWithZero with
  | zero => rw [RingHom.map_zero, map_zero]
  | add x y a b => rw [RingHom.map_add, map_add, a, b]
  | tmul x y =>
    rw [LinearMap.lTensor_tmul, coeffMap, Over.lift_tmul, RingHom.comp_apply,
      Over.ofL_mul_ofR]
    rfl

lemma mapC_injective (f : F →ₐ[ℚ] K) : Function.Injective (P.mapC f) := by
  have := P.flat
  rw [mapC_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (NF.integersLinear_injective f)

lemma inclC_injective (leF : F ≤ K) : Function.Injective (P.inclC leF) :=
  P.mapC_injective _

/-- The invariants after coefficient extension. -/
lemma range_inclC (leF : F ≤ K) (x : P.C K) :
    x ∈ Set.range (P.inclC leF) ↔
      ∀ σ : K.Gal, NF.res leF σ = 1 → P.mapC σ.toAlgHom x = x := by
  have := P.flat
  let f := NF.integersLinear (NF.inclusion leF)
  let g (σ : {σ : K.Gal // NF.res leF σ = 1}) := NF.integersLinear σ.val.toAlgHom
  have h (y) : y ∈ Set.range f ↔ ∀ σ, g σ y = y :=
    (NF.integers_fixed leF y).trans (by rw [Subtype.forall])
  rw [inclC, mapC_lTensor]
  refine (tensor_invariants f g h x).trans ?_
  exact Subtype.forall.trans (forall_congr' fun σ => forall_congr' fun _ => by
    rw [mapC_lTensor]
    rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Induction on the coefficient ring. -/
@[elab_as_elim] lemma inductionC {P : RingPrism p} {motive : P.C F → Prop}
    (x : P.C F) (zero : motive 0) (add : ∀ y z, motive y → motive z → motive (y + z))
    (tensor : ∀ r a, motive (algebraMap P.R (P.C F) r * P.ofO F a)) : motive x :=
  TensorProduct.inductionWithZero (motive := motive) x zero
    (fun r a => (Over.ofL_mul_ofR r a) ▸ tensor r a) add

lemma mapC_comp (g : E →ₐ[ℚ] K) (f : F →ₐ[ℚ] E) (x : P.C F) :
    P.mapC g (P.mapC f x) = P.mapC (g.comp f) x := by
  induction x using inductionC with
  | zero => rw [RingHom.map_zero, RingHom.map_zero, RingHom.map_zero]
  | add x y a b => rw [RingHom.map_add, RingHom.map_add, RingHom.map_add, a, b]
  | tensor r a =>
    simp only [RingHom.map_mul, mapC_algebraMap, mapC_ofO]
    rfl

lemma inclC_trans (leFE : F ≤ E) (leE : E ≤ K) (x : P.C F) :
    P.inclC leE (P.inclC leFE x) = P.inclC (leFE.trans leE) x :=
  P.mapC_comp (NF.inclusion leE) (NF.inclusion leFE) x

lemma mapC_incl (leF : F ≤ K) (τ : K.Gal) (x : P.C F) :
    P.mapC τ.toAlgHom (P.inclC leF x) =
      P.inclC leF (P.mapC (NF.res leF τ).toAlgHom x) := by
  rw [inclC, mapC_comp, mapC_comp]
  exact congrArg (fun f => P.mapC f x)
    (AlgHom.ext fun a => (NF.res_inclusion leF τ a).symm)

open WPrism

variable (w : FinEmb F p) (i : Node F P.J)

def evalC : P.C F →+* Cp p :=
  P.eval w i

lemma evalC_algebraMap (x : P.R) :
    P.evalC w i (algebraMap P.R (P.C F) x) = P.ζ i.1 x :=
  Over.lift_ofL ..

lemma evalC_u : P.evalC w i (P.uC F) = P.ζ i.1 P.u :=
  P.evalC_algebraMap ..

lemma evalC_ofO (x : 𝓞 F) : P.evalC w i (P.ofO F x) = w (i.2 x) :=
  Over.lift_ofR ..

set_option backward.isDefEq.respectTransparency false in
lemma eval_atColor (x : P.T F) :
    Over.atColor (P.ζ i.1) w i.2 x = P.evalC w i x := by
  change _ = P.eval w i x
  induction x using TensorProduct.inductionWithZero with
  | zero => rw [RingHom.map_zero, RingHom.map_zero]
  | add x y a b => rw [RingHom.map_add, RingHom.map_add, a, b]
  | tmul r a => rw [Over.atColor_tmul, eval, Over.lift_tmul]; rfl

end RingPrism

open RankCircuits.WPrism

/-- Restriction at a fixed residue characteristic. -/
abbrev resEmb {p : Nat.Primes} (leF : F ≤ K) (w : FinEmb K p) : FinEmb F p :=
  w.comp (NF.inclusion leF).toRingHom

lemma RingPrism.evalC_incl {p : Nat.Primes} (P : RingPrism p)
    (leF : F ≤ K) (w : FinEmb K p)
    (j : Shift P.J) (τ : K.Gal) (x : P.C F) :
    P.evalC w (j, τ) (P.inclC leF x) =
      P.evalC (resEmb leF w) (j, NF.res leF τ) x := by
  induction x using RingPrism.inductionC with
  | zero => rw [RingHom.map_zero, RingHom.map_zero, RingHom.map_zero]
  | add x y a b => rw [RingHom.map_add, RingHom.map_add, RingHom.map_add, a, b]
  | tensor r a =>
    rw [RingHom.map_mul, RingHom.map_mul, RingHom.map_mul, inclC, mapC_algebraMap, mapC_ofO,
      evalC_algebraMap, evalC_algebraMap, evalC_ofO, evalC_ofO]
    exact congrArg (fun z => P.ζ j r * w z) (NF.res_inclusion leF τ a).symm

end OAI.NumberTheory.BSD.C02

/-!
## Frame construction and invariance of overlap

A frame packages a small set of primitive properties of a branch system for one
field. We can produce these at the top field with the Spindle construction. In
that case we also get the same-shift overlap formula in terms of the different.
We show this extra formula is automatic for any frame: normalized off-diagonal overlaps
are intrinsic, computable as distances between pairs of local embeddings.

Consequently any frame yields the full branch packet of the prism. The proofs
of several of the properties are adapted from `OAI.NumberTheory.RankCircuits.Spindle.Nodes`,
as is the basic construction from `OAI.NumberTheory.RankCircuits.Spindle.Prism`.
-/

namespace OAI.NumberTheory.BSD.C02.RingPrism

open RankCircuits WPrism NumberField

variable {p : Nat.Primes} {F : NF}

def ρ (P : RingPrism p) (j : Shift P.J) := ‖P.ζ j P.u‖

/-- Extra facts on the coefficient base in this construction. -/
structure Surf (P : RingPrism p) : Prop where
  Xi_reg (j) : IsRegular (P.Xi j)
  Xi_dvd (j x) : P.Xi j ∣ x ↔ P.ζ j x = 0
  bound (j x) : ‖P.ζ j x‖ ≤ 1
  unit_norm (j x) : IsUnit x ↔ ‖P.ζ j x‖ = 1
  peel (j x) (h : ¬ IsUnit x) : ∃ a b, x = P.u * a + P.Xi j * b
  quotient (j x y) (h : ‖P.ζ j x‖ ≤ ‖P.ζ j y‖) :
    P.ζ j x / P.ζ j y ∈ (P.ζ j).range
  ρ_pos (j) : 0 < P.ρ j
  ρ_lt (j) : P.ρ j < 1
  log_ρ (j) : Real.log (P.ρ j) = - P.μ / (p.val : ℝ) ^ (-j.val)

/-- Branch generators and overlaps. -/
structure Frame (P : RingPrism p) (w : FinEmb F p) extends Surf P where
  β : Node F P.J → P.C F
  c : Node F P.J → Node F P.J → ℕ
  lifts (j : Shift P.J) (x : F) (hx : ‖w x‖ ≤ 1) : w x ∈ (P.ζ j).range
  prod_beta (j) : ∏ σ, β (j, σ) = algebraMap P.R (P.C F) (P.Xi j)
  zero (i) : P.evalC w i (β i) = 0
  equivariant (j) (σ τ : F.Gal) :
    P.mapC τ.toAlgHom (β (j, σ)) = β (j, σ * τ⁻¹)
  c_self (i) : c i i = 0
  contact {i k} (hne : i ≠ k) : ∃ a : P.R, IsUnit a ∧
    P.evalC w i (β k) = P.ζ i.1 P.u ^ c i k * P.ζ i.1 a
  sum_ne (j σ j') (hne : j ≠ j') :
    ∑ τ, c (j, σ) (j', τ) = P.e (max j j')
  residue {i k} (h : 0 < c i k) (m : ℕ) (hm : k.1.val = i.1.val + m)
    (x : F) (hx : ‖w (i.2 x)‖ ≤ 1) :
    ‖w (k.2 x) - w (i.2 x) ^ (p.val ^ m)‖ < 1
  norms {i k} (h : 0 < c i k) (x : F) : ‖w (k.2 x)‖ = ‖w (i.2 x)‖

variable {P : RingPrism p} {w : FinEmb F p}

/-! ### Basic construction -/

/-- The two different formulas, on a frame. -/
structure Formulas (D : P.Frame w) : Prop where
  sum (j σ) : (∑ τ, (D.c (j, σ) (j, τ) : ℝ)) * P.μ =
    (p.val : ℝ) ^ (-j.val) * diffLog F p
  lb (h : ¬ Unram F p) : Real.log p.val / 2 ≤ diffLog F p

section
open Spindle
variable {J : ℤ}

def base (L : Loom w J) : RingPrism p where
  J := J
  R := Surface p (Spindle.period F p)
  u := Surface.u
  μ := L.μ
  map := L.map
  e := L.e
  Xi := L.Xi
  residue := Surface.residue_card
  p_prime := Surface.p_prime
  u_prime := Surface.u_prime
  p_ndvd := Surface.p_ndvd
  u_ndvd := Surface.u_ndvd
  maximal := Surface.maximal
  μ_pos := L.μ_pos
  teich := L.teich
  teich_norm := L.teich_norm
  e_pos := L.e_pos
  e_mul := L.e_mul
  Xi_eq := L.Xi_eq

lemma surfBase (L : Loom w J) : Surf (base L) where
  Xi_reg j := (L.strand j).regular
  Xi_dvd j := (L.strand j).dvd
  bound j := (L.strand j).bound
  unit_norm j := (L.strand j).unit_norm
  peel j := (L.strand j).peel
  quotient j := (L.strand j).quotient
  ρ_pos := L.ρ_pos
  ρ_lt := L.ρ_lt
  log_ρ := L.log_ρ

set_option backward.isDefEq.respectTransparency false in
def seed (L : Loom w J) : (base L).Frame w where
  toSurf := surfBase L
  β := L.β
  c := L.overlap
  lifts := L.ζ_lifts
  prod_beta := L.prod_beta
  zero := L.eval_zero
  c_self := L.overlap_self
  sum_ne := L.overlap_sum_ne
  residue := L.overlap_residue
  norms := L.overlap_same_norm
  equivariant j σ τ := by
    let Q := base L
    let a := algebraMap Q.R (Q.C F) (L.mark j)
    change Q.mapC τ.toAlgHom (a - Q.ofO F (σ⁻¹ • L.t)) =
      a - Q.ofO F ((σ * τ⁻¹)⁻¹ • L.t)
    rw [RingHom.map_sub, mapC_algebraMap, mapC_ofO, mul_inv_rev, inv_inv, mul_smul]
    rfl
  contact {i k} hne := by
    obtain ⟨a, ha, e⟩ := L.overlap_eq hne
    rw [L.beta_dvd, RingHom.map_sub, sub_eq_zero, RingHom.map_mul, RingHom.map_pow,
      L.eval_ofL, L.eval_ofL] at e
    exact ⟨a, ha, e⟩

theorem formulasSeed (L : Loom w J) : Formulas (seed L) where
  sum := L.overlap_sum
  lb := L.ram_lb

end

theorem fineFormulas (w : FinEmb F p) (J : ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : RingPrism p, ∃ D : P.Frame w, J ≤ P.J ∧ P.μ < ε ∧ Formulas D := by
  obtain ⟨L, h⟩ := Spindle.Loom.fine w J ε hε
  exact ⟨base L, seed L, le_refl J, h, formulasSeed L⟩

namespace Frame

theorem fine (w : FinEmb F p) (J : ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : RingPrism p, Nonempty (P.Frame w) ∧ J ≤ P.J ∧ P.μ < ε := by
  obtain ⟨P, D, hJ, hμ, _⟩ := fineFormulas w J ε hε
  exact ⟨P, ⟨D⟩, hJ, hμ⟩

/-! ### Properties -/

variable (D : P.Frame w)

set_option backward.isDefEq.respectTransparency false in
lemma beta_dvd (i x) : D.β i ∣ x ↔ P.evalC w i x = 0 := by
  rw [← P.eval_atColor]
  exact Over.dvd_of_color _ w _ (D.Xi_reg _) (D.Xi_dvd _)
    (fun σ => D.β (i.1, σ)) (D.prod_beta _)
    (fun σ => (P.eval_atColor w (i.1, σ) _).trans (D.zero _)) i.2 x

lemma beta_reg (i) : IsRegular (D.β i) := by
  obtain ⟨x, e⟩ : D.β i ∣ ∏ σ, D.β (i.1, σ) :=
    Finset.dvd_prod_of_mem (fun σ => D.β (i.1, σ)) (Finset.mem_univ i.2)
  have h : IsRegular (D.β i * x) := by
    rw [← e, D.prod_beta]
    exact Over.regular_ofL F (D.Xi_reg _)
  exact h.of_mul_left

lemma u_not (i) : ¬ D.β i ∣ P.uC F := by
  rw [D.beta_dvd, P.evalC_u]
  exact norm_pos_iff.mp (D.ρ_pos _)

lemma p_not (i) : ¬ D.β i ∣ (p.val : P.C F) := by
  rw [D.beta_dvd, map_natCast]
  exact (W.p_unit p).ne_zero

include D in
lemma eval_range (i) (x) : P.evalC w i x ∈ (P.ζ i.1).range := by
  induction x using inductionC with
  | zero =>
    rw [RingHom.map_zero]
    exact zero_mem _
  | add x y h g =>
    rw [RingHom.map_add]
    exact add_mem h g
  | tensor a b =>
    rw [RingHom.map_mul, evalC_algebraMap, evalC_ofO]
    exact mul_mem ⟨_, rfl⟩ (D.lifts _ _ (finEmb_norm_le_one (padTwist w i.2) b))

include D in
lemma eval_bound (i) (x) : ‖P.evalC w i x‖ ≤ 1 := by
  obtain ⟨a, e⟩ := D.eval_range i x
  rw [← e]
  exact D.bound _ _

set_option backward.isDefEq.respectTransparency false in
lemma beta_unit (i) (x) (h : ‖P.evalC w i x‖ = 1) : ∃ y, D.β i ∣ x * y - 1 := by
  obtain ⟨a, e⟩ := D.eval_range i x
  obtain ⟨b, eq⟩ := ((D.unit_norm _ a).mpr (e ▸ h)).exists_right_inv
  exact ⟨algebraMap _ _ b, (D.beta_dvd ..).mpr (by
    rw [RingHom.map_sub, RingHom.map_one, RingHom.map_mul, evalC_algebraMap, ← e,
      ← RingHom.map_mul, eq, RingHom.map_one, sub_self])⟩

set_option backward.isDefEq.respectTransparency false in
lemma pair (i) (x y) :
    x ∈ Ideal.span {D.β i, y} ↔ ‖P.evalC w i x‖ ≤ ‖P.evalC w i y‖ := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    rw [RingHom.map_add, RingHom.map_mul, D.zero, mul_zero, zero_add, RingHom.map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (D.eval_bound _ _)
  intro h
  obtain ⟨a, ea⟩ := D.eval_range i x
  obtain ⟨b, eb⟩ := D.eval_range i y
  obtain ⟨c, ec⟩ := D.quotient i.1 a b (by rwa [ea, eb])
  obtain ⟨d, e⟩ : D.β i ∣ x - algebraMap _ _ c * y := by
    rw [D.beta_dvd, RingHom.map_sub, RingHom.map_mul, evalC_algebraMap, ec, ea, eb, sub_eq_zero]
    by_cases hy : P.evalC w i y = 0
    · rw [hy, norm_zero] at h
      rw [hy, mul_zero, norm_le_zero_iff.mp h]
    · rw [div_mul_cancel₀ _ hy]
  exact ⟨d, _, by rw [mul_comm d, ← e, sub_add_cancel]⟩

open IsLocalRing in
set_option backward.isDefEq.respectTransparency false in
lemma beta_card (i) :
    Nat.card ((P.C F) ⧸ Ideal.span {D.β i, P.uC F}) =
      Nat.card (P.R ⧸ maximalIdeal P.R) := by
  let g := (Ideal.Quotient.mk (Ideal.span {D.β i, P.uC F})).comp (algebraMap P.R _)
  have hs : Function.Surjective g := by
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, e⟩ := D.eval_range i x
    exact ⟨a, Ideal.Quotient.eq.mpr ((D.pair ..).mpr (by
      rw [RingHom.map_sub, evalC_algebraMap, e, sub_self, norm_zero]
      exact norm_nonneg _))⟩
  have hk : RingHom.ker g = maximalIdeal P.R := by
    ext x
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, D.pair,
      evalC_algebraMap, evalC_u]
    constructor
    · intro h hu
      exact (h.trans_lt (D.ρ_lt _)).ne ((D.unit_norm _ _).mp hu)
    intro h
    obtain ⟨a, b, rfl⟩ := D.peel i.1 x h
    rw [RingHom.map_add, RingHom.map_mul, RingHom.map_mul, (D.Xi_dvd ..).mp (dvd_refl _),
      zero_mul, add_zero, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (D.bound _ _)
  rw [← hk]
  exact Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv.symm

set_option backward.isDefEq.respectTransparency false in
lemma c_eq {i k} (hne : i ≠ k) : ∃ a : P.R, IsUnit a ∧
    D.β i ∣ D.β k - P.uC F ^ D.c i k * algebraMap _ _ a := by
  obtain ⟨a, ha, e⟩ := D.contact hne
  refine ⟨a, ha, ?_⟩
  rw [D.beta_dvd, RingHom.map_sub, sub_eq_zero, e, RingHom.map_mul, RingHom.map_pow,
    evalC_u, evalC_algebraMap]

lemma overlap_norm {i k} (hne : i ≠ k) :
    ‖P.evalC w i (D.β k)‖ = P.ρ i.1 ^ D.c i k := by
  obtain ⟨a, h, e⟩ := D.contact hne
  rw [e, norm_mul, norm_pow, (D.unit_norm _ _).mp h, mul_one, ρ]

lemma overlap_pair {i k} (hne : i ≠ k) (n : ℕ) :
    P.uC F ^ n ∈ Ideal.span {D.β i, D.β k} ↔ D.c i k ≤ n := by
  rw [D.pair, RingHom.map_pow, evalC_u, norm_pow, D.overlap_norm hne]
  exact (pow_right_strictAnti₀ (D.ρ_pos _) (D.ρ_lt _)).le_iff_ge

lemma symm (i k) : D.c i k = D.c k i := by
  by_cases h : i = k
  · rw [h]
  apply eq_of_forall_ge_iff
  intro n
  rw [← D.overlap_pair h, ← D.overlap_pair (Ne.symm h), Set.pair_comm]

lemma frob (hu : Unram F p) {i k} (h : 0 < D.c i k) (m : ℕ)
    (hm : k.1.val = i.1.val + m) :
    k.2 = frobeniusAt w ^ m * i.2 := by
  let τ := frobeniusAt w ^ m * i.2
  let red := Ideal.Quotient.mk (padCenter w)
  have hit (x : 𝓞 F) : red (k.2 • x) = red (τ • x) := by
    unfold τ red
    rw [mul_smul, pad_frob_iter, ← map_pow, Ideal.Quotient.eq, mem_padCenter]
    change ‖w (k.2 x - i.2 x ^ _)‖ < 1
    rw [RingHom.map_sub, RingHom.map_pow]
    exact D.residue h m hm _ (finEmb_norm_le_one (padTwist w i.2) x)
  apply mul_inv_eq_one.mp
  apply (unram_iff_inertia w).mp hu
  apply (mem_padInertia ..).mp
  intro x
  apply Ideal.Quotient.eq.mp
  change red ((k.2 * τ⁻¹) • x) = red x
  rw [mul_smul, hit, smul_inv_smul]

/-! ### Intrinsic nature of same-shift overlap -/

set_option backward.isDefEq.respectTransparency false in
/-- The evaluation norm computes distance between local embeddings on the
algebraic integers. -/
lemma distance (j : Shift P.J) (σ τ : F.Gal) (r : ℝ) :
    ‖P.evalC w (j, σ) (D.β (j, τ))‖ ≤ r ↔
      ∀ x : 𝓞 F, ‖w (σ x) - w (τ x)‖ ≤ r := by
  constructor
  · intro h x
    obtain ⟨a, e⟩ := D.lifts j (τ x) (finEmb_norm_le_one (padTwist w τ) x)
    obtain ⟨y, ey⟩ : D.β (j, τ) ∣ P.ofO F x - algebraMap _ _ a := by
      rw [D.beta_dvd, RingHom.map_sub, evalC_ofO, evalC_algebraMap, e, sub_self]
    have t := congrArg (P.evalC w (j, σ)) ey
    rw [RingHom.map_sub, evalC_ofO, evalC_algebraMap, e, RingHom.map_mul] at t
    rw [t, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (D.eval_bound _ _)).trans h
  · intro h
    suffices ∀ y, ‖P.evalC w (j, σ) y - P.evalC w (j, τ) y‖ ≤ r by
      specialize this (D.β (j, τ))
      rwa [D.zero, sub_zero] at this
    intro y
    induction y using inductionC with
    | zero =>
      rw [RingHom.map_zero, RingHom.map_zero, sub_zero, norm_zero]
      exact (norm_nonneg _).trans (h 0)
    | add x y hx hy =>
      rw [RingHom.map_add, RingHom.map_add, add_sub_add_comm]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
    | tensor a x =>
      rw [RingHom.map_mul, RingHom.map_mul, evalC_ofO, evalC_ofO,
        evalC_algebraMap, evalC_algebraMap, ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (D.bound _ _)).trans (h x)

/-- Comparison with a different frame. -/
lemma compare {Q : RingPrism p} (E : Q.Frame w)
    (j : Shift P.J) (j' : Shift Q.J) (e : j.val = j'.val) (σ τ : F.Gal) :
    D.c (j, σ) (j, τ) * P.μ = E.c (j', σ) (j', τ) * Q.μ := by
  by_cases h : σ = τ
  · rw [h, D.c_self, E.c_self, Nat.cast_zero, zero_mul, zero_mul]
  have t : ‖P.evalC w (j, σ) (D.β (j, τ))‖ = ‖Q.evalC w (j', σ) (E.β (j', τ))‖ :=
    eq_of_forall_ge_iff fun r => (D.distance j σ τ r).trans (E.distance j' σ τ r).symm
  rw [D.overlap_norm (fun g => h (congrArg Prod.snd g)),
    E.overlap_norm (fun g => h (congrArg Prod.snd g))] at t
  have g := congrArg Real.log t
  rw [Real.log_pow, Real.log_pow, D.log_ρ, E.log_ρ, e,
    ← mul_div_assoc, ← mul_div_assoc, mul_neg, mul_neg] at g
  exact neg_inj.mp ((div_left_inj' (zpow_pos (W.q_pos p) _).ne').mp g)

lemma formulas : Formulas D := by
  obtain ⟨Q, E, hJ, _, h⟩ := fineFormulas w P.J 1 one_pos
  refine ⟨?_, h.lb⟩
  intro j σ
  let j' : Shift Q.J := ⟨j.val, j.property.trans hJ⟩
  obtain e := h.sum j' σ
  refine Eq.trans ?_ e
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun τ _ => D.compare E j j' rfl σ τ

/-! ### Passage to packet -/

/-- Each frame gives the full one-field branch packet. -/
def packet : BranchPacket P w where
  β := D.β
  c := D.c
  ζ_lifts := D.lifts
  prod_beta := D.prod_beta
  beta_reg := D.beta_reg
  beta_dvd := D.beta_dvd
  U_not := D.u_not
  p_not := D.p_not
  beta_unit := D.beta_unit
  beta_card := D.beta_card
  c_eq := D.c_eq
  c_symm := D.symm
  c_self := D.c_self
  c_sum := D.formulas.sum
  c_sum_ne := D.sum_ne
  c_residue := D.residue
  c_norm := D.norms
  c_frob := D.frob
  ram_lb := D.formulas.lb

lemma packet_beta (i) : D.packet.β i = D.β i := by unfold packet; rfl

end Frame
end OAI.NumberTheory.BSD.C02.RingPrism

/-!
## Simultaneous prism

We start with a single frame for the top field K, as provided by `Frame.fine`.
For F below K, define each branch generator to be the product over the
colors lying above that of F. This is invariant under Gal(K/F), hence
descends integrally. Define off-diagonal overlap numbers by summing over the lifted
colors on one side while choosing an arbitrary lift on the other; the
resulting data give a frame. (`Frame` shows this suffices for all the
properties required of a branch packet, including overlap symmetry and
the different formulas.) The generators at each level are compatible.
-/

namespace OAI.NumberTheory.BSD.C02

open RankCircuits WPrism

variable {p : Nat.Primes} {F E K : NF}

lemma cluster_filter (leF : F ≤ K) [DecidableEq F.Gal] (σ : F.Gal) :
    clusterColors leF σ = Finset.univ.filter (fun τ => NF.res leF τ = σ) :=
  Finset.ext fun τ => by rw [mem_cluster, Finset.mem_filter, and_iff_right (Finset.mem_univ τ)]

/-- Product over a cluster, grouped by restriction to E. -/
lemma cluster_nested {M : Type} [CommMonoid M]
    (leFE : F ≤ E) (leE : E ≤ K) (σ : F.Gal) (f : K.Gal → M) :
    ∏ τ ∈ clusterColors leFE σ, ∏ g ∈ clusterColors leE τ, f g =
      ∏ g ∈ clusterColors (leFE.trans leE) σ, f g := by
  classical
  have h (g) : g ∈ clusterColors (leFE.trans leE) σ ↔
      NF.res leE g ∈ clusterColors leFE σ := by
    rw [mem_cluster, mem_cluster, NF.res_trans]
  rw [← Finset.prod_fiberwise_of_maps_to (fun g => (h g).mp) f]
  refine Finset.prod_congr rfl fun τ hτ => Finset.prod_congr ?_ (fun _ _ => rfl)
  ext g
  rw [mem_cluster, Finset.mem_filter, h]
  exact ⟨fun e => ⟨e.symm ▸ hτ, e⟩, And.right⟩

namespace RingPrism.Frame

variable {P : RingPrism p} {w : FinEmb K p} (D : P.Frame w) (leF : F ≤ K)

/-! ### Descending the branch generators -/

/-- Product of all branch generators over a color downstairs. -/
def prodOver (j : Shift P.J) (σ : F.Gal) :=
  ∏ g ∈ clusterColors leF σ, D.β (j, g)

lemma prodOver_equivariant (j) (σ : F.Gal) (τ : K.Gal) :
    P.mapC τ.toAlgHom (D.prodOver leF j σ) =
      D.prodOver leF j (σ * (NF.res leF τ)⁻¹) := by
  rw [prodOver, map_prod, prodOver]
  refine Finset.prod_bij' (fun g _ => g * τ⁻¹) (fun g _ => g * τ) ?_ ?_
    (fun _ _ => inv_mul_cancel_right ..)
    (fun _ _ => mul_inv_cancel_right ..)
    (fun _ _ => D.equivariant ..)
  · intro g hg
    rw [mem_cluster] at hg
    rw [mem_cluster, map_mul, map_inv, hg]
  · intro g hg
    rw [mem_cluster] at hg
    rw [mem_cluster, map_mul, hg, inv_mul_cancel_right]

lemma prodOver_range (j) (σ) : D.prodOver leF j σ ∈ Set.range (P.inclC leF) := by
  rw [P.range_inclC]
  intro τ h
  rw [D.prodOver_equivariant, h, inv_one, mul_one]

/-- Descended generator. -/
def βF (i : Node F P.J) : P.C F :=
  (D.prodOver_range leF i.1 i.2).choose

lemma incl_βF (j σ) : P.inclC leF (D.βF leF (j, σ)) = D.prodOver leF j σ :=
  (D.prodOver_range ..).choose_spec

lemma equivariant_βF (j) (σ τ : F.Gal) :
    P.mapC τ.toAlgHom (D.βF leF (j, σ)) = D.βF leF (j, σ * τ⁻¹) := by
  obtain ⟨g, rfl⟩ := NF.res_surjective leF τ
  apply P.inclC_injective leF
  rw [← P.mapC_incl, D.incl_βF, D.incl_βF, D.prodOver_equivariant]

lemma prod_βF (j) :
    ∏ σ, D.βF leF (j, σ) = algebraMap P.R (P.C F) (P.Xi j) := by
  classical
  apply P.inclC_injective leF
  rw [map_prod]
  simp only [D.incl_βF, prodOver, cluster_filter]
  rw [Finset.prod_fiberwise _ (NF.res leF) (fun g => D.β (j, g)), D.prod_beta, inclC, mapC_algebraMap]

lemma nested (leFE : F ≤ E) (leE : E ≤ K) (j σ) :
    P.inclC leFE (D.βF (leFE.trans leE) (j, σ)) =
      ∏ τ ∈ clusterColors leFE σ, D.βF leE (j, τ) := by
  apply P.inclC_injective leE
  rw [inclC_trans, map_prod]
  simp only [D.incl_βF, prodOver]
  rw [cluster_nested]

/-! ### Descending the overlaps -/

/-- Choose a lift of a color. -/
def raise (σ : F.Gal) : K.Gal :=
  (NF.res_surjective leF σ).choose

lemma res_raise (σ) : NF.res leF (raise leF σ) = σ :=
  (NF.res_surjective leF σ).choose_spec

lemma eval_βF (j σ j' τ) :
    P.evalC (resEmb leF w) (j, σ) (D.βF leF (j', τ)) =
      ∏ g ∈ clusterColors leF τ,
        P.evalC w (j, raise leF σ) (D.β (j', g)) := by
  rw [← map_prod, ← prodOver, ← D.incl_βF, P.evalC_incl, res_raise]

lemma zero_βF (i) :
    P.evalC (resEmb leF w) i (D.βF leF i) = 0 := by
  rcases i with ⟨j, σ⟩
  rw [D.eval_βF]
  exact Finset.prod_eq_zero ((mem_cluster ..).mpr (res_raise leF σ)) (D.zero _)

open Classical in
/-- Descended overlap. -/
def cF (i k : Node F P.J) : ℕ :=
  if i = k then 0
  else ∑ g ∈ clusterColors leF k.2, D.c (i.1, raise leF i.2) (k.1, g)

lemma cF_self (i) : D.cF leF i i = 0 := ite_eq_left rfl

lemma cF_eq {j σ j' τ} (hne : (j, σ) ≠ (j', τ)) :
    D.cF leF (j, σ) (j', τ) =
      ∑ g ∈ clusterColors leF τ, D.c (j, raise leF σ) (j', g) :=
  ite_eq_right hne

lemma sum_neF (j σ j') (hne : j ≠ j') :
    ∑ τ, D.cF leF (j, σ) (j', τ) = P.e (max j j') := by
  classical
  have h (τ : F.Gal) : (j, σ) ≠ (j', τ) := fun e => hne (congrArg Prod.fst e)
  simp only [D.cF_eq leF (h _), cluster_filter]
  exact (Finset.sum_fiberwise _ (NF.res leF) (fun g => D.c (j, raise leF σ) (j', g))).trans
    (D.sum_ne _ _ _ hne)

lemma contactF {i k} (hne : i ≠ k) : ∃ a : P.R, IsUnit a ∧
    P.evalC (resEmb leF w) i (D.βF leF k) =
      P.ζ i.1 P.u ^ D.cF leF i k * P.ζ i.1 a := by
  rcases i with ⟨j, σ⟩
  rcases k with ⟨j', τ⟩
  have h (g) (hg : g ∈ clusterColors leF τ) : (j, raise leF σ) ≠ (j', g) := by
    rintro e
    apply hne
    injection e with e₁ e₂
    rw [mem_cluster, ← e₂, res_raise] at hg
    rw [e₁, hg]
  choose! a ha e using fun g hg => D.contact (h g hg)
  refine ⟨∏ g ∈ clusterColors leF τ, a g, IsUnit.prod_iff.mpr ha, ?_⟩
  rw [D.eval_βF, D.cF_eq leF hne, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl e

lemma lift_pos {i k} (h : 0 < D.cF leF i k) :
    ∃ s g : K.Gal, NF.res leF s = i.2 ∧ NF.res leF g = k.2 ∧
      0 < D.c (i.1, s) (k.1, g) := by
  have hne : i ≠ k := by
    rintro rfl
    exact h.ne' (D.cF_self leF i)
  rw [cF, ite_eq_right hne, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
  obtain ⟨g, hg, h⟩ := h
  exact ⟨_, g, res_raise leF i.2, (mem_cluster ..).mp hg, h⟩

/-! ### Assembly -/

def lower : P.Frame (resEmb leF w) where
  toSurf := D.toSurf
  β := D.βF leF
  c := D.cF leF
  lifts j x hx := D.lifts j (NF.inclusion leF x) hx
  prod_beta := D.prod_βF leF
  zero := D.zero_βF leF
  equivariant := D.equivariant_βF leF
  c_self := D.cF_self leF
  contact := D.contactF leF
  sum_ne := D.sum_neF leF
  residue {i k} h m hm x hx := by
    obtain ⟨s, g, hs, hg, h⟩ := D.lift_pos leF h
    change ‖w (NF.inclusion leF (i.2 x))‖ ≤ 1 at hx
    change ‖w (NF.inclusion leF (k.2 x)) - w (NF.inclusion leF (i.2 x)) ^ _‖ < 1
    rw [← hs, NF.res_inclusion] at hx ⊢
    rw [← hg, NF.res_inclusion]
    exact D.residue h m hm _ hx
  norms {i k} h x := by
    obtain ⟨s, g, hs, hg, h⟩ := D.lift_pos leF h
    change ‖w (NF.inclusion leF (k.2 x))‖ = ‖w (NF.inclusion leF (i.2 x))‖
    rw [← hs, ← hg, NF.res_inclusion, NF.res_inclusion]
    exact D.norms h _

end RingPrism.Frame

def simultaneous {v : K.Pl} {P : RingPrism v.1} (D : P.Frame v.2) :
    SimPrism v where
  toRingPrism := P
  packet leF := (D.lower leF).packet
  equivariance leF σ τ j := by
    simp only [RingPrism.Frame.packet_beta]
    exact (D.lower leF).equivariant j σ τ
  cluster leFE leE j σ s hs := by
    have e : s = clusterColors leFE σ :=
      Finset.ext fun τ => (hs τ).trans (mem_cluster_iff ..).symm
    simp only [e, RingPrism.Frame.packet_beta]
    exact D.nested leFE leE j σ

theorem SimPrism.fine (v : K.Pl) (J : ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : SimPrism v, J ≤ S.J ∧ S.μ < ε := by
  obtain ⟨_, ⟨D⟩, hJ, hμ⟩ := RingPrism.Frame.fine v.2 J ε hε
  exact ⟨simultaneous D, hJ, hμ⟩

end OAI.NumberTheory.BSD.C02

/-!
## Choosing the tower

Take a sequence of simultaneous prisms with fineness and cutoff tending to infinity.
For each cell, round duration depths by multiplying a global additive rounding
by a cell-specific integer slope. This retains the crucial undershoot.
-/

namespace OAI.NumberTheory.BSD.C02

open Filter Topology

namespace TowerConstruction

variable {K : NF} {v : K.Pl}

section

variable (μ : ℕ+ → ℝ) (hμ : ∀ n, 0 < μ n)
  (ht : Tendsto μ divF (𝓝 0)) (p : Nat.Primes)

def slope (n : ℕ+) (c : Cell n) : ℕ :=
  ⌊c.left p / μ n⌋₊

include hμ in
lemma slope_le (n : ℕ+) (c : Cell n) :
    slope μ p n c * μ n ≤ c.left p :=
  (le_div_iff₀ (hμ n)).mp
    (Nat.floor_le (div_nonneg (c.left_pos p).le (hμ n).le))

include hμ in
lemma slope_ge (n : ℕ+) (c : Cell n) :
    c.left p - slope μ p n c * μ n ≤ μ n := by
  have t := (div_lt_iff₀ (hμ n)).mp
    (Nat.lt_floor_add_one (c.left p / μ n))
  rw [add_mul, one_mul] at t
  exact (sub_lt_iff_lt_add'.mpr t).le

def d (h : ℝ) (n : ℕ+) (c : Cell n) : ℕ :=
  hrnd h n * slope μ p n c

include hμ in
lemma short (h : ℝ) (hh : 0 < h) (C : ℝ) :
    ∀ᶠ n in divF, ∀ c, d μ p h n c * μ n + C ≤ n * c.left p * h := by
  filter_upwards [hrnd_short hh (max C 0)] with n hn c
  rw [d, Nat.cast_mul, mul_assoc, mul_right_comm _ (c.left p)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (c.left_pos p).le)
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (slope_le μ hμ p n c) (Nat.cast_nonneg _))
    ((le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right _ _) (c.one_le_left p)))

include hμ ht in
lemma approx (h : ℝ) (hh : 0 ≤ h) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in divF, ∀ c, |d μ p h n c * μ n - n * c.left p * h| ≤ n * ε := by
  let x (n : ℕ+) := (hrnd h n : ℝ) / n
  have hx : Tendsto x divF (𝓝 h) := by
    simpa only [max_eq_left hh] using tendsto_hrnd h
  have t : Tendsto (fun n => x n * μ n + |x n - h| * p.val) divF (𝓝 0) := by
    simpa only [mul_zero, sub_self, abs_zero, zero_mul, add_zero] using
      (hx.mul ht).add ((hx.sub_const h).abs.mul_const (p.val : ℝ))
  filter_upwards [t.eventually (ge_mem_nhds hε)] with n hn c
  have xn : 0 ≤ x n := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have np : 0 < (n : ℝ) := by positivity
  rw [← div_le_iff₀' np, ← abs_of_pos np, ← abs_div, abs_of_pos np]
  refine le_trans ?_ hn
  have e : ((d μ p h n c : ℝ) * μ n - n * c.left p * h) / n =
      -(x n * (c.left p - slope μ p n c * μ n)) + (x n - h) * c.left p := by
    rw [d, Nat.cast_mul, sub_div, mul_assoc, mul_div_right_comm,
      mul_assoc (n : ℝ), mul_div_cancel_left₀ _ np.ne']
    dsimp [x]
    ring
  rw [e]
  apply (abs_add_le ..).trans
  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg xn,
    abs_of_nonneg (sub_nonneg.mpr (slope_le μ hμ p n c)), abs_of_pos (c.left_pos p)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (slope_ge μ hμ p n c) xn)
    (mul_le_mul_of_nonneg_left (c.left_mem p).2.le (abs_nonneg _))

end

def tower (s : ℕ+ → SimPrism v)
    (hJ : Tendsto (fun n => (s n).J) divF atTop)
    (ht : Tendsto (fun n => (s n).μ) divF (𝓝 0)) : Tower v where
  sim := s
  tendsto_J := hJ
  tendsto_μ := ht
  d := d (fun n => (s n).μ) v.1
  d_nonpos h hh n c := by rw [d, hrnd_nonpos hh, zero_mul]
  d_add h k hh hk := by
    filter_upwards [hrnd_add hh hk] with n e c
    rw [d, d, d, e, add_mul]
  d_short := short _ (fun n => (s n).μ_pos) _
  d_approx := approx _ (fun n => (s n).μ_pos) ht _

theorem existsTower (v : K.Pl) : Nonempty (Tower v) := by
  choose s hJ ht using fun n : ℕ+ => SimPrism.fine v n (n : ℝ)⁻¹ (by positivity)
  refine ⟨tower s (tendsto_atTop_mono hJ ?_) ?_⟩
  · exact tendsto_natCast_atTop_atTop.comp tendsto_nat
  · exact squeeze_zero (fun n => (s n).μ_pos.le) (fun n => (ht n).le)
      tendsto_real.inv_tendsto_atTop

end TowerConstruction

public theorem towerExists : TowerExists where
  tower := TowerConstruction.existsTower
  prism := SimPrism.fine

end OAI.NumberTheory.BSD.C02
