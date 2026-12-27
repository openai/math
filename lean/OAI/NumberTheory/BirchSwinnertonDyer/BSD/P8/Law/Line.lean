module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Shift
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Probability

/-!
# Contact success bound along a nonsingular line
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open CategoryTheory Filter Function Set


open MeasureTheory
variable {p : Nat.Primes}

open Module.End in
private theorem bound {V : Type*} [AddCommGroup V] [Module (ZMod p.val) V]
    [FiniteDimensional (ZMod p.val) V]
    (b c : LinearMap.BilinForm (ZMod p.val) V) (hb : LinearMap.Nondegenerate b)
    (good : ZMod p.val → Prop)
    (bad : ∀ k, ¬ good k → ∃ x ≠ (0 : V), ∀ y, c x y + k * b x y = 0) :
    1 - (Module.finrank (ZMod p.val) V : ℝ) / p.val ≤
      (Nat.card {k // good k} : ℝ) / Nat.card (ZMod p.val) := by
  classical
  let e := b.toDual hb
  let f : Module.End (ZMod p.val) V := e.symm.toLinearMap ∘ₗ (-c)
  have hroot (k : ZMod p.val) (hk : ¬ good k) : k ∈ f.charpoly.roots := by
    rw [Polynomial.mem_roots f.charpoly_monic.ne_zero, ←hasEigenvalue_iff_isRoot_charpoly]
    obtain ⟨x,hx,h⟩ := bad k hk
    refine hasEigenvalue_of_hasEigenvector (x := x) ⟨mem_eigenspace_iff.mpr ?_, hx⟩
    apply e.injective
    change e (e.symm _) = e (k • x)
    rw [LinearEquiv.apply_symm_apply, map_smul]
    refine LinearMap.ext fun y => ?_
    change -c x y = k * b x y
    exact neg_eq_of_add_eq_zero_right (h y)
  have few : (Finset.univ.filter (fun k => ¬ good k)).card ≤ Module.finrank (ZMod p.val) V := by
    rw [←f.charpoly_natDegree]
    exact Polynomial.card_le_degree_of_subset_roots fun k hk =>
      hroot k (Finset.mem_filter.mp hk).2
  have tot := Finset.card_filter_add_card_filter_not (s := Finset.univ) good
  rw [Finset.card_univ, ZMod.card] at tot
  have enough : (p.val : ℝ) ≤
      (Nat.card {k // good k} : ℝ) + Module.finrank (ZMod p.val) V := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact_mod_cast (tot ▸ Nat.add_le_add_left few _)
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  rw [Nat.card_zmod, sub_le_iff_le_add, ←add_div, le_div_iff₀ hp, one_mul]
  exact enough

variable {A : AV ℚ} {P : Biext A.toGS A.toGS} (t : A.LiftProfile P p.val)
section
variable [MeasurableSpace (GalAbs ℚ)] [BorelSpace (GalAbs ℚ)]
    (μ : Measure (GalAbs ℚ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- Success along a compatible direction. The slice s can e.g. fix
the action on all p-th parts of rational points and impose membership
in U. -/
theorem line (b : symmetricForms p (A.ShortMW p.val))
    (hb : LinearMap.Nondegenerate b.val)
    (ha : (fun x y => b.val x y) ∈ available t)
    (U : Subgroup (GalAbs ℚ)) [U.Normal] (hi : (U.index : ZMod p.val) ≠ 0)
    (s : Set (GalAbs ℚ)) (hs : IsClopen s) (hsp : s ⊆ split p)
    (hinv : ∀ a ∈ U, Stable A p a → ∀ f, a*f ∈ s ↔ f ∈ s)
    (hd : ∀ f ∈ s, ∀ v, A.ρₙ p.val f v = v → v = 0) :
    μ.real s * (1 - (Module.finrank (ZMod p.val) (A.ShortMW p.val) : ℝ) / p.val)
      ≤ μ.real (s ∩ {f | t.Wins f}) := by
  choose a hu he using fun k : ZMod p.val => available_subgroup t
    ((available t).smul_mem k ha) U hi
  refine shift_le μ ?_ (fun k f => a k * f) (fun k => measurePreserving_mul_left _ _)
    (fun k => hinv _ (hu k) (he k).stable) hs.isOpen.measurableSet _ ?_
  · exact (hs.inter ((clopen_iff_lc _).mpr t.lc_wins)).isOpen.measurableSet
  intro f hf
  obtain ⟨onto, rel⟩ := A.test_easy p.val f (hd f hf)
  have all (x) : x ∈ A.relators p.val f := by rw [rel]; exact Submodule.mem_top
  let i := LinearMap.id.codRestrict _ all
  let c := (t.form f).compl₁₂ i i
  refine bound b.val c hb (fun k => t.Wins (a k * f)) ?_
  intro k hk
  have h := (he k).stable.agrees f
  have bad : ¬ t.Nondegenerate (a k * f) := fun e => hk ⟨h.testOnto_iff.mpr onto, e⟩
  unfold AV.LiftProfile.Nondegenerate at bad
  push Not at bad
  obtain ⟨x, _, heq, hx⟩ := bad
  refine ⟨x, hx, fun y => ?_⟩
  exact ((he k).eqn f (hsp hf) x (all x) y (all y)).symm.trans <|
    heq y (by rw [h.relators_eq]; exact all y)

end

/-- Linear operators with d zero. -/
@[expose] def dZero (A : AV ℚ) (p : Nat.Primes) : Set (GalAbs ℚ) :=
  {f | ∀ v, A.ρₙ p.val f v = v → v = 0}

theorem clopen_dZero (A : AV ℚ) (p : Nat.Primes) : IsClopen (dZero A p) :=
  clopen_of_lc (A.lc_ρₙ p.val) (fun u => ∀ v, u v = v → v = 0)

@[expose] def special : Set (GalAbs ℚ) :=
  split p ∩ (dZero A p ∩ {f | t.Wins f})

theorem clopen_special : IsClopen (special t) :=
  (clopen_split p).inter ((clopen_dZero A p).inter ((clopen_iff_lc _).mpr t.lc_wins))

theorem special_conj (g f : GalAbs ℚ) (hf : f ∈ special t) : g*f*g⁻¹ ∈ special t := by
  refine ⟨(split_conj p g f).mpr hf.1, ?_, (t.wins_conj g f).mpr hf.2.2⟩
  intro v hv
  apply (A.ρₙ p.val g⁻¹).injective
  rw [map_zero]
  apply hf.2.1
  have h : f*g⁻¹ = g⁻¹*(g*f*g⁻¹) := by group
  calc
    _ = A.ρₙ p.val (f*g⁻¹) v := by rw [map_mul]; rfl
    _ = _ := by rw [h, map_mul, LinearEquiv.mul_apply, hv]

variable [MeasurableSpace (GalAbs ℚ)] [BorelSpace (GalAbs ℚ)]
    (μ : Measure (GalAbs ℚ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem special_bound (b : symmetricForms p (A.ShortMW p.val))
    (hb : LinearMap.Nondegenerate b.val)
    (ha : (fun x y => b.val x y) ∈ available t)
    (hr : Module.finrank (ZMod p.val) (A.ShortMW p.val) = A.rank)
    (U : Subgroup (GalAbs ℚ)) [U.Normal] (hu : IsOpen (U : Set (GalAbs ℚ)))
    (hi : ¬ p.val ∣ U.index) :
    let H := U ⊓ (cycMod ℚ p.val).ker
    let Γ := H.map (A.ρₙ p.val)
    (1 - (A.rank : ℝ) / p.val) *
      ((Nat.card {g : Γ // ∀ v, g.val v = v → v = 0} : ℝ) / Nat.card Γ) *
      μ.real H ≤ μ.real ((H : Set (GalAbs ℚ)) ∩ special t) := by
  intro H Γ
  let s := (H : Set (GalAbs ℚ)) ∩ dZero A p
  have hc : IsClopen (H : Set (GalAbs ℚ)) :=
    IsClopen.inter ⟨U.isClosed_of_isOpen hu, hu⟩ (clopen_split p)
  have : Finite (A.Short p.val ≃ₗ[ZMod p.val] A.Short p.val) :=
    Finite.of_injective _ DFunLike.coe_injective
  have eqn : μ.real s = μ.real H *
      ((Nat.card {g : Γ // ∀ v, g.val v = v → v = 0} : ℝ) / Nat.card Γ) :=
    subgroup_map μ H hc.isOpen.measurableSet (A.ρₙ p.val) (A.lc_ρₙ p.val)
      (fun u => ∀ v, u v = v → v = 0)
  rw [mul_assoc, mul_comm _ (μ.real H), ← eqn, mul_comm _ (μ.real s), ←hr]
  refine (line t μ b hb ha U ((CharP.cast_eq_zero_iff _ p.val _).not.mpr hi)
      s (hc.inter (clopen_dZero A p)) (fun _ hf => hf.1.2) ?_ (fun _ hf => hf.2)).trans ?_
  · intro a hu ha f
    change _ ∈ H ∧ (∀ v, A.ρₙ p.val (a*f) v = v → v = 0) ↔
      _ ∈ H ∧ (∀ v, A.ρₙ p.val f v = v → v = 0)
    rw [H.mul_mem_cancel_left (show a ∈ H from ⟨hu,ha.1⟩), (ha.agrees f).ρₙ]
  · exact measureReal_mono (fun f hf => ⟨hf.1.1, hf.1.1.2, hf.1.2, hf.2⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
