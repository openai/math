module

public import OAI.ArithmeticGeometry.Langlands.Cyclo
public import OAI.Analysis.Langlands.MNA.NA
public import OAI.ArithmeticGeometry.Langlands.Depth
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Fields for a depth of local representation matrices

Choose simultaneous control on the matrices and the cyclotomic character
at degree cost exponential in depth.
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Adic

open Analysis.Langlands NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime]

open scoped MNA

/-- Use a finite palette distinguishing cosets. -/
lemma of_palette {K : Type} [Field K] [PerfectField K] {C : Type} [Finite C]
    (c : AbsGal K → C) (P : AbsGal K → Prop) (hp : IsClosed {g | P g})
    (h : ∀ a b, c a = c b ↔ P (a⁻¹*b)) :
    ∃ M : IntermediateField K (AlgClosure K),
      FiniteDimensional K M ∧ Module.finrank K M ≤ Nat.card C ∧
      ∀ g ∈ M.fixingSubgroup, P g := by
  have e (a) : c 1 = c a ↔ P a := by simpa using h 1 a
  let H : Subgroup (AbsGal K) := {
    carrier := {g | P g}
    one_mem' := (e 1).mp rfl
    mul_mem' := fun {a b} ha hb => by
      apply (e _).mp
      refine ((e a).mpr ha).trans ((h ..).mpr ?_)
      rwa [inv_mul_cancel_left]
    inv_mem' := fun {a} ha => by
      change P a⁻¹
      simpa using (h a 1).mp ((e a).mpr ha).symm }
  let M := IntermediateField.fixedField H
  have hm : M.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H,hp⟩
  have hr : Module.finrank K M = Nat.card (AbsGal K ⧸ H) := by
    rw [M.finrank_eq_fixingSubgroup_index, hm]; rfl
  have hinj : Function.Injective (fun x : AbsGal K ⧸ H => c (Quotient.out x)) := by
    intro x y he
    rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    exact QuotientGroup.eq.mpr ((h ..).mp he)
  have := Finite.of_injective _ hinj
  refine ⟨M, Module.finite_of_finrank_pos (hr.symm ▸ Nat.card_pos),
    hr.trans_le (Nat.card_le_card_of_injective _ hinj), ?_⟩
  rw [hm]
  exact fun _ h => h

set_option backward.isDefEq.respectTransparency.types false in
lemma color_depth (m : ℕ) {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    PadicInt.toZModPow m ⟨x,hx⟩ = PadicInt.toZModPow m (⟨y,hy⟩ : ℤ_[p]) ↔
      ‖y-x‖ ≤ pRad p m := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, pRad, Real.rpow_neg (by positivity),
    Real.rpow_natCast, zpow_neg, zpow_natCast]
  rfl

variable {d : Type} [Fintype d] [DecidableEq d]

lemma dist_change {G R : Type} [Group G] [SeminormedRing R]
    (f : G →* R) (hf : ∀ g, ‖f g‖ ≤ 1) (a b : G) :
    ‖f (a⁻¹*b) - 1‖ = ‖f b - f a‖ := by
  have h (g) (x) : ‖f g * x‖ ≤ ‖x‖ :=
    (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (hf g))
  apply le_antisymm
  · simpa only [mul_sub, ← map_mul, inv_mul_cancel, map_one] using h a⁻¹ (f b - f a)
  · simpa only [mul_sub, ← map_mul, mul_inv_cancel_left, mul_one] using h a (f (a⁻¹*b)-1)

set_option backward.isDefEq.respectTransparency.types false in
public theorem depth_field {K : Type} [Field K] [PerfectField K]
    (ρ : AbsGal K →* Matrix d d ℚ_[p]) (hc : Continuous ρ) (hint : ∀ g, ‖ρ g‖ ≤ 1) (m : ℕ) :
    ∃ M : IntermediateField K (AlgClosure K), FiniteDimensional K M ∧
      Module.finrank K M ≤ p ^ (m*(Fintype.card d * Fintype.card d + 1)) ∧
      ∀ g ∈ M.fixingSubgroup,
        Deep p (ρ g - 1) m ∧ Deep p (cycloQ K p g - 1) m := by
  let χ := (cycloQ K p).toMonoidHom
  have hχ (g) : ‖χ g‖ ≤ 1 := (cyclo K p g).val.property
  have he (g i j) : ‖ρ g i j‖ ≤ 1 := (MNA.entry_le ..).trans (hint g)
  let c : AbsGal K → (d → d → ZMod (p^m)) × ZMod (p^m) := fun g =>
    (fun i j => PadicInt.toZModPow m ⟨_,he g i j⟩, PadicInt.toZModPow m ⟨_,hχ g⟩)
  let P (g) := ‖ρ g - 1‖ ≤ pRad p m ∧ ‖χ g - 1‖ ≤ pRad p m
  have hp : IsClosed {g | P g} :=
    (isClosed_le (hc.sub continuous_const).norm continuous_const).inter
      (isClosed_le ((cycloQ K p).continuous.sub continuous_const).norm continuous_const)
  have h (a b) : c a = c b ↔ P (a⁻¹*b) := by
    unfold P
    rw [dist_change ρ hint, dist_change χ hχ, Matrix.norm_le_iff (pRad_pos ..).le]
    simp only [c, Prod.mk.injEq, funext_iff, color_depth, Matrix.sub_apply]
  obtain ⟨M,hfin,hr,hm⟩ := of_palette c P hp h
  refine ⟨M,hfin,hr.trans (le_of_eq ?_),hm⟩
  simp [Nat.card_eq_fintype_card, pow_mul, pow_add]

end OAI.ArithmeticGeometry.Langlands.Adic
