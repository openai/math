module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Fiber
public import Mathlib.AlgebraicGeometry.OrderOfVanishing

/-!
# Divisor of a meromorphic section

Any noetherian integral scheme. Orders via `Scheme.ord` (length).
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry TopologicalSpace

namespace AlgebraicGeometry.Scheme

abbrev PrimeDiv (X : Scheme.{0}) := {x : X // Order.coheight x = 1}

abbrev WeilDiv (X : Scheme.{0}) := X.PrimeDiv →₀ ℤ

variable {X : Scheme.{0}}

lemma finite_primes [IrreducibleSpace X] [NoetherianSpace X]
    {S : Set X} (hS : IsClosed S) (hg : genericPoint X ∉ S) :
    {x : X.PrimeDiv | (x : X) ∈ S}.Finite := by
  obtain ⟨T,fin,cl,ir,e⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hS
  have := fin.to_subtype
  have sub : {x : X | Order.coheight x = 1 ∧ x ∈ S}.Finite := by
    apply (Set.finite_range (fun t : T => (ir t t.property).genericPoint)).subset
    rintro x ⟨hx,h⟩
    obtain ⟨t,ht,h⟩ := e ▸ h
    let y := (ir t ht).genericPoint
    refine ⟨⟨t,ht⟩, ?_⟩
    change y = x
    have g := (ir t ht).isGenericPoint_genericPoint (cl t ht)
    by_contra ne
    have lt : x < y := lt_of_le_not_ge (g.specializes h) (fun w =>
      ne (((g.specializes h).antisymm w).eq))
    have hy := Order.coheight_add_one_le lt
    rw [hx, show (1 : ℕ∞) = 0 + 1 from (zero_add 1).symm] at hy
    have mx : IsMax y := Order.coheight_eq_zero.mp (by
      apply le_zero_iff.mp
      exact (ENat.add_le_add_iff_right (show (1 : ℕ∞) ≠ ⊤ from by simp)).mp
        (by simpa using hy))
    exact hg (by rw [((genericPoint_specializes y).antisymm
      (mx (genericPoint_specializes y))).eq, e]; exact ⟨t,ht,g.mem⟩)
  exact (sub.preimage (Subtype.val_injective (p := fun x : X => Order.coheight x = 1)).injOn).subset
    (fun x h => ⟨x.property,h⟩)

variable [IsIntegral X] [IsLocallyNoetherian X]

lemma ord_toFrac {x : X} (hx : Order.coheight x = 1) {a : X.Os x} (ha : a ≠ 0) :
    ord (toFrac x a) x = (Ring.ord _ a).toNat := by
  have hn : toFrac x a ≠ 0 := (map_ne_zero_iff _ (toFrac_injective x)).mpr ha
  apply (ord_eq_iff hx hn).mpr
  let a' : X.presheaf.stalk x := a
  have d : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  have h : a' ∈ nonZeroDivisors (X.presheaf.stalk x) := mem_nonZeroDivisors_of_ne_zero (show a' ≠ 0 from ha)
  have hn : a' ≠ 0 := ha
  have g := (Ring.ordFrac_eq_ord (K := X.functionField) (X.presheaf.stalk x) hn).trans
    (Ring.ordMonoidWithZeroHom_eq_coe _ h
      (ENat.natCast_toNat (Ring.ord_lt_top h).ne).symm)
  exact g

lemma ord_toFrac_of_unit {x : X} {a : X.Os x} (ha : IsUnit a) :
    ord (toFrac x a) x = 0 := by
  by_cases h : Order.coheight x = 1
  · rw [ord_toFrac h ha.ne_zero, Ring.ord_of_isUnit ha]
    simp
  exact ord_eq_zero_of_coheight_neq_one h _

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle
open Scheme
variable {X : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]

/-- Weil divisor of a meromorphic section (returns zero on the zero section). -/
def divisor (L : X.Line) (m : X.functionField) : X.WeilDiv :=
  Finsupp.ofSupportFinite (fun x => ord (L.fiberValue x m) x) (by
    by_cases hm : m = 0
    · simp [hm, fiberValue, Scheme.ord_zero]
    obtain ⟨s,hs,e⟩ := L.exists_regAt (x := genericPoint X) m
    have em : X.genericValue s = m := e
    have hu : IsUnit (s (genericPoint X)) := e.symm ▸ (show IsUnit m from isUnit_iff_ne_zero.mpr hm)
    obtain ⟨U,hU,op,mem⟩ := mem_nhds_iff.mp
      (hs.eventually.and (Scheme.mem_unitOpen.mp (hs.mem_unitOpen.mpr hu)))
    apply (finite_primes op.isClosed_compl (not_not.mpr mem)).subset
    intro x hx mem'
    obtain ⟨hr,unit⟩ := hU mem'
    exact hx (by dsimp only; rw [← em, hr.fiberValue, ord_toFrac_of_unit unit]))

lemma divisor_apply (L : X.Line) (m : X.functionField) (x : X.PrimeDiv) :
    L.divisor m x = ord (L.fiberValue x m) x := rfl

variable {L K : X.Line} {s : X.Raw} {m n : X.functionField}

lemma divisor_mul (hm : m ≠ 0) (hn : n ≠ 0) :
    (L * K).divisor (m * n) = L.divisor m + K.divisor n := by
  ext x
  rw [divisor_apply, fiberValue_mul, ord_mul, Finsupp.add_apply, divisor_apply, divisor_apply]
  · exact div_ne_zero hm (weight_ne_zero _ _)
  · exact div_ne_zero hn (weight_ne_zero _ _)

lemma divisor_one : (1 : X.Line).divisor 1 = 0 := by
  simpa using (divisor_mul (X := X) (L := 1) (K := 1) one_ne_zero one_ne_zero)

lemma divisor_div (hm : m ≠ 0) (hn : n ≠ 0) :
    (L / K).divisor (m / n) = L.divisor m - K.divisor n := by
  rw [eq_sub_iff_add_eq, ← divisor_mul (div_ne_zero hm hn) hn,
    div_mul_cancel, div_mul_cancel₀ _ hn]

omit [AlgebraicGeometry.IsNoetherian X] in
lemma Reg.genericValue_ne_zero_iff (hs : L.Reg s) (x : X) :
    X.genericValue s ≠ 0 ↔ s x ≠ 0 := by
  rw [(hs x).genericValue_eq, mul_ne_zero_iff_right (weight_ne_zero _ _)]
  exact map_ne_zero_iff _ (toFrac_injective x)

omit [AlgebraicGeometry.IsNoetherian X] in
lemma Reg.genericValue_ne_zero (hs : L.Reg s) (hne : s ≠ 0) :
    X.genericValue s ≠ 0 :=
  fun hz => hne (funext fun x => by_contra fun h => (hs.genericValue_ne_zero_iff x).mpr h hz)

lemma Reg.divisor_apply (hs : L.Reg s) (hne : s ≠ 0) (x : X.PrimeDiv) :
    L.divisor (X.genericValue s) x = (Ring.ord _ (s x)).toNat := by
  rw [LineBundle.divisor_apply, (hs x).fiberValue,
    ord_toFrac x.property ((hs.genericValue_ne_zero_iff _).mp (hs.genericValue_ne_zero hne))]

lemma Reg.divisor_nonneg (hs : L.Reg s) (hne : s ≠ 0) : 0 ≤ L.divisor (X.genericValue s) := by
  intro x
  rw [Finsupp.zero_apply, hs.divisor_apply hne]
  positivity

end OAI.NumberTheory.Transcendence.LineBundle
