module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Gauge
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Spread
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.V

/-!
# Model metrics on a generic fiber

Here the metric and the model are separately given; we record when
the metric agrees with the one induced by the model.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG
open CategoryTheory Space

theorem Space.mapValue_bijective {K : Type} [Field K] (O : ValuationSubring K)
    (X : Space O) [X.ValProper] :
    Function.Bijective (X.mapValue O.subtype) :=
  ValProper.bijective O (Algebra.ofId _ _) fun _ => rfl

variable {p : Nat.Primes} {v : Abs (some p)} {X Y : Space v.V} [X.Group] [Y.Group]

namespace Line

/-- The gauge acts as the model metric: transporting the fiber frame
at a model point gives an element of norm one. -/
structure Modeled (L : Line X) : Prop where
  canonical : (L.base v.V.subtype).Canonical
  weight (x) : v.abs (L.mapAct v.V.subtype x) *
    (L.base v.V.subtype).gauge v (X.mapValue v.V.subtype x) = 1

namespace Modeled

variable {L M : Line X}
local notation "φ" => v.V.subtype

theorem zero : Modeled (0 : Line X) where
  canonical := Canonical.zero
  weight _ := by simp

theorem add (h : L.Modeled) (k : M.Modeled) : (L+M).Modeled where
  canonical := h.canonical.add k.canonical
  weight _ := by
    rw [mapAct_add, Units.val_mul, map_mul, base_add, gauge_add, mul_mul_mul_comm,
      h.weight, k.weight, one_mul]

theorem neg (h : L.Modeled) : (-L).Modeled where
  canonical := h.canonical.neg
  weight _ := by
    rw [mapAct_neg, Units.val_inv_eq_inv_val, map_inv₀, base_neg, gauge_neg, ← mul_inv,
      h.weight, inv_one]

private def good : AddSubgroup (Line X) where
  carrier := {L | L.Modeled}
  zero_mem' := zero
  add_mem' := add
  neg_mem' := neg

theorem sub (h : L.Modeled) (k : M.Modeled) : (L-M).Modeled := good.sub_mem h k

theorem nsmul (h : L.Modeled) (n : ℕ) : (n • L).Modeled := good.nsmul_mem h n

theorem zsmul (h : L.Modeled) (n : ℤ) : (n • L).Modeled := good.zsmul_mem h n

theorem sum {ι : Type*} {S : Finset ι} {L : ι → Line X}
    (h : ∀ i ∈ S, (L i).Modeled) : (∑ i ∈ S, L i).Modeled := good.sum_mem h

theorem finsum {ι : Type*} {L : ι → Line X}
    (h : ∀ i, (L i).Modeled) : (∑ᶠ i, L i).Modeled := by
  classical
  by_cases h' : (Function.support L).Finite
  · rw [finsum_eq_sum_of_support_subset (s := h'.toFinset)
      _ (by simpa only [Set.Finite.coe_toFinset] using Set.Subset.rfl)]
    exact sum (fun i _ => h i)
  · rw [finsum_of_infinite_support h']
    exact zero

theorem pull [X.ProperConnected] [X.ValProper] [Y.ProperConnected] [Y.ValProper]
    (h : L.Modeled) {f : Y ⟶ X} (hf : f.Additive) : (L.pull f).Modeled where
  canonical := h.canonical.pull (hf.base φ)
  weight x := by
    have e : (L.pull f).base φ = (L.base φ).pull (f.base φ) := rfl
    rw [mapAct_pull, e, h.canonical.gauge_pull (hf.base φ), ← Hom.mapValue_apply, h.weight]

theorem size_extend (h : L.Modeled) {s : X.Fn} (hs : s ∈ L.sects) (x) :
    (L.base φ).size v (X.extend φ s) (X.mapValue φ x) = v.abs (φ (s x)) := by
  rw [size, extend_mapValue hs, map_mul, mul_right_comm, h.weight, one_mul]

variable [X.ValProper]

theorem extend_le (h : L.Modeled) {s : X.Fn} (hs : s ∈ L.sects) (x) :
    (L.base φ).size v (X.extend φ s) x ≤ 1 := by
  obtain ⟨y,rfl⟩ := (X.mapValue_bijective v.V).2 x
  rw [h.size_extend hs]
  exact v.V_le _

theorem valuesOver_iff (h : L.Modeled) {s : (X.base φ).Fn} :
    L.ValuesOver φ s ↔ ∀ x, (L.base φ).size v s x ≤ 1 := by
  rw [(X.mapValue_bijective v.V).2.forall]
  refine forall_congr' fun x => ?_
  rw [size, ← h.weight x,
    mul_le_mul_iff_of_pos_right ((L.base φ).gauge_pos _ _)]
  exact v.V_mul_exists _ _

theorem exists_extend_iff (h : L.Modeled) (hL : L.Spread φ)
    {s : (X.base φ).Fn} (hs : s ∈ (L.base φ).sects) :
    (∃ t ∈ L.sects, X.extend φ t = s) ↔ ∀ x, (L.base φ).size v s x ≤ 1 := by
  constructor
  · rintro ⟨_,ht,rfl⟩
    exact h.extend_le ht
  · exact fun hh => hL hs (h.valuesOver_iff.mpr hh)

end Modeled
end Line

end OAI.NumberTheory.BSD.RADCOM.AG
