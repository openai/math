module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Divisor
import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances

/-!
# Meromorphic sections on normal schemes

The divisor detects extendibility; equal divisors imply isomorphism.
-/

public section
noncomputable section
open _root_.AlgebraicGeometry

variable {X : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]

namespace AlgebraicGeometry.Scheme

omit [AlgebraicGeometry.IsNoetherian X] in
lemma coheight_of_dvr (x : X) [IsDiscreteValuationRing (X.Os x)] : Order.coheight x = 1 :=
  WithBot.coe_injective <| (ringKrullDim_stalk_eq_coheight x).symm.trans
    (IsDiscreteValuationRing.ringKrullDim_eq_one (R := X.Os x))

lemma exists_of_ord_nonneg (x : X) [hd : IsDiscreteValuationRing (X.Os x)]
    {m : X.functionField} (h : 0 ≤ ord m x) : m ∈ Set.range (toFrac x) := by
  by_cases hm : m = 0
  · exact ⟨0, (map_zero _).trans hm.symm⟩
  have : IsDiscreteValuationRing (X.presheaf.stalk x) := hd
  have g : 1 ≤ Ring.ordFrac (X.presheaf.stalk x) m :=
    (le_ord_iff (coheight_of_dvr x) hm).mp h
  rw [Ring.ordFrac_eq_valuation_inv] at g
  exact IsDiscreteValuationRing.exists_lift_of_le_one (A := X.presheaf.stalk x)
    (by simpa only [inv_inv] using inv_le_one_of_one_le₀ g)

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle
open Scheme
variable (nor : ∀ x, IsIntegrallyClosed (X.Os x)) {L K : X.Line} {m n : X.functionField}
include nor

lemma exists_section (h : 0 ≤ L.divisor m) :
    ∃ s : X.Raw, L.Reg s ∧ X.genericValue s = m :=
  exists_section_of_fiber (fun _ => inferInstance) nor m
    (fun x _ => exists_of_ord_nonneg x (h ⟨x, coheight_of_dvr x⟩))

lemma isomorphic_of_divisor (hm : m ≠ 0) (hn : n ≠ 0) (h : L.divisor m = K.divisor n) :
    L.Isomorphic K := by
  obtain ⟨s,hs,es⟩ := exists_section nor (L := L / K) (m := m / n)
    (by rw [divisor_div hm hn, h, sub_self])
  obtain ⟨t,ht,et⟩ := exists_section nor (L := K / L) (m := n / m)
    (by rw [divisor_div hn hm, h, sub_self])
  have hst : (1 : X.Line).Reg (s * t) := by simpa using hs.mul ht
  have e : X.genericValue (s * t) = 1 := by rw [map_mul, es, et, div_mul_div_cancel₀ hn, div_self hm]
  have eq : s * t = 1 := by
    funext x
    apply toFrac_injective x
    rw [← (hst x).fiberValue, e, fiberValue, weight_one, div_one]
    exact (map_one _).symm
  let u : X.Rawˣ := ⟨s,t,eq,(mul_comm _ _).trans eq⟩
  rw [← X.pic_eq, ← sub_eq_zero, ← X.pic_div, (Reg.eq_principalLine (u := u) hs),
    X.pic_principalLine]

end OAI.NumberTheory.Transcendence.LineBundle
