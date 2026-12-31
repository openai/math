module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Abode
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FixedScene
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Slate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printed

/-!
# Common pricing of kit implementations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Vertical Oscillator OC
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L]
variable {s : Scale} {f : Frame s}
local notation "D" => FixedScene f p N

/-- Common implementation at a prime and frame
(components can be different prices as well as different categories). -/
def Common (x : (c : D) → State c.D.data L) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Kit s p N L, ∃ t : ℝ,
    ∀ c : D, Abode c.toLocalScene (x c) ε K t

namespace Common

variable {x y : (c : FixedScene f p N) → State c.D.data L}

theorem approx (h : ∀ ε : ℝ, 0 < ε → ∃ y, Common y ∧
    (∀ c, y c ≤ x c) ∧ (∀ c, State.gap (y c) (x c) ≤ ENNReal.ofReal ε)) :
    Common x := by
  intro ε he
  obtain ⟨y,hy,le,g⟩ := h _ (half_pos he)
  obtain ⟨K,t,hk⟩ := hy _ (half_pos he)
  refine ⟨K,t,fun c => ?_⟩
  rw [← add_halves ε]
  apply (hk c).congr
  · apply (Probe.gap_le_ofReal_iff (half_pos he).le).mp
    exact (State.gap_eq_zero.mpr (le c)).trans_le zero_le
  · exact (Probe.gap_le_ofReal_iff (half_pos he).le).mp (g c)


theorem exactKit {K : Kit s p N L} (hg : K.Good)
    (hp : ∀ c : D, Printed c.toLocalScene K)
    (he : ∀ c : D, bill c.toLocalScene K .one = (x c).val)
    (ht : ∀ c : D, Through c.toLocalScene 1 K (x c).val 0) :
    Common x := by
  intro ε he'
  refine ⟨K,0,fun c => ?_⟩
  have le : (x c).val ≤ (x c).val.shift ε := by
    nth_rw 1 [← Probe.shift_zero (x c).val]
    exact Probe.shift_mono le_rfl (by exact_mod_cast he'.le)
  exact ⟨hg,hp c,by simpa [output,he],by simpa [output,he],(ht c).mono le_rfl he'.le⟩

variable [Process] [Literal.Helpers]

theorem bot : Common (fun c : D => (⊥ : State c.D.data L)) :=
  exactKit Kit.good_empty (fun _ => printed_empty) (fun _ => bill_empty_one)
    (fun _ => through_one)

variable {M : Type} [Finite M]

theorem record (a) (z : L → M) : Common (fun c : D => c.D.record a z) :=
  exactKit (Kit.good_empty.add Kit.legal_slate)
    (fun _ => printed_empty.add program_slate)
    (fun c => by rw [bill_add_slate Kit.good_empty Stamp.legal_one,bill_empty_one,mul_one])
    (fun _ => through_record Kit.control_add_slate)

theorem sup (hx : Common x) (hy : Common y) : Common (fun c => x c ⊔ y c) := by
  intro ε he
  obtain ⟨K,t,h⟩ := hx _ (half_pos he)
  obtain ⟨J,z,g⟩ := hy _ (half_pos he)
  obtain ⟨e,_,ha⟩ := Kit.empty.exists_apart K J
  rw [← add_halves ε]
  exact ⟨(K.rename e).union J,t+z,
    fun c => ((h c).rename e).union (g c) (Kit.empty_apart.mp ha)⟩

omit [Literal.Helpers] in
theorem pull (hx : Common x) (z : M → L) : Common (fun c => (x c).pull z) := by
  intro ε he
  obtain ⟨K,t,h⟩ := hx ε he
  exact ⟨K.pull z,t,fun c => (h c).pull z⟩

variable {I : Type} {z : (c : FixedScene f p N) → I → State c.D.data L}

theorem finite (T : Finset I) (h : ∀ i, Common (fun c => z c i)) :
    Common (fun c => T.sup (z c)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using bot (p:=p) (N:=N) (f:=f) (L:=L)
  | @insert i s _ ih =>
    simp_rw [Finset.sup_insert]
    exact (h i).sup ih

theorem all [Finite I] (h : ∀ i, Common (fun c => z c i)) :
    Common (fun c => ⨆ i, z c i) := by
  let := Fintype.ofFinite I
  simpa [Finset.sup_eq_iSup] using finite Finset.univ h

end Common
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
