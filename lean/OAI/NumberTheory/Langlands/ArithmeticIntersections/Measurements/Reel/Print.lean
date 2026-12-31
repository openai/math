module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Show
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap

/-!
# Certificates to evaluate length at one frequency
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel

open ArithmeticGeometry.Langlands

open Digit Reading Filter
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime]
variable {D : Type} [AddCommGroup D] [Finite D]
local notation "R" => AinfC p

local notation "M" => Loc p (DA p D)
local notation "Lat" => Submodule R M

lemma range_wire : (wire p D).range = std p _ := by
  classical
  have sur : Function.Surjective (combine p (DA.ι p : D →+ DA p D)) := by
    intro x
    induction x using DA.induction_on with
    | smul a d => exact ⟨Pi.single d a,by simp⟩
    | add x y hx hy =>
      obtain ⟨z,rfl⟩ := hx
      obtain ⟨w,rfl⟩ := hy
      exact ⟨z+w,map_add _ _ _⟩
  rw [wire,LinearMap.range_comp,LinearMap.range_eq_top.mpr sur,
    Submodule.map_top]
  rfl

/-- A sandwich certifying length of a family. -/
structure Print (P : Cut p D) (q : Plane) (U : Lat) : Prop where
  over : ∀ z, wire p D z ∈ U → ∀ i, z ∈ (P.r i).reading.ball (P.d i q)
  under : ∃ u : Finset P.I, ∀ ε : ℝ, 0 < ε → ∀ z,
    (∀ i ∈ u, z ∈ (P.r i).reading.ball (P.d i q + ε)) → wire p D z ∈ U

namespace Print
variable {P : Cut p D} {q : Plane} {U : Submodule (AinfC p) (Loc p (DA p D))}

lemma of_family {I : Type} [Finite I]
    (h₁ : ∀ z, wire p D z ∈ U → ∀ i, z ∈ (P.r i).reading.ball (P.d i q))
    (k : I → P.I)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∀ z,
      (∀ j, z ∈ (P.r (k j)).reading.ball (P.d (k j) q + ε)) → wire p D z ∈ U) :
    Print P q U :=
  ⟨h₁,(Set.finite_range k).toFinset,fun ε he z hz =>
    h₂ ε he z fun j => hz (k j) (by simp)⟩

theorem length (h : Print P q U) :
    P.length q = boxOut p (std p _) U := by
  rw [← range_wire,← Submodule.map_top,boxOut_map]
  refine le_antisymm (iSup_le fun u => boxOut_mono le_rfl (P.le_kernel.mpr
    (fun i _ z hz => h.over z hz i))) ?_
  obtain ⟨u,hu⟩ := h.under
  let C : Capacity p (D → R) := ⟨boxOut p ⊤, {⊤}, by simp [DirectedOn]⟩
  let rows (i : u) := (P.r i).reading
  let depths (ε : ℝ) (i : u) := P.d i q + ε
  have cont : Continuous (fun ε => C (balls rows (depths ε))) :=
    (C.continuous_balls (fun i : u => (P.r i).valid_reading)).comp
      (by unfold depths;fun_prop)
  calc
    _ ≤ C (balls rows (depths 0)) := by
      refine ge_of_tendsto (cont.continuousWithinAt (x:=0) (s:=Set.Ioi 0)) ?_
      filter_upwards [self_mem_nhdsWithin] with ε he
      refine boxOut_mono le_rfl (fun z hz => hu ε he z fun i hi =>
        (Submodule.mem_iInf ..).mp hz (⟨i,hi⟩ : u))
    _ = P.fee u q := by simp [depths];rfl
    _ ≤ _ := P.fee_le ..

lemma join {J : Type} [Finite J] {F : J → Cut p D} {V : J → Lat}
    (h : ∀ j, Print (F j) q (V j)) : Print (Cut.join F) q (⨅ j, V j) := by
  choose s hs using fun j => (h j).under
  apply of_family _ (fun i : Σ j, s j => (⟨i.1,i.2.val⟩ : (Cut.join F).I))
  · exact fun ε he z hz => (Submodule.mem_iInf ..).mpr fun j =>
      hs j ε he z (fun i hi => hz ⟨j,i,hi⟩)
  · exact fun z hz i => (h i.1).over z ((Submodule.mem_iInf ..).mp hz i.1) i.2

end Print

lemma Cut.On.zero {P : Cut p D} {o : Copy.Octave p} (h : P.On o) {q}
    (hq : q ∉ o.band) : P.length q = 0 :=
  nonpos_iff_eq_zero.mp (iSup_le fun _ => (boxOut_zero (P.le_kernel.mpr
    (fun i _ => ((P.r i).valid_reading.ball_top (h i q hq)).ge))).le)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel
