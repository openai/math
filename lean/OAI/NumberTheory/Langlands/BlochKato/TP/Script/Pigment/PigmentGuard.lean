module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pigment
public import OAI.ArithmeticGeometry.Langlands.Script.Request

/-!
# Finite elliptic column tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open ArithmeticGeometry.Langlands.Script ED
open scoped Scalar

variable {V : Type}
variable {C : Ac.{0}} [Abel C] [Scalar C] {Y : C}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Pigment

variable (γ : Pigment V Y) (ls : ι → Lens V)

def sliceTests : Req (fun l : Lens V => l.Index) (Lens.Entries ls) where
  eqs := ∅
  tests := by
    classical
    exact (Finset.univ : Finset (ι × Lens.Entries ls)).image
      (fun w => ⟨ls w.1, fun j => Function.update w.2 w.1 j⟩)

/-- Tests: slices lie in their columns. -/
def slices : Sb (copies (Lens.Entries ls) Y) :=
  (sliceTests ls).sol γ (fun _ => ⊤)

theorem mem_slices (u : Lens.Entries ls → El Y) :
    bipro.tuple u ∈ γ.slices ls ↔ ColumnSlices γ.col ls u := by
  classical
  simp only [slices, Req.mem_sol, Generic.proj, bipro.proj_tuple]
  constructor
  · intro h i s
    exact h.2.2 ⟨ls i, fun j => Function.update s i j⟩
      (Finset.mem_image.mpr ⟨(i, s), Finset.mem_univ _, rfl⟩)
  · intro h
    refine ⟨by simp, by simp [sliceTests], ?_⟩
    intro k hk
    obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_image.mp hk
    exact h i s

theorem row_tuple (c : Lens.Entries ls → K0) (u : Lens.Entries ls → El Y) :
    Req.row Y c (bipro.tuple u) = ∑ s, c s • u s := by
  simp [Req.row, Scalar.smul_act, Generic.proj]

variable [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]

theorem vanish_iff :
    VanishLaw γ.col ls ↔ ∀ c, Lens.Vanishes ls c → γ.slices ls ≤ (Req.row Y c).ker := by
  constructor
  · intro h c hc x
    rw [← bipro.tuple_eta x, mem_slices, Mor.mem_ker, row_tuple]
    exact h c hc _
  · intro h c hc u hu
    rw [← row_tuple ls, ← Mor.mem_ker]
    exact h c hc ((γ.mem_slices ..).mpr hu)

theorem hit_iff (l : Lens V) :
    HitLaw γ.col ls l ↔ ∀ c, Lens.Hits ls l c →
      γ.slices ls ≤ (bipro.lift (fun i => Req.row Y (c i))).pull (γ l) := by
  constructor
  · intro h c hc x
    rw [← bipro.tuple_eta x, mem_slices, Mor.mem_pull, bipro.lift_apply]
    simp only [row_tuple]
    exact h c hc _
  · intro h c hc u hu
    have e := h c hc ((γ.mem_slices ..).mpr hu)
    rw [Mor.mem_pull, bipro.lift_apply] at e
    simp only [row_tuple] at e
    exact e

end Pigment
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
