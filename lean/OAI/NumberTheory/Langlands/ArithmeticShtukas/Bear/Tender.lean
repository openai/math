module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Layers
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Light
public import OAI.NumberTheory.Langlands.ULPlan.TotalSub

/-! Packing gap tests to total meals. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications PIT Cube Filter
open scoped Ac Topology

variable {I : Type} {p : I → Film} (U : UFrame I) [Serre.Available.{0}]
variable (clear : ∀ i X, (p i).Clear X) (cost : ∀ i, (p i).factor = 1)
local notation "H" => fun i => Film.H (p i)
local notation "B" => tray U H
local notation "L" => clearPath p clear cost

private theorem cut (X) (S) (h : (B).ok X) :
    ((L).joint U X h).Cut S (((L).beam U).sub ((B).totalSub X S)) := by
  rw [ULPlan.totalSub_eq _ _ h, ((L).beam_exact U).sub_push, LightPath.beam_sub]
  have eq : (fun i => ((L).inc i).sub (S i)) = S := funext (fun _ => AF.id_sub _)
  rw [eq]
  rfl

include clear cost
theorem layer {n : ℕ}
    (X : Vtx n → ∀ i, (p i).C)
    (e : ∀ v w, Edge v w → ∀ i, Mor (X v i) (X w i))
    (S T : ∀ v i, Sb (X v i))
    (ok : ∀ v, (B).ok (X v))
    (k : ℕ) :
    LayerTest (fun v => (B).totalObj (X v)) (fun v w g => (B).totalMap _ _ (e v w g))
      (fun v => (B).totalSub _ (S v)) (fun v => (B).totalSub _ (T v)) k ↔
      Tendsto (fun i => (p i).ν
        (gap (fun v => X v i) (fun v w g => e v w g i) (fun v => S v i) (fun v => T v i) k))
        U.f (𝓝 0) := by
  rw [LayerTest.af ((L).beam_exact U) ((L).beam_faithful U), LayerTest.iff_gap]
  have m := Fuse.Seam.gap_iso (fun s => (L).joint U _ (ok s))
    (fun s t g => (L).joint_arrow U _ _ _ _ (e s t g))
    (fun s => cut U clear cost _ (S s) _)
    (fun s => cut U clear cost _ (T s) _) k
  refine ((haze U p).isZero_of_seam ⟨m.some⟩).trans ?_
  have sc (a : ∀ i, (p i).C) : (haze U p).cost a = fun i => (p i).ν (a i) := funext (fun _ => div_one _)
  rw [sc]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
