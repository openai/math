module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactCoreRooms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.BrickFrame

/-!
# Joint peel at the overlap

For PRS exactness. Interface used by the nonlinear split solver. At a
single metric, `Prism` asks for high-order split linear surjectivity,
jointly on the chamber Einstein and overlap divergence rows, allowing a
gauge correction. This is also needed with twists, for density verification.
`Seas` asks for just the overlap row, but with a regular linear right inverse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact

set_option autoImplicit false

@[expose] public section

noncomputable section

open Render Cyl House
open Ultra hiding Box
open scoped FastInstances Render.ModuleShortcut

abbrev wing (i : Bool) : Set (V 4) := zone i 0.13
def overlap : Set (V 4) := wing false ∩ wing true

theorem overlap_sub (i : Bool) : overlap ⊆ wing i := by
  cases i
  · exact Set.inter_subset_left
  · exact Set.inter_subset_right

section

variable {E : Type*} [Neg E]

def swing (i : Bool) (x : E) : E := if i then -x else x

@[simp] theorem swing_false (x : E) : swing false x = x := rfl
@[simp] theorem swing_true (x : E) : swing true x = -x := rfl

end

local notation "Two" => Fin 2

def Prism (b : Budget) (p : Hy ℕ) (d : Hy VField) (G : Hy Fabric) (B : Hy Box) : Prop :=
  ∀ (n : ℕ), 100000000 ≤ n →
    ∀ (z : Hy Circle) (f : Hy (Bool → Two → Fabric)) (q : Hy (Two → VField)),
    (∀ i : Bool, f i ≲g[b, rooms p z (wing i) (n+1)] 1) → q ≲g[b, rooms p z overlap n] 1 →
    ∃ (u : Hy (Bool → Two → Fabric)) (v : Hy (Bool → Two → VField)) (J : Hy (Two → Fabric)),
      (∀ i : Bool, u i ≲g[b, rooms p z (wing i) (n+2)] 1) ∧
      (∀ i : Bool, v i ≲g[b, rooms p z (wing i) (n+2)] 1) ∧
      J ≲g[b, rooms p z overlap (n+1)] 1 ∧
      Ev (∀ i j, B.addBand d G (u i j) + B.addCut d G (v i j) + swing i (J j) = f i j) ∧
      Ev (∀ j, divert G (J j) = q j)

variable {b : Budget} {p : Hy ℕ} {d : Hy VField} {G : Hy Fabric} {B : Hy Box}

theorem Prism.real (h : Prism b p d G B) {n : ℕ} (hn : 100000000 ≤ n)
    {f : Hy (Bool → Fabric)} {q : Hy VField}
    (hf : ∀ i : Bool, f i ≲g[b, room p (wing i) (n+1)] 1)
    (hq : q ≲g[b, room p overlap n] 1) :
    ∃ (u : Hy (Bool → Fabric)) (v : Hy (Bool → VField)) (J : Hy Fabric),
      (∀ i : Bool, u i ≲g[b, room p (wing i) (n+2)] 1) ∧
      (∀ i : Bool, v i ≲g[b, room p (wing i) (n+2)] 1) ∧
      J ≲g[b, room p overlap (n+1)] 1 ∧
      Ev (∀ i, B.addBand d G (u i) + B.addCut d G (v i) + swing i J = f i) ∧
      Ev (divert G J = q) := by
  obtain ⟨u, v, J, hu, hv, hJ, he, hq⟩ :=
    h _ hn 1 (fun i _ => f i) (fun _ => q)
      (fun i => rooms_one_gbound.mpr fun _ => hf i) (rooms_one_gbound.mpr fun _ => hq)
  exact ⟨fun i => u i 0, fun i => v i 0, J 0,
    fun i => rooms_one_gbound.mp (hu i) 0, fun i => rooms_one_gbound.mp (hv i) 0,
    rooms_one_gbound.mp hJ 0, he.mono fun h i => h i 0, hq.mono fun h => h 0⟩

structure Rigger (b : Budget) (p : Hy ℕ) (G : Hy Fabric) (s : ℕ)
    (L : Hy (VField →ₗ[ℝ] Fabric)) : Prop where
  runs : Runs b (room p overlap s) (room p overlap (s+1)) (fun q => L q)
  solves : Ev (∀ q, (room p overlap s).mem q → divert G (L q) = q)

def Seas (b : Budget) (p : Hy ℕ) (G : Hy Fabric) : Prop :=
  ∀ n : ℕ, ∃ L : Hy (VField →ₗ[ℝ] Fabric), ∀ s, 5 ≤ s → s ≤ n → Rigger b p G s L

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact
