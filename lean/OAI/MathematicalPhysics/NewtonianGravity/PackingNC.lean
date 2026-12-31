module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Packing
public import OAI.MathematicalPhysics.NewtonianGravity.NCCoord
public import OAI.MathematicalPhysics.NewtonianGravity.NC.At

/-!
# Packing lemmas for NC
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open NC Final
open scoped FastNormed

@[nc] lemma Final.Param.ncAt_mass (p : Param) : NCAt Param.mass p := by
  apply NCAt.pi
  exact Fin.forall_fin_succ.2
    ⟨NCAt.id.snd.fst, Fin.forall_fin_two.2
      ⟨NCAt.id.snd.snd, (.sub (.sub .one NCAt.id.snd.fst) NCAt.id.snd.snd)⟩⟩

variable {d : ℕ}

lemma ncAt_pcRead (hd : d = 2 ∨ d = 3) (z : PC d) : NCAt (pcRead d) z := by
  change NCAt (fun x => pcRead d x) z
  rcases hd with rfl | rfl
  · simp only [pcRead_two]
    nc
  · simp only [pcRead_three]
    nc

lemma ncAt_pcWrite (hd : d = 2 ∨ d = 3) (z : Port d) : NCAt (pcWrite d) z := by
  have hz := NCAt.id (x := z)
  rcases hd with rfl | rfl
  · exact .pair (.pi (Fin.forall_fin_two.2 ⟨hz.snd.fst, hz.fst.fst⟩))
      (.pi (Fin.forall_fin_two.2 ⟨hz.snd.snd, hz.fst.snd⟩))
  · exact .pair (.pi (Fin.forall_fin_succ.2 ⟨hz.snd.fst,
        Fin.forall_fin_two.2 ⟨hz.fst.fst.fst, hz.fst.snd.fst⟩⟩))
      (.pi (Fin.forall_fin_succ.2 ⟨hz.snd.snd,
        Fin.forall_fin_two.2 ⟨hz.fst.fst.snd, hz.fst.snd.snd⟩⟩))

end OAI.MathematicalPhysics.NewtonianGravity.Two

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.NCAt

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Coord G]

/-- Composition, first map first to improve type inference. -/
lemma andThen {f : E → F} {x : E} (hf : NCAt f x) {g : F → G} (hg : NCAt g (f x)) :
    NCAt (fun z => g (f z)) x :=
  hg.fun_comp hf

open Two Two.Final
open scoped FastNormed

variable {d : ℕ} {x : E}

@[nc] lemma param_mass {p : E → Param} (hp : NCAt p x) :
    NCAt (fun z => (p z).mass) x :=
  hp.andThen (Param.ncAt_mass _)

@[nc 1050] lemma pc_read {p : E → PC d} (hp : NCAt p x) :
    NCAt (fun z => pcRead d (p z)) x := by
  by_cases hd : d = 2 ∨ d = 3
  · exact hp.andThen (ncAt_pcRead hd _)
  · have e : pcRead d = 0 := by unfold pcRead; split <;> first | rfl | omega
    rw [e]
    exact NCAt.zero

@[nc 1050] lemma pc_write {p : E → Port d} (hp : NCAt p x) :
    NCAt (fun z => pcWrite d (p z)) x := by
  by_cases hd : d = 2 ∨ d = 3
  · exact hp.andThen (ncAt_pcWrite hd _)
  · have e : pcWrite d = 0 := by unfold pcWrite; split <;> first | rfl | omega
    rw [e]
    exact NCAt.zero

end OAI.MathematicalPhysics.NewtonianGravity.NC.NCAt
