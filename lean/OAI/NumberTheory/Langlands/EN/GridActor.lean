module

public import OAI.NumberTheory.Langlands.BiproData.On.BiproActor
public import OAI.NumberTheory.Langlands.EN.Patchbay.PatchTracks

/-! # Grid matrix actors

On ordinary labels, horizontal endomorphisms of a grid are matrices of horizontal
endomorphisms of a single coordinate. We also lift such biproducts macro and to
marker families.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open scoped Ac
open BiproData

namespace Socket

variable [Env] {G : Geo finiteKit} [Control G] [Split G] (S : Socket G)
  (A : Type) [Finite A] [AddCommGroup A] (I : Type) [Fintype I] [DecidableEq I]

def grid : On (fun _ : I => S.cell A) (S.cell (I → A)) :=
  On.ofSplitSum (fun i => S.castMap (Pi.evalAddMonoidHom _ i))
    (fun i => S.castMap (.single (fun _ => A) i))
    (fun i => by
      rw [← S.castMap_comp, ← S.castMap_id]
      exact congrArg _ (AddMonoidHom.ext fun x => Pi.single_eq_same (M := fun _ => A) i x))
    (fun {i j} h => by
      rw [← S.castMap_comp, ← map_zero S.castMap]
      exact congrArg _ (AddMonoidHom.ext fun x => Pi.single_eq_of_ne (M := fun _ => A) h x))
    (by
      simp only [← S.castMap_comp, ← map_sum, ← S.castMap_id]
      apply congrArg
      apply AddMonoidHom.ext
      intro x
      rw [AddMonoidHom.finsetSum_apply]
      exact Finset.univ_sum_single x)

lemma grid_incl (i) :
    (S.grid A I).incl i = S.castMap (Pi.evalAddMonoidHom _ i) := rfl

lemma grid_proj (i) :
    (S.grid A I).proj i = S.castMap (.single (fun _ => A) i) := rfl

lemma grid_cast (g : (I → A) →+ (I → A)) (M)
    (h : ∀ j i, S.castMap ((Pi.evalAddMonoidHom _ i).comp (g.comp (.single _ j))) = M j i) :
    (S.grid A I).actor M = S.castMap g := by
  apply On.actor_eq
  intro j i
  rw [grid_incl, grid_proj, ← S.castMap_comp, ← S.castMap_comp, h]

end Socket

namespace Patchbay

variable {N : Type} {F : LabelFamily N} {s : ULScale N} (B : Patchbay F s) [Env]
variable {I : Type} [Fintype I] (X Y : B.C)
variable [PatchTheorem]
  (g : ∀ n, On (fun _ : I => B.src X n) (B.src Y n))

lemma lift_sum {ι : Type*} (t : Finset ι) (f : ι → B.ArrayMor X Y) :
    B.lift X Y (fun n => ∑ i ∈ t, f i n) = ∑ i ∈ t, B.lift X Y (f i) := by
  rw [← map_sum]
  apply congrArg
  ext n
  rw [Finset.sum_apply]

def liftOn : On (fun _ : I => B.tgt X) (B.tgt Y) :=
  On.ofSplitSum
    (fun i => B.lift X Y (fun n => (g n).incl i))
    (fun i => B.lift Y X (fun n => (g n).proj i))
    (fun i => by rw [← lift_seq]; simp_rw [On.diag]; rw [lift_aid])
    (fun {i j} h => by
      rw [← lift_seq]
      simp_rw [On.off _ h]
      exact map_zero (B.lift X X))
    (by
      simp_rw [← lift_seq, ← lift_sum, On.total_projectors]
      rw [lift_aid])

lemma liftOn_incl (i) :
    (B.liftOn X Y g).incl i = B.lift X Y (fun n => (g n).incl i) := rfl

lemma liftOn_proj (i) :
    (B.liftOn X Y g).proj i = B.lift Y X (fun n => (g n).proj i) := rfl

lemma liftOn_actor (a : ∀ n, Matrix I I (Mor (B.src X n) (B.src X n))) {m}
    (h : ∀ j i, B.lift X X (fun n => a n j i) = m j i) :
    (B.liftOn X Y g).actor m = B.lift Y Y (fun n => (g n).actor (a n)) := by
  apply On.actor_eq
  intro j i
  rw [liftOn_incl, liftOn_proj, ← lift_seq, ← lift_seq]
  simp_rw [On.actor_entry]
  exact h j i

end Patchbay

namespace Patchbay

variable {N : Type} {F : LabelFamily N} {s : ULScale N} (B : Patchbay F s) [Env]
variable [SortTheorem] [UltraResults] {I : Type} [Fintype I] (M : N → Type)
variable (X Y : B.C) (p : On (fun _ : I => B.tgt X) (B.tgt Y))

lemma actor_path (e : ∀ n, M n) (m : Matrix I I (Mor (B.port M X) (B.port M X))) :
    (B.path M e).map ((p.conduct (B.const M)).actor m) =
      p.actor (m.map ((B.path M e).endHom (B.port M X))) := by
  symm
  apply On.actor_eq
  intro j i
  change _ = (B.path M e).map (m j i)
  rw [← path_map_const B M e (p.incl i), ← path_map_const B M e (p.proj j),
    ← AF.map_seq, ← AF.map_seq, ← On.conduct_incl, ← On.conduct_proj, On.actor_entry]

end Patchbay

end OAI.NumberTheory.Langlands.EN
