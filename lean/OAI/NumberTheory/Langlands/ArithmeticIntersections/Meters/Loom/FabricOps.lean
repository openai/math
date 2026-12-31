module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Fabric

/-!
# Loom: padding tensor records
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

open Patchwork Measurements Directed
open scoped Ac Classical

variable {D : Ac.{0}} [Tensor D] {good : D → Prop} {N Ω : Type}
variable {p : Ω → Scene D (RayStar N) good} {w : Finset (Book N)}
variable {X Y K J : Type} [Finite X] [Finite Y]

variable {P : Scene D (RayStar N) good} (a b : State P.data X)

lemma back_sup : back P (a ⊔ b) = back P a ⊔ back P b := by
  unfold back; rw [sup_sup_sup_comm,sup_idem]

lemma back_infog : back P a ⊔ P.record (0,0) id = back P a := by
  unfold back; rw [sup_assoc,sup_idem]

lemma back_iSup {ι : Type} [Nonempty ι] (f : ι → State P.data X) :
    back P (⨆ i, f i) = ⨆ i, back P (f i) := by
  unfold back
  refine le_antisymm (sup_le (iSup_le fun i => le_trans le_sup_left (le_iSup (fun i => f i ⊔ P.record (0,0) id) i))
    (le_trans le_sup_right (le_iSup (fun i => f i ⊔ P.record (0,0) id) (Classical.arbitrary ι)))) ?_
  exact iSup_le fun i => sup_le_sup (le_iSup _ i) le_rfl

namespace Fabric

@[implicit_reducible] def pull (f : Y → X) (x : Fabric p X K) : Fabric p Y K where
  tag y := x.tag (f y)
  raw u := (x.raw u).pull f
  pad m := x.pad (fun i => (m i).map f)

lemma Tight.pull {x : Fabric p X K} (h : x.Tight w) (f : Y → X) : (x.pull f).Tight w where
  idle e := h.idle fun i => by rw [e]; rfl
  run a k e e' u := by
    unfold Fabric.pull; dsimp
    rw [← State.pull_comp]
    exact h.run (f ∘ a) k (fun i => by rw [e]; rfl) e' u
  guard _ := h.guard _


@[implicit_reducible] def pair (x : Fabric p X K) (y : Fabric p X J) :
    Fabric p X (K × J) where
  tag s := (x.tag s,y.tag s)
  raw u := x.raw u ⊔ y.raw u
  pad f u := x.pad f u ⊔ y.pad f u

lemma Tight.pair {x : Fabric p X K} {y : Fabric p X J}
    (h : x.Tight w) (l : y.Tight w) : (x.pair y).Tight w where
  idle e u := by
    simp only [Fabric.pair,State.pull_sup,back_sup,h.idle e,l.idle e,sup_idem]
  run a k e e' u := by
    simp only [Fabric.pair,State.pull_sup,back_sup,
      h.run a k.1 e (fun i => congrArg Prod.fst (e' i)),
      l.run a k.2 e (fun i => congrArg Prod.snd (e' i))]
  guard f u := (h.guard f u).sup (l.guard f u)

@[implicit_reducible] def pile (x y : Fabric p X Unit) : Fabric p X Unit :=
  { x.pair y with tag := fun _ => () }

lemma Tight.pile {x y : Fabric p X Unit} (h : x.Tight w) (l : y.Tight w) :
    (x.pile y).Tight w where
  idle := (h.pair l).idle
  run a _ e _ := (h.pair l).run a ((),()) e (fun _ => rfl)
  guard := (h.pair l).guard

variable (p X) in
@[implicit_reducible] def plain : Fabric p X Unit where
  tag _ := ()
  raw _ := ⊥
  pad _ _ := ⊥

lemma plain_tight : (plain p X).Tight w where
  idle _ _ := by simp [plain,back]
  run _ _ _ _ _ := by simp [plain]
  guard _ _ := .bot


@[implicit_reducible] def stack {ι : Type} (x : ι → Fabric p X Unit) :
    Fabric p X Unit where
  tag _ := ()
  raw u := ⨆ i, (x i).raw u
  pad f u := ⨆ i, (x i).pad f u

lemma stack_tight {ι : Type} {x : ι → Fabric p X Unit} (h : ∀ i, (x i).Tight w) :
    (stack x).Tight w where
  idle e _ := by
    rcases isEmpty_or_nonempty ι with hι|hι
    · simp [stack,back]
    simp only [stack,State.pull_iSup,back_iSup,(h _).idle e,iSup_const]
  run a k e _ _ := by
    rcases isEmpty_or_nonempty ι with hι|hι
    · simp [stack,back]
    simp only [stack,State.pull_iSup,back_iSup,(h _).run a k e (fun _ => rfl)]
  guard f u := .iSup fun i => (h i).guard f u

end Fabric
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
