module

public import OAI.NumberTheory.Langlands.Fock.GridShapes
public import OAI.NumberTheory.Langlands.DG.TouchControl
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.Ctx.ShapeSplit

/-!
# Test points on grids of copies of a shape

Assign one test per slot (on the whole index set). These give points
on each grid compatible with splitting. They are sufficient for tests of
equality under negative vanishing hypotheses.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

open DG (Touch)
open DG.Shape

variable {ι : Type} {K : DG.Shape} (T : Touch K)

@[instance_reducible]
def powerK (K : DG.Shape) (a : Finset ι) := grid (fun _ => K) a

namespace Practice

@[instance_reducible]
def touch (s : Shape) :
    Touch (unK (s.geval (fun _ => sgK K))) :=
  Shape.rec (motive := fun s => Touch (unK (s.geval (fun _ => sgK K))))
    Touch.unit T (fun _ _ => Touch.tensor) s

theorem pure (h : T.PureTest) (s : Shape) : (touch T s).PureTest := by
  induction s with
  | one => exact Touch.unit_pure
  | leaf => exact h
  | pair _ _ p q => exact p.tensor q

@[instance_reducible]
def assign (s : Shape) : (s.pos → T.Idx) → (touch T s).Idx :=
  Shape.rec (motive := fun s => (s.pos → T.Idx) → (touch T s).Idx)
    (fun _ => ()) (fun f => f ())
    (fun _ _ p q f => (p (fun i => f (.inl i)), q (fun i => f (.inr i)))) s

theorem surjective (s : Shape) : Function.Surjective (assign T s) := by
  induction s with
  | one => exact fun _ => ⟨Empty.elim,rfl⟩
  | leaf => exact fun i => ⟨fun _ => i,rfl⟩
  | pair _ _ p q =>
    rintro ⟨i,j⟩
    obtain ⟨f,rfl⟩ := p i
    obtain ⟨g,rfl⟩ := q j
    exact ⟨Sum.elim f g,rfl⟩

section

variable (ω : ι → T.Idx)

def point (X : Ctx ι) : (unK (X.geval (fun _ => sgK K))).Obj :=
  (touch T X.shape).v (assign T X.shape (ω ∘ X.lab))

def move {K L : sg} (f : GA K L) : (unK K).Obj → (unK L).Obj :=
  (IsoK.hom (K := unK K) (L := unK L) f).obj

theorem move_back {K L : sg} (f : GA K L) (i : (unK K).Obj) :
    move f.inv (move f i) = i := by
  change move (f.seq f.inv) i = _
  rw [GA.seq_inv]
  rfl

open Ctx.Iso in
theorem move_point {X Y : Ctx ι} (e : X.Iso Y) :
    move (e.gcoh (fun _ => sgK K)) (point T ω X) = point T ω Y := by
  induction e using Ctx.Iso.induction with
  | refl => rw [gcoh_refl]; rfl
  | assoc => rw [gcoh_assoc]; rfl
  | braid => rw [gcoh_braid]; rfl
  | lunit => rw [gcoh_lunit]; rfl
  | runit => rw [gcoh_runit]; rfl
  | trans _ f h k =>
    rw [gcoh_trans]
    exact (congrArg (move (f.gcoh (fun _ => sgK K))) h).trans k
  | symm _ h => rw [gcoh_symm, ← h, move_back]
  | pair _ _ h k =>
    rw [gcoh_pair]
    exact congr (congrArg Prod.mk h) k

end
end Practice

@[instance_reducible]
def powerTest (a : Finset ι) : Touch (powerK K a) :=
  Practice.touch T (Layout.of a).shape

@[instance_reducible]
def practiceAt (a : Finset ι) (ω : ι → T.Idx) : (powerTest T a).Idx :=
  Practice.assign T _ (ω ∘ (Layout.of a).lab)

@[instance_reducible]
def spot (a : Finset ι) (ω : ι → T.Idx) : (powerK K a).Obj :=
  (powerTest T a).v (practiceAt T a ω)

theorem practiceAt_surj [Nonempty T.Idx] (a : Finset ι) :
    Function.Surjective (practiceAt T a) := by
  intro i
  obtain ⟨f,rfl⟩ := Practice.surjective T _ i
  refine ⟨Function.extend (Layout.of a).lab f (fun _ => Classical.ofNonempty), ?_⟩
  exact congrArg (Practice.assign T _) (funext (fun j => (Layout.of a).inj.extend_apply f _ j))

theorem spot_split {a b c : Finset ι} (p : Cut a b c) (ω : ι → T.Idx) :
    (grid.split (fun _ => K) p).obj (spot T c ω) = (spot T a ω, spot T b ω) :=
  Practice.move_point T ω (Layout.cut p)

theorem spot_single (i : ι) (ω : ι → T.Idx) :
    spot T {i} ω = T.v (ω i) := rfl

open DG

theorem spot_ext [Nonempty T.Idx] (h : T.PureTest)
    {a : Finset ι} {A : DGCat.{0}} [Stable A] {X Y : Diag (powerK K a) A}
    {x y : Cord (powerK K a ⤇ A)}
    (n : ∀ i j, A.NoNeg (X.ob (spot T a i)) (Y.ob (spot T a j)))
    (s : x.src = X) (t : x.tgt = Y) (s' : y.src = X) (t' : y.tgt = Y)
    (e : ∀ i, x.tip (spot T a i) = y.tip (spot T a i)) : x = y := by
  have p : (powerTest T a).PureTest := Practice.pure T h _
  have q : (powerTest T a).Tight X Y := p (by
    intro i j
    obtain ⟨_,rfl⟩ := practiceAt_surj T a i
    obtain ⟨_,rfl⟩ := practiceAt_surj T a j
    exact n _ _)
  refine q.rigid.detect.ext s t s' t' fun i => ?_
  obtain ⟨_,rfl⟩ := practiceAt_surj T a i
  exact e _

end OAI.NumberTheory.Langlands.Fock
