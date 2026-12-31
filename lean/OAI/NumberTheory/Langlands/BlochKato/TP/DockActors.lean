module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Dock.Bow
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridUL
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Shift

/-!
# Actors on each Room

Marker actors descend. So do pin-shifting actors on W;
they commute and are compatible with the bow action.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

variable {C : Ac.{0}} [Abel C] {P Q : Type} [Nonempty P] [Nonempty Q]
  [SemilatticeSup P] [SemilatticeSup Q]
  (g : Grid C Q) (j : P → Q) (m : Monotone j)
  {R : Type*} [Semiring R] (f : R →+* g.Actor)
  (k : ∀ x p, ∃ q, (f x).Sends (j p) (j q))

theorem reindexHom_plays {x p q} {i : Mor (g.obj (j p)) (g.obj (j q))}
    (h : (f x).Plays i) : (g.reindexHom j m f k x).Plays (p := p) (q := q) i := by
  intro y
  apply g.reindexSpace_injective j m
  rw [reindexSpace_reindexHom, reindexSpace_incl, reindexSpace_incl, h]

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join.Dock

open Script Twist
open scoped Ac

variable {P J μ : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup J] [Lattice J] [IsOrderedAddMonoid J]
  {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
  {A : Anch} {b : Piers P} {k : Beacon P A}
  (d : Dock C b k J μ)
  (n : k.I)

private theorem dye_move {a : (d.M n).Actor} {s : Base μ}
    (h : Shift a s) (x : Pin × J) (p : Base μ) :
    (d.mask n).Moves (crossR d.W (d.M n) a) (x, p) (x, p+s) := by
  have hs : a.Sends p.full (Base.full (p+s)) := h _
  refine ⟨_, crossR_plays _ _ hs.plays (atPin b x), d.sends_mask n ?_⟩
  intro i
  have hi : a.Sends (p.attach i.val.2) (Base.attach (p+s) i.val.2) := h _
  exact sends_bar (Mor.sends_aid_iff.mpr le_rfl) (hs.plays.sends_inlet hi _ _)

private def maskedDye : Twist.bounded (d.M n) →+* (d.mask n).sub :=
  ((crossR d.W (d.M n)).comp (Twist.bounded (d.M n)).subtype).codRestrict _ (by
    rintro ⟨a, s, hs⟩ ⟨x, p⟩
    exact ⟨_, d.dye_move n hs x p⟩)

def color : Twist.bounded (d.M n) →+* (d.room n).Actor :=
  (d.mask n).descend.comp (d.maskedDye n)

theorem color_right (a : Twist.bounded (d.M n)) {s : Base μ}
    (h : Shift a.val s) (p : Rim J μ) :
    (d.color n a).Sends (right k n p) (right k n (p + dye s)) := by
  have e : right k n (p + dye s) = ((right k n p).1, (right k n p).2 + s) :=
    Prod.ext (Prod.ext rfl (add_zero _)) rfl
  rw [e]
  exact (d.mask n).descend_sends (d.maskedDye n a) (crossR_sends _ _ (h _) _)

def bowWord : d.W.Actor →+* (d.bowGrid n).Actor :=
  (d.board n).reindexHom _ (mono_bow k n) (crossL d.W (d.M n)) (by
    rintro a ⟨p, I⟩
    obtain ⟨q, h⟩ := a.exists_sends p
    exact ⟨(q, I), crossL_sends _ _ h _⟩)

theorem bowWord_sends {a : d.W.Actor} {p q} (h : a.Sends p q) (I : Band μ) :
    (d.bowWord n a).Sends (p, I) (q, I) := by
  unfold bowWord
  rw [Grid.reindexHom_sends]
  exact crossL_sends _ _ h _

variable {a : d.W.Actor} {s : Pin × J}

private theorem mem_mask (h : a.Shifts (atPin b s)) :
    crossL d.W (d.M n) a ∈ (d.mask n).sub := by
  rintro ⟨p, x⟩
  have hp : a.Sends (atPin b p) (atPin b (p+s)) := by
    rw [map_add]
    exact h _
  refine ⟨(p+s, x), _, crossL_plays _ _ hp.plays x.full, d.sends_mask n ?_⟩
  intro i
  have hi : a.Sends (cut b p i.val.1) (cut b (p+s) i.val.1) := by
    rw [cut_add]
    exact h _
  exact sends_bar (hp.plays.sends_inlet hi _ _) (Mor.sends_aid_iff.mpr le_rfl)

/-- Descend a pin-shifting W actor; compatibility on the rim. -/
theorem old_color (h : a.Shifts (atPin b s)) :
    ∃ r : (d.room n).Actor, (∀ x, Commute r (d.color n x)) ∧
      ∀ p : Rim J μ,
        let q : Rim J μ := (p.1+s, p.2)
        ∃ (f : Mor ((d.bowGrid n).obj (edge b p)) ((d.bowGrid n).obj (edge b q)))
          (g : Mor ((d.room n).obj (left k n p)) ((d.room n).obj (left k n q))),
          ((d.mask n).proj (left k n p)) ≫ₐ g = f ≫ₐ (d.mask n).proj (left k n q) ∧
            (d.bowWord n a).Plays f ∧ r.Plays g := by
  let z : (d.mask n).sub := ⟨_, d.mem_mask n h⟩
  refine ⟨(d.mask n).descend z, fun x => ?_, fun p => ?_⟩
  · have c : Commute z (d.maskedDye n x) :=
      Subtype.ext (cross_commute d.W (d.M n) a x.val)
    exact c.map _
  · intro q
    have hp : a.Sends (atPin b p.1) (atPin b (p.1+s)) := by
      rw [map_add]
      exact h _
    have pl := crossL_plays d.W (d.M n) hp.plays (left k n p).2.full
    obtain ⟨g, pg, eq⟩ := (d.mask n).descend_square
      (p := left k n p) (q := left k n q) z pl
    exact ⟨_, g, eq, (d.board n).reindexHom_plays _ _ _ _ pl, pg⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Join.Dock

/-! ### Helper: Grid limits at varying contexts -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
open scoped Ac

variable {I P : Type} [Nonempty P] [SemilatticeSup P]
  {C : I → Ac.{0}} [∀ i, Abel (C i)]
  (g : ∀ i, Grid (C i) P)

/-- Reindex through one evaluation. -/
@[expose, instance_reducible] def atSeq (i : I) : Grid (C i) (I → P) :=
  (g i).reindex (· i) (fun _ _ h => h i)

private def evalSeq (i : I) : (∀ j, (g j).Actor) →+* (atSeq g i).Actor :=
  (g i).reindexHom _ _ (Pi.evalRingHom _ i) (by
    intro a p
    obtain ⟨q, h⟩ := (a i).exists_sends (p i)
    exact ⟨fun _ => q, h⟩)

private theorem evalSeq_sends (a : ∀ j, (g j).Actor) {p q : I → P} (i)
    (h : (a i).Sends (p i) (q i)) : (evalSeq g i a).Sends p q :=
  ((g i).reindexHom_sends ..).mpr h

variable {U : UFrame I} [Serre.Available.{0}] (L : ULPlan U C)
  (ok : ∀ p : I → P, L.ok (fun i => (g i).obj (p i)))

@[expose, instance_reducible] def ulSeq : Grid L.cat (I → P) :=
  ul L (atSeq g) ok

def ulSeqActor : (∀ i, (g i).Actor) →+* (ulSeq g L ok).Actor :=
  ulHom L (atSeq g) ok (evalSeq g) (by
    intro a p
    choose q h using (fun i => (a i).exists_sends (p i))
    exact ⟨q, .of_forall fun i => evalSeq_sends g a i (h i)⟩)

theorem ulSeqActor_sends (a : ∀ i, (g i).Actor) {p q : I → P}
    (h : ∀ i, Grid.Actor.Sends (a i) (p i) (q i)) :
    (ulSeqActor g L ok a).Sends p q := by
  unfold ulSeqActor
  erw [ulHom_apply]
  exact ulActor_sends _ _ _ _ (.of_forall fun i => evalSeq_sends g a i (h i))

theorem ulSeqActor_plays (a : ∀ i, (g i).Actor) {p q : I → P}
    (f : ∀ i, Mor ((g i).obj (p i)) ((g i).obj (q i)))
    (h : ∀ i, Grid.Actor.Plays (a i) (f i)) :
    (ulSeqActor g L ok a).Plays (p := p) (q := q) (L.map _ _ f) := by
  unfold ulSeqActor
  erw [ulHom_apply]
  exact ulActor_plays _ _ _ _ _ (.of_forall fun i => (g i).reindexHom_plays _ _ _ _ (h i))

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
