module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Pullback of prices

Along a strong tensor functor; also allows scaling all color parameters.
`Rotor.send` on arrows is functorial in the port product category
(respects tensor, rewiring and feedback). Price laws pass to pullback
if coherence isos are cheap on good wires (see PullLaw).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal

variable {C D : Ac.{0}} [Tensor C] [Tensor D] (F : TFun C D) {r : ℝ≥0}

abbrev Ports.send (r : ℝ≥0) (A : Ports C) : Ports D :=
  ⟨A.shape, vectors A.shape (fun i => F (A.wire i)), A.time,
    vectors A.shape (fun i => r * A.color i)⟩

theorem Ports.send_wire (A : Ports C) (i : A.pos) :
    (A.send F r).wire i = F (A.wire i) := by simp [vectors_eq]

theorem Ports.send_color (A : Ports C) (i : A.pos) :
    (A.send F r).color i = r * A.color i := by simp [vectors_eq]

namespace Rotor

def joint (A : Ports C) : IsoA (A.send F 1).obj (F A.obj) :=
  Shape.rec (motive := fun s => (X : s.pos → C) →
      IsoA (s.eval (Ports.vectors s (fun i => F (X i)))) (F (s.eval X)))
    (fun _ => F.unit)
    (fun _ => .refl _)
    (fun _ _ l r X =>
      ((l (fun i => X (.inl i))).tensor (r (fun i => X (.inr i)))).trans (F.mul _ _))
    A.shape A.wire

variable (A B E G : Ports C)

theorem joint_one : joint F .one = F.unit := rfl

theorem joint_leaf (X t c) : joint F (.leaf X t c) = .refl _ := rfl

theorem joint_pair : joint F (A ⊗ₚ B) =
    ((joint F A).tensor (joint F B)).trans (F.mul _ _) := rfl

def send : Mor A.obj B.obj →+ Mor (A.send F 1).obj (B.send F 1).obj where
  toFun f := (joint F A).hom ≫ₐ F.map f ≫ₐ (joint F B).inv
  map_zero' := by simp
  map_add' := by simp [Mor.add_seq, Mor.seq_add]

theorem send_def (f) :
    send F A B f = (joint F A).hom ≫ₐ F.map f ≫ₐ (joint F B).inv := rfl

theorem send_leaf (X t c Y u d) (f) :
    send F (.leaf X t c) (.leaf Y u d) f = F.map f := by
  simp [send_def, joint_leaf, IsoA.refl]

theorem send_aid : send F A A (aid _) = aid _ := by simp [send_def]

theorem send_seq (f g) :
    send F A E (f ≫ₐ g) = send F A B f ≫ₐ send F B E g := by simp [send_def]

theorem send_if (f g)
    (h : (joint F A).hom ≫ₐ F.map f = g ≫ₐ (joint F B).hom) :
    send F A B f = g := by
  rw [send_def, ← Mor.seq_assoc, h]
  simp

theorem send_joint (f) :
    send F A B f ≫ₐ (joint F B).hom = (joint F A).hom ≫ₐ F.map f := by simp [send_def]

theorem send_tensor (f g) :
    send F (A ⊗ₚ E) (B ⊗ₚ G) (f ⊗ₐ g) = send F A B f ⊗ₐ send F E G g := by
  apply send_if
  simp only [joint_pair, IsoA.trans_hom, IsoA.tensor, Mor.seq_assoc]
  rw [← F.mul_nat, raₐ% tMap_seq_tMap, raₐ% tMap_seq_tMap, send_joint, send_joint]

theorem send_braid :
    send F (A ⊗ₚ B) (B ⊗ₚ A) (tBraid _ _).hom = (tBraid _ _).hom := by
  apply send_if
  simp only [joint_pair, IsoA.trans_hom, IsoA.tensor, Mor.seq_assoc]
  rw [F.braid, raₐ% tBraid_nat]

theorem send_assoc :
    send F ((A ⊗ₚ B) ⊗ₚ E) (A ⊗ₚ B ⊗ₚ E) (tAssoc _ _ _).hom = (tAssoc _ _ _).hom := by
  apply send_if
  simp only [joint_pair, IsoA.trans_hom, IsoA.tensor, Mor.seq_assoc]
  conv_lhs =>
    rw [← Mor.seq_aid (joint F E).hom, tMap_seq, Mor.seq_assoc, F.assoc,
      raₐ% tAssoc_nat]
    rw [raₐ% tMap_seq_tMap, Mor.seq_aid]

theorem send_lunit :
    send F (.one ⊗ₚ A) A (tLUnit _).hom = (tLUnit _).hom := by
  apply send_if
  simp only [joint_pair, joint_one, IsoA.trans_hom, IsoA.tensor, Mor.seq_assoc]
  rw [← wl_seq_wr, Mor.seq_assoc, F.lunit, tLUnit_nat]

theorem send_runit :
    send F (A ⊗ₚ .one) A (tRUnit _).hom = (tRUnit _).hom := by
  apply send_if
  simp only [joint_pair, joint_one, IsoA.trans_hom, IsoA.tensor, Mor.seq_assoc]
  rw [← wr_seq_wl, Mor.seq_assoc, F.runit, tRUnit_nat]

def ship (i : IsoA A.obj B.obj) : IsoA (A.send F 1).obj (B.send F 1).obj :=
  ⟨send F A B i.hom, send F B A i.inv, by simp [←send_seq, send_aid],
    by simp [←send_seq, send_aid]⟩

theorem send_assoc_inv :
    send F (A ⊗ₚ B ⊗ₚ E) ((A ⊗ₚ B) ⊗ₚ E) (tAssoc _ _ _).inv =
    (tAssoc _ _ _).inv := by
  have h : ship F ((A ⊗ₚ B) ⊗ₚ E) (A ⊗ₚ B ⊗ₚ E) (tAssoc _ _ _) = tAssoc _ _ _ :=
    IsoA.ext (send_assoc F A B E)
  exact congrArg IsoA.inv h

end Rotor
open Rotor

variable {A B E : Ports C} (r : ℝ≥0)

theorem Rewire.send {i} (h : Rewire A B i) :
    Rewire (A.send F r) (B.send F r) (ship F A B i) := by
  induction h with
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh =>
    convert ih.trans jh using 1
    exact IsoA.ext (send_seq ..)
  | tensor _ _ ih jh =>
    convert ih.tensor jh using 1
    exact IsoA.ext (send_tensor ..)
  | refl A =>
    convert Rewire.refl (A.send F r) using 1
    exact IsoA.ext (send_aid ..)
  | assoc A B E =>
    convert Rewire.assoc (A.send F r) (B.send F r) (E.send F r) using 1
    exact IsoA.ext (send_assoc ..)
  | braid A B =>
    convert Rewire.braid (A.send F r) (B.send F r) using 1
    exact IsoA.ext (send_braid ..)
  | lunit A =>
    convert Rewire.lunit (A.send F r) using 1
    exact IsoA.ext (send_lunit ..)
  | runit A =>
    convert Rewire.runit (A.send F r) using 1
    exact IsoA.ext (send_runit ..)

theorem Runs.send {f} (h : Runs A B f) :
    Runs (A.send F r) (B.send F r) (send F A B f) := by
  induction h with
  | zero => rw [map_zero]; exact .zero ..
  | add _ _ ih jh => rw [map_add]; exact ih.add jh
  | tensor _ _ ih jh => rw [send_tensor]; exact ih.tensor jh
  | @seq A B _ _ _ _ _ ih jh => rw [send_seq F A B]; exact ih.seq jh
  | rewire h => exact .rewire (h.send F r)
  | forward h => exact .forward h

theorem Feedback.send (A B E : Ports C) {f g} (h : Feedback E.obj f g) :
    Feedback (E.send F 1).obj (send F (A ⊗ₚ E) (B ⊗ₚ E) f) (send F A B g) := by
  obtain ⟨M, p, q, rfl, rfl⟩ := h
  let N := Ports.leaf M 0 0
  refine ⟨(N.send F 1).obj, Rotor.send F A (N ⊗ₚ E) p, Rotor.send F (N ⊗ₚ E) B q,
    ?_, send_seq F A (N ⊗ₚ E) B p q⟩
  rw [opened, send_seq F _ ((N ⊗ₚ E) ⊗ₚ E), send_tensor, send_aid,
    send_seq F _ (N ⊗ₚ E ⊗ₚ E), send_assoc,
    send_seq F _ (N ⊗ₚ E ⊗ₚ E), send_tensor, send_aid, send_braid,
    send_seq F _ ((N ⊗ₚ E) ⊗ₚ E), send_assoc_inv, send_tensor, send_aid]
  rfl

variable {H : Type}

namespace Price

def pull (p : Price D H) (F : TFun C D) (r : ℝ≥0) : Price C H where
  val A B _ _ G s f := p.val (A.send F r) (B.send F r) G s (fun i => send F A B (f i))
  width := p.width

variable (p : Price D H)

theorem pull_val {L : Type} [Finite L] (G : Tensor.Format (H × ℝ) L) (s f) :
    (p.pull F r).val A B G s f =
    p.val (A.send F r) (B.send F r) G s (fun i => send F A B (f i)) := rfl

theorem pull_cost (f) :
    (p.pull F r).cost A B f =
    p.cost (A.send F r) (B.send F r) (send F A B f) := rfl

theorem pull_wire (t u c d) {X Y : C} (f : Mor X Y) :
    (p.pull F r).cost (.leaf X t c) (.leaf Y u d) f =
    p.cost (.leaf (F X) t (r*c)) (.leaf (F Y) u (r*d)) (F.map f) := by
  rw [pull_cost, send_leaf]

theorem pull_size (c d) {X Y : C} (f : Mor X Y) :
    (p.pull F r).size c d f = p.size (r*c) (r*d) (F.map f) :=
  pull_wire ..

/-- Nonpositive size in both directions. -/
def FreeIso (p : Price D H) (c : ℝ≥0) {X Y : D} (e : IsoA X Y) : Prop :=
  p.size c c e.hom ≤ 0 ∧ p.size c c e.inv ≤ 0

/-- Structural isos are cheap enough for pullback. No faithfulness hypothesis. -/
structure Embeds (p : Price D H) (F : TFun C D) (r : ℝ≥0)
    (good : C → Prop) (good' : D → Prop) : Prop where
  good_unit : good (tUnit C)
  good_tensor : ∀ {X Y}, good X → good Y → good (X ⊗ₒ Y)
  maps_good : ∀ {X}, good X → good' (F X)
  unit : ∀ c, p.FreeIso (r*c) F.unit
  mul : ∀ {X Y}, good X → good Y → ∀ c, p.FreeIso (r*c) (F.mul X Y)

end Price

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
