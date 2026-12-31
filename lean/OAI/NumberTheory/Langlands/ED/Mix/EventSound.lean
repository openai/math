module

public import OAI.NumberTheory.Langlands.ED.Mix.MixEvents
public import OAI.NumberTheory.Langlands.ED.Mix.DeviceEvent
public import OAI.NumberTheory.Langlands.ED.Mix.PipeRecover
public import OAI.NumberTheory.Langlands.RelA.RelSign
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.LiftOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesCanonical
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.ED.Family

/-!
# The pipe event test
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Mor
open scoped Ac

section

variable {C : Ac} [Tensor C] {Y Z : C} {q : Mor (Y ⊗ₒ Z) (Y ⊗ₒ Z)}

private def tail (X : C) (q : Mor (Y ⊗ₒ Z) (Y ⊗ₒ Z)) :=
  (tAssoc X Y Z).hom ≫ₐ X ◁ₐ q ≫ₐ (tAssoc X Y Z).inv

private theorem tail_rule (X : C) (q : Mor (Y ⊗ₒ Z) (Y ⊗ₒ Z)) :
    tail X q ≫ₐ (tAssoc X Y Z).hom = (tAssoc X Y Z).hom ≫ₐ X ◁ₐ q := by
  simp [tail]

private theorem tail_idem (X : C) (h : q.Idem) : (tail X q).Idem := by
  apply (tAssoc X Y Z).hom_isIso.cancel_right.mp
  rw [seq_assoc, tail_rule, ← seq_assoc, tail_rule, seq_assoc, ← wl_seq, h]

private theorem tail_nat {X X' : C} (f : Mor X X') (q : Mor (Y ⊗ₒ Z) (Y ⊗ₒ Z)) :
    (f ▷ₐ Y) ▷ₐ Z ≫ₐ tail X' q = tail X q ≫ₐ (f ▷ₐ Y) ▷ₐ Z := by
  apply (tAssoc X' Y Z).hom_isIso.cancel_right.mp
  rw [seq_assoc, tail_rule, ← seq_assoc, tAssoc_nat₁, seq_assoc, wr_seq_wl,
    seq_assoc, tAssoc_nat₁, ← Mor.seq_assoc (tail ..), tail_rule, seq_assoc, wl_seq_wr]

private theorem tail_compl (X : C) (q : Mor (Y ⊗ₒ Z) (Y ⊗ₒ Z)) :
    tail X (aid _ - q) = aid _ - tail X q := by
  apply (tAssoc X Y Z).hom_isIso.cancel_right.mp
  rw [tail_rule, sub_seq, aid_seq, tail_rule]
  change _ ≫ₐ (tLeft X).map _ = _
  rw [AF.map_sub, AF.map_aid, seq_sub, seq_aid]
  rfl

end

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}

private theorem tail_lifts [RelAPI] {A D B X Y Z}
    (a : Bridge p A X) (b : Bridge p D Y) (c : Bridge p B Z)
    {q : Mor (Y.inB ⊗ₒ Z.inB) (Y.inB ⊗ₒ Z.inB)}
    {r} (h : (b.tensor c).Lifts (b.tensor c) r q) :
    ((a.tensor b).tensor c).Lifts ((a.tensor b).tensor c)
      (fun i => (tAssoc ..).hom.asRel ≫ᵣ
        (tLeft _).relMap ((aid _).asRel - r i) ≫ᵣ (tAssoc ..).inv.asRel)
      (S.obj.map (aid _ - tail X.inB q)) := by
  rw [← tail_compl]
  have h₁ := (((b.tensor c).arrives_aid.lifts.sub h).left a)
  refine ((a.arrives_tAssoc b c).lifts.seq
    (h₁.seq (a.arrives_tAssoc_inv b c).lifts)).congr ?_
  filter_upwards with i
  erw [Bundle.map_tAssoc_hom (A i) (D i) (B i), Bundle.map_tAssoc_inv (A i) (D i) (B i),
    Bundle.map_aid ((D i).tensor (B i))]

variable [Division] {d e κ : Type} [Fintype d] [Fintype e] [Fintype κ]
  {B : Diagram e S.B} {W : S.Bundle}
  {F : Frame d B W.inB κ} {s : Scalar S}

private def EventPanel (F : Frame d B W.inB κ) (j : κ) :
    Panel (F.A.post (tRight W.inB)) B where
  J := F.C
  split := F.split
  p := F.left j
  q V := tail (F.A V) (F.q j)
  E := F.E j

private theorem event_laws (h : F.Valid s) (hs : s.Valid) (j : κ) :
    (EventPanel F j).Laws s where
  first := h.horizontal.pencil.post hs.effective (s.preservesTensor.right _)
  joint := h.joint.pencil
  left := by
    change (F.p j ▷ₐ (B 0) ≫ₐ F.p j ▷ₐ (B 0)) = F.p j ▷ₐ (B 0)
    rw [← wr_seq, h.left]
  right := tail_idem _ (h.right j)
  idem := h.idem j
  lr := h.lr j
  rl := h.rl j
  move f := tail_nat (F.A.map f) _
  natural := h.natural j

public theorem event_sound [RelAPI] [PencilExtension.{0}]
    (h : F.Valid s) (hs : s.Valid) (j : κ)
    {X : ∀ i, RelDiagram d (R i)} {Y : ∀ i, RelDiagram e (R i)} {P}
    (a : Landing p X F.A) (b : Landing p Y B)
    (w : Bridge p P W)
    {r t}
    (hr : ((a.bridge 0).tensor w).Lifts ((a.bridge 0).tensor w) r (F.p j))
    (ht : (w.tensor (b.bridge 0)).Lifts (w.tensor (b.bridge 0)) t (F.q j))
    {L : Shape d e} (T : Pattern L) :
    Patch.Sound U (fun i =>
      (Pipe.event L (X i) (Y i) (P i) (r i) ((aid ((P i).tensor (Y i 0)).gen).asRel - t i)).patch T)
      (F.mass j) (F.degree j L.cost) := by
  rw [← h.rank j L.cost, ← rk_obj]
  let a' : Landing p (fun i => (X i).tensor (P i)) (F.A.post (tRight W.inB)) :=
    { bridge := fun V => (a.bridge V).tensor w
      lifts := fun f => (a.lifts f).right w }
  exact (event_laws h hs j).sound hs.effective s.preservesTensor T _ a' b
    (hr.right (b.bridge 0))
    (tail_lifts _ w (b.bridge 0) ht)

end OAI.NumberTheory.Langlands.ED.Mix
