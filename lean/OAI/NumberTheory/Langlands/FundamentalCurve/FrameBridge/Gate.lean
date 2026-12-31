module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FrameAPI
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Two ends of the gate

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter MeasureTheory
open scoped Ac


namespace Gate

variable {C : Ac} [Tensor C] {X Y P : C}

/-- Swap the first spectator to next to the second. -/
def shift (P Y : C) : IsoA (P ⊗ₒ Y ⊗ₒ P) (Y ⊗ₒ P ⊗ₒ P) :=
  (tAssoc P Y P).symm.trans (((tBraid ..).tensor (.refl P)).trans (tAssoc ..))

/-- The edge on factors 1,3. -/
def gate (Y : C) (c : Mor (P ⊗ₒ P) (P ⊗ₒ P)) :
    Mor (P ⊗ₒ Y ⊗ₒ P) (P ⊗ₒ Y ⊗ₒ P) :=
  (shift P Y).hom ≫ₐ Y ◁ₐ c ≫ₐ (shift P Y).inv

def join (b : Mor (Y ⊗ₒ P) (Y ⊗ₒ P)) (c : Mor (P ⊗ₒ P) (P ⊗ₒ P)) :
    Mor (P ⊗ₒ Y ⊗ₒ P) (P ⊗ₒ Y ⊗ₒ P) :=
  P ◁ₐ b ≫ₐ gate Y c

def extend (X : C) (q : Mor (P ⊗ₒ Y ⊗ₒ P) (P ⊗ₒ Y ⊗ₒ P)) :
    Mor ((X ⊗ₒ P) ⊗ₒ Y ⊗ₒ P) ((X ⊗ₒ P) ⊗ₒ Y ⊗ₒ P) :=
  (tAssoc ..).hom ≫ₐ X ◁ₐ q ≫ₐ (tAssoc ..).inv


variable (a : Mor (X ⊗ₒ P) (X ⊗ₒ P)) (b : Mor (Y ⊗ₒ P) (Y ⊗ₒ P)) (c : Mor (P ⊗ₒ P) (P ⊗ₒ P))

theorem gate_idem (Y : C) (hc : c ≫ₐ c = c) : gate Y c ≫ₐ gate Y c = gate Y c := by
  simp [gate]
  rw [← Mor.seq_assoc (Y ◁ₐ c), ← wl_seq, hc]

omit [Tensor C] in
private theorem comp_idem {X : C} {p q : Mor X X} (hp : p ≫ₐ p = p)
    (hq : q ≫ₐ q = q) (h : p ≫ₐ q = q ≫ₐ p) :
    (p ≫ₐ q) ≫ₐ p ≫ₐ q = p ≫ₐ q := by
  rw [Mor.seq_assoc, ← Mor.seq_assoc q, ← h, Mor.seq_assoc, hq,
    ← Mor.seq_assoc, hp]

theorem join_idem (hb : b ≫ₐ b = b) (hc : c ≫ₐ c = c)
    (h : P ◁ₐ b ≫ₐ gate Y c = gate Y c ≫ₐ P ◁ₐ b) :
    join b c ≫ₐ join b c = join b c :=
  comp_idem (by rw [← wl_seq, hb]) (gate_idem _ _ hc) h

theorem extend_gate :
    extend X (gate Y c) = act24 c X Y := by
  unfold extend gate shift act24 tInterchange
  strings

theorem extend_seq (p q : Mor (P ⊗ₒ Y ⊗ₒ P) (P ⊗ₒ Y ⊗ₒ P)) :
    extend X (p ≫ₐ q) = extend X p ≫ₐ extend X q := by
  simp [extend, wl_seq]

theorem extend_join :
    extend X (join b c) = (X ⊗ₒ P) ◁ₐ b ≫ₐ act24 c X Y := by
  rw [join, extend_seq, extend_gate]
  congr 1
  unfold extend
  strings

theorem product :
    a ▷ₐ (Y ⊗ₒ P) ≫ₐ extend X (join b c) = a ⊗ₐ b ≫ₐ act24 c X Y := by
  rw [extend_join, ← Mor.seq_assoc, wr_seq_wl]

def pass (X Y P : C) : IsoA ((X ⊗ₒ P) ⊗ₒ Y ⊗ₒ P) (Y ⊗ₒ X ⊗ₒ P ⊗ₒ P) :=
  (tInterchange ..).trans (((tBraid ..).tensor (.refl _)).trans (tAssoc ..))

def back (Y : C) (f : Mor (X ⊗ₒ P ⊗ₒ P) (X ⊗ₒ P ⊗ₒ P)) :
    Mor ((X ⊗ₒ P) ⊗ₒ Y ⊗ₒ P) ((X ⊗ₒ P) ⊗ₒ Y ⊗ₒ P) :=
  (pass ..).hom ≫ₐ Y ◁ₐ f ≫ₐ (pass ..).inv

theorem back_seq (f g : Mor (X ⊗ₒ P ⊗ₒ P) (X ⊗ₒ P ⊗ₒ P)) :
    back Y (f ≫ₐ g) = back Y f ≫ₐ back Y g := by
  simp [back,wl_seq]

def upLeft (a : Mor (X ⊗ₒ P) (X ⊗ₒ P)) :
    Mor (X ⊗ₒ P ⊗ₒ P) (X ⊗ₒ P ⊗ₒ P) :=
  (tAssoc ..).inv ≫ₐ a ▷ₐ P ≫ₐ (tAssoc ..).hom

theorem back_left : back Y (upLeft a) = a ▷ₐ (Y ⊗ₒ P) := by
  unfold back pass tInterchange upLeft
  strings

theorem back_edge : back Y (X ◁ₐ c) = act24 c X Y := by
  unfold back pass act24
  strings

theorem product'
    (h : upLeft a ≫ₐ X ◁ₐ c = X ◁ₐ c ≫ₐ upLeft a) :
    extend X (join b c) ≫ₐ a ▷ₐ (Y ⊗ₒ P) = a ⊗ₐ b ≫ₐ act24 c X Y := by
  have hc := congr_arg (back Y) h
  rw [back_seq, back_seq, back_edge, back_left] at hc
  rw [extend_join, Mor.seq_assoc, ← hc, ← Mor.seq_assoc, wl_seq_wr]

end Gate

variable [Division]

section basic

variable {S : Arith} {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H]
    {Y : Type} [MeasurableSpace Y] {d : Type} [Fintype d] {Q : S.B}

/-- Core compatibility of a framed family. -/
structure GoodFrame (s : Scalar S) (r : Label (Q ⊗ₒ Q) H) (A : FramedList Q d Y) : Prop
    extends A.Valid s r where
  scalar : s.Valid
  edge : Edge r

def rightEnd (r : Label (Q ⊗ₒ Q) H) (A : FramedList Q d Y) (E : Set Y) (F : Set H) :
    Mor (Q ⊗ₒ A.full 0) (Q ⊗ₒ A.full 0) :=
  Gate.join (project A.m E) (project r F)

theorem painted_integral {X : Diagram d S.B} {y : Label (X 0) Y} (h : X.Paints y) :
    Integral y := by
  intro E hE
  obtain ⟨p,hp⟩ := h E hE
  exact ⟨_, hp.idem 0,hp.range,hp.ker⟩

variable {s : Scalar S} {r : Label (Q ⊗ₒ Q) H} {A : FramedList Q d Y}

theorem GoodFrame.integral (h : GoodFrame s r A) : Integral A.m :=
  painted_integral h.paints

theorem edge_integral [Full S] [FrameAPI] (h : Edge r) : Integral r :=
  FrameAPI.clear_integral (h.neutral.tensor h.neutral) h.clear

end basic

namespace GoodFrame

variable [FrameAPI] {S : Arith} [Full S] {s : Scalar S}
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]
  [StandardBorelSpace H]
variable {Q : S.B} {r : Label (Q ⊗ₒ Q) H} {d : Type} [Fintype d]
variable {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] {A : FramedList Q d Y}
variable {e : Type} [Fintype e] {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
variable {B : FramedList Q e Z}

variable (ha : GoodFrame s r A) (hb : GoodFrame s r B) {E : Set Y} {F : Set Z} {C : Set H}
include ha

theorem rules : FrameRules s r A := FrameAPI.frame ha.scalar ha.edge ha.toValid

theorem full : s.Horizontal A.full := ha.rules.horizontal

theorem project_eq (hE : MeasurableSet E) : project A.m E = A.full.proj A.m E 0 :=
  FrameAPI.project_eq_proj ha.scalar ha.full ha.paints hE

theorem right_idem (hE : MeasurableSet E) (hC : MeasurableSet C) :
    rightEnd r A E C ≫ₐ rightEnd r A E C = rightEnd r A E C := by
  refine Gate.join_idem _ _ (ha.integral.isProject hE).idem
    ((edge_integral ha.edge).isProject hC).idem ?_
  rw [ha.project_eq hE]
  exact ha.rules.rightComm 0 _ _ hE hC

include hb

theorem pair : PairRules s r A B :=
  FrameAPI.pair ha.scalar ha.edge ha.toValid hb.toValid

theorem ends (hE : MeasurableSet E) (hF : MeasurableSet F) (hC : MeasurableSet C) :
    let p := project A.m E ▷ₐ (B.full 0)
    let q := Gate.extend (A.A 0) (rightEnd r B F C)
    let x := project (A.weave B r) ((E ×ˢ F) ×ˢ C)
    p ≫ₐ q = x ∧ q ≫ₐ p = x := by
  rw [(ha.pair hb).project_rect hE hF hC]
  refine ⟨Gate.product .., Gate.product' _ _ _ ?_⟩
  rw [ha.project_eq hE]
  exact ha.rules.leftComm 0 _ _ hE hC

omit hb

theorem commute (hE : MeasurableSet E) (hC : MeasurableSet C) :
    Gate.upLeft (project A.m E) ≫ₐ (A.A 0) ◁ₐ project r C =
    (A.A 0) ◁ₐ project r C ≫ₐ Gate.upLeft (project A.m E) := by
  rw [ha.project_eq hE]
  exact ha.rules.leftComm 0 _ _ hE hC

end GoodFrame

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
