module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Schedule
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Normalize
import OAI.NumberTheory.Langlands.FiniteArrowSums
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-!
# Reflecting inequalities from richer flags
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Tensor (Format)
open scoped Ac NNReal

namespace Ferris
open Folio

variable {D : Ac.{0}} [Tensor D] (S : Skin D)

private abbrev sides {a b : Shape} (w : (a.pair b).pos → D) :
    (a.pair b).pos → D :=
  Sum.rec (motive := fun _ => D) (fun i => w (.inl i)) (fun i => w (.inr i))

variable {L I : Type} [Finite L] [Finite I]

private theorem restitch {H : Type} (p : Price D H)
    {a b c d : Shape} (w : (a.pair b).pos → D) (v : (c.pair d).pos → D)
    (t g u h)
    (F : Format (H × ℝ) I) (s : I → ℝ)
    (f : I → Mor ((a.pair b).eval w) ((c.pair d).eval v)) :
    p.val ⟨_, w, t, g⟩ ⟨_, v, u, h⟩ F s f =
    p.val ⟨_, sides w, t, g⟩ ⟨_, sides v, u, h⟩ F s f := by
  induction w using Runs.sumFun
  induction v using Runs.sumFun
  rfl

theorem unmask_finsum (A B : Ports S.cat) (f : L → Mor A.obj B.obj) :
    S.unmask A B (∑ᶠ l, f l) = ∑ᶠ l, S.unmask A B (f l) := by
  change _ ≫ₐ S.peel.map (∑ᶠ l, f l) ≫ₐ _ = _
  rw [AF.map_finsum, Mor.finsum_seq, Mor.seq_finsum]
  rfl

private theorem latch_pair (A C : Ports S.cat) :
    latch S.peel (A ⊗ₚ C) = (latch S.peel A).tensor (latch S.peel C) :=
  S.lid_peel _ _ _

theorem unmask_tensor (A B C E : Ports S.cat) (f : Mor A.obj B.obj) (g : Mor C.obj E.obj) :
    S.unmask (A ⊗ₚ C) (B ⊗ₚ E) (f ⊗ₐ g) =
      S.unmask A B f ⊗ₐ S.unmask C E g := by
  change _ ≫ₐ S.peel.map (f ⊗ₐ g) ≫ₐ _ = _
  rw [latch_pair, latch_pair]
  change (_ ⊗ₐ _) ≫ₐ S.peel.map f ⊗ₐ S.peel.map g ≫ₐ (_ ⊗ₐ _) = _
  rw [tMap_seq_tMap, tMap_seq_tMap]
  rfl

abbrev bare (A : Ports S.cat) (a : A.pos → ℝ≥0) := (S.skinless A).recolor a

abbrev append {A C : Ports S.cat} (a : A.pos → ℝ≥0) (c : C.pos → ℝ≥0) :
    (A ⊗ₚ C).pos → ℝ≥0 :=
  Sum.rec (motive := fun _ => ℝ≥0) a c

theorem unzip {H} (p : Price D H)
    (A B C E : Ports S.cat) (a b c e)
    (F : Format (H × ℝ) I) (s : I → ℝ) (f) :
    p.val (bare S (A ⊗ₚ C) (append S (A := A) (C := C) a c))
        (bare S (B ⊗ₚ E) (append S (A := B) (C := E) b e)) F s f =
    p.val (bare S A a ⊗ₚ bare S C c) (bare S B b ⊗ₚ bare S E e) F s f :=
  restitch _ _ _ _ _ _ _ _ _ _

end Ferris

open Arith Folio Ferris
variable {B : Base} {N L I : Type}
variable [Compatible B.R] [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

/-- Library for the chosen prices. -/
structure Shelf (X : Roster B N) where
  agenda : Schedule B.ground N
  q : Price (library B.ground) (RayStar N)
  law : Librarian X.f.m X.Q.gen q

namespace Shelf

open Analysis.Langlands

variable {X : Roster B N} (s : Shelf X)

def full : Scene (library B.ground) (RayStar N) Good := ⟨s.q, s.law.book.toLaw⟩

local notation "S" => album B.ground

variable [Finite L] [Finite I] {A D : Ports (library B.ground)}
  {F : Format (Book N) I} {t : I → ℝ} {f : L → I → Mor A.obj D.obj}

section
omit [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

private theorem hues_pair {a d} (ha : SameHues A a) (hd : SameHues D d) :
    SameHues (A ⊗ₚ D) (append S (A := A) (C := D) a d) :=
  fun i => by cases i with
  | inl i => exact ha i
  | inr i => exact hd i

omit [Finite L] [Finite I] in
theorem legal {a d} (h : Legal Good A D F t f) :
    Legal (C := arena B) Bundle.BoundedSlopes (bare S A a) (bare S D d) F t
      (fun l i => (S).unmask A D (f l i)) where
  source i := (h.source i).1
  target i := (h.target i).1
  scores := h.scores
  runs l i := (((S).runs_iff ..).mp (h.runs l i)).recolor _ _

abbrev decorate (A : Ports (arena B)) : Ports (library B.ground) :=
  ⟨A.shape, fun i => ⟨A.wire i, hue (A.wire i) (A.color i)⟩, A.time, 1⟩

private theorem hues_decorate (A : Ports (arena B)) : SameHues (decorate A) A.color :=
  fun i => accent_one ((decorate A).wire i)

end

set_option backward.isDefEq.respectTransparency.types false in
/-- Lift any elementary play as a spectator. -/
def view (s : Shelf X) (y : Play B N L) :
    Trial (C := library B.ground) (RayStar N) Good L :=
  ⟨decorate y.A, decorate y.B, y.F, y.s,
    fun l i => ((S).unmask (decorate y.A) (decorate y.B)).symm (y.f l i),
   { source := fun i => ⟨y.legal.source i, s.agenda.hues (y.legal.source i) _⟩
     target := fun i => ⟨y.legal.target i, s.agenda.hues (y.legal.target i) _⟩
     scores := y.legal.scores
     runs := fun l i => by
       rw [(S).runs_iff, Equiv.apply_symm_apply]
       exact (y.legal.runs l i).recolor _ _ }⟩

/-- Generic elementary token is the shadow of a full-library probe:
same value paired with every elementary spectator. -/
structure Shadow (p : Probe X.generic.data L) (q : Probe s.full.data L) : Prop where
  price : p.price = q.price
  spectator : ∀ y : Play B N L, (p * X.generic.ofTrial y).price =
    (q * s.full.ofTrial (s.view y)).price

private theorem price_shadow {a d} (ha : SameHues A a) (hd : SameHues D d)
    (h : Legal Good A D F t f) :
    (X.generic.token (bare S A a) (bare S D d) F t
      (fun l i => (S).unmask A D (f l i))).price =
    (s.full.token A D F t f).price := by
  rw [X.generic.price_token (legal (a := a) (d := d) h), s.full.price_token h]
  have e := s.law.agree ha hd h.total
  simp_rw [unmask_finsum] at e
  exact congrArg _ e.symm

theorem shadow {a d} (ha : SameHues A a) (hd : SameHues D d)
    (h : Legal Good A D F t f) :
    s.Shadow
      (X.generic.token (bare S A a) (bare S D d) F t
        (fun l i => (S).unmask A D (f l i)))
      (s.full.token A D F t f) := by
  refine ⟨price_shadow s ha hd h, ?_⟩
  intro y
  rw [X.generic.price_token_bg (legal (a := a) (d := d) h), s.full.price_token_bg h]
  have e := s.law.agree (hues_pair ha (hues_decorate y.A))
    (hues_pair hd (hues_decorate y.B)) (h.tensor (s.view y).legal).total
  refine Eq.trans ?_ (congrArg wExtend e.symm)
  rw [unzip]
  refine congrArg wExtend (congrArg _ (funext fun i => ?_))
  erw [unmask_finsum]
  refine congrArg _ (funext fun l => (unmask_tensor (S) A D (decorate y.A) (decorate y.B)
    (f l i.1) ((s.view y).f l i.2)).trans ?_ |>.symm)
  exact congrArg _ (((S).unmask (decorate y.A) (decorate y.B)).apply_symm_apply _)

theorem Shadow.fee {s : Shelf X} {p p'} {q q' : Probe s.full.data L}
    (h : s.Shadow p q) (k : s.Shadow p' q') {c}
    (e : q ≤ q'.shift c) : p ≤ p'.shift c := by
  refine X.generic.le_iff.mpr fun y => ?_
  rw [Probe.shift_mul, Probe.price_shift, k.spectator, h.spectator,
    ← Probe.price_shift, ← Probe.shift_mul]
  exact Probe.price_mono (mul_le_mul' e le_rfl)

end Shelf
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
