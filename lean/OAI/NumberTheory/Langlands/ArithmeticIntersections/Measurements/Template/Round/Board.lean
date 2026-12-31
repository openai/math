module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Round
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Costs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic

/-!
# The settlement board

Putting the center play and a rotor's operation in a common
layout. Legalize both; compare prices. This step doesn't yet
use the recovery equation relating the entries.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open OC Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal Oscillator
open scoped Ac

variable {p : ℕ} [Fact p.Prime] {s : Scale} {C : Ac.{0}} [Tensor C]
  {good : C → Prop} {N : Type} {q : Scene C (RayStar N) good}
  {I : Incarnation s C (QpBar p)}
  {f : Frame s} {r : Reader s (QpBar p) N q.data} {R : Reserve f r}

namespace Round

open Analysis.Langlands

variable (a : Round I R)

abbrev input := a.cap.input.pair a.g.slots
abbrev output := a.cap.output.pair a.g.slots
abbrev pre := (reg s).pair a.input
abbrev tail := (reg s).pair a.output
abbrev enter := a.Y.pair a.pre
abbrev exit := a.Y.pair a.tail
abbrev home := a.enter.ports I.atom
abbrev away := a.V ⊗ₚ a.tail.ports I.atom

abbrev tag := a.cap.tag ⊗ₜₛ a.g.tag N
abbrev append (t : a.T → ℝ) := a.tag ⊗ₜₛ .single (0, 0) t
abbrev sign := a.append a.score

abbrev Board := a.L → a.sign.Val → Mor a.home.obj a.away.obj

def Plays (b : a.Board) : Prop :=
  Legal good a.home a.away a.sign.fmt a.sign.score b

def plays (b : a.Board) := q.token a.home a.away a.sign.fmt a.sign.score b * q.ofTrial a.cash

abbrev seed (l : a.L) (j : a.tag.Val) :
    Mat a.input.wire.space a.output.wire.space (QpBar p) :=
  a.cap.extract a.z a.g l j

def start : a.Board :=
  fun l j => spot (a.ctrl l)
    (a.run a.stock l ⊗ₐ
      (aid (I.obj (reg s).wire) ⊗ₐ I.map a.input.wire a.output.wire (a.seed l j.1))) j.2

variable {a}

private lemma wheel_one (t : Tuned I R) (L : Type) [Finite L] :
    q.arrow ((reg s).ports I.atom) ((reg s).ports I.atom) (fun _ : L => aid _) = 1 := by
  let A (r : ℝ) := Ports.leaf (I.atom (wheel s)) r
  have goodA (r) : (A r).Good good := .leaf (t.compatible.good _)
  have k (J : Type) : Runnable good (A 0) (A 1) (fun _ : J => aid _) :=
    ⟨goodA _, goodA _, fun _ => .forward fun _ _ => zero_le_one⟩
  have rank : (wheel s).rank = 1 := by
    unfold Space.rank Scale.lim
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr' (.of_forall fun i => ?_)
    have := s.K_pos i
    simp [wheel, this.ne']
  have wire := t.compatible.wire (wheel s) 1 one_pos
  simp only [rank, one_ne_zero, ↓reduceIte, Real.log_one, mul_zero,
    WithBot.coe_zero] at wire
  have free : q.arrow (A 0) (A 1) (fun _ : L => aid _) = 1 := by
    rw [arrow_const q (k Unit), wire, wExtend_zero, Probe.scalar_zero]
  refine le_antisymm (arrow_id q (goodA 0)) ?_
  simpa [free] using q.arrow_seq (runnable_id (goodA 0)) (k L)

lemma Valid.start (t : Tuned I R) (h : a.Valid) :
    a.Plays a.start ∧ a.plays a.start = a.probe := by
  obtain ⟨legal, read⟩ := t.read a.input a.output a.tag _ h.played
  have G : ((reg s).ports I.atom).Good good := fun _ => t.compatible.good _
  have r := h.runnable t a.stock
  have mid := legal_left (runnable_id G) legal
  have fin := legal_left r mid
  refine ⟨legal_spot (x := (0, 0)) fin a.ctrl a.score, ?_⟩
  have eq := q.token_tag fin (.single (0, 0) a.score) a.ctrl
  rw [← q.arrow_token r mid, ← q.arrow_token (runnable_id G) legal, wheel_one t,
    one_mul, ← read] at eq
  change _ = q.token a.home a.away a.sign.fmt a.sign.score a.start at eq
  unfold plays probe pay
  rw [← eq]
  unfold Scene.score Cap.read
  ac_rfl

namespace Rotor

variable (e : a.Rotor)

abbrev tag := a.append (e.offer.delta e.budget)

def tiles (l : a.L) (j : e.tag.Val) : Mat a.enter.wire.space a.exit.wire.space (QpBar p) :=
  fun i => Matrix.of fun y x => a.cap.get l j.1.1 i y.2.2.1 x.2.2.1
    (a.cap.plug e.offer.z (e.gate j.1.2 j.2 i (y.1, y.2.1, y.2.2.2) (x.1, x.2.1, x.2.2.2)))

def endgame : a.Board :=
  fun l j => spot (a.ctrl l)
    (I.map a.enter.wire a.exit.wire (e.tiles l j) ≫ₐ
      (a.run e.offer.stock l ⊗ₐ aid (I.obj a.tail.wire))) j.2

private def swap (A B D : Bundle s) : Iso (A ⊗ᵦ B ⊗ᵦ D) (B ⊗ᵦ A ⊗ᵦ D) :=
  .trans (.symm (.assoc A B D)) (.trans (.pair (.comm A B) (.refl D)) (.assoc ..))

private def move (a : Round I R) (X : Slots s) :
    Iso (.ofSlots (a.Y.pair ((reg s).pair (X.pair a.g.slots)))) (.ofSlots (X.pair a.slots)) :=
  .trans (.pair (.refl (.ofSlots a.Y))
      (swap (.ofSlots (reg s)) (.ofSlots X) (.ofSlots a.g.slots)))
    (swap ..)

variable [Helpers] {e} {P : ℝ}

lemma Within.tiles (t : Tuned I R) (k : e.Within P) :
    Literal.Valid (localBudget f p) (.ofSlots a.enter) (.ofSlots a.exit) e.tag e.tiles ∧
    q.ofTrial a.cash * r.read (.ofSlots a.enter) (.ofSlots a.exit) e.tag e.tiles ≤ e.offer.fund := by
  obtain ⟨play, bound⟩ := t.law.license k.valid.license k.legal
  have fmt : ∀ x (u v : e.tag.Val),
      e.tag.fmt.eqAt x u v ↔ (a.cap.tag ⊗ₜₛ e.deck.tag N).fmt.eqAt x
        ((Equiv.prodAssoc _ _ _) u) ((Equiv.prodAssoc _ _ _) v) := by
    intro x u v
    simp only [tag, append, Round.tag, Deck.tag, Tensor.Format.prod_eqAt,
      Tensor.Format.single_eqAt, Equiv.prodAssoc_apply, Prod.mk.injEq, imp_and,
      and_assoc]
  obtain ⟨pr, eq⟩ := Helpers.iso t.law.toLaw play (move a _) (move a _)
    (U := e.tag) _ fmt (fun _ => add_assoc ..) (g := e.tiles)
    (fun _ _ => .of_forall fun _ _ _ => rfl)
  refine ⟨pr, le_trans ?_ bound⟩
  exact mul_le_mul' k.valid.credit eq.le

lemma Within.endgame (t : Tuned I R) (h : a.Valid) (k : e.Within P) :
    a.Plays e.endgame ∧ (a.plays e.endgame).price ≤ P := by
  obtain ⟨tiles, cheap⟩ := k.tiles t
  obtain ⟨legal, read⟩ := t.read a.enter a.exit e.tag e.tiles tiles
  rw [read] at cheap
  obtain ⟨mid, spend⟩ := compose_left q (B := a.tail.ports I.atom)
    legal (h.runnable t e.offer.stock)
  obtain ⟨fin, le⟩ := select q (x := (0, 0)) a.tag.ok a.score e.offer.score a.ctrl e.budget mid
  refine ⟨fin, ?_⟩
  have hl : a.plays e.endgame ≤
      (a.pay e.offer.stock e.offer.score e.offer.fund).shift e.budget := by
    refine (mul_le_mul' le le_rfl).trans ?_
    rw [Probe.shift_mul]
    apply Probe.shift_mono _ le_rfl
    refine (mul_le_mul' (mul_le_mul' spend le_rfl) le_rfl).trans ?_
    rw [mul_comm _ (q.ofTrial _), ← mul_assoc, ← mul_assoc, mul_assoc _ (q.arrow ..),
      mul_left_comm _ (q.arrow ..)]
    exact mul_le_mul' le_rfl (mul_le_mul' cheap le_rfl)
  refine (Probe.price_mono hl).trans ?_
  rw [Probe.price_shift]
  exact (add_le_add_left k.valid.price _).trans (by exact_mod_cast k.bound)

end Rotor
end Round

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template
