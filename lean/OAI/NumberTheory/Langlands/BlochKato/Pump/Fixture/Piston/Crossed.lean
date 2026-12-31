module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Fixture.Piston
import OAI.NumberTheory.Langlands.BlochKato.Pump.Fixture.Optimize
import Mathlib.Tactic.LinearCombination

/-!
# Combining activations: crossed transfer

It remains to exercise the power of the *joint* activations on two
bands from a belt. When pairing an input port with an output port,
the joint activation should attain not only their stand-alone reserve
contributions but also a mixed contact term. We work in losses relative
to an ideal rebate. Given such activations and a ticket bound on the sum
of losses both ways, we prove the rest of the spool rules.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open EN Lab FinLaw

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {A A' : Lab finiteKit} {P : Spool B}

namespace Fixture

variable {X : Type*} [PseudoMetricSpace X] [Zero X]
variable {R : Fixture P X} {s : Scale} {k : Patrol B A} {δ : ℝ}
  {p : R.Frame A} {z x : State P.Y A} {f : Concave X}

namespace Piston

variable (L : Piston R)

/-- A joint activation, its expected reserve relative to a pairing rebate.
Clauses: single-port credits, mixed activation credit, interaction loss,
tiny error (allowed). Kicks g and m on y and x respectively; we keep
the pairing against the *unmoved* x for the mixed rebate. -/
def Joint (p : R.Frame A) (s : Scale)
    (b : Band B) (y : State P.Y A) (g : b.Cell → Gate A A)
    (a : Band B) (x : State P.Y A) (m : a.Cell → Gate A A)
    (loss : ℝ) : Prop :=
  Pulse.Cross (L.fire p s b y g) (L.fire p s a x m) R.free.h R.free.v
    (s (-10) * R.free.v (R.draw p y) + s (-100) * R.free.h (R.draw p x)
      + s (-10) * s (-100) * (R.focus p b y g (R.draw p x) + (s 2/2)^2 - loss)
      - s (-600))

/-- Full activation and ticket payload. -/
structure Linked : Prop extends L.Working where
  rates {s b a} {w : Belt b a} (hw : w.Valid s)
      {A : Lab finiteKit} {x : State P.Y A} (hx : P.Fine x (2 * s 1)) :
    P.Rates s w x
  joint {s b a} {w : Belt b a} (hb : b.Hot s false) (ha : a.Hot s true)
      (hw : w.Valid s) (hi : w.low = false)
      {A : Lab finiteKit} {y x : State P.Y A}
      (hy : P.Fine y (2*s 1)) (hx : P.Fine x (2*s 1))
      (g : b.Cell → Gate A A) (m : a.Cell → Gate A A) :
    ∃ loss loss', L.Joint (R.pin A) s b y g a x m loss ∧
      L.Joint (R.pin A) s b y g a x (fun c => (m c).symm) loss' ∧
      loss + loss' ≤ P.ticket s w x (m ∘ w.r) *
        P.ticket s w y (fun o => through (g (w.l o)) (m (w.r o)))

variable {L} {a : Band B}

lemma Working.vertical (h : L.Working) {y} (hy : y ∈ R.free.dom) :
    R.free.v y ≤ 0 :=
  h.nonpos true y hy

lemma Working.origin_v (h : L.Working) (p : R.Frame A) :
    (0:X) ∈ R.free.v.dom ∧ R.free.v 0 = 0 := by
  rw [← h.origin p]
  have z := h.zero A
  have m := h.dom p z
  refine ⟨m.2, le_antisymm (h.vertical m) ?_⟩
  have n : R.free.h _ ≤ 0 := h.nonpos false _ m
  linarith [h.cheap p z,h.fee_zero A]

lemma Working.vertical_pick (h : L.Working)
    (t : R.Hit s k δ z x (s (-1000))) (p : R.Frame A) (o) :
    R.free.v (R.draw p x) ≤ R.free.v (R.draw p (pick z x o)) + s (-1000) := by
  cases o
  · have n : R.free.h _ ≤ 0 := h.nonpos false _ (h.dom p t.center)
    rw [pick]
    linarith [h.vertical (h.dom p t.fine),h.cheap p t.center,t.fee]
  · exact le_add_of_nonneg_right (s.nn _)

private lemma pick_fine (t : R.Hit s k δ z x (s (-1000))) (o) :
    P.Fine (pick z x o) (2*s 1) := by
  cases o
  · exact t.center
  · exact t.fine

variable [CAT0 X] [CompleteSpace X]

lemma Working.return_bound (h : L.Working) (t : R.Hit s k δ z x (s (-1000)))
    (p : R.Frame A) (ha : a.Hot s true) (m : a.Cell → Gate A A)
    {loss : k.I × Option Bool → ℝ}
    (joint : ∀ o, L.Joint p s (k.band o.1) (pick z x o.2)
      (k.fire o.1 o.2) a x m (loss o)) :
    P.shake a x m ^ 2 / 2 ≤ (k.law δ).expect loss + s (-60) := by
  obtain ⟨H,c⟩ := h.current t.ready t.center t.fine p
  obtain ⟨good,rad,bnd⟩ := c.settle h t
  have fires := h.fires p ha t.fine m
  have v := h.origin_v p
  have E : s (-100) = s (-90) * s (-10) := by rw [s.mul]; rfl
  have E' : s (-110) = s (-100) * s (-10) := by rw [s.mul]; rfl
  refine rebate v.1 v.2 bnd c.avg good rad c.input fires.test ?_ ?_
  · rw [fires.value h.toZoom,h.focus_draw,h.zoom_norm,h.norm_draw,h.center,
      Spool.shake,Real.sq_sqrt (expect_nonneg _ fun _ _ => sq_nonneg _)]
    rw [tempo,ite_eq_left rfl,E',E]
    ring
  intro o
  obtain ⟨χ,low,r⟩ := joint o
  refine ⟨χ,le_trans ?_ low,r⟩
  have dom := h.dom p t.fine
  rw [shot,(h.fires p (t.ready.hot _) (pick_fine t _) _).value h.toZoom,
    h.v _ _ dom,h.h _ _ dom]
  have lo := h.vertical_pick t p o.2
  have err := (((s.cap (-10)).mul (s.cap (-1000))).add (s.cap (-600))).atMost (-500)
  rw [show tempo false = -10 from rfl,E',E]
  have t1 := s.nn (-10)
  have t2 := s.nn (-90)
  linear_combination mul_le_mul_of_nonneg_left lo t1 +
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg t2 t1) (h.vertical dom) + err

lemma Linked.crossed (h : L.Linked) (t : R.Hit s k δ z x (s (-1000)))
    (ha : a.Hot s true)
    (w : (i : k.I) → Belt (k.band i) a)
    (hw : ∀ i, (w i).Valid s) (hi : ∀ i, (w i).low = false)
    (m : a.Cell → Gate A A) {M}
    (hc : ∀ σ, (k.p.expect fun i => P.commTicket s (w i) x (k.gate i) m σ) ≤ M) :
    P.shake a x m ≤ P.shake a z m + M / δ + s (-1) := by
  choose loss loss' fwd rev both using fun o : k.I × Option Bool =>
    h.joint (t.ready.hot o.1) ha (hw _) (hi _) (pick_fine t o.2) t.fine (k.fire o.1 o.2) m
  have f := h.return_bound t _ ha m fwd
  have b := h.return_bound t _ ha _ rev
  have rev_d : P.shake a x (fun c => (m c).symm) = P.shake a x m := by
    simp [Spool.shake,inv_gap]
  rw [rev_d] at b
  have rates (i) := h.rates (hw i) t.fine
  have nn : 0 ≤ P.shake a x m := Real.sqrt_nonneg _
  refine dispatch t.ready nn ?_ hc f b ?_
  · exact fun i _ => (rates i).nonneg _
  intro o
  have p := h.rates (hw o.1) (pick_fine t o.2)
  refine (both o).trans (mul_le_mul
    (((rates _).right _).trans (add_le_add_right s.mono _)) ?_ (p.nonneg _) (add_nonneg nn (s.nn _)))
  refine le_trans ?_ (add_le_add_right (s.mono (n := -100)) _)
  rcases o with ⟨i,_|σ⟩
  · simp only [Patrol.fire,bid,pick,through_refl]
    exact p.right _
  · simp only [Patrol.fire,bid,pick,through_eq]
    rw [add_comm (P.shake ..),add_assoc]
    exact ((rates i).trans ..).trans (add_le_add_right ((rates i).right _) _)

/-- The activated spool satisfies the rules. -/
theorem Linked.rules (h : L.Linked) (recov : R.Recovers) : R.start.Rules where
  toBasics := by
    rcases h.toBasics with ⟨a,b,c,d,e,f,g,j,l⟩
    exact ⟨a,b,c,d,e,f,g,j,l⟩
  rates hw _ _ hx := by
    rcases h.rates hw hx with ⟨a,b,c,d,e,f,g,j,l⟩
    exact ⟨a,b,c,d,e,f,g,j,l⟩
  atShot {s A k δ z x} t := by
    change R.Hit .. at t
    exact ⟨t.fine, t.gap h.toBasis, t.generic h.toBasis, h.crossed t⟩
  solve _ _ _ hot _ _ hd hd' hu hu' _ hz :=
    solve h.toBasis h.creates recov ⟨hd,hd',hot⟩ hu hu' hz

end Piston
end Fixture
end OAI.NumberTheory.Langlands.BlochKato.Pump
