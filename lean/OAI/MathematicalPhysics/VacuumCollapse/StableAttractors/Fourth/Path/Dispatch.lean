module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path.Pay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Clear patch solution

Apply ELaunch and ERun at one tiny source patch.
Each start current gets twice the launch coefficient (we
take real parts with `cash`), restoring opportunely the weight
at the patch center. This leaves only short pieces furnished
directly by the launch solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ep (K)
open I Run
variable [Epoch] {q : Ticket}

def Ticket.rateAt (q : Ticket) [Cur] (y : X 4) : ℂ :=
  q.W (y 0)

/-- A localized patch input. Its temporal weight is factored out.
The incoming tests are required only for tight requests. -/
structure Mail (s : Stage q) (w : Slot) where
  y : ℋ (X 4)
  f : ℋ q.k.Field
  center : Center s.δ y
  window : Ev (|y 0 - w.o| ≤ 0.3*length)
  past : Ev (q.j.rough → w.a ≤ y 0 ∧ ∀ p, p 0 < w.a → f p = 0)
  delay : Ev (w.τ = s.h.c.d)
  support : Ev (∀ p, f p ≠ 0 → dist p y ≤ s.h.c.d^3)
  real : Ev (star f = f)
  smooth : Ev (COn ⊤ f Set.univ)
  band : (View.all K (X 4)).Band q.n q.x q.c f
  clear (p : ℋ (X 4)) : Ev (p ∈ tsupport f) → Ep.Clear p
  test : q.Tight →
    ∀ (i : Twin.Idx q.k.Idx) (p : ℋ (X 4)), Ep.ClearIn p →
      ∀ φ : ℋ (X 4 → ℝ), Ep.EntryWave q.t p φ → WTest.Quiet p φ (fun x => f x i)

/-- Patch answer for a `Mail`. -/
def Stage.dispatch (s : Stage q) [Cur] (y : X 4) (f : q.k.Field) : q.Out :=
  let D := s.launch y f
  let W := q.rateAt y
  (cash W D.u, 0, 0) +
  (∑ a ∈ D.atoms, s.pay a (W * (2*D.coeff a))) +
  (0, 0, cash W (-D.low))

variable {s : Stage q} {w : Slot}

abbrev Mail.D (l : Mail s w) [Cur] := s.launch l.y l.f

/-- Incidence hypothesis: launch coefficient must be negligible
if we demand the cheaper price and the atom has an entry pose. -/
def Incidence : Prop :=
  ∀ {q : Ticket} {s : Stage q} {w : Slot} (l : Mail s w) (a : ℋ q.A) (m : ℝ),
    Ev (a ∈ l.D.atoms) → K.Mag m a.M →
    q.Tight → 1.0558 * Ep.a ≤ m → Ep.EntryRay q.t a.node → K.Negl (l.D.coeff a)

namespace Mail
open scoped Dominance Price
variable (l : Mail s w)

abbrev W [Cur] := q.rateAt l.y

theorem launched : Launch.Launched s.h.c q.C q.n q.x q.c Ep.p s.B l.y l.f l.D := by
  have hs := s.guides.safe l.center
  have ha := s.guides.clear l.center
  have e := Launch.eligible s.guides.good s.good hs ha
  refine s.launches _ _ ⟨hs, ?_, fun z hz => (e z hz).2, l.support, l.real, l.smooth, l.band⟩
  exact Ev.forall_imp.mpr fun z hz => (e z hz).1

theorem weight : q.Wt (l.y 0) 0 l.W := by
  apply Gauge.Dom.of_le
  evt []
  simp [W, Ticket.rateAt]

theorem start {a : ℋ q.A} (ha : Ev (a ∈ l.D.atoms)) :
    s.h.Seed s.δ q.top a ∧ Ev (a.s = l.y 0 + s.h.c.d) := by
  have he := (l.launched.atoms.and ha).mono fun ⟨h, h'⟩ => h a h'
  exact ⟨⟨⟨l.y, l.center, he.mono fun h => h.2.2.1⟩, he.mono fun h => ⟨h.1, h.2.2.2⟩⟩,
    he.mono fun h => h.2.1⟩

variable [Ladder]

theorem atom (label : CanLabel) (quiet : Incidence) {a : ℋ q.A}
    (ha : Ev (a ∈ l.D.atoms)) :
    Paid q w (7*q.inc)
      (cash (l.W * (2*l.D.coeff a)) (s.B.J q.C a))
      (s.pay a (l.W * (2*l.D.coeff a))) := by
  obtain ⟨seed, hs⟩ := l.start ha
  obtain ⟨m, _, hm⟩ := (s.guides.report seed).valid.scale _ (Ev.all Input.Reaches.start)
  change K.Mag m a.M at hm
  have hz {b : ℝ} (hc : K.Bd b (l.D.coeff a)) :
      q.Wt a.s b (l.W * (2*l.D.coeff a)) :=
    ((l.weight.mul ((K.const_bd 2).mul hc)).mono (by simp)).shift (by
      evt [hs]; price! only [hs, d_range s.h.c])
  refine Coupon.pay (s := s) ⟨a, _, m, seed, hm, hz ?_, ?_, ?_, ?_⟩ label
  · dominance! only [hm, l.launched.size _ ha, q.launch_le]
  · exact fun tight high entry b => hz (quiet l a m ha hm tight high entry b)
  · evt [hs, l.window, window_size 0] with hs hw hw'
    price! only [hs, hw, hw', d_range s.h.c]
  · evt [hs, l.past, l.delay] with hs hp hd
    intro hj
    price! only [hs, (hp hj).1, hd, d_range s.h.c]

omit [Ladder] in
theorem stamp (slow : Bool) {v : ℋ q.k.Field}
    (hv : Ev (∀ x, v x ≠ 0 →
      dist x l.y ≤ √s.h.c.d ∧ (q.j.rough → w.a + (if slow then w.τ else 0) ≤ x 0))) :
    Timely q w slow (l.y 0) v := by
  apply Timely.of_ne
  evt [hv, l.window, window_size 0] with hv hw hw'
  intro x hx
  have hm := hv x hx
  refine ⟨?_, ?_, hm.2⟩ <;>
    price! only [hm.1, d_range s.h.c, dist_le_pi_dist x l.y 0, hw, hw']

theorem short :
    Paid q w (8*q.inc) (q.P.act (cash l.W l.D.u)) (cash l.W l.D.u, 0, 0) := by
  have ht := l.stamp (v := l.D.u) false (by
    evt [l.launched.support, l.launched.past, l.past] with hs hp hu
    intro x hx
    refine ⟨(hs x hx).1, fun h => ?_⟩
    simpa only [Bool.false_eq_true, ite_false, add_zero] using
      (not_lt.mp fun h' => hx (hp w.a (hu h).2 x h')))
  have hb := cash_band (d := q.all) l.weight ht.after l.launched.band
  refine Paid.emitShort ?_ ht.cashTime
  refine ((hb.widen ?_).grow ?_).restrict (fun _ _ => ⟨trivial, Gauge.Dom.refl⟩)
  · price
  · price only [q.launch_le, q.incPos, q.sign]

theorem slow :
    Paid q w (8*q.inc) (cash l.W (-l.D.low)) (0, 0, cash l.W (-l.D.low)) := by
  have ht := l.stamp (v := -l.D.low) true (by
    evt [l.launched.delay, l.past, l.delay] with hd hu he
    intro x hx
    have hm := hd x (neg_ne_zero.mp hx)
    refine ⟨hm.1, fun h => ?_⟩
    rw [ite_eq_left rfl, he]
    exact (add_le_add (hu h).1 le_rfl).trans hm.2.1)
  have hb := cash_band (d := q.all) l.weight ht.after (l.launched.low.neg.trade q.n)
  have hs : 0 < Launch.slow R ∧ Launch.slow R ≤ slowCut := by
    unfold Launch.slow
    rw [base_eq]
    price
  refine Paid.emitSlow ?_ ht.cashTime
  refine ((hb.widen hs.2).grow ?_).restrict (fun _ _ => ⟨trivial, Gauge.Dom.refl⟩)
  rw [Nat.sub_zero, max_eq_left hs.1.le]
  price only [q.launch_le, q.incPos, q.sign, q.slow_le]

theorem wave (label : CanLabel) (quiet : Incidence) :
    Paid q w (8*q.inc)
      (∑ a ∈ l.D.atoms, cash (l.W * (2*l.D.coeff a)) (s.B.J q.C a))
      (∑ a ∈ l.D.atoms, s.pay a (l.W * (2*l.D.coeff a))) := by
  let : ∀ [Cur], Nonempty q.A := fun [_] =>
    ⟨⟨0, Classical.ofNonempty, .inl Classical.ofNonempty⟩⟩
  refine Paid.grow (z := 7*q.inc + 10*q.x) ?_ ?_
  · exact Paid.dsum l.launched.card fun _ ha => l.atom label quiet ha
  · price only [q.top_le, q.incPos]

omit [Ladder] in
private theorem cash_star [Cur] (z : ℂ) (v : q.k.Field) :
    cash (l.W * (2*z)) v = cash l.W (z • v + star (z • v)) := by
  ext
  simp [cash, W, Ticket.rateAt]
  ring

theorem dispatch (label : CanLabel) (quiet : Incidence) :
    Paid q w (8*q.inc) (cash l.W l.f) (s.dispatch l.y l.f) := by
  refine ((l.short.add (l.wave label quiet)).add l.slow).congr ?_
  evt [l.launched.equation, l.launched.smooth] with he hs
  rw [act_cash _ _ (fun x => (hs.1 x trivial).of_le (WithTop.coe_le_coe.mpr le_top))]
  simp only [l.cash_star, ← map_sum, ← map_add]
  exact congrArg (cash l.W) ((congrArg (· + -l.D.low) he).trans (add_neg_cancel_right ..))

end Mail

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path
