module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysTuneTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Cabin.SysNeutralBoarding

/-!
# Dispatch from training into tuning

We have training (in the form of the neutral solution) and station
ingress conditions, and aim to solve the reduced system. We verify
the starting conditions for tuning. In particular:

* use the book prism and the trained row, adding throughs at
  the end;
* verify the DC speed, mesh and pin conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Dispatch

set_option autoImplicit false

public section
noncomputable section

open scoped StampCalc

open ZoomCalc Soft Pod Cabin
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] [ResetKit] [Casting]

variable {S : Seats} {s : Stage} {G : Rest} {z : ℝ} {r : S.Dock}

@[expose]
def start (S : Seats) (s : Stage) (G : Rest) (r : S.Dock) (f : ℤˣ → Beat → MF) :
    Drive s S.toBook :=
  ⟨⟨G,S.carrier s G,S.micro s⟩, { r.row s G with thru := f }⟩

variable {f : ℤˣ → Beat → MF}

omit [Casting] in
open Classical in
theorem entries :
    (start S s G r f).speed.entry =
      fun k i => if i = 0 then ((S.carrier s G k + r.vel k : K) : KC) else 0 := by
  funext k i
  change ((if i = 0 then (r.vel k : KC) else 0) +
    (if i = 0 then (S.carrier s G k : KC) else 0)) = _
  split
  · rw [KC.ofK_add, add_comm]
  · exact add_zero _

omit [Casting] [ResetKit] in
open Pod.Duty in
theorem vel_le (s : Stage) (e) : s.fy 100 ≤ velPay s e := by
  rcases Int.units_eq_one_or e with rfl|rfl
  · rw [velPay, sidePower_pos_side]
    stamp_calc s.weight_pos []
  · rw [velPay, sidePower_neg_side]
    stamp_calc s.weight_pos []

variable {j : Metric} (h : Boarding S s G z .tanner none r)
include h

open Classical in
theorem speed (st : S.Station s G z .tanner j r) (w : ℝ) :
    (start S s G r f).speed.Valid s w where
  lifts := by
    rw [entries]
    exact (LiftsOn.id.snd.eq (.const 0)).if_then_else
      (LiftsOn.id.fst.post (h.stock.lifts_carrier.add h.lifts_vel).ofK) (.const 0)
  sym i u := by
    rw [entries]
    simp only [neg_eq_zero]
    split
    · rw [KC.conj_ofK]
    · rw [map_zero]
  allowed i u := by
    rw [entries]
    by_cases e : u = 0
    · rw [e]; exact fun _ => ⟨fun _ => rfl,.zero⟩
    · exact fun hh => (hh (ite_eq_right e) : _).elim
  slow i u := by
    rw [entries]
    by_cases e : u = 0
    · rw [e]; exact fun _ => rfl
    · exact fun hh => (hh (ite_eq_right e) : _).elim
  clean m hm := by
    funext u
    rw [Speed.part, entries]
    by_cases hu : u = 0
    · simp only [ite_eq_left hu]
      refine (Word.map_dot m.word (algebraMap K KC).toAddMonoidHom
        (S.carrier s G + r.vel)).symm.trans ?_
      rw [Word.dot_add, h.stock.ann m hm, h.ann m hm, add_zero]
      exact map_zero _
    · simp only [ite_eq_right hu]; exact m.word.dot_zero
  mesh i := by simp only [entries, ↓reduceIte, KC.ofK_re]; exact st.mesh i
  mean i := by
    simp only [entries, ↓reduceIte]
    exact (((h.stock.price_carrier.apply i).mono (by stamp_calc s.weight_pos [])).add
      ((h.price_vel i).mono (vel_le ..))).ofK
  weak i u hu := by simp only [entries, ite_eq_right hu]; exact .zero

variable [ResetTheory]

theorem unpinned : (start S s G r f).Unpinned := by
  change pins s 0 (mid s G 0 (r.reset s G)) = 0
  have e : sight s 0 (mid s G 0 (r.reset s G)) = r.badge := h.reset.badge
  rw [sight, h.reset_badge] at e
  exact add_right_cancel (e.trans (zero_add _).symm)

theorem reset_eq (st : S.Station s G z .tanner j r) :
    Set.EqOn (r.reset s G) (s.wash j) s.U := by
  intro x hx
  have hd : dil s.α x ∈ sleeve (Reset.span s) :=
    (show High s.shirt (s.α * x 2) from hx).mono (by stamp_calc s.weight_pos [])
  rw [← st.flash, Book.Dock.reset, Stage.wash, Book.Dock.flash]
  apply Matrix.ext
  intro i k
  simp only [Reset.real, penF, dilate, Matrix.of_apply, Matrix.map_apply]
  rw [← ResetTheory.brief_eq h.lit.legal hd, map_mul, Algebra.smul_def]
  congr 1
  have e := congrArg (fun g => g (dil s.α x) i k) h.reset.awake.reality
  suffices ∀ a : KC, conj a = a → a = (a.re : KC) from this _ e
  intro a ha
  refine KC.ext (KC.ofK_re _).symm ?_
  rw [KC.ofK_im, ← neg_eq_self, ← KC.conj_im, ha]

variable {c : Chamber}

theorem real (through : c.Through s G j S.toBook f) : (start S s G r f).row.Real := by
  have e := h.row_real
  refine Pod.Row.ext ((congrArg Pod.Row.strike e) : _) ((congrArg Pod.Row.pace e) : _)
    ((congrArg Pod.Row.reset e) : _) ?_ ((congrArg Pod.Row.needle e) : _)
  exact funext fun o => funext fun i =>
    (through.bar o (-i)).trans (congrArg (f o) (neg_neg i))

variable [ColdTheory] [PodTheory]

theorem warm (st : S.Station s G z .tanner j r)
    (ticket : c.Ticket s G z j) (loader : c.LoaderTicket s)
    (through : c.Through s G j S.toBook f)
    {w} (hw : Width s w) :
    (start S s G r f).Warm c w where
  stage := h.isValid
  pilot := h.isCalm
  book := h.valid.toValid
  lifts_rho := h.stock.lifts_carrier
  lifts_delta := h.stock.lifts_micro
  ann := h.stock.ann
  rho := h.stock.price_carrier.mono (by stamp_calc s.weight_pos [])
  delta := h.stock.price_micro
  speed := speed h st w
  ticket := ⟨_,_,ticket⟩
  loader := loader
  row := by
    have g := h.row_valid hw
    have l := PodTheory.thru h.isValid h.valid.toValid through
    exact { g with lifts_thru := l.lifts, thru := l.thru hw, tine := l.tine }

theorem running (st : S.Station s G z .tanner j r)
    (ticket : c.Ticket s G z j) (loader : c.LoaderTicket s)
    (through : c.Through s G j S.toBook f) :
    (start S s G r f).Running c z j where
  warm := warm h st ticket loader through (by constructor <;> stamp_calc s.weight_pos [])
  grant := ticket
  thru := through
  reset_eq := reset_eq h st
  real := real h through
  pin := unpinned h

theorem tuned [LoaderTheory] [TuneTheory] (st : S.Station s G z .tanner j r)
    (ticket : c.Ticket s G z j) (loader : c.LoaderTicket s)
    {k : S.Net} (chair : S.Chair s k) (valid : k.Valid s) :
    ∃ R : Drive s S.toBook, R.G = G ∧ R.Running c z j ∧
      Recovery.Report s R.row ∧ Gear k ((R.tree c).tally (cap c) (fun _ _ => 1)) (100 * c.p) := by
  obtain ⟨f,lf⟩ := (LoaderTheory.seedling ticket loader).through
  have through := lf S.toBook h.valid.toValid
  obtain ⟨R,hr,rest⟩ := TuneTheory.tune ticket.eligible h.ready st chair valid rfl rfl
    (running h st ticket loader through)
  exact ⟨R,congrArg Prism.G hr,rest⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Dispatch
