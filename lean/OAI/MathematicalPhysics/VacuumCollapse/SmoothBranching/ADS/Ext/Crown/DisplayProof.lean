module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Display
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterCalibration

/-!
# Checking the real screen

* Render pen snapshots with their annual menus. Use pen renderer
  (specified argument of a display) to get matching devices.
* Score pilots run the real score's pipes: for pens these are
  precisely device pipes; guest pilot provided separately.
* Score inputs render: pen writing at zero veil renders from
  amplitudes and periodic programs; guest seeds provided.
* Use the score rendering theorem and read off the screen.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Score Pen ZoomCalc Ultra

variable [Request] [Design] [Forecast] [Zoom]
variable {p : Plan} {σ β ρ : Type} {a : Agency p σ β ρ}

namespace Agency.Guest.Shows

omit [Request] [Design] [Forecast] in
private theorem emission {k n : ℕ} {g : Single k n} {r : Hy (SingleR k n)}
    (h : ∀ j, Models (g.seed j) (r.seed j)) (stamp : Fin n → σ) (d : MI σ) :
    Models (g.emit stamp d) (r.emit stamp d) := by
  intro x _ y hy
  simp only [Single.emit, SingleR.emit, Finset.sum_apply]
  apply Reads.sum
  intro j _
  by_cases e : MI.basis (stamp j) = d
  · simp only [ite_eq_left e]
    exact (h j).reads_univ hy
  · simp only [ite_eq_right e]
    exact Reads.zero

private theorem thread {v : p.visits} {g : a.Guest v} {b r} (h : g.Shows b r) :
    (g.thread b).Renders a.D (r.thread p v a.stamps.guest) :=
  fun d _ _ _ _ hz =>
    (emission h.seed _ d).reads_univ ((hz.fst.apply (p.guestNote v)).pair hz.snd)

end Agency.Guest.Shows

variable [Press] [Chief] [Finite σ]

omit [Zoom] [Chief] in
private theorem Stamps.Badged.screenR {menus : p.Leaf → Menu} {s : Stamps p menus σ}
    (hs : s.Badged) (render : Pen.Render) (cost : RenderCost) (h : ¬p.rings)
    (d : ℕ) (r : Card p ℝ ℂ) (v : VisitorR p) (g : MFR) :
    Crown.screenR render cost h menus d r v g =
      replyR cost d (r.scoreR render h menus v) (r.inkR render h menus v s g) := by
  cases hs; rfl

namespace User.Built

variable {u : User a} {G : a.board.Stack}
variable {c : Screenplay p β ρ} {b : Cases β ρ} {render : Pen.Render} {cost : Hy RenderCost}
variable {r : Hy (Card p ℝ ℂ)} {v : Hy (VisitorR p)} {g : Hy MFR}

/-- Input matches for the score theorem. -/
private theorem inputs [Finite ρ]
    (hu : u.Built 0 G) (hk : u.Use c.plays) (hr : render.Valid) (h : ¬p.rings)
    (l : (c.card a b).Link r) (showing : ∀ w, (u.guest w).Shows b (v w))
    (bed : Models (c.bed b) g) :
    a.hall.Plays (u.lines 0) b (r.scoreR render h (p.menus a.m) v) ∧
    (u.ink 0 c.plays b).Renders a.D (r.inkR render h (p.menus a.m) v a.stamps g) := by
  have good := hu.licensed.firm.leaflet
  have runs (i : p.Leaf) : ((a.snap i b).device (i.key a.m)).Runs (a.snap i b)
      (r.deviceR render (p.menus a.m) i) :=
    hr.runs (hu.approved.ready i b)
      ((l.stage i).lobby.snap (l.stage i).leaflet (good i) _ _ (Finset.mem_singleton_self _))
  refine ⟨⟨l.lambda, ?_⟩, ⟨?_, ?_⟩⟩
  · intro e θ Θ read
    cases e using p.noteCases with
    | pen i j =>
      simp only [User.pilot_pen, Card.pipe_pen]
      exact (runs i).pilot _ _ _ read
    | guest w =>
      simp only [User.lines_guest, Card.pipe_guest]
      exact (showing w).pilot θ
    | tone e => exact (h e).elim
  · exact Series.RendersOn.single _ bed
  · intro e
    cases e using p.noteCases with
    | pen i j =>
      simp only [User.ink, Tape.seed_pen, Card.seed_pen]
      exact (runs i).seed i.seat ((l.stage i).leaflet.drum (good i) _ _)
        (fun _ _ _ => l.pen i) ((hk.pen i).periodic b) _ _ _
    | guest w =>
      simp only [User.seed_guest, Card.seed_guest]
      exact (showing w).thread
    | tone e => exact (h e).elim

private theorem from_reply {s : Hy (ScoreR p.tune)} {k : Hy (ScoreR.Ink p.tune σ)}
    (r : (u.score b).Renders (u.ink 0 c.plays b) a.D (a.Ω b) s cost k)
    (cap : ∀ n : MI σ, n.size ≤ a.cap → n ∈ a.D) :
    Hosts (a.Ω b) (reply a.cap (u.score b) (u.ink 0 c.plays b)) (replyR cost a.cap s k) := by
  constructor
  · exact fun _ _ _ h =>
      ((r.e Set.univ).eval cap).reads_univ (Reads.zero.pair h)
  · exact fun _ hx _ h =>
      ((r.ham isLowerSet_univ).eval cap).reads hx (Reads.zero.pair h)

end User.Built

omit [Zoom] in
theorem display [Score.RenderTheory] : Display where
  hosts := by
    intro z p σ β ρ fs fr a u G c b render cost h r v g
      hu labelOK hk hw hr clean l showing bed
    simp only [c.screen h labelOK, labelOK.screenR]
    obtain ⟨pilot, ink⟩ := hu.inputs hk hr h l showing bed
    apply User.Built.from_reply _ hw.deposit.cap
    rw [← hu.score b]
    have le (n : MI σ) : -(10^8 * a.meter.w) ≤ a.meter.target n.size :=
      le_trans (neg_nonpos.mpr (mul_nonneg (by norm_num) a.meter.w_pos.le))
        (add_nonneg (mul_nonneg a.meter.spin_pos.le (Nat.cast_nonneg _))
          (mul_nonneg (by norm_num) a.meter.reserve_pos.le))
    exact (hu.played hk).renders pilot hu.licensed.down (fun _ => id) clean ink
      (fun n hn hn0 => (hw.bed hn hn0).mono (le n))
      (fun n hn hn0 e => (hw.deposit.seed hu.credible hu.allows hn hn0 e).mono (le n))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Crown.display

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
