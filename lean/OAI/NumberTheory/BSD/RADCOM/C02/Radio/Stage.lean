module
public import OAI.NumberTheory.BSD.RADCOM.C02.Radio.OnAir
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Goal
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Concert
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Victory
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Start
public import OAI.NumberTheory.BSD.RADCOM.C02.FestivalPlan

/-!
# From arithmetic through enlargement

Combines:
* victory system of contacts/tags (Sep)
* arithmetic venue, grammar, tour (CT)
* transfer to common book and matched towers (Stamp)
* local realization on those towers (Print)
* universal signal palette for these local realizations
* comparison for broadcasts and box tests (Radio)
* graph and packet attachments
* enlargement.
-/

namespace OAI.NumberTheory.BSD.RADCOM.CT

open Print Stamp C02 Enlarge
open OAI.NumberTheory.HeckeWeil G

variable {P τ : Type} {ν : P → ℝ} {R : Rhythm ν} {D : Decor τ}
    {V : Venue R Coord D}

/-- Local realization after marking. -/
private theorem performed [Goal] [SaneGoal] (tower : V.Towers) :
    ∃ r : Concert V, r.tower = tower := by
  choose U w t using fun a : R.outer.Beat => Goal.realize (tower a.i a.v a.j)
  let := w
  exact ⟨⟨tower, U, w, fun a => SaneGoal.sane (t a), t⟩, rfl⟩

/-- Mark and realize once; compare on every arithmetic query. -/
private theorem tune [Fintype P] [Nonempty P] [Goal] [SaneGoal]
    (transfer : Transfer) (readout : Readout)
    {G : Grammar V.w} (w : Grammar.Wins V G) (c : Contact D) :
    ∃ (b : Book D) (r : Concert V),
      b.Sharp V.cold c ∧ (∀ i v j, (r.tower i v j).Matches b) ∧
      ∀ i v j, r.U.OnAir G (R.outer.diff i v j) (R.rate i / R.mass) := by
  obtain ⟨A, T, ready, ride, budget⟩ := w.tour
  let T' : Tour V A (Query G D) := { T with ride := fun i v q => q.ride i v }
  have eqn : T = T' :=
    congrArg (fun r => { T with ride := r }) (by funext i v q; exact ride i v q)
  rw [eqn] at ready budget
  obtain ⟨b, tower, sharp, matches', compares⟩ := transfer w.common ready c
  obtain ⟨r, rfl⟩ := performed tower
  refine ⟨b, r, sharp, matches', ?_⟩
  intro i v j q z along disp len
  rw [← budget]
  let := r.works
  exact compares q _ (readout r.U r.tested ready q z along disp len) i v j

private theorem box [PaintLawsAPI] (r : Concert V) (a : R.outer.Beat) :
    BoxLaws (r.U.paint a) :=
  let := r.works
  let h := PaintLawsAPI.paintLaws (r.U a)
  ⟨h.mono, h.units, h.shift, h.perm, h.stack, h.mix, h.relabel, h.prod⟩

private theorem common [PaintDistAPI] (r : Concert V) {b : Book D}
    (h : ∀ i v j, (r.tower i v j).Matches b) :
    Common r.U.web r.U.paint := by
  obtain ⟨_, e⟩ := PaintDistAPI.dist b
  let := r.works
  intro a a' L I x y hx hy
  exact (e _ (h ..) (r.tested a) L I x y hx hy).trans
    (e _ (h ..) (r.tested a') L I x y hx hy).symm

private theorem rigid (u : ∀ i v, (V.w i v).setup.u = ui) (r : Concert V) :
    Rigid r.U.web := by
  intro I J g
  obtain ⟨e, h⟩ := fixed_perm I J g
  let := r.works
  refine ⟨e, fun a L x => Printer.Congruent.act_eq (F := r.U a)
    (inputGate g) (inputGate (frame.perm I J e)) (.refl L) ?_ x⟩
  rw [u]
  exact h

private theorem ready [PaintLawsAPI] [PaintDistAPI] [AR.DisplAPI.{1}]
    {N : ℕ → ℕ} {req : τ → Sep.Request} (r : Concert V) (G : Grammar V.w)
    (u : ∀ i v, (V.w i v).setup.u = ui)
    {b : Book D} (m : ∀ i v j, (r.tower i v j).Matches b)
    (cov : ∀ q : Sep.Request, N q.p ≤ q.D → ∃ t, req t = q)
    (wins : ∀ t, ∃ a, Sep.Wins (req t) ((r.U a).paintDist (.one t))) :
    Ready N req (r.U.meter G) r.U.paint :=
  let := r.works
  { center a := inferInstanceAs (TrivialCenter (r.U.web a))
    tight a := inferInstanceAs (AllTight (r.U.web a))
    win a A := Printer.Works.windows (F := r.U a) (incl A)
    fuse a I J A := Printer.Works.fuse (F := r.U a) I J (incl A)
    clear := r.U.clear G
    box := box r
    common := common r m
    rigid := rigid u r
    covers := cov
    wins t _ := wins t }

public theorem opening
    [Sep.VictoryAPI] [ArithmeticAPI]
    [Goal] [SaneGoal] (transfer : Transfer) (readout : Readout)
    [PaintLawsAPI] [PaintDistAPI] [AR.DisplAPI.{1}]
    [Radio] [LocalRays] [Graph.SampleGoal] [Start] : Opening where
  start := by
    obtain ⟨N, τ, spec⟩ := Sep.VictoryAPI.victory
    obtain ⟨D, contact, dir, req, cov, wins⟩ := spec Fan.zen Fan.norm_zen
    obtain ⟨C, pos, arith⟩ := ArithmeticAPI.arithmetic
    refine ⟨C, pos, N, ?_⟩
    intro K hK M A _ ane
    have hne := Tape.local_nonempty K ane
    obtain ⟨c, G, paid, reads, game⟩ := arith K hK M A ane
    have w := game D dir
    obtain ⟨b, r, sharp, m, onAir⟩ := tune transfer readout w contact

    let := r.works
    let := r.sane
    have prepared := ready r G (fun _ _ => rfl) m cov (fun t => by
      obtain ⟨a⟩ := (c.rhythm.outer.globalMean 0).nonempty
      exact ⟨a, wins t sharp _ c.kern (fun _ => rfl) (m ..) (r.tested a)⟩)

    obtain ⟨buoy, hold, rep⟩ := LocalRays.play c G reads dir r
    let : Full frame := ⟨frame_full⟩
    exact Start.overture c.rhythm.outer prepared
      (fun i v j => Radio.compares r.U prepared.box prepared.common w.closed (onAir i v j))
      (r.hasSample G paid) buoy hold rep

end OAI.NumberTheory.BSD.RADCOM.CT
