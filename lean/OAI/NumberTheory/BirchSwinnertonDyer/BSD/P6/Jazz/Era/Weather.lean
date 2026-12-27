module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Treble
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PaintTrip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Lyre

/-!
# Weather on positive edges

Switch geometry. The static operations on layout slots of
positive faces use exactly the trip payloads of the performance.
Cost of a switch is paid with its four masks to intermediate
depth (also in the unmasked low corner).
-/

@[expose] public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Era

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 P4.Snake Perf Dawn Epoch Motion

attribute [local irreducible] LegTwist.instPartialOrder

variable {e : Epoch} {T : Theme} {q : ℝ → ℝ}
  (E : Era e T q) (c : Clef) {i j : c.Faces T}


include E in
lemma admits (h : i ≤ j) :
    Adm 0 (q (apex i)) (q (apex j)) (c.star i) (c.star j) := by
  rcases (apex_mono h).eq_or_lt with z|z
  · exact .same (c.le_star h) z (congrArg q z).le
  refine ⟨c.le_star h, ?_,?_⟩
  · apply (P3.Stars.Aster.canSwitch_uniform ..).mp
    refine P3.Stars.Aster.canSwitch_move z.ne ?_
    exact E.crescendo (apex i,apex j) ⟨c.in_all i,c.in_all j,z⟩
  · intro x hx
    exact T.pos.le.trans (Gear.starOf_delay (c.tuned T) (c.here T) h z.ne x hx)


private lemma breeze (i j : c.Faces T) (k) :
    ((E.post c j).band k).star.spoke ((E.post c i).band k).star.root =
      E.X.spoke (apex i,apex j) k :=
  E.spoke Grid.rhythm Grid.scale c j (apex i) k

private lemma edge (h : i ≤ j) (k) :
    (E.post c i).pose.edge (E.post c j).band k =
      E.X.cable (apex i) (apex j) k := by
  rcases (apex_mono h).eq_or_lt with z|z
  · rw [z,E.X.cable_self]
    exact (E.post c j).lay.edge_zero k (Subtype.ext z)
  · have sw : ((E.post c i).band k).Switch ((E.post c j).band k) :=
      (E.admits c h).switch ..
    rw [(E.post c i).lay.edge_eq_connector k sw.star,
      P3.Stars.Aster.connector_move z.ne,breeze,E.X.cable_eq z]



lemma payload (h : i ≤ j) :
    (E.post c i).payload (E.post c j) =
      E.X.jet c.voice (peg (c.here T) i) (peg (c.here T) j) := by
  funext k
  rw [Roster.payload,WX.Pose.go,edge E c h]
  rfl

lemma price (h : i ≤ j) :
    (E.post c i).charge (E.post c j) =
      E.X.jetPrice c.voice (peg (c.here T) i) (peg (c.here T) j) := by
  rcases (apex_mono h).eq_or_lt with z|z
  · rw [Roster.charge_zero z, Perf.jetPrice, ite_eq_left z]
  · rw [Perf.jetPrice, ite_eq_right z.ne]
    apply congrArg ((E.X.W _).pole _)
    refine Ctrl.ext (funext fun k => ?_)
    rw [WX.Pose.Lays.ticket_apply,edge E c h,E.X.cable_eq z,E.X.ticket_apply]
    exact E.X.charge_tone ..


lemma brass (h : i ≤ j) :
    (E.post c i).Restricts (E.X.cuts _ (rays i)) (E.X.cuts _ (rays j)) :=
  E.X.holes_restr (c.sub T) (c.here T) h

lemma swerve (h : i ≤ j) (u v) :
    (E.post c i).swerve (E.post c j) Grid.spend (E.brass c h) u v =
      (E.bank.player c.voice).liftOff (c.sub T) (c.here T) h u v :=
  Jet.trip_congr _ _ _ _ (E.price c h) (E.payload c h)


/-! ## Physical payment -/

private lemma override (i : c.Faces T) (d t m) :
    (E.post c i).cap d t m =
      E.X.S.sc (e.square d t m) := by
  refine Ctrl.ext (funext fun k => ?_)
  rw [Roster.cap_val,Wide.Dilation.pole_eq]
  rfl


/-- The masks (including low pitch cap) pay to the deeper square. -/
lemma flourish (lt : apex i < apex j) (m) :
    E.X.Pays (apex i,apex j)
      ((E.post c i).cap E.deep (E.sky (apex i)) m)
      ((E.post c j).cap E.deeperX (E.sky (apex j)) m) := by
  rw [override,override]
  exact .of_nominal (E.pay Grid.rhythm (c.in_pos i) (c.in_pos j) lt m)


lemma funded_masks (lt : apex i < apex j) :
    (E.post c i).Funded (E.post c j) E.deep (E.sky (apex i)) E.deeperX (E.sky (apex j)) := by
  intro m k v
  have price :
      ((E.post c i).band k).charge ((E.post c j).band k) = E.X.ticket (apex i,apex j) k := by
    rw [Ribbon.charge,P3.Stars.Aster.charge,P3.Stars.Aster.connector_move lt.ne,breeze,
      E.X.ticket_apply]
    exact E.X.charge_tone ..
  rw [P3.Stars.Aster.buys_move lt.ne,breeze,price]
  exact E.flourish c lt m k v


lemma harbor (i : c.Faces T) (g k) :
    E.X.fee g k ≤ (E.post c i).scale k * ((E.deeperX k : ℝ) - E.deep k) :=
  mul_le_mul_of_nonneg_left (surge_room T (E.deep k)) ((E.post c i).scale_pos k).le

section

variable (l : Live (c.axes T) (apex i,apex j))

lemma phase_fee (m) :
    (E.post c j).hat E.deeperX (E.sky (apex j)) m +
      E.X.fuel c.voice l ≤
      (E.post c j).hat E.deep (E.sky (apex j)) m :=
  (E.post c j).hat_arch (E.deeper _) le_rfl (Finset.Subset.refl m)
    (E.harbor c j (apex i,apex j))


@[instance_reducible]
def initial (i : c.Faces T) := E.X.height (c.tip i) (c.rest T)

@[instance_reducible]
def midStep (j : c.Faces T) := (E.post c j).hat E.deeperX (E.sky (apex j)) ∅

private lemma stride :
    E.X.stride c.voice l
      ((E.post c i).cap E.deep (E.sky (apex i)) ∅)
      ((E.post c j).cap E.deeperX (E.sky (apex j)) ∅) =
        E.midStep c j - E.initial c i := by
  rw [midStep,initial,E.pitch,Roster.hat_eq,Roster.hat_eq,add_sub_add_left_eq_sub]
  rfl


def chart (f : i ⟶ j) :=
  ((E.bank.player c.voice).charts (c.line T) (c.rest T)).map f

def repaint (h : i ≤ j) :=
  (E.post c i).swerve (E.post c j) Grid.spend (E.brass c h) (E.initial c i)

lemma chart_same (f : i ⟶ j) (z : apex i = apex j) :
    E.chart c f = E.repaint c f.le (E.initial c j) := by
  rewrite [repaint,E.swerve]
  unfold chart initial height Clef.tip Clef.line
  exact (E.bank.player c.voice).liftOff_same (c.sub T) (c.here T) (c.rest T) f z

private lemma phase_app_heq (p : T.scene.Covers (rays j) [(apex i,apex j)])
    {σ σ' : State T (c.axes T)} {v v' : (E.X.W c.voice).T}
    {k : E.midStep c j + E.X.fuel c.voice l ≤ v}
    {k' : E.midStep c j + E.X.fuel c.voice l ≤ v'}
    (s : σ = σ') (t : v = v') :
    HEq (((E.bank.player c.voice).phaseOn σ l p).app (E.midStep c j) v k)
      (((E.bank.player c.voice).phaseOn σ' l p).app (E.midStep c j) v' k') := by
  subst σ' v'
  exact HEq.rfl

lemma chart_lt (f : i ⟶ j)
    (p : T.scene.Covers (rays j) [(apex i,apex j)]) :
    E.chart c f =
      E.repaint c f.le (E.midStep c j) ≫
        ((E.bank.player c.voice).phaseOn (c.tip j) l p).app _ (E.initial c j)
          ((E.phase_fee c l ∅).trans (E.pitch c j).ge) := by
  have h := (E.bank.player c.voice).liftOff_strict (c.sub T) (c.here T) (c.rest T)
    f l p (E.flourish c l.lt ∅) (E.midStep c j) (stride E c l)
    ((E.phase_fee c l ∅).trans (E.pitch c j).ge)
  refine h.trans (congrArg₂ (· ≫ ·) ?_ ?_)
  · exact (E.swerve c f.le (E.initial c i) (E.midStep c j)).symm
  · refine eq_of_heq (phase_app_heq E c l p ?_ ?_) <;> rfl


end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Era
