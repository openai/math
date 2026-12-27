module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Era.Weather
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Scheme
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Qual

/-!
# Calibrating positive switches

On a positive face, the actual pitch-level comparison is a
glint map over the plasma arrow for this face. If apexes differ,
the last gust of the trip is an exponential phase for the
corresponding stellar ray. The paid four corners through deeper
budget and the hop formula then incur exactly this phase.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Era

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 P4.Snake Perf Dawn Epoch Motion

attribute [local irreducible] LegTwist.instPartialOrder

variable {e : Epoch} {T : Theme} {q : ℝ → ℝ}
  (E : Era e T q) (c : Clef) {i j : c.Faces T}



@[instance_reducible]
def music (h : i ≤ j) : E.treble c i ⟶ E.treble c j :=
  (e.plasma (E.X.zone c.voice) q).map (homOfLE (c.le_star h))

/-- Positive coefficient arrow, when the music is forward. -/
def score {h : i ≤ j} (m : Forward (E.music c h)) :
    Grid.upper _ (E.treble c i) ⟶ Grid.upper _ (E.treble c j) :=
  (Grid.forward _).map ((e.region (c.axes T)).read m)


section

open Time Phase

private lemma crossing_eq {C : Context} {W : WX C} {a b : Crossing W}
    (x : a.x = b.x) (y : a.y = b.y) (p : ∀ i, a.p i = b.p i) :
    a = b := by
  have hp : a.p = b.p := Ctrl.ext (funext p)
  cases a; cases b; cases x; cases y; cases hp; rfl

private lemma same_phase {C : Context} {s : Finset ℝ} {hs : C.Zone s}
    {I : Type} {u : I → ℝ} {P : Rail u} {a b : Crossing (hs.wx u)}
    (eq : a = b) {d} {F} (h : Ready P a d F) (g : Ready P b d F)
    {w} (hw : (hs.wx u).Valid w) {ps} (k : Forced a w ps) (l : Forced b w ps) :
    h.on hw k ≍ g.on hw l := by
  subst b
  rfl

end

private lemma orbit : Grid.budget.Orb (Docking.plate ∘ Grid.scale.place) :=
  Era.pure _ Grid.len_cost

private def move (h : i ≤ j) : (E.post c i).Move (E.post c j) :=
  Roster.fixedMove e (E.X.zone c.voice) orbit (E.admits c h)



variable (f : i ⟶ j)

section
variable (l : Live (c.axes T) (apex i,apex j))

include f l

private lemma leaf : apex i ∈ (E.post c j).leaves :=
  Roster.fixed_leaf e (E.X.zone c.voice) orbit (c.le_star f.le) l.lt.ne

private lemma ray :
    (E.post c j).ray (leaf E c f l) = E.X.cross c.voice l :=
  crossing_eq rfl rfl fun k =>
    congrArg Spoke.seam (E.spoke Grid.rhythm Grid.scale c j (apex i) k)

private lemma tuned :
    (E.post c j).Tuned (leaf E c f l) Grid.spend (E.X.fee (apex i,apex j)) (.exp 0) := by
  rw [Roster.Tuned,ray E c f l]
  exact E.bank.ready c.voice l

private def gust : (E.post c j).Gust Grid.spend (E.X.fuel c.voice l) :=
  fun qs h => (tuned E c f l).on (E.post c j).blank.valid
    (by subst qs; exact (E.post c j).ray_forced _)

private lemma play_late (p : T.scene.Covers (rays j) [(apex i,apex j)]) :
    (E.bank.player c.voice).phaseOn (c.tip j) l p =
      gust E c f l _ (E.post_cuts c j) := by
  refine (E.bank.descend c.voice l (E.X.valid_word _ (c.tip j)) p).trans ?_
  refine eq_of_heq (same_phase (ray E c f l).symm _ (tuned E c f l) _ _ ?_)
  rw [E.post_cuts]
  exact (E.post c j).ray_forced _

end


variable (m : Forward (E.music c f.le))

private abbrev hue (i : c.Faces T) :=
  (E.post c i).shine Grid.spend (E.open_post c i) (E.post_cuts c i) (E.pitch c i)

private def sheet :
    (E.post c i).hem Grid.spend E.deep ⟶ (E.post c j).hem Grid.spend E.deep :=
  (Grid.prec (e.region (c.axes T))).cut _ _
    ((Grid.point _).map (E.music c f.le))
    (Grid.stable _ (m.map _)).ok


private lemma draft_same (z : apex i = apex j) :
    (hue E c i).Map (hue E c j) (E.chart c f) (sheet E c f m) := by
  rw [E.chart_same c f z]
  refine (move E c f.le).placid _ _ _ _ (E.brass c f.le)
    (Roster.funded_same z le_rfl (congrArg E.sky z).le) ?_
  have s := (Roster.hop_stencil_same (hk := orbit)
    (E.admits c f.le) (E.open_post c i) (E.open_post c j) z
    le_rfl (congrArg E.sky z).le Grid.spend).spell
  exact s



private lemma draft_lt (l : Live (c.axes T) (apex i,apex j)) :
    (hue E c i).Map (hue E c j) (E.chart c f) (sheet E c f m) := by
  rw [E.chart_lt c l f (cover_ray (f.le (apex_mem i)) l.lt), play_late E c f]
  refine (move E c f.le).billowing _ _ _ _ (E.brass c f.le)
    (E.funded_masks c l.lt) (gust E c f l) (E.phase_fee c l) ?_
  have w : Phase.Flavor.exp 0 = (E.post c j).solar (apex i) :=
    (Roster.solar_of_zero ((E.post c j).lag_plate Grid.scale.place (fun _ => rfl) _)).symm
  have s := (Roster.hop_stencil (hk := orbit) (E.admits c f.le)
    (E.open_post c i) (E.open_deeper c j) (E.open_post c j) (E.funded_masks c l.lt)
    (fun _ => le_rfl) (tuned E c f l) w le_rfl (E.harbor c j (apex i,apex j))).spell
  exact s


lemma positive_map :
    (E.positive c i).Map (E.positive c j) (E.chart c f) (E.score c m) := by
  have h : (hue E c i).Map (hue E c j) (E.chart c f) (sheet E c f m) :=
    (apex_mono f.le).eq_or_lt.elim (draft_same E c f m)
      (fun l => draft_lt E c f m ⟨(c.axis i).here,(c.axis j).here,l⟩)
  refine h.post ?_
  exact E.front_natural _ m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Era
