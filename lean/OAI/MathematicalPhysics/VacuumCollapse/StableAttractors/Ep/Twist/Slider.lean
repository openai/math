module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist.Free
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendSlide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi

/-!
# Sliding the printing spots

Install the sliding rule in a print cell and at its root; apply
propagation across the solution.

* The rule. A lane in one duct asks for straight motion of the label,
  through precision x (velocity well-defined through that precision).
  Also, for fast beams within the narrow tube, a prescription of one
  velocity component. Global moves ask for straight motion and the
  same prescriptions on labels.
* Spot geometry.
* Stability, Pels: with just one prescription we can get exact
  preservation in duct-coordinates translation. With two,
  prescriptions are stable on translating leaps in spacetime.
* Time bridges: on an active ray, moving its labels in-lane,
  allowable time velocities are constrained at most by the *other*
  beam prescription. This only occurs in the overlap of two tubes;
  we can use linearization at spot center, and a single choice
  of velocity along the whole ray.
* Input test and conclusion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist

set_option autoImplicit false

@[expose] public section
noncomputable section

-- Uniform kit hypotheses (single application via sliding).

set_option linter.unusedSectionVars false

open scoped Price

open scoped Accelerate
open Fifth Scale Cell

variable [Epoch] [Kit]

/-- Bundle of parameters in the sliding test. -/
structure Slider where
  spot : ℋ Spot
  x : ℝ
  y : ℝ
  w : ℝ
  onBeam : Bool → Prop
  fast : Bool → Prop
  d : Bool → ℋ ℝ
  f : ℋ LF
  u : ℋ (ℝ → Feed)

namespace Slider
variable (S : Slider)

abbrev Ok (c : ℋ Cell) : Prop :=
  Slide c S.spot S.x S.y S.w S.onBeam S.fast S.d S.f S.u

abbrev port (i : Bool) : ℋ Port := (S.spot.loom.beam i).port
abbrev slot (i : Bool) : ℋ Addr := (S.spot.loom.beam i).gate

def Wide (i : Bool) (Y : ℋ (X 3)) : Prop :=
  K.Bd (-(r/2)) (Y - spotY S.spot i)

def Narrow (i : Bool) (Y : ℋ (X 3)) : Prop :=
  K.Bd (-S.w) (Y - spotY S.spot i)

def Aim (i : Bool) (v : ℋ (X 3)) : Prop :=
  K.Fine S.x ((S.spot.fastDir i ⬝ᵥ v) - S.d i)

def Straight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℋ (Leap E)) : Prop :=
  ∃ v : ℋ E, Heads S.x h v

/-- Prescription on label motion. -/
def Test (i : Bool) (L : ℋ (Leap (X 3))) : Prop :=
  ∀ ⦃v : ℋ (X 3)⦄, Heads S.x L v → S.Aim i v

def rule : Rule where
  y := S.y
  lit p Y := ∃ i, S.onBeam i ∧ Ev (p = S.port i) ∧ S.Wide i Y
  freq := 0
  lane p L := S.Straight L ∧ ∀ i, S.fast i → Ev (p = S.port i) →
    S.Narrow i L.x → S.Test i L

theorem quiet : S.rule.Quiet := Ev.all rfl

structure Live (c : ℋ Cell) (i : Bool) : Prop where
  fast : S.fast i
  has : Has c (S.port i)

structure Hit (c : ℋ Cell) (i : Bool) (x : ℋ (X 4)) : Prop extends S.Live c i where
  narrow : S.Narrow i ((c.tube (S.port i)).labels x)

def policy (c : ℋ Cell) : Policy := fun h =>
  S.Straight h ∧ ∀ i, S.Hit c i h.x → S.Test i (h.map (c.tube (S.port i)).labels)

variable {S} {c : ℋ Cell} {i : Bool} {p : ℋ Port} {x x' : ℋ (X 4)}
  {Y Y' v : ℋ (X 3)} {h k : ℋ (Leap (X 4))} {L : ℋ (Leap (X 3))}

theorem nudge (hn : S.Narrow i Y) (he : K.Fine S.w (Y' - Y)) : S.Narrow i Y' :=
  he.bd.hop hn

theorem back (hx : Here c x) (hp : Has c p) (he : K.Fine z (x' - x)) :
    K.Wander z (-z) (c.tube p).back x' :=
  (Atlas.duct hp).back (hx.nudge a_z he) _ le_rfl

theorem label (hx : Here c x) (hp : Has c p) (he : K.Fine z (x' - x)) :
    K.Wander z (-z) (c.tube p).labels x' := by
  simpa only [zero_add] using! (back hx hp he).kmap (K.const_bd (X.tailL 3))

theorem emb (hx : Place c p x) (he : K.Fine z (x' - x)) :
    K.Wander z (-z) (c.tube p).emb x' :=
  map_emb (delivery hx.has) le_rfl (hx.nudge a_z he).duct

variable [PatchKit] [DabKit]

local macro "budget" h:ident : tactic =>
  `(tactic| (have : Ladder := inferInstance; price [Slide.range $h, Slide.narrow $h]))

namespace Ok
variable (hc : S.Ok c)
include hc

theorem scene : PrintScene c :=
  ⟨hc.ok, by evt [hc.place] with h; exact ⟨_, h⟩⟩

theorem root : S.Ok c.root :=
  { hc with ok := hc.scene.root.ok }

theorem yx : S.y ≤ S.x := hc.range.2.1

theorem zy : z ≤ S.y := by budget hc

theorem ay : a ≤ S.y := by budget hc

theorem curve : S.x ≤ 2 * S.y - z := by budget hc

theorem floor : Floor c S.y := .high hc.zy (by budget hc)

theorem cap_time (x : ℋ (X 4)) : timeCap c S.y x = S.y :=
  time_iso (by budget hc) c x

theorem stable : Stable S.rule.lit S.y := by
  rintro p q x z ⟨i, hi, he, hw⟩ hp hx
  exact ⟨i, hi, by evt [hp, he]; exact hp.symm.trans he,
    (hx.bd.mono (by budget hc)).hop hw⟩

end Ok

/-! ### Spot geometry -/

abbrev Interaction (c : ℋ Cell) : Prop := Ev (c.leg = none)

theorem two_here (h : Has c (S.port i)) (h' : Has c (S.port (!i))) : Interaction c := by
  by_contra he
  have hf : i = (!i) := Ev.const_iff.mp (by
    evt [h.leg h' (Ev.not_iff.mpr he)] with k
    exact S.spot.loom.beam_injective (Fibre.port_injective k))
  exact (Bool.not_eq_self i).mp hf.symm

def center (S : Slider) (c : ℋ Cell) : ℋ (X 4) :=
  fromPrint S.spot.loom.sender c.ep S.spot.center

namespace Ok
variable (hc : S.Ok c)
include hc

theorem print_eq (hl : Interaction c) : Ev (c = Cell.print S.spot.loom.sender c.ep) := by
  evt [hc.place, hl] with h hl
  change c = ⟨⟨_, none⟩, _⟩
  rw [← h, ← hl]

theorem dab (hl : Interaction c) : DabLaw S.spot c := by
  obtain ⟨_, hs⟩ := hc.ready
  have he := hc.print_eq hl
  have hd := DabKit.law hs c.ep
  refine ⟨hd.small, Here.cell_congr hd.center_view (he.mono Eq.symm),
    hd.center_close.congr (by evt [he]; rw [← he]), ?_, ?_⟩
  · intro w hw x hx h
    exact hd.contact hw (Here.cell_congr hx he) (fun i => Bd.congr (h i) (by evt [he]; rw [← he]))
  · intro i
    exact (hd.transverse i).congr (by evt [he]; rw [← he])

theorem slots (hl : Interaction c) (i : Bool) :
    Has c (S.port i) ∧ Ev (c.slot (S.port i) = S.slot i) := by
  obtain ⟨_, hs⟩ := hc.ready
  have he := hc.print_eq hl
  have hp := PatchKit.law (f := S.spot.loom.beam i) (hs.loom.mono beam_mem_fibres.mpr) c.ep
  apply Ev.and_iff.mp
  evt [hp.has, hp.slot, he] with h h' he
  rw [Loom.sender_beam, ← he] at h h'
  exact ⟨h, h'⟩

theorem center_view (hl : Interaction c) : Here c (S.center c) := (hc.dab hl).center_view

theorem cut (hl : Interaction c) (hp : Has c p)
    (hx : K.Fine (l + z) (x - S.center c)) :
    ¬ Ev ((c.tube p).time x = c.lo ∨ (c.tube p).time x = c.hi) := by
  have hb : K.Bd (-a) (x - c.loc) :=
    (hx.bd.mono (by budget hc)).hop ((hc.dab hl).center_close.mono (by budget hc))
  have ht := (contact_coords hl hp le_rfl (by budget hc) hb).2.1
  intro he
  have hu : K.Bd (-a) cutWidth := ht.norm.congr (by
    evt [hl, he]
    rcases he with he | he <;>
      simp [he, Cell.lo, Cell.hi, hl, Real.norm_eq_abs, abs_of_pos cut_pos])
  have := cut_mag.lo.le hu
  budget hc

theorem narrow_wide (hn : S.Narrow i Y) : S.Wide i Y :=
  Bd.mono hn (by budget hc)

theorem hit (hh : S.Hit c i x) (hx : Here c x) (he : Margin (x' - x)) : S.Hit c i x' :=
  ⟨hh.toLive, nudge hh.narrow
    (hx.label hh.has (by budget hc) (he.mono (by budget hc)))⟩

/-! ### Velocity transfer -/

theorem dot {b : ℝ} (hv : K.Fine b v) (i : Bool) : K.Fine b (S.spot.fastDir i ⬝ᵥ v) := by
  obtain ⟨_, hs⟩ := hc.ready
  obtain ⟨d, hd, h⟩ := hv.exists_bd
  exact ((hs.dir i).bd.dot h).fine (by price)

/-- One velocity suffices; headings are unique to precision x. -/
theorem test (hv : Heads S.x L v) (ha : S.Aim i v) : S.Test i L := by
  intro w hw
  have h : K.Fine S.x (w - v) := by
    have h1 : dom (1 : ℋ ℝ) := K.const_bd _
    simpa using (hw 1 h1).back.hop (hv 1 h1)
  exact ((hc.dot h i).congr (Ev.all (dotProduct_sub ..))).hop ha

theorem radius : z ≤ S.x - S.y + z := by budget hc

variable {w : ℋ (X 4)}

/-- Velocity of mapped leap by linearization at a nearby base. -/
theorem transfer {n : ℕ} {F : ℋ (X 4 → X n)}
    (hw : Heads S.x h w) (hh : Wiggle S.y h)
    (hf : ∀ y : ℋ (X 4), K.Fine z (y - h.x) → K.Wander z (-z) F y)
    (he : K.Fine (S.x - S.y + z) (x - h.x)) :
    Heads S.x (h.map F) (fderiv ℝ F x w) :=
  (hw.map hh hc.zy hc.curve fun y hy => hf y (hy.mono hc.zy)).velocity
    ((wander_D hc.radius (fun y hy => hf y (hy.mono hc.radius)) he
      (hw.fine hh hc.yx)).mono (by price))

theorem heading (hh : Cruise c S.y h) (hp : Has c p) (hw : Heads S.x h w)
    (he : K.Fine (S.x - S.y + z) (x - h.x)) :
    Heads S.x (h.map (c.tube p).labels) (fderiv ℝ (c.tube p).labels x w) :=
  hc.transfer hw hh.euler (fun _ => label hh.base hp) he

theorem back_straight (hh : Cruise c S.y h) (hp : Has c p) (hs : S.Straight h) :
    S.Straight (h.map (c.tube p).back) :=
  let ⟨_, hw⟩ := hs
  ⟨_, hc.transfer hw hh.euler (fun _ => back hh.base hp) Fine.stay⟩

theorem emb_heading (hh : Chart c S.y p h) (hw : Heads S.x h w)
    (he : K.Fine (S.x - S.y + z) (x - h.x)) :
    Heads S.x (h.map (c.tube p).emb) (fderiv ℝ (c.tube p).emb x w) :=
  hc.transfer hw hh.wiggle (fun _ => emb hh.place) he

/-! ### Stability and Pels -/

variable (hh : S.rule.Move (S.policy c) c h)
include hh

theorem lane (hp : Has c p) : S.rule.lane p (h.map (c.tube p).labels) := by
  obtain ⟨_, hw⟩ := hh.ok.1
  refine ⟨⟨_, hc.heading hh.toCruise hp hw Fine.stay⟩, ?_⟩
  intro i hf he hn v hv
  have hs : Same (h.map (c.tube p).labels) (h.map (c.tube (S.port i)).labels) :=
    .of_eq (by evt [he]; rw [he])
  exact hh.ok.2 i ⟨⟨hf, hp.congr he⟩, nudge hn (.via_eq hs.symm.x)⟩ (hv.congr hs)

/-- Stable if a nearby leap keeps the velocity. With two beams
we can do this on Pel margins; also covers finer perturbations. -/
theorem stable_move (hk : Cruise c S.y k) (hm : Margin (k.x - h.x))
    (hr : ∀ i, S.Live c i → K.Fine (S.x - S.y + z) (h.x - k.x))
    (he : ∀ w : ℋ (X 4), Heads S.x h w → Heads S.x k w) : S.policy c k := by
  obtain ⟨w, hw⟩ := hh.ok.1
  refine ⟨⟨_, he w hw⟩, fun i hi =>
    hc.test (hc.heading hk hi.has (he w hw) (hr i hi.toLive))
      (hh.ok.2 i (hc.hit hi hk.base hm.back)
        (hc.heading hh.toCruise hi.has hw Fine.stay))⟩

theorem perturb (hk : Cruise c S.y k) (hx : Ev (h.x = k.x))
    (he : ∀ t : ℋ ℝ, dom t → K.Fine 1 (k.path t - h.path t)) : S.policy c k :=
  hc.stable_move hh hk (Fine.via_eq (hx.mono Eq.symm)) (fun _ _ => .via_eq hx)
    (fun _ hw => hw.nearby fun t ht => ((he t ht).mono (by budget hc)).congr
      (by evt [hx]; simp [Leap.delta, hx]))

/-- With one beam, translate in duct coordinates. -/
theorem single_move (hi : Has c (S.port i)) (hu : ∀ j, S.Live c j → j = i)
    (hk : Cruise c S.y k) (hm : Margin (k.x - h.x))
    (he : Parallel (h.map (c.tube (S.port i)).back) (k.map (c.tube (S.port i)).back)) :
    S.policy c k := by
  obtain ⟨w, hw⟩ := hc.back_straight hh.toCruise hi hh.ok.1
  have hw' := he.heads hw
  refine ⟨⟨_, (hc.emb_heading (hk.chart hi) hw' Fine.stay).congr (hk.emb hc.ay hi)⟩, ?_⟩
  intro j hj
  have he := hu j hj.toLive
  subst j
  exact hc.test (hw'.linear (X.tailL 3))
    (hh.ok.2 i (hc.hit hj hk.base hm.back) (hw.linear (X.tailL 3)))

omit hh

theorem gap (h : S.onBeam i) (h' : S.onBeam (!i)) : S.x - S.y ≤ l :=
  hc.two (by intro j; rcases Bool.eq_or_eq_not j i with rfl | he; exact h; rwa [he])

theorem active (hi : S.Live c i) : S.onBeam i := hc.fast_on i hi.fast

theorem pels : S.rule.Pels (S.policy c) c := by
  have hz : 1.1 * z ≤ S.y := by budget hc
  by_cases hu : ∃ i, S.Live c i ∧ ¬ S.Live c (!i)
  · obtain ⟨i, hi, hu⟩ := hu
    apply Rule.Kernel.pels _ (Atlas.duct hi.has) hc.floor hz
    exact fun hh => hc.single_move hh hi.has (by
      intro j hj; rcases Bool.eq_or_eq_not j i with he | he; exact he; subst j; contradiction)
  · push Not at hu
    apply Rule.Kernel.pels _ Atlas.euler hc.floor hz
    intro h k hh hk hm he
    change Parallel h k at he
    refine hc.stable_move hh hk hm ?_ (fun _ => he.heads)
    intro i hi
    have := hc.gap (hc.active hi) (hc.active (hu i hi))
    exact hm.back.mono (by budget hc)

end Ok

/-! ### The time bridge

We freeze a linear map of velocities at the center of contact.
-/

/-- Map of velocity in beam (!i) tube chart to label velocity for beam i.
Both chart derivatives at spot center. -/
def across (S : Slider) (c : ℋ Cell) (i : Bool) : ℋ (X 4 →L[ℝ] X 3) :=
  let t := c.tube (S.port (!i))
  (fderiv ℝ (c.tube (S.port i)).labels (S.center c)).comp
    (fderiv ℝ t.emb (t.back (S.center c)))

/-- The time velocity constraint in a crossing. -/
def SetTime (S : Slider) (c : ℋ Cell) (i : Bool) (v : ℋ (X 3)) (β : ℋ ℝ) : Prop :=
  S.Aim i (S.across c i (X.cons β v))

theorem SetTime.mix {β β' u : ℋ ℝ}
    (h : S.SetTime c i v β) (h' : S.SetTime c i v β') (hu : dom u) :
    S.SetTime c i v (β + u • (β' - β)) :=
  (Fine.add h ((Fine.sub h' h).smul hu)).congr (by
    evt []
    have e : X.cons (β + u • (β' - β)) v =
        X.cons β v + u • (X.cons β' v - X.cons β v) := by
      simp [← X.cons_sub, ← X.cons_smul, ← X.cons_add]
    rw [e, map_add, map_smul, map_sub, dotProduct_add, dotProduct_smul, dotProduct_sub,
      sub_sub_sub_cancel_right]
    exact sub_add_eq_add_sub ..)

namespace Ok
variable (hc : S.Ok c) (hl : Interaction c) {b : ℝ}
include hc hl

theorem across_fine {β : ℋ ℝ} (hβ : K.Fine b β) (hv : K.Fine b v) (i : Bool) :
    K.Fine b (S.across c i (X.cons β v)) := by
  have hx := hc.center_view hl
  exact wander_vel (label hx (hc.slots hl i).1 Fine.stay)
    (wander_vel (emb (hx.place (hc.slots hl (!i)).1) Fine.stay)
      ((fine_cons hβ hv).mono (split_le le_rfl le_rfl)).fine)

/-- Transversality. Any required velocity component can be furnished
by moving in the time variable alone. -/
theorem transverse {s : ℋ ℝ} (hs : K.Fine b s) (i : Bool) :
    ∃ β : ℋ ℝ, K.Fine b β ∧ Ev (S.spot.fastDir i ⬝ᵥ S.across c i (X.cons β 0) = s) := by
  let t : ℋ ℝ := S.spot.fastDir i ⬝ᵥ S.across c i (X.cons 1 0)
  have ht : K.Lo 0 t := ((hc.dab hl).transverse i).congr (by
    have h : axis (X 4) 0 = X.cons 1 0 := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp
    evt []
    rw [jac_mv, pd, h, dotProduct_comm]
    rfl)
  have hf := hs.smul (ht.inv.mono (by price))
  refine ⟨t⁻¹ * s, hf, ?_⟩
  evt [ht.ne_zero] with hn
  rw [show X.cons (t⁻¹ * s) (0 : X 3) = (t⁻¹ * s) • X.cons 1 0 by simp [← X.cons_smul],
      map_smul, dotProduct_smul]
  change _ * t = s
  exact (mul_comm _ _).trans (mul_inv_cancel_left₀ hn _)

theorem set_time (hi : S.fast i) (hv : K.Fine S.y v) :
    ∃ β : ℋ ℝ, K.Fine S.y β ∧ S.SetTime c i v β := by
  have h := hc.dot (hc.across_fine hl Fine.zero hv i) i
  obtain ⟨β, hβ, he⟩ := hc.transverse hl ((hc.cost i hi).sub h) i
  exact ⟨β, hβ, Fine.via_eq (by
    evt [he]
    simpa [← dotProduct_add, ← map_add, ← X.cons_add] using (eq_sub_iff_add_eq.mp he))⟩

/-- For the incoming test: strengthen an approximate aim to exact by
adjusting the label velocity. -/
theorem aim {v : ℋ (X 3)} (ha : S.Aim i v) :
    ∃ v' : ℋ (X 3), K.Fine S.x (v' - v) ∧ Ev (S.spot.fastDir i ⬝ᵥ v' = S.d i) := by
  obtain ⟨β, hβ, he⟩ := hc.transverse hl (Fine.back ha) i
  exact ⟨_ + v, by simpa using (hc.across_fine hl hβ Fine.zero i), by
    evt [he]; rw [dotProduct_add, he]; exact sub_add_cancel ..⟩

end Ok

/-- Setting for the bridge. Own port p for beam (!i), other beam i. -/
structure Route (S : Slider) (c : ℋ Cell) (p : ℋ Port) (L : ℋ (Leap (X 3)))
    (i : Bool) (v : ℋ (X 3)) : Prop where
  ok : S.Ok c
  has : Has c p
  good : S.rule.Good p L
  active : S.onBeam (!i)
  port : Ev (p = S.port (!i))
  wide : S.Wide (!i) L.x
  heads : Heads S.x L v

abbrev Can (S : Slider) (c : ℋ Cell) := S.rule.Can (S.policy c) c

namespace Route
variable (D : S.Route c p L i v) {s t : ℋ (Leap ℝ)} {β : ℋ ℝ}
include D

theorem interaction (hi : S.Live c i) : Interaction c :=
  two_here hi.has (D.has.congr D.port)

section
variable (hs : S.rule.Course c p L s)
include hs

theorem label :
    Same ((ray c p s L).map (c.tube (S.port (!i))).labels) L :=
  .trans (.of_eq (by evt [D.port] with h; rw [h])) (hs.label D.ok.ay)

/-- Its own constraint needs no hypothesis on the time motion beyond the course. -/
theorem own (hh : S.Hit c (!i) (ray c p s L).x) :
    S.Test (!i) ((ray c p s L).map (c.tube (S.port (!i))).labels) := by
  intro _ hv
  exact D.good.lane.2 _ hh.fast D.port
    (nudge hh.narrow (.via_eq (D.label hs).symm.x))
    (hv.congr (D.label hs))

theorem contact (hi : S.Hit c i (ray c p s L).x) :
    K.Fine (l + z) ((ray c p s L).x - S.center c) := by
  have hd := D.ok.dab (D.interaction hi.toLive)
  have hn : ∀ j, InDab (r/2) c S.spot j (ray c p s L).x := by
    intro j
    rcases Bool.eq_or_eq_not j i with he | he <;> subst j
    · exact D.ok.narrow_wide hi.narrow
    · exact (Bd.via_eq (D.label hs).x).hop D.wide
  have : Ladder := inferInstance
  exact (hd.contact le_rfl hs.here hn).1.fine (by price)

/-- At a crossing we can use velocities frozen at spot center. -/
theorem crossing (hβ : Heads S.x s β) (hi : S.Hit c i (ray c p s L).x) :
    Heads S.x ((ray c p s L).map (c.tube (S.port i)).labels)
      (S.across c i (X.cons β v)) := by
  have := D.ok.gap (D.ok.active hi.toLive) D.active
  have he := (D.contact hs hi).back.mono (show S.x - S.y + z ≤ _ by price)
  have hc := D.ok
  have hb := hs.here.fine D.has (by budget hc) he
  have hw := hc.emb_heading hs.chart (hβ.cons D.heads) (hb.hop (.via_eq hs.place.back))
  exact (hc.heading (hs.cruise hc.floor) hi.has hw he).velocity (.via_eq (by
    evt [D.port] with h
    rw [h]
    rfl))

end

theorem course (hw : Window c s.x) (hs : Wiggle S.y s) : S.rule.Course c p L s :=
  ⟨D.has, D.good, hw, by simpa only [Slider.rule, D.ok.cap_time] using hs⟩

theorem can (hs : S.rule.Course c p L s) (hβ : Heads S.x s β)
    (hi : S.Hit c i (ray c p s L).x → S.SetTime c i v β) : S.Can c p L s := by
  have hv := D.ok.emb_heading hs.chart (hβ.cons D.heads) Fine.stay
  refine ⟨hs, ⟨_, hv⟩, ?_⟩
  intro j hj
  rcases Bool.eq_or_eq_not j i with he | he <;> subst j
  · exact D.ok.test (D.crossing hs hβ hj) (hi hj)
  · exact D.own hs hj

theorem only (h : S.Can c p L s) :
    ∃ β : ℋ ℝ, Heads S.x s β ∧ (S.Hit c i (ray c p s L).x → S.SetTime c i v β) := by
  have hs := h.toCourse
  obtain ⟨w, hw⟩ := D.ok.back_straight (hs.cruise D.ok.floor) D.has h.ok.1
  have hv := (hw.linear (ContinuousLinearMap.proj (φ := fun _ => ℝ) 0)).congr (hs.time D.ok.ay)
  exact ⟨_, hv, fun hi => h.ok.2 i hi (D.crossing hs hv hi)⟩

theorem vertical (hs : S.Can c p L s) (ht : S.Can c p L t) (he : Ev (s.x = t.x))
    {u : ℋ ℝ} (hu : dom u) : S.Can c p L (s.mix t u) := by
  obtain ⟨_, hv, hi⟩ := D.only hs
  obtain ⟨_, hv', hi'⟩ := D.only ht
  have h := hs.mix ht.toCourse he hu
  refine D.can h (hv.mix hv' hu) fun hj => (hi (D.ok.hit hj h.here ?_)).mix
    (hi' (D.ok.hit hj h.here ?_)) hu
  all_goals
    apply Fine.via_eq
    evt [he]
    simp [ray, he]

theorem speed : ∃ β : ℋ ℝ, K.Fine S.y β ∧ (S.Live c i → S.SetTime c i v β) := by
  by_cases hi : S.Live c i
  · obtain ⟨β, hβ, h⟩ := D.ok.set_time (D.interaction hi) hi.fast
      (D.heads.fine D.good.wiggle D.ok.yx)
    exact ⟨_, hβ, fun _ => h⟩
  · exact ⟨_, .zero, fun h => (hi h).elim⟩

theorem still {t : ℋ ℝ} (ht : Window c t) (he : Ev (t = c.lo ∨ t = c.hi)) :
    S.Can c p L (.still t) := by
  have h := D.course (s := .still t) ht (.still _)
  refine D.can h (Heads.zero (.still _)) fun hi => ?_
  exfalso
  apply D.ok.cut (D.interaction hi.toLive) D.has (D.contact h hi)
  have ht : Ev ((c.tube p).time (ray c p (.still t) L).x = t) := h.place.time
  evt [he, ht]
  rwa [ht]

theorem bridge : Bridge c (S.Can c p L) where
  lo := D.still (window_start D.ok.ok) (Ev.all (.inl rfl))
  hi := D.still (window_end D.ok.ok) (Ev.all (.inr rfl))
  vertical hs ht he _ hu := D.vertical hs ht he (dom_Icc hu)
  horizontal :=
    let ⟨β, hβ, h⟩ := D.speed
    .inl ⟨β, fun t ht =>
      D.can (D.course (s := .line t β) ht (.line _ hβ)) (.line _ _) (fun hi => h hi.toLive)⟩

end Route

namespace Ok
variable (hc : S.Ok c)
include hc

theorem bridge (hp : Has c p) (hg : S.rule.Good p L) : Bridge c (S.Can c p L) := by
  obtain ⟨v, hv⟩ := hg.lane.1
  obtain ⟨i, hi, he, hw⟩ := hg.lit
  apply Route.bridge (i := !i) (v := v)
  exact ⟨hc, hp, hg, by simpa using hi, by simpa using he, by simpa using hw, hv⟩

theorem works : S.rule.Works (S.policy c) c where
  ok := hc.ok
  floor := hc.floor
  stable := hc.stable
  saturated := (hc.scene.plain _).saturated
  lane hh _ hp _ _ := hc.lane hh hp
  perturb := hc.perturb
  bridge := hc.bridge
  merger _ _ _ _ hs := (hc.scene.plain S.rule.lit hs).elim

theorem install : S.rule.Install (S.policy c) c (fun _ => S.f) :=
  ⟨hc.works, hc.pels, Rule.slow_constant hc.ay hc.lf⟩

/-! ### Incoming test at root -/

theorem pair (hp : Has c.root p) (i : Bool) :
    Ev (p = S.port i) ↔ Ev (c.root.slot p = S.slot i) := by
  obtain ⟨hq, he⟩ := hc.root.slots (Ev.all rfl) i
  constructor
  · intro h; evt [h, he]; rwa [h]
  · intro h; evt [hp.port, hq.port, h, he] with hp hq h he
    rw [h, ← he, hq] at hp
    exact hp.symm

theorem lit (hp : Has c.root p) (hi : Ev (c.root.slot p ∈ c.root.inputs))
    (t : ℋ ℝ) (ht : dom t) :
    Lit (fun _ => S.rule.lit p) c.root.vertex p (S.u t (c.root.slot p)) := by
  intro n _ Y _ hs
  obtain ⟨i, ha, he, hw⟩ := hc.source _ hi _ _ t ht hs
  refine ⟨i, ha, (hc.pair hp i).mpr he, (hw.mono (by price)).congr ?_⟩
  evt [hc.root.scene.up p] with h
  rw [h, inv_smul_smul₀ H.pos.ne']

theorem exact_aim (hg : S.rule.Good p L) (he : Ev (p = S.port i)) :
    ∃ v : ℋ (X 3), Heads S.x L v ∧
      (S.fast i → S.Narrow i L.x → Ev (S.spot.fastDir i ⬝ᵥ v = S.d i)) := by
  obtain ⟨v, hv⟩ := hg.lane.1
  by_cases h : S.fast i ∧ S.Narrow i L.x
  · obtain ⟨_, hd, ha⟩ := hc.root.aim (Ev.all rfl) (hg.lane.2 i h.1 he h.2 hv)
    exact ⟨_, hv.velocity hd, fun _ _ => ha⟩
  · exact ⟨_, hv, fun hf hn => (h ⟨hf, hn⟩).elim⟩

theorem incoming : S.rule.Load c.root S.u := by
  intro p hp hi
  refine ⟨hc.lit hp hi, ?_⟩
  intro n _ L hg
  obtain ⟨i, hb, he, _⟩ := hg.lit
  obtain ⟨v, hv, ha⟩ := hc.exact_aim hg he
  have hw : Wiggle S.y L := hg.wiggle
  have hv' := hv.smul magH.bd
  have hw := hw.smul magH.bd
  have hf := hv'.fine hw (by budget hc)
  have hm : K.Mode 0 (fun t => S.u t (c.root.slot p) n (H.val • L.path t)) := by
    refine hv'.modeEval (f := fun t => S.u t (c.root.slot p) n) hw hf.bd.modt
      (fun t ht Y => ((hc.fed t ht _ hi).rapid n).band.all_sym (by budget hc) Y) ?_
    intro Y hY
    have hd : K.Fine S.x (H.val⁻¹ • Y - L.x) := (downFine hY).congr
      (by evt []; rw [smul_sub, Leap.map_x, inv_smul_smul₀ H.pos.ne'])
    refine mode_zero.mpr ((hc.motion i hb n Y _ hf ?_).congr
      fun _ _ => by evt [(hc.pair hp i).mp he] with h; rw [h])
    intro hfast hn
    have := ha hfast (nudge hn (hd.back.mono (by budget hc)))
    evt [this]
    rwa [inv_smul_smul₀ H.pos.ne']
  exact (Scale.mode_phase (by evt []; funext t; simp [rule])).mpr
    (hm.congr fun _ _ => by evt [hc.root.scene.up p] with he; rw [he])

/-! ### Propagation and output -/

theorem run (r : ℋ FieldTag) :
    S.rule.Complete (S.policy c) c (fun t => c.run S.f (S.u t) r) :=
  hc.install.run hc.root.install
    (fun t ht => hc.scene.running (base (by budget hc) hc.lf)
      (fed_base (by budget hc) (hc.fed t ht))) hc.incoming r

theorem moving {v : ℋ (X 4)} {R : ℋ (ℝ → X 4)}
    (hg : GlidePath c S.spot S.x S.y S.w S.fast S.d x v R)
    (tag : ℋ FieldTag) {q : ℋ Far.Charge} (hq : Token q) :
    K.Plot .arc (fun t => c.run S.f (S.u t) tag q (x + t • v + R t)) := by
  let h : ℋ (Leap (X 4)) := .jump x (fun t => t • v + R t)
  have hv : Heads S.x h v := fun t ht =>
    (hg.error t ht).congr (Ev.all (by simp [h]))
  have hw : Wiggle S.y h := .jump x
    (((K.plot_id .arc).smul (Plot.const hg.fine.bd.modt)).add hg.path)
    (fun t ht => (hg.fine.smul ht).add ((hg.error t ht).mono hc.yx))
  have hk := Cruise.iso (h := h) hc.floor (by budget hc) hg.start hw
  have hm : S.rule.Move (S.policy c) c h := by
    refine ⟨hk, ⟨_, hv⟩, fun i hi => hc.test (hc.heading hk hi.has hv Fine.stay) ?_⟩
    simpa only [jac_mv] using! hg.respect i hi.fast hi.has hi.narrow
  exact ((hc.run tag).moves.quiet S.quiet hq h hm).congr fun _ _ =>
    Ev.all (by simp [h, add_assoc])

end Ok
end Slider

theorem sliding [DabKit] [PatchKit] : SlideKit where
  ruled _ hok hv _ hf _ hu := by
    have hc := PrintScene.mk hok hv
    have : Ladder := inferInstance
    exact ⟨fun tag _ hx _ _ _ hq =>
        hc.needs ⟨by price, le_rfl⟩ hf hu tag hx hq,
      fun tag _ hy hf hu _ hq => hc.cap hy hf hu tag hq⟩
  moving {c s x y w onBeam fast d f u} hc _ _ _ hg tag _ hq :=
    Slider.Ok.moving (S := ⟨s, x, y, w, onBeam, fast, d, f, u⟩) hc hg tag hq

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist
