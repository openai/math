module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Chart.Calm
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Rotor
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Prices from readings

How to get drive estimates even all-orders, from small amounts of
data: a single representative with an all-order cost (any finite
budget) and an observation model explaining its point values.

The readings (drift, diffusion) only need to be priced through
points in a modest window: for the rest we use the freezing
formula. Everything is pointwise, compatible with taking
differences; interpolation takes care of derivative costs.
Then show how to read at actual seats, using booking and roster
information.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CascadeTransport

open Analysis.AsymptoticField RegularStages CapsuleExposure ParabolicEvolution Set
open scoped FastCol FastVector

variable [Scale] [p : Params]

namespace Chart
open PacketTravel PodCad
open scoped Matrix Matrix.Norms.Elementwise

open Rotor

section
open Metric

/-! ## From raw sup to flat costs -/

section
variable {m : ℕ} {B : RepresentativeSequence (Breeze m)}

omit p

private def Low (B : RepresentativeSequence (Breeze m)) (c : ℝ) : Prop :=
  ∀ (T : RepresentativeSequence ℝ) (U : RepresentativeSequence R3), ∃ v :
    AsymptoticVector3, VRep (fun i => B i (T i) (U i)) v ∧ ‖v‖ ≤ c

private lemma Low.sup {c a} (h : Low B c) (hc : c ≤ Real.exp a) :
    (fun i => (B i).atOrder 0) ≼ scalePower a := by
  rw [growth_iff_le_scalePower]
  intro b hab
  have d : Ev i, ∀ t u, ‖B i t u‖ < scalePower b i := by
    refine holds_all.mpr fun T => holds_all.mpr fun U => ?_
    obtain ⟨_, r, e⟩ := h T U
    exact r.eventually_lt (e.trans_lt (hc.trans_lt (Real.exp_lt_exp.mpr hab)))
  filter_upwards [d] with i w
  refine (Breeze.norm_le_iff _).mpr fun t => (Sm.norm_le_iff _).mpr fun u _ => ?_
  let f := (B i).atOrder 0 t
  exact ⟨(f.jet u).smooth, by rw [jetNorm_zero_order]; exact (w t u).le⟩

private lemma Low.price {c a} (h : Low B c) (g : EvenBreeze B) (hc : c ≤ Real.exp a) (k) :
    (fun i => (B i).atOrder k) ≼ scalePower a := by
  obtain ⟨_, j⟩ := g
  exact Breeze.sharpen_flat (h.sup hc) j k

private lemma Low.osc {a} (h : Low (fun i => (B i).gusts) (Real.exp a)) (g : EvenBreeze B) :
    (fun i => (B i).gusts) ≼ scalePower a := by
  obtain ⟨_, j⟩ := g
  have d := h.sup le_rfl
  simp only [Breeze.gusts_atOrder] at d
  simpa only [Breeze.gusts_atOrder, Breeze.atOrder_atOrder, Breeze.atOrder_self] using
    Breeze.sharpen_osc d j m

end

/-! ## Observation window -/

def clamp (i : ℕ) (v : R3) : R3 :=
  if ‖v‖ ≤ 2 * Raw.cloakScale i then v else 0

/-- Observe any raw point after clamping; retain its cutoff multiplier.
The observation uses only the panel in a modest window. -/
structure Lens (U : RepresentativeSequence R3) (u : AsymptoticVector3) (c : 𝓡) : Prop where
  point : VRep (fun i => clamp i (U i)) u
  weight : Represents (fun i => Raw.cloak i (U i)) c

private lemma clamp_formula {i} (d : Raw.Dial i) (p v) :
    d.dry p v =
      d.drift p 0 + Raw.cloak i v • (d.drift p (clamp i v) - d.drift p 0) := by
  unfold Raw.Dial.dry clamp
  split
  · rfl
  · rename_i h
    rw [Raw.cloak_eq_zero (not_le.mp h).le, zero_smul, zero_smul]

variable [HarmonicTransfer.FarApart]

private lemma lens (U : RepresentativeSequence R3) : ∃ u ∈ hold, ∃ c, ‖c‖ ≤ 1 ∧ Lens U u c := by
  have h : (fun i => clamp i (U i)) ≼ scalePower (Expo.visc * p.S 981) := by
    have d : Ev i, 2 * Raw.cloakScale i ≤ scalePower (Expo.visc * p.S 981) i := by growth
    apply Growth.of_le_scalePower
    filter_upwards [d] with i hi
    unfold clamp
    split
    · exact le_trans (by assumption) hi
    · rw [norm_zero]; exact (scalePower_pos ..).le
  have g : (fun i => Raw.cloak i (U i)) ≼ scalePower 0 :=
    Growth.of_le_scalePower (holds_of_all fun i => by
      rw [Real.norm_of_nonneg (show 0 ≤ Raw.cloak i (U i) from Raw.bump.nonneg), scalePower_zero]
      exact Raw.bump.le_one)
  obtain ⟨u, r⟩ := VRep.of_poly h.polyGrowth
  obtain ⟨c, s⟩ := (poly_iff_represents (X := 𝓡)).mp g.polyGrowth
  exact ⟨_, mem_closedBall_zero_iff.mpr (r.norm_le_exp_iff.mpr h), _,
    (s.norm_le_exp_iff.mpr g).trans_eq Real.exp_zero, r, s⟩

private lemma lens_deck {U u} (r : VRep U u) (hu : u ∈ deck) : Lens U u 1 := by
  have e : Ev i, ‖U i‖ < Raw.cloakScale i :=
    r.eventually_lt ((mem_closedBall_zero_iff.mp hu).trans_lt (by trop))
  refine ⟨r.congr ?_, Represents.one.congr (e.mono fun _ h => (Raw.cloak_eq_one h.le).symm)⟩
  exact e.mono fun _ h => (ite_eq_left (h.le.trans
    (le_mul_of_one_le_left (scalePower_pos ..).le one_le_two))).symm

/-! ## Observation prescription -/

abbrev Reading := Hyper ℝ → AsymptoticVector3 → Panel

/-- Freeze the drift, given a point and multiplier in the observation window. -/
def frost (p : Reading) (t : Hyper ℝ) (u : AsymptoticVector3) (c : 𝓡) : AsymptoticVector3 :=
  (p t 0).1 + c • ((p t u).1 - (p t 0).1)

/-- Observation through the whole leg. The panel `p` sees the *symmetric*
matrix encoded in the motor `w`; in our case even the unsymmetrized matrix.
Drift here is dry (`d` has the higher grade). -/
structure Sight (w : Motor) (d : Dry) (p : Reading) : Prop where
  matrix (t u) : matrix w t = (p t u).2
  mat (t) : toMc (w.2 t) = (p t 0).2
  window :
    ∃ B : RepresentativeSequence (Breeze Raw.high), EvenBreeze B ∧
      Represents B d ∧ Represents (fun i => (B i).atOrder grade) w.1 ∧
      ∀ {T t}, Represents T t → ∀ {U u c}, Lens U u c →
        VRep (fun i => B i (T i) (U i)) (frost p t u c)

namespace Sight

variable {w : Motor} {d : Dry} {g : Reading}

omit [HarmonicTransfer.FarApart] in
lemma fine (h : Sight w d g) : Fine w.1 :=
  let ⟨_, ⟨a, b⟩, _, s, _⟩ := h.window
  ⟨_, s, a, b⟩

omit p [HarmonicTransfer.FarApart] in
private lemma frost_one (g : Reading) (t u) : frost g t u 1 = (g t u).1 := by
  rw [frost, one_smul, add_sub_cancel]

lemma deck_view (h : Sight w d g) (t) {u} (hu : u ∈ deck) :
    (gust w.1 u t, CascadeTransport.matrix w t) = g t u := by
  obtain ⟨_, _, _, s, f⟩ := h.window
  obtain ⟨_, ht⟩ := exists_represents t
  obtain ⟨_, hr⟩ := VRep.exists_rep u
  refine Prod.ext ?_ (h.matrix ..)
  exact ((gust_represents s hr ht).eq (f ht (lens_deck hr hu))).trans (frost_one ..)

theorem fit (h : Sight w d g)
    (align : ∀ t, ∀ u ∈ hold,
      ‖(g t 0).1‖ ≤ Real.exp still ∧ ‖(g t u).1 - (g t 0).1‖ ≤ Real.exp hum) :
    Fit d := by
  obtain ⟨B, b, r, _, f⟩ := h.window
  have k : Low B (Real.exp still) := by
    intro T U
    obtain ⟨_, hu, _, hc, l⟩ := lens U
    refine ⟨_, f (t := Hyper.mk T) rfl l, ?_⟩
    obtain ⟨a, e⟩ := align (Hyper.mk T) _ hu
    unfold frost; trop [a, e, hc]
  refine ⟨r.norm_le_exp_iff.mpr (k.price b le_rfl Raw.high), B, r,
    Low.osc (fun T U => ?_) b⟩
  obtain ⟨_, hu, _, hc, l⟩ := lens U
  have z := f (t := Hyper.mk T) rfl (lens_deck VRep.zero (mem_closedBall_self (by trop)))
  rw [frost_one] at z
  refine ⟨_, (f (t := Hyper.mk T) rfl l).sub z, ?_⟩
  rw [frost, add_sub_cancel_left]; trop [hc, (align (Hyper.mk T) _ hu).2]

/-- Promote prices at readings to prices on the drive difference.
There is no loss, even for a zero price. -/
theorem cost {w' d' g'} (h : Sight w d g) (h' : Sight w' d' g') {a b : ℝ}
    (hd : ∀ t, ∀ u ∈ hold,
      ‖(g t u).1 - (g' t u).1‖ ≤ a ∧ ‖(g t u).2 - (g' t u).2‖ ≤ b) :
    ‖w.1 - w'.1‖ ≤ a ∧ ‖w.2 - w'.2‖ ≤ b := by
  constructor
  · obtain ⟨B, k, _, s, f⟩ := h.window
    obtain ⟨B', k', _, s', f'⟩ := h'.window
    have low : Low (B - B') a := by
      intro T U
      let t := Hyper.mk T
      have r : Represents T t := rfl
      obtain ⟨_, hu, _, hc, l⟩ := lens U
      refine ⟨_, (f r l).sub (f' r l), ?_⟩
      rw [frost, frost, add_sub_add_comm, ← smul_sub, sub_sub_sub_comm]
      have a := (hd t _ zero_hold).1
      exact um_add a (um_smul_left hc (um_sub (hd t _ hu).1 a))
    refine dc_le_by_exp ((norm_nonneg _).trans (hd 0 _ zero_hold).1) fun _ e =>
      (s.sub s').norm_le_exp_iff.mpr ?_
    exact low.price (k.sub k') e grade
  · refine MCad.norm_le_iff.mpr fun t => ?_
    rw [MCad.sub_apply, ← toMc.norm_map, map_sub, h.mat, h'.mat]
    exact (hd t _ zero_hold).2

end Sight

end

/-!
## From roster to observation

The roster assigns a site to every port; with booking information
this gives a cradle in which to run the drive. Here we show that the
panel readings on that site really match the drive coefficients
(dry case with smooth proxies) – not just their slices through
the deck but a through-leg representative.
-/

open MemoryGeometry

variable {l : Leg}

structure Seat (l : Leg) [Width] where
  k : Crew
  r : rides l k
  j : Ultra (Idx k)

section

variable [Width]

abbrev Seat.port (b : Seat l) := uport b.r b.j

omit [Scale] p in
lemma seat (x : PortAt l) : ∃ b : Seat l, b.port = x := by
  obtain ⟨X, hx⟩ := exists_represents x
  have h : Ev i, ∃ k : {k // rides l k}, ∃ j, port k.2 j = X i :=
    holds_of_all fun i => let ⟨k, r, j, e⟩ := board_covers _ (X i); ⟨⟨k, r⟩, j, e⟩
  obtain ⟨k, hk⟩ := holds_exists_fin.mp h
  obtain ⟨j, hj⟩ := holds_exists_dep.mp hk
  exact ⟨⟨k.1, k.2, Ultra.mk j⟩, (Ultra.map_mk ..).trans ((Ultra.mk_eq_mk.mpr hj).trans hx)⟩

variable [Roster]

namespace Seat

variable (b : Seat l)

abbrev room := house (route l) b.k
abbrev label := site b.r b.j
private def ports (i) := CascadeTransport.port b.r (reprSeq b.j i)

variable (a : Atlas l)

private def pod (i) := a.pod i (b.ports i)

def stop (t) (ht : t ∈ l.active) : Stop a := ⟨b.room, opens .., t, ht⟩

omit [Scale] p [Roster] in
private lemma port_represents : Represents b.ports b.port :=
    Ultra.represents_map _ (represents_reprSeq b.j)

def readings (x : Day) : Reading :=
  fun t u => if t ∈ l.active then x.panel (a.entry b.room) b.room t b.label u else 0

lemma at_stop (x : Day) (t) (ht : t ∈ l.active) (u) :
    b.readings a x t u = (b.stop a t ht).read x b.label u := ite_eq_left ht

lemma off (x : Day) (t) (ht : t ∉ l.active) (u) :
    b.readings a x t u = 0 := ite_eq_right ht

end Seat
end

/-! ## Fragrant inputs and through-leg drive -/

section Air

private lemma scent [HarmonicTransfer.FarApart] {x : Fax.X} (h : AmbientField.Blend x) :
    ∃ X, Represents X x ∧ ∃ a : ℝ, ∀ b : ℝ, a < b →
      ∀ k, Ev i, Raw.Fragrant k (scalePower b i) (X i) := by
  obtain ⟨X, r, a, h⟩ := h
  refine ⟨_, r, a, fun b hb k => ?_⟩
  have c : Ev i, ∀ j : Fin (k + 1), ‖(X i).order j‖ ≤
    scalePower b i * PhysicalCascade.vpow 0.1 i ^ (j : ℕ) := by
    refine holds_all_fin.mpr fun j => ?_
    have d := add_lt_add_of_lt_of_le hb
      (mul_le_mul_of_nonneg_right (show p.B 500 ≤ Expo.visc * 0.1 by
        apply Real.exp_le_exp.mp; trop) (Nat.cast_nonneg (α := ℝ) j.val))
    have e := growth_iff_le_scalePower.mp (h j) _ d
    simp only [scalePower_add, scalePower_mul_natCast] at e
    exact e
  exact c.mono fun _ f j hj => f ⟨j, Nat.lt_succ_of_le hj⟩

private abbrev Skyraw := ∀ i, Raw.Pond i

private def Fragrant (X : Skyraw) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ ∀ k, Ev i,
    Raw.Fragrant k (scalePower b i) (X i).1.2.2.2.2 ∧ Raw.Fragrant k (scalePower b i) (X i).2.2

private lemma fragrant [HarmonicTransfer.FarApart] {x : Pond.X}
    (h : AmbientField.Blend x.1.2.2.2.2) (g : AmbientField.Blend x.2.2) (d : x.2.1 = 0) :
    ∃ X, Represents X x ∧ (∀ i, (X i).2.1 = 0) ∧ Fragrant X := by
  obtain ⟨_, r, a, c⟩ := scent h
  obtain ⟨_, s, b, c'⟩ := scent g
  obtain ⟨_, u⟩ := exists_represents x.1
  have z : Represents 0 x.2.1 := by rw [d]; exact Represents.zero
  obtain ⟨f, hf⟩ := exists_gt (max (max a b) 0)
  rw [max_lt_iff, max_lt_iff] at hf
  have cf := u.fst.prod (u.snd.fst.prod (u.snd.snd.fst.prod (u.snd.snd.snd.fst.prod r)))
  exact ⟨_, cf.prod (z.prod s), fun _ => rfl, f, hf.2.le,
    fun k => (c _ hf.1.1 k).and (c' _ hf.1.2 k)⟩

private def trail (l) (r : RepresentativeSequence Pod) (X : Skyraw) (i : ℕ) :=
  Raw.throttle l (r i) (X i)

private lemma Fragrant.flat [Raw.ThrottleLaw] {X : Skyraw} (h : Fragrant X)
    (e : Ev i, Raw.Fueled.At l (X i))
    {r : RepresentativeSequence Pod} (s : Ev i, (r i).Sound (Root.system i) l) :
    EvenBreeze (fun i => (trail l r X i).2) := by
  obtain ⟨b, hb, f⟩ := h
  refine ⟨Expo.visc * p.B 929.32 + b, fun k => Growth.of_le_scalePower ?_⟩
  filter_upwards [Raw.ThrottleLaw.high k, f k, e, s] with i v w t a
  rw [scalePower_add_apply]
  exact v _ _ a _ t _ (one_le_scalePower hb i) w.1 w.2

private lemma dry_downgrade {i} {r} {x : Raw.Pond i} {y}
    (h : Raw.Fueled l r x y) (d : x.2.1 = 0) :
    y.1.1 = y.2.atOrder grade := by
  refine Breeze.ext fun t => ?_
  change y.1.1 t = (y.2 t).atOrder grade
  by_cases ht : t ∈ Ico l.start l.stop
  · rw [blend h ht, d, show (0 : Lane) t = 0 from rfl, smul_zero, add_zero]
  · rw [(h.off ht).1, (h.off ht).2.2]; rfl

private def band (X : Skyraw) (T : RepresentativeSequence ℝ) (i) := Raw.dial (X i) (T i)

private lemma band_represents [Width] {x : (Air l).X} {j X}
    (h : Represents X (soak j 1 x)) {T t} (ht : Represents T t) :
    Represents (fun i => ambient (band X T i)) ((pack 1 x).atTime t) := by
  have u := h.fst
  have s := u.snd.snd.snd
  change Hyper.mk T = t at ht
  subst t
  have ht : Represents T (Hyper.mk T) := rfl
  exact ⟨vaporReads.rep u.1 T, FrameRegistration.chartReads.rep u.2.1 T, Rep.atCad s.fst ht,
    Rep.atCad (SmTime.trace_represents s.2) ht, Rep.atCad (SmTime.trace_represents h.2.2) ht⟩

private lemma slice_represents [HarmCol] {w : Sky} (h : w.Live)
    {r : RepresentativeSequence Pod} {X : Skyraw} {T}
      (hw : Represents (fun i => ambient (band X T i)) w)
    {k} (m : Models r T k)
    {y : RepresentativeSequence Raw.Throttle}
    (hy : Ev i, Raw.Fueled l (r i) (X i) (y i))
    (ht : Ev i, T i ∈ Ico l.start l.stop) :
    MRep (fun i => (y i).1.2 (T i)) (w.g k) ∧
    ∀ {U u c}, Lens U u c →
      VRep (fun i => (y i).2 (T i) (U i)) (w.drift k 0 + c • (w.drift k u - w.drift k 0)) := by
  have a {U u} (e : VRep U u) :=
    Sky.panel_represents h hw (k := k) (fun i => Raw.podData (r i) (T i))
      e m.pos m.arm m.inv m.vel m.speed
  obtain ⟨z, g⟩ := a VRep.zero
  constructor
  · refine g.congr ?_
    filter_upwards [hy, ht] with i f t using (f.diffusion t).symm
  · intro U u c b
    have p := (a b.point).1
    refine (z.add ((p.sub z).smul b.weight)).congr ?_
    filter_upwards [hy, ht] with i f t
    exact ((f.dry t _).trans (clamp_formula ..)).symm

end Air

variable [Width] [Roster] {a : Atlas l}

namespace Seat
variable (b : Seat l)

private lemma matrix (x : Day) (t : Hyper ℝ) (w : Motor)
    (g : toMc (w.2 t) = (b.readings a x t 0).2) (u) :
    matrix w t = (b.readings a x t u).2 := by
  rw [matrix_apply, sym, g]
  simp only [readings]
  split
  · simp only [Day.panel, Sky.panel, Sky.g, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    rw [← two_smul 𝓡, inv_smul_smul₀ two_ne_zero]
  · simp

variable [HarmonicTransfer.FarApart] [Roster.Sound] [Census] [HarmCol]

private lemma observe (ha : a.Ok) {x : (Air l).X}
    (d : Door x) {X} (h : Represents X (soak b.port 1 x))
    {y : RepresentativeSequence Raw.Throttle}
    (hy : Ev i, Raw.Fueled l (b.pod a i) (X i) (y i))
    {T t} (ht : Represents T t) :
    let p := b.readings a (pack 1 x)
    MRep (fun i => (y i).1.2 (T i)) (p t 0).2 ∧
    ∀ {U u c}, Lens U u c →
      VRep (fun i => (y i).2 (T i) (U i)) (frost p t u c) := by
  have e : t ∈ l.active ↔ Ev i, T i ∈ Ico l.start l.stop :=
    (show Hyper.mk T = t from ht) ▸ Leg.mk_active l T
  dsimp only [frost]
  by_cases g : t ∈ l.active
  · simp only [readings, ite_eq_left g]
    have live : ((pack 1 x).atTime t).Live := (d.warm t g).trans_lt (by trop)
    have m := rider ha b.r (represents_reprSeq b.j) g ht
    exact slice_represents live (band_represents h ht) m hy (e.mp g)
  · simp only [readings, ite_eq_right g]
    have ht' := holds_not.mpr (e.not.mp g)
    refine ⟨MRep.zero.congr ?_, fun _ => ?_⟩
    · filter_upwards [hy, ht'] with i f s using (f.off s).2.1.symm
    · rw [sub_self, smul_zero, add_zero]
      apply VRep.zero.congr
      filter_upwards [hy, ht'] with i f s
      rw [(f.off s).2.2]; rfl

end Seat

/-- Conditions for observation: through the door, Main proxy and far field
with the all-order estimates, no near water. -/
structure Watch (x : (Air l).X) : Prop where
  door : Door x
  blue : (pack 1 x).Blue
  dry : x.2.1 = 0

variable [HarmonicTransfer.FarApart] [Roster.Sound] [Census] [HarmCol]
  [PodLaw] [Raw.ThrottleLaw]

theorem Seat.sight (b : Seat l) (ha : a.Ok) {x} (d : Watch x) :
    Sight ((motor a b.port).out x) ((spin a b.port).out x).2
      (b.readings a (pack 1 x)) := by
  have t := turns ha
  have z : (soak b.port 1 x).2.1 = 0 := by
    show cget x.2.1 _ = _
    rw [d.dry, cget_zero]
  obtain ⟨X, h, zero, air⟩ := fragrant d.blue.1 d.blue.2 z
  let y := trail l (b.pod a) X
  have s : Represents y ((spin a b.port).out x) := t.rep b.port_represents d.door h
  have f : Ev i, Raw.Fueled l (b.pod a i) (X i) (y i) := t.fuel b.ports d.door h

  have mat (t) : toMc (((motor a b.port).out x).2 t) = (b.readings a (pack 1 x) t 0).2 :=
    (Rep.atCad s.fst.snd (represents_reprSeq t)).mc.eq
      (b.observe ha d.door h f (represents_reprSeq t)).1
  refine ⟨fun t => b.matrix _ _ _ (mat t), mat, _, ?_, s.snd, s.fst.fst.congr ?_,
    fun ht => (b.observe ha d.door h f ht).2⟩
  · exact air.flat ((d.door.ok b.port).at_raw h)
      ((Atlas.sound ha).mono fun i q => q (b.ports i))
  · exact f.mono fun i g => dry_downgrade g (zero i)

end Chart

end StableCascade.CascadeTransport

end

end OAI.MathematicalPhysics.NavierStokes
