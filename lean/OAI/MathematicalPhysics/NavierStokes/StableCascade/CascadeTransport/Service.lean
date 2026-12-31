module

public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Convoy
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Blend
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Chart.Sight
import OAI.Analysis.AsymptoticField.ValuationHistory.Slice
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Travel service

Sell convoys with sharp and renewal quotes.

* Book the direct-to-Main method early (step `express`).
* After the other bookings, use all four legs and feed sign trajectories
  into wet emission. This completes the game signature and also exposes
  for verification the rigs used to realize these methods (step `fleet`).

## Prices through the drive

At rest: the gate and the renewal price. Along beams: all-order
qualification and sharp price for variations. On the deck: we can
read off the face (including variations) by differentiating the
observations themselves.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.CascadeTransport

open Analysis.AsymptoticField RegularStages CapsuleExposure ParabolicEvolution Set
open scoped FastCol FastVector

variable [Scale] [p : Params]

namespace Chart
open PacketTravel PodCad
open scoped Matrix Matrix.Norms.Elementwise

open MemoryGeometry Rotor Metric Filter
open scoped Topology

section Tools
omit p

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {f g : 𝓡 → E} {x : Dot E}

lemma again (h : Shows f x) (e : g =ᶠ[𝓝 0] f) : Shows g x :=
  ⟨e.eq_of_nhds.trans h.val, h.vel.congr_of_eventuallyEq e⟩

lemma pay (h : Shows f x) {c} (hc : 0 ≤ c)
    (b : ∀ᶠ r in 𝓝 0, ‖f r - x.val‖ ≤ ‖r‖ * c) : ‖x.vel‖ ≤ c := by
  rw [← h.vel.deriv]
  exact norm_deriv_le_of_lip' hc (b.mono fun r d => by rwa [h.val, sub_zero, mul_comm])

lemma all_order {x : Dot (Col Lane)} {f} (h : Shows f x) (b : ∀ᶠ r in 𝓝 0, Fine (f r)) :
    Fine x.val ∧ Fine x.vel := by
  rw [← h.val]
  refine ⟨b.self_of_nhds, Fine.isClosed.mem_of_tendsto h.vel.tendsto_slope_zero ?_⟩
  filter_upwards [b.filter_mono nhdsWithin_le_nhds] with r d
  rw [zero_add]; exact (d.sub b.self_of_nhds).smul _

lemma show_sym {w : Dot (Col Mat3)} {f} (h : Shows f w) :
    Shows (fun s => sym (f s)) (sym w.val, sym w.vel) := by
  let tr : AsymptoticMatrix3 →L[𝓡] AsymptoticMatrix3 :=
    (Matrix.transposeLinearEquiv ..).toLinearMap.toContinuousLinearMap
  have m := h.clm toMc.toContinuousLinearEquiv.toContinuousLinearMap
  exact (m.add (m.clm tr)).clm ((2 : 𝓡)⁻¹ • ContinuousLinearMap.id ..)

lemma show_face {w : Dot Motor} {f} (h : Shows f w) (t u) :
    Shows (fun s => (gust (f s).1 u t, matrix (f s) t)) (face w t u) := by
  simp only [face, gust_apply, matrix_apply]
  exact ((h.l.slice t).clm (peekL u)).pair (show_sym (h.r.clm (MCad.eval t)))

lemma ev_small (c : 𝓡) {w} (hw : 0 < w) :
    ∀ᶠ r : 𝓡 in 𝓝 0, ‖r * c‖ ≤ w :=
  (continuousAt_id.mul continuousAt_const).norm.eventually
    (ge_mem_nhds (by simpa))

end Tools

/-! ## At rest -/

section

variable [Width] {l : Leg} {a : Atlas l}

section Rest

variable [FrameRegistration.Rest.Law] {H J : FrameRegistration.Fields} {F : Fax.X}

lemma watch_rest (hd : Door (quiet l H J F)) (hf : Clear l F) : Watch (quiet l H J F) :=
  ⟨hd, (plain_rest _ _ _ hf).blue, congrArg Prod.fst (pour_dry ..)⟩

lemma collects : (collect l).out (quiet l H J F) = 1 := gain_rest ..

lemma door_rest (h : ‖(quiet l H J F).1‖ ≤ breezeCap) (hf : Clear l F) :
    Door (quiet l H J F) := by
  refine ⟨h, ?_, (plain_rest _ _ _ hf).warm, ?_⟩
  · rw [quiet, pour_dry, norm_zero]; positivity
  · rw [collects, sub_self, norm_zero]; positivity

lemma stop_wind (c : Stop a) (y) :
    c.wind (pack 1 (quiet l H J F)) y = wind l H F c.t y := wind_rest _ _ _ c.active _

variable [Roster] [HarmonicTransfer.FarApart] [Roster.Sound] [Census] [HarmCol]
  [PodLaw] [Raw.ThrottleLaw]

theorem activate (ha : a.Ok)
    (h : ‖(quiet l H J F).1‖ ≤ breezeCap) (hf : Clear l F)
    (aligned : a.every fun t x v => ‖wind l H F t x - v‖ ≤ alignedFee) :
    Open a (quiet l H J F) := by
  have d := door_rest h hf
  refine ⟨d, fun j => ?_⟩
  obtain ⟨b, rfl⟩ := seat j
  refine (b.sight ha (watch_rest d hf)).fit (fun t u hu => ?_)
  by_cases ht : t ∈ l.active
  · let c := b.stop a t ht
    rw [b.at_stop _ _ _ ht, b.at_stop _ _ _ ht]
    refine c.align ha (site_abroad b.r b.j) (plain_rest _ _ _ hf) (fun s hs => ?_) hu
    rw [stop_wind]
    exact aligned _ c.used _ ht s hs
  · simp [b.off _ _ _ ht, Real.exp_nonneg]

theorem renew {H' J' : FrameRegistration.Fields} {F' : Fax.X} (ha : a.Ok)
    (d : Open a (quiet l H J F)) (d' : Open a (quiet l H' J' F'))
    (hf : Clear l F) (hf' : Clear l F')
    {ε} (he : 0 ≤ ε)
    (hd : a.every fun t x _ => ‖wind l H F t x - wind l H' F' t x‖ ≤ ε)
    (j) :
    ‖(motor a j).out (quiet l H J F) - (motor a j).out (quiet l H' J' F')‖ ≤
      Real.exp (0.7 * Expo.visc) * ε := by
  obtain ⟨b, rfl⟩ := seat j
  have e : 0 ≤ Real.exp (0.7 * Expo.visc) * ε := by positivity
  have r := b.sight ha (watch_rest d.door hf)
  have s := b.sight ha (watch_rest d'.door hf')
  refine max_le_iff.mpr (r.cost s fun t u hu => ?_)
  by_cases ht : t ∈ l.active
  · let c := b.stop a t ht
    rw [b.at_stop _ _ _ ht, b.at_stop _ _ _ ht]
    obtain ⟨p, q⟩ := c.renew ha (site_abroad b.r b.j) (plain_rest H J _ hf) (plain_rest H' J' _ hf')
      (fun s hs => by
        rw [stop_wind, stop_wind]
        exact hd _ c.used _ ht s hs) hu
    exact ⟨p.trans (mul_le_mul_of_nonneg_right (by trop) he),
      (norm_eq_zero.mpr (sub_eq_zero.mpr q)).trans_le e⟩
  · simp [b.off _ _ _ ht, e]

end Rest

/-! ## Along beams -/

variable [Roster] {z : Dot (Air l).X}

/-- Blue dry base and variation, through the gate at base. -/
structure Cast (a : Atlas l) (z : Dot (Air l).X) : Prop where
  ok : Open a z.val
  blue : (pack 1 z.val).Blue
  blue' : (pack 0 z.vel).Blue
  dry : z.val.2.1 = 0
  dry' : z.vel.2.1 = 0

lemma Exposure.cast (e : Exposure a z) (g : Open a z.val) : Cast a z :=
  ⟨g, e.bright.blue, e.bright'.blue, congrArg Prod.fst e.dry, congrArg Prod.fst e.dry'⟩

namespace Cast

lemma watch (h : Cast a z) : Watch z.val := ⟨h.ok.door, h.blue, h.dry⟩

variable [HarmonicTransfer.FarApart]

lemma near (h : Cast a z) : ∀ᶠ r in 𝓝 0, Watch (beam z r) := by
  filter_upwards [(shows_beam z).lim (closedBall_mem_nhds z.val
    (show 0 < price⁻¹ by positivity))] with r d
  refine ⟨h.ok.door.move (mem_closedBall_iff_norm.mp d), ?_, ?_⟩
  · rw [beam, pack_mix]; exact h.blue.mix _ h.blue'
  · show z.val.2.1 + r • z.vel.2.1 = 0
    rw [h.dry, h.dry', smul_zero, add_zero]

lemma lit (h : Cast a z) :
    ∃ r : 𝓡, r ≠ 0 ∧ Lit l (pack 1 z.val) (r • pack 0 z.vel) :=
  lit_rescale h.blue h.ok.door.warm h.blue'

variable [Roster.Sound] [PodLaw] [Raw.ThrottleLaw]

lemma from_wet (ha : a.Ok) (g : Open a z.val) (s : BlendBoth z) :
    Cast a (CascadeTransport.dry z) := by
  have d := (turns ha).refill g (n := 0) (by rw [norm_zero]; positivity)
  exact ⟨d, ⟨s.1, s.2.2.1⟩, ⟨s.2.1, s.2.2.2⟩, rfl, rfl⟩

variable (h : Cast a z) (ha : a.Ok)
include h ha

lemma shows (j) : Shows (fun r => (motor a j).out (beam z r)) ((motor a j).run z) :=
  (shows_beam z).run ((turns ha).reg j) h.ok

variable [Census] [HarmCol]

theorem fine (j) :
    let w := (motor a j).run z
    Fine w.val.1 ∧ Fine w.vel.1 := by
  obtain ⟨b, rfl⟩ := seat j
  exact all_order (h.shows ha b.port).l (h.near.mono fun _ d => (b.sight ha d).fine)

lemma view (b : Seat l) (t) {u} (hu : u ∈ deck) :
    Shows (fun r => b.readings a (pack 1 z.val + r • pack 0 z.vel) t u)
      (face ((motor a b.port).run z) t u) := by
  refine again (show_face (h.shows ha b.port) t u) (h.near.mono fun r d => ?_)
  dsimp only
  rw [← pack_mix]
  exact ((b.sight ha d).deck_view t hu).symm

end Cast

/-! ## Sharp probe -/

namespace Exposure

variable [HarmonicTransfer.FarApart] [Roster.Sound] [Census] [HarmCol]
  (e : Exposure a z) (ha : a.Ok)

include e ha

lemma tick (b : Seat l) {r : 𝓡} (hr : ‖r * shade⁻¹‖ ≤ rad)
    (t) (u) (hu : u ∈ hold) :
    let w := b.readings a (pack 1 z.val) t u
    let v := b.readings a (pack 1 (beam z r)) t u
    ‖v.1 - w.1‖ ≤ ‖r‖ * sharpDrift ∧ ‖v.2 - w.2‖ ≤ ‖r‖ * 1 := by
  dsimp only
  by_cases ht : t ∈ l.active
  · rw [b.at_stop _ _ _ ht, b.at_stop _ _ _ ht, beam, pack_mix]
    exact (b.stop a t ht).sharp ha e.bright e.bright' e.still (site_abroad b.r b.j) hu hr
  · rw [b.off _ _ _ ht, b.off _ _ _ ht, sub_self, sub_self, norm_zero, norm_zero]
    constructor
    · unfold sharpDrift; positivity
    · positivity

variable [PodLaw] [Raw.ThrottleLaw]

theorem score (g : Open a z.val) (j) :
    let w := ((motor a j).run z).vel
    ‖w.1‖ ≤ sharpDrift ∧ ‖w.2‖ ≤ 1 := by
  obtain ⟨b, rfl⟩ := seat j
  have h := e.cast g
  have d := h.shows ha b.port
  have price := (h.near.and (ev_small _ rad_pos)).mono fun r w =>
    (b.sight ha w.1).cost (b.sight ha h.watch) (e.tick ha b w.2)
  exact ⟨pay d.l (by trop) (price.mono fun _ p => p.1),
    pay d.r zero_le_one (price.mono fun _ p => p.2)⟩

theorem bound (g : Open a z.val) (j) :
    ‖((motor a j).run z).vel‖ ≤ Real.exp (0.68 * Expo.visc) :=
  let ⟨u, v⟩ := e.score ha g j
  max_le (u.trans (by trop)) (v.trans (by trop))

end Exposure

end

/-!
## Stationary group geometry

Differentiating the wind at a fixed physical point is adequate when
the group pose and speed are stationary in the variation. Main still
moves, contributing two transport terms.
-/

section

namespace Sky

omit p
open FrameRegistration

lemma tangent {X} {X₀ : RepresentativeSequence Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] (a b : X) :
    HasRegularDerivAlongAt 0 (1 : 𝓡) (fun r => a + r • b) b :=
  ((HasRegularDerivAlongAt.const _).add (HasRegularDerivAlongAt.id.smul (.const _))).of_eq (by simp)

lemma transported (F G : AsymptoticVector3 → AsymptoticVector3) (hf : Regular F) (hg : Regular G)
    (m : Sim 𝓡) (y : AsymptoticVector3) :
    let L := dlin ident m
    HasRegularDerivAlongAt 0 (1 : 𝓡) (fun r =>
      let p := ident + r • m
      let z := unput p y
      lin p *ᵥ (F z + r • G z))
      (G y + L *ᵥ F y - jacobianWithin univ F y *ᵥ (L *ᵥ y + m.2.2)) := by
  intro L
  have d := tangent ident m
  have l := (cda_lin d).of_eq (show _ = L by rw [zero_smul, add_zero])
  have v := l.matInv (by simp [ident])
  have w : HasRegularDerivAlongAt 0 (1 : 𝓡)
    (fun r => unput (ident + r • m) y) (-(L *ᵥ y + m.2.2)) := by
    refine (v.mulVec ((HasRegularDerivAlongAt.const y).sub d.snd.snd)).of_eq ?_
    simp [ident, add_comm, Matrix.neg_mulVec]
  have f := w.after F (hf.regAt Filter.univ_mem)
  have g := w.after G (hg.regAt Filter.univ_mem)
  refine (l.mulVec (f.add (HasRegularDerivAlongAt.id.smul g))).of_eq ?_
  rw [dirDerivWithin_neg_dir]
  simp [ident, jacobianWithin_mulVec]
  abel

structure Level (x y : Sky) : Prop where
  still : x.Still
  group : y.group = 0
  speed : y.speed = 0
  reg : Regular x.emit
  reg' : Regular y.emit
  far (z) : x.far z = 0
  far' (z) : y.far z = 0

def delta (x y : Sky) (z : AsymptoticVector3) : Dot AsymptoticVector3 :=
  let L := dlin ident y.film
  (x.wide z + x.emit z,
    y.wide z + y.1.1 • x.wide z + y.emit z + L *ᵥ x.emit z -
      jacobianWithin univ x.emit z *ᵥ (L *ᵥ z + y.film.2.2))

variable {x y : Sky} (h : Level x y)
include h p

lemma rate_line (r : 𝓡) : rate (x + r • y) = 1 + r • y.1.1 := by simp [rate, h.still.pose, calm]

lemma base_wind (z) : x.wind z = (delta x y z).val := by
  simp [wind, film, rate, h.still.pose, calm, ident, h.far]
  rfl

lemma der_wind [HarmCol] (z) :
    HasRegularDerivAlongAt 0 (1 : 𝓡) (fun r => wind (x + r • y) z) (delta x y z).vel := by
  have e (r : 𝓡) : film (x + r • y) = ident + r • y.film := by simp [film, h.still.pose, calm]
  simp only [wind, rate_line h, wide_mix, far_mix, h.far, h.far', smul_zero, add_zero, e, emit_mix]
  refine (((tangent ..).smul (tangent ..)).add (transported _ _ h.reg h.reg' y.film z)).of_eq ?_
  simp [delta, Dot.vel]
  abel

lemma group_line (r : 𝓡) : group (x + r • y) = ident := by
  change x.1.2.1 + r • y.group = _
  rw [h.still.pose, h.group, smul_zero, add_zero]

lemma speed_line (r : 𝓡) : speed (x + r • y) = 0 := by
  change x.2.1 + r • y.speed = _
  rw [h.still.speed, h.speed, smul_zero, add_zero]

variable [HarmCol]

lemma show_panel {l} {a : Atlas l} (b : Stop a) (s u) :
    let z := b.P s *ᵥ u + b.y s
    let v := b.U s *ᵥ u + b.v s
    let w := delta x y z
    Shows (fun r => panel (x + r • y) (b.K s) u)
      ((b.N s *ᵥ (w.val - v), b.g s), (b.N s *ᵥ w.vel, y.1.1 • b.g s)) := by
  intro z v w
  simp only [b.cruise (group_line h _) (speed_line h _), rate_line h]
  constructor
  · rw [zero_smul, add_zero, zero_smul, add_zero, one_smul, base_wind h]
  · have q := (HasRegularDerivAlongAt.const (b.N s)).mulVec ((der_wind h z).sub (.const v))
    have g := (tangent 1 y.1.1).smul (.const (b.g s))
    rw [Matrix.zero_mulVec, zero_add, sub_zero] at q
    rw [smul_zero, add_zero] at g
    exact (q.prod g).hasDerivAt

end Sky

variable [Width] [Roster] {l : Leg} {a : Atlas l}
  [HarmonicTransfer.FarApart] [Roster.Sound] [Census] [HarmCol]
  [PodLaw] [Raw.ThrottleLaw]

theorem Exposure.face {z} (h : Exposure a z) (ha : a.Ok) (g : Open a z.val)
    {t} (ht : t ∈ l.active) (e : level z t) (b : Seat l) {u} (hu : u ∈ deck) :
    face ((motor a b.port).run z) t u = atLevel a b.room z t b.label u := by
  have d : Sky.Level ((pack 1 z.val).atTime t) ((pack 0 z.vel).atTime t) :=
    ⟨h.still.still t ht, e.1, e.2,
      h.bright.blue.1.reg _, h.bright'.blue.1.reg _,
      Day.far_null h.bright.far t, Day.far_null h.bright'.far t⟩
  let c := b.stop a t ht
  have v := (h.cast g).view ha b t hu
  have w := Sky.show_panel d c b.label u
  dsimp only at w
  rw [add_comm _ (c.y _), add_comm _ (c.v _)] at w
  refine v.eq w (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [b.at_stop _ _ _ ht, Stop.read, Day.panel, Day.mix]
  rfl

end

/-! ## Reading variations as cheap spatial jets

Work on the whole prism, including time as a parameter; uniform
spatial jet bounds and internality let us differentiate histories
in the segment parameter. The resulting profile recovers each
port's face, evaluated at its site. -/

omit p in
lemma through_dirDerivWithin {E F : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    [NormedAddCommGroup F] [NormedSpace 𝓡 F]
    {f : 𝓡 → E} {x : Dot E} {g : E → F} {S}
    (h : Shows f x) (s : S ∈ 𝓝 x.val) (d : DifferentiableAt 𝓡 g x.val) :
    Shows (fun t => g (f t)) (g x.val, dirDerivWithin S x.vel g x.val) := by
  rw [dirDerivWithin, fderivWithin_of_mem_nhds s]
  exact ⟨congrArg g h.val, d.hasFDerivAt.comp_hasDerivAt_of_eq _ h.vel h.val.symm⟩

variable [HarmonicTransfer.FarApart] {d : House}

lemma deck_hold : deck ⊆ hold := closedBall_subset_closedBall (by trop)

lemma clearance (z) (hz : z ∈ prism d) : ball z rad ⊆ prism d :=
  Subset.trans ball_subset_closedBall (space_prism z hz)

/-- Joint readings as histories, with spatial estimates slice by slice. -/
abbrev Profile (d : House) (F : Vars → MCad Panel) (B : ℝ) :=
  Slice.Good MCad.eval (prism d) rad B F

lemma Lit.profile [HarmCol] {l : Leg} {x y : Day} (h : Lit l x y)
    {e : Entry} (he : e.Ok l d) :
    ∃ F B, Profile d F B ∧ ∀ z ∈ prism d, ∀ t, F z t = rays l e d x y t z := by
  obtain ⟨F, n, p⟩ := rays_ni he h.live
  obtain ⟨B, q⟩ := h.cheap he
  refine ⟨_, B, ⟨n, fun t => (q t).1.congr (fun _ hz => p _ hz t), ?_⟩, p⟩
  exact fun t _ hz => ((q t).2 _ hz).congr (Filter.eventually_of_mem
    (space_prism.isOpen.mem_nhds hz) (fun _ hw => p _ hw t))

namespace Profile

variable {F : Vars → MCad Panel} {B : ℝ} (h : Profile d F B)
include h

lemma restrict : Woven (abroad d ×ˢ deck) (fun z => F (z, 0)) := by
  have m : MapsTo (fun z => (z, 0)) (abroad d ×ˢ deck) (prism d) :=
    fun _ hz => ⟨⟨hz.1, deck_hold hz.2⟩, zero_unit⟩
  refine ⟨h.ni.comp (NearlyInternalOn.id.prod (.const 0)) m,
    fun t => (h.reg t).comp (RegularOn.id.prod (.const 0)) m, B, fun t z hz => ?_⟩
  let L : Pane →L[𝓡] Vars := (ContinuousLinearMap.id ..).prod 0
  have j := PositiveOrderJetBound.id (x := z) (mem_closedBall_self rad_pos.le) Subset.rfl
  refine (h.jetNorm t _ (m hz)).comp (x := z) (j.clm L ?_)
  intro w hw
  simpa [L, mem_closedBall_zero_iff, Prod.norm_def] using hw

/-- Differentiate the history and restrict both along the zero-section. -/
lemma cheap (v) : Woven (abroad d ×ˢ deck) (fun z =>
    (F (z, 0)).prod (dirDerivWithin (prism d) v F (z, 0))) :=
  h.restrict.prod (restrict (h.step (fun q => MCad.norm_le q) clearance rad_pos rad_pos v))

lemma shows (c : 𝓡) (t) {z} (hz : (z, 0) ∈ prism d) :
    Shows (fun r => F (z, r * c) t)
      ((F (z, 0)).prod (dirDerivWithin (prism d) (0, c) F (z, 0)) t) := by
  rw [MCad.prod_apply]
  have d := h.first (fun q => MCad.norm_le q) clearance rad_pos rad_pos hz
  have a : Shows (fun r => (z, r * c)) ((z, 0), (0, c)) := by
    refine again (shows_beam _) (Eventually.of_forall fun r => ?_)
    exact Prod.ext (by show z = z + r • (0 : Pane); rw [smul_zero, add_zero])
      (zero_add (r * c)).symm
  exact (through_dirDerivWithin a (space_prism.isOpen.mem_nhds hz) d.diff).clm (MCad.eval t)

end Profile

variable [Width] [Roster] [Roster.Sound] [PodLaw] [Census] [HarmCol] [Raw.ThrottleLaw]
  {l : Leg} {a : Atlas l}

theorem Cast.cheap {z : Dot (Air l).X} (h : Cast a z) (ha : a.Ok)
    {k} (r : rides l k) :
    ∃ F : Pane → MCad Face, Woven (domain l k) F ∧
      ∀ j t u, u ∈ deck → face ((motor a (uport r j)).run z) t u = F (site r j, u) t := by
  -- Prism parameter includes rescaling of the direction to ensure good pose costs.
  -- Differentiate along an appropriately rescaled direction to undo that.
  obtain ⟨c, nc, lit⟩ := h.lit
  obtain ⟨F, _, p, f⟩ := lit.profile (ha _ (opens l k))
  refine ⟨_, p.cheap (0, c⁻¹), fun j t u hu => ?_⟩
  let b : Seat l := ⟨k, r, j⟩
  have hz : ((site r j, u), 0) ∈ prism (house (route l) k) :=
    ⟨⟨site_abroad .., deck_hold hu⟩, zero_unit⟩
  refine (h.view ha b t hu).eq (p.shows _ t hz) ?_
  filter_upwards [ev_small c⁻¹ zero_lt_one] with v hv
  rw [f ((site r j, u), v * c⁻¹) ⟨hz.1, mem_closedBall_zero_iff.mpr hv⟩]
  simp only [rays, mul_smul, inv_smul_smul₀ nc]
  rfl

end Chart

end StableCascade.CascadeTransport

end

/-! ## Assembly -/

namespace StableCascade.CascadeTransport

open Analysis.AsymptoticField RegularStages CapsuleExposure PacketTravel Rotor Chart Splash
open scoped FastCol

section

variable [Scale] [Params] [Width] [MemoryGeometry.Roster]

lemma tied [Wet] [HarmonicTransfer.FarApart] {a : Atlas .issue} (h : Turns a) {x y p}
    (hx : (emit (T := Tide2) (rig a) t2).Ok (x, p))
    (hy : (emit (T := Tide2) (rig a) t2).Ok (y, p)) (t : Tie x y) :
    (emit (T := Tide2) (rig a) t2).out (x, p) = (emit (T := Tide2) (rig a) t2).out (y, p) := by
  have q : (here (rig a) .sign).out (x, p) = (here (rig a) .sign).out (y, p) :=
    Prod.ext (congrArg (fun c : FrameRegistration.Feed2.X => (steam .issue).out (c, 0)) t.climate)
      (h.trip_tie hx.1.1.2.1 hy.1.1.2.1 t .sign p).2
  unfold emit cloud
  simp only [Arrow.comp, q]

public noncomputable def early [PacketTravel.Direct] : Method .toMain := book .early

/-- Carry the early construction forward to bookings of later legs. -/
public class Prior [PacketTravel.Direct] [Express] : Prop where
  fixed : Express.thru = early

variable [HarmCol] [HarmonicTransfer.FarApart] [FrameRegistration.Rest.Law]
  [Raw.ThrottleLaw] [Census] [PodLaw] [MemoryGeometry.Roster.Sound]
  {l : Leg} {a : Atlas l}

lemma torque (ha : a.Ok) : Torque a (book a) (rig a) where
  near := (turns ha).near
  roomy g j := ((turns ha).primed g j).roomy
  bound := (turns ha).bound
  sharp g s := (exposure s).bound ha g
  fine g b := (Cast.from_wet ha g b).fine ha
  cheap g b := (Cast.from_wet ha g b).cheap ha
  face g s _ ht e _ r j := (exposure s).face ha g ht e ⟨_, r, j⟩

lemma quotes (ha : a.Ok) : Tariff a (book a) where
  activate := activate ha
  renew g g' f f' _ he hd _ _ _ hw :=
    (turns ha).fresh g g' collects collects he (renew ha g g' f f' he hd) hw _
  sharp k := by
    intro x y h s
    obtain ⟨⟨u, v⟩, rfl⟩ := h
    have e := exposure s
    exact (turns ha).sharp (x := x.val) (v := x.vel) u v e.gain' (e.score ha u)

end

public theorem express [HarmCol] : WStep
    (HarmonicTransfer.FarApart FrameRegistration.Rest.Law
      Raw.ThrottleLaw Census PodLaw MemoryGeometry.Roster.Sound DirectOk)
    (Express ExpressLaw ExpressTariff : Prior) := by
  filter_upwards
  intros
  have h := Atlas.early_ok
  let e : Express := ⟨early⟩
  exact ⟨e, ⟨(turns h).fare⟩, ⟨quotes h⟩, ⟨rfl⟩⟩

public theorem fleet [HarmCol] : WStep
    (HarmonicTransfer.FarApart FrameRegistration.Rest.Law
      Raw.ThrottleLaw Census PodLaw MemoryGeometry.Roster.Sound DirectOk
      Prior Wet.Price Secure)
    (Fleet FleetLaw FleetTariff Gimbal GimbalLaw TorqueLaw : Crossing) := by
  filter_upwards
  intros
  let g : Gimbal := ⟨fun l => rig (.late l)⟩
  let f : Fleet :=
    ⟨book (.late _), book (.late _), book (.late _),
      emit (g.rig _) t0, emit (g.rig _) t1, emit (g.rig _) t2⟩
  have e (l) : method l = book (.late l) := by
    cases l <;> try rfl
    exact Prior.fixed
  have t (l) := turns (Atlas.late_ok l)
  have q (l) := quotes (Atlas.late_ok l)
  refine ⟨f, ?_, ⟨q _, q _, q _⟩, g, ⟨?_, rfl, rfl, rfl⟩, ⟨?_⟩, ⟨?_⟩⟩
  · refine ⟨(t _).fare, (t _).fare, (t _).fare, law ?_ (t _).law (t _).fare,
      law ?_ (t _).law (t _).fare, law ?_ (t _).law (t _).fare,
      fun u v b k p => ((t _).trip_tie u v b k p).1, tied (t _)⟩
    · exact .pair (Arrow.Lin.wire _).fst .zero
    · exact .pair (.pair (Arrow.Lin.wire _).fst .zero) (.pair .zero (Arrow.Lin.wire _).snd.fst)
    · exact .pair (.pair (Arrow.Lin.wire _).fst .zero) (Arrow.Lin.wire _).snd.snd
  · intro l; rw [e]; exact (t _).law
  · intro l; rw [e]; exact torque (Atlas.late_ok _)
  · intro l x x₀
    unfold Gate
    rw [e]
    exact fun h => (t _).tickets h

end StableCascade.CascadeTransport

end OAI.MathematicalPhysics.NavierStokes
