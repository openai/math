module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Chart.Prism
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonClock
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Pointwise reprise

Aligned gate at identity, tariffs at quiet poses, sharp rates
through poses – using the booking envelope, cheaply priced rays,
and interpolation. This is all **before** extending from readings
to motor coefficients.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CascadeTransport

open Analysis.AsymptoticField RegularStages CapsuleExposure ParabolicEvolution Set
open scoped FastCol FastVector FastMatrix

variable [Scale] [p : Params]

namespace Chart
open PacketTravel PodCad
open scoped Matrix Matrix.Norms.Elementwise

/-! ## Straight and sharp

Reading off the properties of the pose state on the nominal run
and on sharp probes. This is essentially unpacking the climate
payloads, with pose speed, main-only emissions and gain all treated
according to their conventions.
-/

structure Sky.Still (w : Sky) : Prop where
  pose : w.1 = calm
  speed : w.2.1 = 0

structure Day.Plain (l : Leg) (x : Day) : Prop where
  blue : x.Blue
  still (t) (ht : t ∈ l.active) : (x.atTime t).Still

/-- The part often cheap: posing data (speed too!) and ambient jet. -/
abbrev Sky.core (w : Sky) := (w.1, w.speed, w.2.2.1)

/-- Cheap on booked boxes, whether for a base day or a direction. -/
structure Day.Bright {l : Leg} (a : Atlas l) (x : Day) : Prop where
  blue : x.Blue
  far : x.far = 0
  core (t) (ht : t ∈ l.active) : ‖(x.atTime t).core‖ ≤ q
  emit : a.every fun t y _ => ‖(x.atTime t).emit y‖ ≤ q

section Zero

omit p in
lemma sim_zero (t) : sim 0 t = 0 := by simp [sim, FrameRegistration.lookChart]

omit p in
lemma sim_default (k : 𝓡) (t) : sim (defaultChart k) t = (0, k, 0) := by
  simp [sim, FrameRegistration.lookChart, defaultChart]

lemma Sky.emit_smul (r : 𝓡) (x : Sky) (y) :
    emit (r • x) y = r • x.emit y := SolX.evalLift_smul (by decide) ..

lemma paint_zero (t y) : paint (SmTime.trace (0 : Fax.X) t) y = 0 := by
  rw [map_zero, MCad.zero_apply]
  exact map_zero (SolX.evalMap (by decide : 1 ≤ 1000200) _)

lemma Day.far_null {x : Day} (h : x.far = 0) (t y) : (x.atTime t).far y = 0 := by
  change paint (SmTime.trace x.far t) y = _
  rw [h, paint_zero]

lemma Day.Plain.lit {l x} (h : Plain l x) : Lit l x 0 where
  blue := h.blue
  blue' := ⟨AmbientField.Blend.zero, AmbientField.Blend.zero⟩
  pose t ht := by rw [(h.still t ht).pose, sub_self, norm_zero]; positivity
  turn t _ := by rw [time_zero, Prod.fst_zero, norm_zero]; positivity

lemma Day.Plain.warm {l x} (h : Plain l x) : Warm l x.1 := by
  intro t ht
  have e : vapor x.1 t = calm := (h.still t ht).pose
  rw [e, sub_self, norm_zero]
  exact (Real.exp_pos _).le

end Zero

abbrev view (l : Leg) [Width] (k : 𝓡) (g : FrameRegistration.Bundle.X) (F : Fax.X) :=
  pack k (pour l g F)

section Pour
variable [Width]

lemma pour_dry (l : Leg) (g : FrameRegistration.Bundle.X)
    (F) : (pour l g F).2 = 0 := by cases l <;> rfl

variable {l : Leg} (k : 𝓡) (g : FrameRegistration.Bundle.X) {F : Fax.X}

lemma view_far : (view l k g F).far = 0 :=
  congrArg Prod.snd (pour_dry ..)

lemma view_blue (h : Clear l F) : (view l k g F).Blue := by
  refine ⟨?_, by rw [view_far]; exact AmbientField.Blend.zero⟩
  cases l
  · exact AmbientField.Blend.zero
  · exact AmbientField.Blend.zero
  · exact AmbientField.Blend.zero
  · exact h rfl

lemma view_emit (t y) : ((view l k g F).atTime t).emit y = mark l F t y := by
  cases l
  · exact paint_zero ..
  · exact paint_zero ..
  · exact paint_zero ..
  · rfl

lemma view_bright {a : Atlas l} (hf : ClearDay a F)
    (hc : ∀ t ∈ l.active, ‖((view l k g F).atTime t).core‖ ≤ q) :
    (view l k g F).Bright a := by
  refine ⟨view_blue _ _ hf.1, view_far .., hc, ?_⟩
  intro d hd t ht z hz
  rw [view_emit]
  exact hf.2 d hd t ht z hz

end Pour

section Quiet

open FrameRegistration

variable [Rest.Law] (H J : FrameRegistration.Fields)

variable [Width]

abbrev monitor (l) (H J : FrameRegistration.Fields) (F) := pack 1 (quiet l H J F)

variable (l : Leg) (F : Fax.X)

lemma gain_rest : (prepare 1 l (quiet l H J F).1).2.2.1 = 1 := by
  cases l
  · rfl
  · exact congrArg (·.2.2.1.2.2) (Rest.Law.look H J 0)
  · rfl
  · rfl

variable {l} {t : Hyper ℝ}

lemma neutral (ht : t ∈ l.active) : ((monitor l H J F).atTime t).core = (calm, 0, H t) := by
  have a := Leg.full_unit l (Ico_subset_Icc_self ht)
  have m : 0 ≤ t ∧ t < Age.last := ⟨a.1, a.2.trans_lt Age.good.one_lt_last⟩
  let x := look (rest H J) t
  let u := x.2.2.1
  let v := x.2.2.2
  let d := sim (defaultChart 1) t
  have e (ht : 0.055 ≤ t ∧ t < 0.13) : u = ((H t, 0), (ident, 0), 1) := by
    simp only [u, x, Rest.Law.look, Mask.bundle, Rest.nominal, Mask.neutral, Mask.feed,
      Mask.cut, ite_eq_left ht, ite_eq_left m]
  have ed : d = ident := sim_default ..
  cases l
  · change ((MCad.apply (0 : MCad 𝓡) t, d, d), sim 0 t, x.2.1.2) = _
    have ha : 0 ≤ t ∧ t < 0.02 := Leg.arrive_active.subset ht
    simp only [ed, MCad.zero_apply, sim_zero, x, Rest.Law.look, Mask.bundle, Rest.nominal,
      Mask.neutral, Mask.cut, ite_eq_left ha, ite_eq_left m]
  · change ((u.1.2, u.2.1.1, d), u.2.1.2, u.1.1) = _
    rw [e (Leg.toMain_active.subset ht), ed]
  · change ((u.1.2, d, d), sim 0 t, u.1.1) = _
    rw [e (Leg.sail_active.subset ht), ed, sim_zero]
  · change ((v.1.2, v.2.1.1, v.2.2), v.2.1.2, v.1.1) = _
    have ha : 0.13 ≤ t ∧ t < 1 := Leg.issue_active.subset ht
    simp only [v, x, Rest.Law.look, Mask.bundle, Rest.nominal, Mask.neutral, Mask.cut,
      ite_eq_left ha, ite_eq_left m]

lemma plain_rest (hf : Clear l F) : (monitor l H J F).Plain l :=
  ⟨view_blue _ _ hf, fun _ ht =>
    let e := neutral H J F ht
    ⟨congrArg Prod.fst e, congrArg (·.2.1) e⟩⟩

lemma wind_rest (ht : t ∈ l.active) (y) :
    ((monitor l H J F).atTime t).wind y = wind l H F t y := by
  have m : ((monitor l H J F).atTime t).emit y = mark l F t y := view_emit ..
  have f := Day.far_null (x := monitor l H J F) (view_far ..) t y
  have e := neutral H J F ht
  have hp : ((monitor l H J F).atTime t).1 = calm := congrArg Prod.fst e
  have hw : ((monitor l H J F).atTime t).2.2.1 = H t := congrArg (·.2.2) e
  simp only [Sky.wind, Sky.wide, Sky.rate, Sky.film, hp, calm, ident,
    lin_id, unput_id, Matrix.one_mulVec, f, m, hw, add_zero, one_smul, wind]

variable {a : Atlas l}

lemma bright_rest [HarmonicTransfer.FarApart] (hf : ClearDay a F) (hc : ‖H‖ ≤ q) :
    (monitor l H J F).Bright a := by
  apply view_bright _ _ hf
  intro t ht
  change ‖((monitor l H J F).atTime t).core‖ ≤ _
  rw [neutral H J F ht]
  exact max_le
    (le_trans (by simp [calm, ident, Prod.norm_def]) (show 1 ≤ q by trop))
    (max_le (by rw [norm_zero]; positivity) ((MCad.norm_apply_le ..).trans hc))

end Quiet

section Sharp

variable [Width]

lemma bright_probe {l : Leg} {a : Atlas l} {g : FrameRegistration.Bundle.X} (hg : ‖g‖ ≤ q) {F}
    (hf : ClearDay a F) :
    (view l 0 g F).Bright a ∧ ‖(prepare 0 l (pour l g F).1).2.2.1‖ ≤ q := by
  let u J := prepare 0 l (pour l g J).1
  have c : ‖u 0‖ ≤ q := by
    have z : ‖(0 : 𝓡)‖ ≤ q := by rw [norm_zero]; positivity
    refine ((prepare_lin l).le (0, (pour l g 0).1)).trans (max_le z ?_)
    cases l
    · change ‖g.2.1.2‖ ≤ _
      trop [hg]
    · change ‖g.2.2.1‖ ≤ _
      trop [hg]
    · change ‖g.2.2.1‖ ≤ _
      trop [hg]
    · exact max_le (show ‖g.2.2.2‖ ≤ q by trop [hg])
        (show ‖(0 : Fax.X)‖ ≤ q by rw [norm_zero]; positivity)
  let core f t := ((view l 0 g f).atTime t).core
  have e : core F = core 0 ∧ (u F).2.2.1 = (u 0).2.2.1 := by cases l <;> exact ⟨rfl, rfl⟩
  refine ⟨view_bright 0 g hf fun t _ => ?_, show ‖(u F).2.2.1‖ ≤ _ by rw [e.2]; trop [c]⟩
  change ‖core F t‖ ≤ _
  rw [e.1]
  have p := vaporReads.norm_le (u 0).1 t
  have s := FrameRegistration.chartReads.norm_le (u 0).2.1 t
  have w := FrameRegistration.jetReads.norm_le (u 0).2.2.2.1 t
  exact max_le (p.trans (by trop [c])) (max_le (s.trans (by trop [c])) (w.trans (by trop [c])))

variable {l : Leg} {a : Atlas l} {z : Dot (Air l).X}

/-- Expose just what is needed from a sharp probe. -/
structure Exposure (a : Atlas l) (z : Dot (Air l).X) : Prop where
  still : (pack 1 z.val).Plain l
  bright : (pack 1 z.val).Bright a
  bright' : (pack 0 z.vel).Bright a
  gain' : ‖(prepare 0 l z.vel.1).2.2.1‖ ≤ q
  dry : z.val.2 = 0
  dry' : z.vel.2 = 0

lemma exposure [FrameRegistration.Rest.Law]
    [HarmonicTransfer.FarApart] (h : Sunny a z) : Exposure a z := by
  obtain ⟨_, _, _, _, _, e, f, c, g, p, r⟩ := h
  obtain ⟨u, v⟩ := bright_probe g r
  constructor
  · rw [e]; exact plain_rest _ _ _ p.1
  · rw [e]; exact bright_rest _ _ _ p c
  · rw [f]; exact u
  · rw [f]; exact v
  · rw [e]; exact pour_dry ..
  · rw [f]; exact pour_dry ..

end Sharp

lemma Day.Blue.scale {x : Day} (h : x.Blue) (r : 𝓡) : Blue (r • x) :=
  ⟨h.1.smul _, h.2.smul _⟩

lemma Day.Bright.scale {l : Leg} {a : Atlas l} {x : Day} (h : x.Bright a) {r : 𝓡}
    (hr : ‖r‖ ≤ 1) : Bright a (r • x) where
  blue := h.blue.scale _
  far := by change r • x.far = 0; rw [h.far, smul_zero]
  core t ht := by rw [Day.time_scale]; exact um_smul_left hr (h.core t ht)
  emit d hd t ht s hs := by
    dsimp only
    rw [Day.time_scale, Sky.emit_smul]
    exact um_smul_left hr (h.emit d hd t ht s hs)

/-- Rescale the beam on sharp probes by a fixed factor. -/
abbrev shade : 𝓡 := (ratio ^ 30)⁻¹

lemma Lit.shade [HarmonicTransfer.FarApart] {l : Leg} {a : Atlas l} {x y : Day} (hx : x.Plain l)
    (hy : y.Bright a) : Lit l x (shade • y) where
  blue := hx.blue
  blue' := hy.blue.scale _
  pose := hx.lit.pose
  turn t ht := by
    rw [Day.time_scale, Prod.smul_fst, norm_smul]
    have b := (max_le_iff.mp (hy.core t ht)).1
    exact (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans (by trop)

lemma lit_rescale [HarmonicTransfer.FarApart] {l : Leg} {x y : Day} (hx : x.Blue)
    (tx : Warm l x.1) (hy : y.Blue) : ∃ r : 𝓡, r ≠ 0 ∧ Lit l x (r • y) := by
  obtain ⟨r, h, hr⟩ := NormedField.exists_norm_lt 𝓡
    (show 0 < (q ^ 20)⁻¹ / max 1 ‖y.1‖ by positivity)
  refine ⟨r, norm_pos_iff.mp h, hx, hy.scale _,
    fun t ht => (tx t ht).trans (by trop), fun t _ => ?_⟩
  rw [Day.time_scale, Prod.smul_fst, norm_smul]
  refine le_trans ?_ ((lt_div_iff₀ (by positivity)).mp hr).le
  exact mul_le_mul_of_nonneg_left ((vapor_norm y.1 t).trans (le_max_right ..)) h.le

/-! ## Point-price reprise -/

open Metric
omit [Scale] in
lemma rad_pos : 0 < rad := Real.exp_pos _

section Disc

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- Space to interpolate across balls at the prism radius. -/
def Space (S : Set X) : Prop := ∀ x ∈ S, closedBall x rad ⊆ S

variable {S : Set X}
section
omit [Scale]

lemma Space.prod {U : Set Y} (h : Space S) (h' : Space U) : Space (S ×ˢ U) := by
  intro x hx y hy
  rcases max_le_iff.mp (mem_closedBall.mp hy) with ⟨hy₁, hy₂⟩
  exact ⟨h _ hx.1 hy₁, h' _ hx.2 hy₂⟩

lemma space_disc [IsUltrametricDist X] (r) (hr : rad ≤ r) : Space (closedBall (0 : X) r) := by
  intro x hx
  rw [IsUltrametricDist.closedBall_eq_of_mem hx]
  exact closedBall_subset_closedBall hr

lemma Space.isOpen (h : Space S) : IsOpen S :=
  isOpen_iff_mem_nhds.mpr fun x hx =>
    Filter.mem_of_superset (closedBall_mem_nhds x rad_pos) (h x hx)

end

variable {X₀ Y₀ : RepresentativeSequence Type} [Model X X₀] [Model Y Y₀]
  [NormedSpace 𝓡 X] [NormedSpace 𝓡 Y] [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]
  {f : X → Y} {a b : ℝ}

lemma Space.lip (h : Space S) (r : RegularOn f S)
    (g : ∀ x ∈ S, JetBound (closedBall 0 rad) f x b)
    (p : ∀ x ∈ S, ‖f x‖ ≤ a)
    {x y} (hx : x ∈ S) (hy : ‖y - x‖ ≤ rad) :
    ‖f y - f x‖ ≤ ‖y - x‖ * (a / rad) := by
  have t : JetThick S (closedBall 0 rad) := by
    intro x hx v hv s hs
    apply h _ hx
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.le).trans (mem_closedBall_zero_iff.mp hv)
  let : IsUltrametricDist X := ModelVectorSpace.ultraDist
  exact r.lip_of_cjet h.isOpen (fun _ ht => h _ hx (segment_closedBall
    (mem_closedBall_self rad_pos.le) (mem_closedBall_iff_norm.mpr hy) ht))
    rad_pos (r.interp h.isOpen Subset.rfl t.step g p)

end Disc

variable [HarmonicTransfer.FarApart]

omit [HarmonicTransfer.FarApart] in
lemma zero_hold : (0 : AsymptoticVector3) ∈ hold := mem_closedBall_self (by trop)

omit [HarmonicTransfer.FarApart] p in
lemma zero_unit : (0 : 𝓡) ∈ unit := mem_closedBall_self zero_le_one

lemma space_domain {d : House} : Space (abroad d) :=
  fun _ hs => Subset.trans (closedBall_subset_closedBall (by trop)) (abroad_wide _ hs)

lemma space_prism {d : House} : Space (prism d) :=
  (space_domain.prod (space_disc _ (by trop))).prod (space_disc _ (by trop))

/-- A frame in the booking film. -/
structure Stop {l : Leg} (a : Atlas l) where
  d : House
  used : l.opens d
  t : Hyper ℝ
  active : t ∈ l.active

namespace Stop
variable {l} {a : Atlas l} (b : Stop a)

-- Booked quantities before pose.
abbrev e := a.entry b.d
abbrev domain := abroad b.d
abbrev K := kit b.e b.d b.t
abbrev y := b.e.pos b.t
abbrev v := b.e.vel b.t
abbrev P := b.e.arm b.d b.t
abbrev U := b.e.speed b.d b.t
abbrev N (s) := (b.P s)⁻¹

def read (x : Day) := x.panel b.e b.d b.t
def wind (x : Day) := (x.atTime b.t).wind

/-- Discrepancy before pose. -/
def error (x : Day) (s u) :=
  b.wind x (b.P s *ᵥ u + b.y s) - (b.U s *ᵥ u + b.v s)

/-- Diffusion before pose. -/
def g (s) := Sky.viscosity • (b.N s * (b.N s)ᵀ)

def slice (x y : Day) : Slice := ⟨l, b.e, b.d, b.t, x, y⟩

variable {x : Day} {s u : AsymptoticVector3}

section
omit [HarmonicTransfer.FarApart]

lemma unposed {w : Sky} (i : w.group = ident) (j : w.speed = 0) (s u) :
    w.pos (b.K s) u = b.P s *ᵥ u + b.y s ∧
    w.vel (b.K s) u = b.U s *ᵥ u + b.v s ∧
    w.inv (b.K s) = b.N s := by
  simp only [Sky.pos, Sky.vel, Sky.inv, i, j, ident, FrameRegistration.put_id,
    FrameRegistration.lin_id, FrameRegistration.dlin_zero,
    Matrix.zero_mulVec, Matrix.one_mulVec, Prod.snd_zero, zero_add, add_zero,
    inv_one, mul_one]
  exact ⟨rfl, rfl, rfl⟩

lemma cruise {w : Sky} (i : w.group = ident) (j : w.speed = 0) (s u) :
    w.panel (b.K s) u =
      (b.N s *ᵥ (w.wind (b.P s *ᵥ u + b.y s) - (b.U s *ᵥ u + b.v s)), w.rate • b.g s) := by
  obtain ⟨hp, hv, hi⟩ := b.unposed i j s u
  rw [Sky.panel, Sky.drift, Sky.g, hp, hv, hi, mul_smul]
  rfl

lemma plain (h : x.Plain l) (s u) :
    b.read x s u = (b.N s *ᵥ b.error x s u, b.g s) := by
  have k := h.still _ b.active
  show (x.atTime b.t).panel (b.K s) u = _
  rw [b.cruise _ k.speed, Sky.rate, k.pose, calm, add_zero, one_smul]
  · rfl
  · rw [Sky.group, k.pose]

lemma error_center (x s) : b.error x s 0 = b.wind x (b.y s) - b.v s := by simp [error]

omit p in
lemma full : b.t ∈ l.full := Ico_subset_Icc_self b.active

lemma slice_ok (ha : a.Ok) {z : Day} (h : Lit l x z) : (b.slice x z).Ok :=
  ⟨ha _ b.used, b.active, h⟩

end

lemma frame [HarmCol] (ha : a.Ok) (hx : x.Plain l) :
    RegularOn (fun s => b.error x s 0) b.domain ∧ ∀ s ∈ b.domain,
      JetBound (closedBall 0 rad) (fun s => b.error x s 0) s (rain x 0) := by
  let f : AsymptoticVector3 → Vars := fun s => ((s, 0), 0)
  have m : MapsTo f b.domain (b.slice x 0).space :=
    fun _ hs => ⟨⟨hs, zero_hold⟩, zero_unit⟩
  have e (s) : b.error x s 0 = (b.slice x 0).hazeVel (f s) := by
    have eq : (b.slice x 0).sky (f s) = x.atTime b.t :=
      (show x.atTime b.t + (0 : 𝓡) • Day.atTime 0 b.t = _ by rw [zero_smul, add_zero])
    obtain ⟨hp, hv, _⟩ := b.unposed (by rw [Sky.group, (hx.still _ b.active).pose])
      (hx.still _ b.active).speed s 0
    simp only [Slice.hazeVel, Slice.vel, Slice.wind, Slice.windPos, eq]
    exact congrArg₂ (· - ·) (congrArg _ hp.symm) hv.symm
  simp only [e]
  have h := b.slice_ok ha hx.lit
  refine ⟨(Slice.reg h).1.comp ((RegularOn.id.prod (.const _)).prod (.const _)) m,
    fun s hs => ?_⟩

  let L : AsymptoticVector3 →L[𝓡] Vars := ((ContinuousLinearMap.id ..).prod 0).prod 0
  refine (Slice.haze_jet h (m hs)).comp ((PositiveOrderJetBound.id
    (mem_closedBall_self rad_pos.le) Subset.rfl).clm L ?_)
  intro v hv
  simpa [L, mem_closedBall_zero_iff, Prod.norm_def] using hv

variable (ha : a.Ok) (hs : s ∈ b.domain)

/-! ## First-order change of basis -/

include ha hs
section
omit [HarmonicTransfer.FarApart]

lemma det : IsUnit (b.P s).det :=
  isUnit_iff_ne_zero.mpr (PodCad.det (ha _ b.used) hs b.full)

lemma carry :
    b.U s * (b.N s * jacobianWithin univ b.y s) = jacobianWithin univ b.v s := by
  -- The booked arm is the differential after *the same*
  -- linear booking change used for its speed.
  let B := pitch • (slope b.d)⁻¹
  have f : jacobianWithin univ b.y s * B = b.P s := mul_smul_comm ..
  have g : jacobianWithin univ b.v s * B = b.U s := mul_smul_comm ..
  have h : b.N s * jacobianWithin univ b.y s * B = 1 := by
    rw [mul_assoc, f]
    exact Matrix.nonsing_inv_mul _ (b.det ha hs)
  rw [← g, mul_assoc, mul_eq_one_comm.mp h, mul_one]

lemma ride_linear (v) :
    b.U s *ᵥ (b.N s *ᵥ dirDerivWithin univ v b.y s) = dirDerivWithin univ v b.v s := by
  rw [← jacobianWithin_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc,
    b.carry ha hs, jacobianWithin_mulVec]

end

/-! ## Second order, using re-registration at image points -/

lemma torque : ‖b.N s‖ ≤ torqueFee :=
  let h := (ha _ b.used).jet_inv b.full hs
  h.norm.trans (by rw [torqueFee, norm_cpowN])

abbrev roam : ℝ := q ^ 6 * ‖pitch‖

/-- Re-register the off-center cabin point as a booked center, still
on the enlarged booking box. -/
lemma settle (hu : u ∈ hold) :
    ∃ s' ∈ b.domain, b.y s' - b.y s = b.P s *ᵥ u ∧ ‖s' - s‖ ≤ roam := by
  have f := ha _ b.used
  have p : ‖b.P s *ᵥ u‖ ≤ q ^ 4 * ‖pitch‖ := by
    refine (norm_mulVec_le ..).trans ?_
    have h : ‖b.P s‖ ≤ _ := (f.jet_arm b.full hs).norm
    trop [h, mem_closedBall_zero_iff.mp hu]
  have m : b.P s *ᵥ u + b.y s ∈ closedBall (b.y s) (‖ratio‖⁻¹ ^ 5) := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_right]
    exact p.trans (by trop)
  obtain ⟨s', hs', g⟩ := f.image b.full hs m
  have e := sub_eq_iff_eq_add.mpr g
  refine ⟨_, hs', e, (f.co b.full hs' hs).trans ?_⟩
  erw [e]
  trop [p]

abbrev square := roam * (toll / toll⁻¹ / toll⁻¹) * roam
abbrev glint := Real.exp (-1.25 * Expo.visc)

omit ha in
lemma approx {s'} (h : ‖s' - s‖ ≤ roam)
    {v : AsymptoticVector3 → AsymptoticVector3} (hv : RegularOn v b.domain)
    (j : ∀ s ∈ b.domain, JetBound (closedBall 0 toll⁻¹) v s toll) :
    ‖v s' - v s - dirDerivWithin univ (s' - s) v s‖ ≤ square :=
  let d := space_domain s hs
  (hv.approx_closedBall space_domain.isOpen j (by positivity)
    (Subset.trans (closedBall_subset_closedBall (by trop)) d)
    (mem_closedBall_self ((norm_nonneg _).trans h)) (mem_closedBall_iff_norm.mpr h)).trans
      (mul_le_mul_of_nonneg_left h (by unfold roam; positivity))

lemma match_vel {s'} (e : b.y s' - b.y s = b.P s *ᵥ u) (h : ‖s' - s‖ ≤ roam) :
    ‖b.v s' - b.v s - b.U s *ᵥ u‖ ≤ glint := by
  have f := ha _ b.used
  have y := b.approx hs h (v := b.y) (f.reg_pos b.full) (f.jet _ b.full)
  have v := b.approx hs h (v := b.v) (f.reg_vel b.active) (f.jet_vel _ b.active)
  have n := b.torque ha hs
  have p : ‖b.U s‖ ≤ _ := (f.jet_speed b.active hs).norm
  -- δ is second-order. Open it up in two ways: use the re-registration
  -- identity, and transport the linear term through U N.
  let δ := b.y s' - b.y s - dirDerivWithin univ (s' - s) b.y s
  have w : ‖b.U s *ᵥ (b.N s *ᵥ δ)‖ ≤ glint := by
    trop [norm_mulVec_le (b.U s) (b.N s *ᵥ δ), norm_mulVec_le (b.N s) δ, y, n, p]

  have inv : b.N s * b.P s = 1 := Matrix.nonsing_inv_mul _ (b.det ha hs)
  unfold δ at w
  rw [Matrix.mulVec_sub, e, Matrix.mulVec_mulVec (v := u), inv, Matrix.one_mulVec,
    Matrix.mulVec_sub, b.ride_linear ha hs] at w
  exact um_trans' (v.trans (by trop)) w

/-- Compare poses at rest using only booked-box sup prices. -/
theorem renew {x z : Day} (hx : x.Plain l) (hz : z.Plain l)
    {ε} (h : ∀ s ∈ b.domain, ‖b.wind x (b.y s) - b.wind z (b.y s)‖ ≤ ε)
    (hu : u ∈ hold) :
    ‖(b.read x s u).1 - (b.read z s u).1‖ ≤ torqueFee * ε ∧
      (b.read x s u).2 = (b.read z s u).2 := by
  obtain ⟨s', hs', e, _⟩ := b.settle ha hs hu
  rw [b.plain hx, b.plain hz]
  refine ⟨?_, rfl⟩
  simp only [← Matrix.mulVec_sub, error, sub_sub_sub_cancel_right, ← sub_eq_iff_eq_add.mp e]
  exact (norm_mulVec_le ..).trans (mul_le_mul (b.torque ha hs) (h _ hs')
    (norm_nonneg _) (by unfold torqueFee; positivity))

/-! ## Alignment, including oscillation of drift

Oscillation uses both kinds of cheap movement. In the affine cabin,
compare error at each point with error at the re-registration (same
ambient point!). And *on* the bookings, the center error has cheap
slope at the full alignment price, by interpolation.
-/

variable [HarmCol] (hx : x.Plain l)
  (aligned : ∀ s ∈ b.domain, ‖b.wind x (b.y s) - b.v s‖ ≤ alignedFee)
include hx aligned

lemma osc_error (hu : u ∈ hold) : ‖b.error x s u - b.error x s 0‖ ≤ glint := by
  obtain ⟨s', _, e, r⟩ := b.settle ha hs hu
  have w : ‖b.error x s' 0 - b.error x s 0‖ ≤ glint := by
    obtain ⟨f, j⟩ := b.frame ha hx
    refine (space_domain.lip f j ?_ hs (r.trans (by trop)) (a := alignedFee)).trans (by trop [r])
    exact fun _ hs => by rw [error_center]; exact aligned _ hs

  refine um_trans ?_ w
  rw [error_center, error, ← sub_eq_iff_eq_add.mp e, sub_sub_sub_cancel_left, add_comm, ← sub_sub]
  exact b.match_vel ha hs e r

abbrev idling := Real.exp (Expo.visc * (-0.26))
abbrev murmur := Real.exp (Expo.visc * (-0.51))

theorem align (hu : u ∈ hold) :
    ‖(b.read x s 0).1‖ ≤ idling ∧
    ‖(b.read x s u).1 - (b.read x s 0).1‖ ≤ murmur := by
  have t := b.torque ha hs
  simp only [b.plain hx]
  constructor
  · rw [b.error_center]
    refine (norm_mulVec_le ..).trans ?_
    trop [t, aligned _ hs]
  · simp only [← Matrix.mulVec_sub]
    refine (norm_mulVec_le ..).trans ?_
    trop [t, b.osc_error ha hs hx aligned hu]

end Stop

/-! ## Sharp rates

Rooms on sharp probes have good zero-order prices on the original
geometry. To use that even for pose rates, and pose perturbations
taking probes *off* their references, use the geometric coverage on a
whole segment and reprice the prism.
-/

abbrev gustPrice := q ^ 2
abbrev sharpDrift := q ^ 500 / Real.exp pitchExp

namespace Stop

variable [HarmCol] {l} {a : Atlas l} {x z : Day}
    (b : Stop a) (ha : a.Ok) (h : Lit l x z)
    (hx : x.Bright a) (hz : z.Bright a)

omit [HarmonicTransfer.FarApart] [HarmCol] in
lemma bright_emit (hx : x.Bright a) {v} (hv : v ∈ b.y '' b.domain) :
    ‖(x.atTime b.t).emit v‖ ≤ q :=
  let ⟨_, hs, e⟩ := hv
  e ▸ hx.emit _ b.used _ b.active _ hs

include ha h hx hz

lemma cap_drift (r) (hr : r ∈ prism b.d) :
    ‖(b.slice x z).drift r‖ ≤ torqueFee * gustPrice := by
  let s := b.slice x z
  have ok := b.slice_ok ha h
  have d : s.Stage r := Slice.stage ok hr
  have c := ok.covered d.mem
  have hx' := max_le_iff.mp (max_le_iff.mp (hx.core _ b.active)).2
  have hz' := max_le_iff.mp (max_le_iff.mp (hz.core _ b.active)).2
  have p := ((x.atTime b.t).wide_jet c).norm.trans hx'.2
  have j := ((z.atTime b.t).wide_jet c).norm.trans hz'.2
  have e := b.bright_emit hx d.mem'
  have f := b.bright_emit hz d.mem'
  have n := mem_closedBall_zero_iff.mp hr.2

  have w : ‖s.wind r‖ ≤ q := by
    change ‖Sky.wind (x.atTime b.t + _ • z.atTime b.t) _‖ ≤ _
    rw [Sky.wind, Sky.far_mix, Day.far_null hx.far, Day.far_null hz.far,
      smul_zero, add_zero, add_zero, Sky.emit_mix, Sky.wide_mix]
    refine um_add (um_smul_left d.rate.norm (um_add p (um_smul_left n j))) ?_
    exact (norm_mulVec_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (FrameRegistration.cjet_lin d.film).norm).trans (um_add e (um_smul_left n f)))

  have sp : s.rush ≤ q := max_le (by trop) (max_le hx'.1 hz'.1)
  refine (norm_mulVec_le ..).trans (mul_le_mul d.inv.norm ?_ (norm_nonneg _) d.inv.nonneg)
  change ‖s.wind r - s.vel r‖ ≤ _
  trop [d.motion.norm, w, sp]

omit h in
theorem sharp (rest : x.Plain l) {s} (hs : s ∈ b.domain) {u} (hu : u ∈ hold)
    {r : 𝓡} (hr : ‖r * shade⁻¹‖ ≤ rad) :
    let p := b.read x s u
    let p' := b.read (x + r • z) s u
    ‖p'.1 - p.1‖ ≤ ‖r‖ * sharpDrift ∧ ‖p'.2 - p.2‖ ≤ ‖r‖ * 1 := by
  let y := shade • z
  have hy := hz.scale (r := shade) (by trop)
  have h : Lit l x y := Lit.shade rest hz
  let m := b.slice x y
  have ok : m.Ok := b.slice_ok ha h
  have e (w : 𝓡) : b.read (x + w • y) s u = (m.drift ((s, u), w), m.g ((s, u), w)) :=
    panel_mix m ((s, u), w)
  have f := e 0
  rw [zero_smul, add_zero] at f
  have n : shade ≠ 0 := norm_pos_iff.mp (by trop)
  have g : (r * shade⁻¹) • y = r • z := by
    rw [mul_smul, show y = shade • z from rfl, inv_smul_smul₀ n]
  simp only [← g, e, f]
  have d : Space m.space := space_prism
  have w : ((s, u), 0) ∈ m.space := ⟨⟨hs, hu⟩, zero_unit⟩
  have eq (c : 𝓡) : ‖((s, u), c) - ((s, u), 0)‖ = ‖c‖ := by simp [Prod.norm_def]

  obtain ⟨_, i, j⟩ := Slice.reg ok
  constructor
  · refine (d.lip i (fun _ h => Slice.drift_jet ok h) (b.cap_drift ha h hx hy) w
      ((eq _).trans_le hr)).trans ?_
    rw [eq, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by trop) (norm_nonneg _)
  · refine (d.lip j (fun _ h => Slice.viscosity ok h)
      (fun _ hz => (Slice.viscosity ok hz).norm) w ((eq _).trans_le hr)).trans ?_
    rw [eq, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by trop) (norm_nonneg _)

end Stop
end Chart

end StableCascade.CascadeTransport

end

end OAI.MathematicalPhysics.NavierStokes
