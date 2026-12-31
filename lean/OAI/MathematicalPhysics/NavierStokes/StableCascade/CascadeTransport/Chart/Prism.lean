module

public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.CoordinateAndHistoryLemmas
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Point
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.RidingAtPoseIdentity
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Raw.CoefficientOperator
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.SpatialPortEstimates
import OAI.Analysis.AsymptoticField.Offset
import OAI.Analysis.AsymptoticField.Tropical.NormRules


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

/-- A uniform format omitting the landing gain. -/
abbrev Day := Steam.X × FrameRegistration.Chart.X × FrameRegistration.Fields × Fax.X × Fax.X

def pack (k : 𝓡) {l : Leg} [Width] (x : (Air l).X) : Day :=
  let f := prepare k l x.1
  (f.1, f.2.1, f.2.2.2.1, f.2.2.2.2, x.2.2)

abbrev Cloud := DCol Raw.Message

/-- One slice of weather data. No landing gain or local water. -/
abbrev Sky := Vapor 𝓡 × Sim 𝓡 × FrameRegistration.FieldsAt × Cloud × Cloud

namespace Day

variable (d : Day)

abbrev main := d.2.2.2.1
abbrev far := d.2.2.2.2

def Blue : Prop := AmbientField.Blend d.main ∧ AmbientField.Blend d.far

def atTime (t : Hyper ℝ) : Sky :=
  (vapor d.1 t, sim d.2.1 t, d.2.2.1 t, SmTime.trace d.main t, SmTime.trace d.far t)

end Day

/-- Drift (before cutoff) and diffusion. -/
abbrev Panel := AsymptoticVector3 × AsymptoticMatrix3

def paint (c : Cloud) := SolX.evalLift c

namespace Sky

variable (w : Sky)

abbrev rate := 1 + w.1.1
abbrev group := w.1.2.1
abbrev film := w.1.2.2
abbrev speed := w.2.1
abbrev wide := FrameRegistration.evalWide w.2.2.1
abbrev emit := paint w.2.2.2.1
abbrev far := paint w.2.2.2.2

def wind (y : AsymptoticVector3) : AsymptoticVector3 :=
  w.rate • (w.wide y + w.far y) + FrameRegistration.lin w.film *ᵥ w.emit
    (FrameRegistration.unput w.film y)

def base (k : Kit) (u : AsymptoticVector3) := k.1.2.1 *ᵥ u + k.1.1
def baseVel (k : Kit) (u : AsymptoticVector3) := k.2.2 *ᵥ u + k.2.1

variable (k : Kit)

def pos (u : AsymptoticVector3) := FrameRegistration.put w.group (base k u)
def vel (u : AsymptoticVector3) :=
  FrameRegistration.dlin w.group w.speed *ᵥ base k u +
    FrameRegistration.lin w.group *ᵥ baseVel k u + w.speed.2.2

def inv := k.1.2.2 * (FrameRegistration.lin w.group)⁻¹
def drift (u : AsymptoticVector3) := w.inv k *ᵥ (w.wind (w.pos k u) - w.vel k u)

abbrev viscosity : 𝓡 := cpowN (-2 * Expo.visc)
def g := (w.rate * viscosity) • (w.inv k * (w.inv k)ᵀ)

def panel (u : AsymptoticVector3) : Panel := (w.drift k u, w.g k)

def Live : Prop := ‖w.1 - calm‖ < 1

end Sky

def Day.panel (d : Day) (e : Entry) (h : House)
    (t : Hyper ℝ) (s u : AsymptoticVector3) : Panel :=
  (d.atTime t).panel (kit e h t s) u

section Linear

variable {x : Day}

lemma Day.Blue.mix (h : x.Blue) (r : 𝓡) {y : Day} (g : y.Blue) : Day.Blue (x + r • y) :=
  ⟨h.1.add (g.1.smul _), h.2.add (g.2.smul _)⟩

def dayEval (t : Hyper ℝ) : Day →L[𝓡] Sky :=
  let c : Fax.X →L[𝓡] Cloud := (MCad.eval t).comp SmTime.trace
  (vaporReads.lin t).prodMap ((FrameRegistration.chartReads.lin t).prodMap
    ((MCad.eval t).prodMap (c.prodMap c)))

lemma Day.time_zero (t) : atTime 0 t = 0 := map_zero (dayEval t)

lemma Day.time_scale (r : 𝓡) (x : Day) (t) : atTime (r • x) t = r • x.atTime t :=
  map_smul (dayEval t) _ _

lemma Day.mix (x y : Day) (r : 𝓡) (t) :
    Day.atTime (x + r • y) t = x.atTime t + r • y.atTime t := by
  rw [← time_scale]
  exact map_add (dayEval t) _ _

lemma pack_mix {l : Leg} [Width] (x y : (Air l).X) (r : 𝓡) :
    pack 1 (x + r • y) = pack 1 x + r • pack 0 y := by
  have eq : prepare 1 l (x + r • y).1 = prepare 1 l x.1 + r • prepare 0 l y.1 := by
    let f : 𝓡 × (Climate l).X → Forecast.X := fun x => prepare x.1 l x.2
    have h : Arrow.Lin (VS.r ×ₚ Climate l) Forecast f 1 := prepare_lin l
    change f (1, _) = f (1, x.1) + r • f (0, y.1)
    rw [← h.smul, ← h.add]
    exact congrArg f (Prod.ext (by change 1 = 1 + r * 0; simp) rfl)
  rw [pack, eq]
  rfl

end Linear

/-! ## Slice representatives -/

def ambient {i : ℕ} (d : Raw.Dial i) :=
  (d.fog, d.speed, d.wide, d.proxy, d.far)

namespace Sky

omit p in
lemma sim_det {x : Sim 𝓡} (h : ‖x - ident‖ < 1) : (FrameRegistration.lin x).det ≠ 0 := by
  rw [FrameRegistration.lin_det]; exact pow_ne_zero _ (FrameRegistration.len_near h)

lemma Live.group {w : Sky} (h : w.Live) : ‖w.group - ident‖ < 1 :=
  (max_lt_iff.mp (max_lt_iff.mp h).2).1

lemma Live.film {w : Sky} (h : w.Live) : ‖w.film - ident‖ < 1 :=
  (max_lt_iff.mp (max_lt_iff.mp h).2).2

variable {w : Sky} {D : ∀ i, Raw.Dial i}
variable (h : w.Live) (hw : Represents (fun i => ambient (D i)) w)
include h hw

lemma wind_represents [HarmCol] {y Y} (hy : VRep Y y) :
    VRep (fun i => (D i).wind (Y i)) (w.wind y) := by
  have f := hw.fst.snd.snd
  have g := FrameRegistration.represents_unput f hy (FrameRegistration.len_near h.film)
  have pp := SolX.evalLift_represents (by decide) hw.snd.snd.snd.fst g
  have a := SolX.evalLift_represents (by decide) hw.snd.snd.snd.snd hy
  have r : Represents PhysicalCascade.rc HarmonicTransfer.Rc := represents_cpowN _
  have e := hy.smul (r.inv (cpowN_pos _).ne')
  have b : VRep (fun i => VJet.eval (D i).wide ((PhysicalCascade.rc i)⁻¹ • Y i)) (w.wide y) :=
    VJet.represents_ceval hw.snd.snd.fst e
  exact ((b.add a).smul (Represents.one.add hw.fst.fst)).add
    ((FrameRegistration.represents_lin f).apply pp)

lemma panel_represents [HarmCol] (r : RepresentativeSequence Raw.PodData)
    {k : Kit} {U u} (hu : VRep U u)
    (pos : VRep (fun i => (r i).center) k.1.1)
    (arm : MRep (fun i => (r i).arm) k.1.2.1)
    (inv : MRep (fun i => (r i).inverse) k.1.2.2)
    (vel : VRep (fun i => (r i).velocity) k.2.1)
    (speed : MRep (fun i => (r i).speed) k.2.2) :
    VRep (fun i => (D i).drift (r i) (U i)) (w.drift k u) ∧
    MRep (fun i => (D i).diffusivity (r i)) (w.g k) := by
  have p := hw.fst.snd.fst
  have s := hw.snd.fst
  have z : VRep (fun i => WithLp.toLp 2 (D i).speed.2.2) w.speed.2.2 := s.snd.snd
  have g := FrameRegistration.represents_lin p
  have j := inv.comp (g.inverse (sim_det h.group))
  have b := (arm.apply hu).add pos
  have c := (speed.apply hu).add vel
  have v := (((FrameRegistration.represents_dlin p s).apply b).add (g.apply c)).add z
  have a : Represents (fun i => (scalePower Expo.visc i ^ 2)⁻¹) viscosity := by
    rw [viscosity, neg_mul, two_mul, cpowN_neg, cpowN_add, ← pow_two]
    exact ((represents_cpowN _).pow 2).inv (pow_ne_zero _ (cpowN_pos _).ne')
  exact ⟨j.apply ((wind_represents h hw (FrameRegistration.represents_put p b)).sub v),
    (j.comp j.transp).smul ((Represents.one.add hw.fst.fst).mul a)⟩

omit h hw in
lemma panel_ni [HarmCol] :
    NearlyInternalOn (fun z : Sky × Kit × AsymptoticVector3 => z.1.panel z.2.1 z.2.2)
      {z | z.1.Live} := by
  refine ⟨fun i (a, b, c) =>
    let d : Raw.Dial i := ((a.1, a.2.1, a.2.2.1), a.2.2.2.2, a.2.2.2.1, 0)
    let v : _ → R3 := WithLp.toLp 2
    let r : Raw.PodData :=
      ((matEquiv b.1.2.1, v b.1.1), (matEquiv b.2.2, v b.2.1), matEquiv b.1.2.2)
    ((d.drift r (v c)).ofLp, matEquiv.symm (d.diffusivity r)), ?_⟩
  intro Z z hz e
  have m := e.snd.fst
  refine panel_represents hz ?_ _ ?_ ?_ ?_ ?_ ?_ ?_
  · exact e.fst
  · exact e.snd.snd
  · exact m.fst.fst
  · simp only [MRep, Raw.PodData.arm, LinearEquiv.symm_apply_apply]; exact m.fst.snd.fst
  · simp only [MRep, Raw.PodData.inverse, LinearEquiv.symm_apply_apply]; exact m.fst.snd.snd
  · exact m.snd.fst
  · simp only [MRep, Raw.PodData.speed, LinearEquiv.symm_apply_apply]; exact m.snd.snd

end Sky

/-! ## Panel histories -/

section Memory

variable {X Y Z : Type} {X₀ Y₀ Z₀ : RepresentativeSequence Type}
  [Model X X₀] [Model Y Y₀] [Model Z Z₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [∀ i, NormedAddCommGroup (X₀ i)]
  [∀ i, NormedSpace ℝ (X₀ i)] [ModelNorm X X₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [∀ i, NormedAddCommGroup (Y₀ i)]
  [∀ i, NormedSpace ℝ (Y₀ i)] [ModelNorm Y Y₀]

omit p

/-- NI of whole histories, not just individual snapshots. -/
def Recording (S : Set Z) (u : Set (Hyper ℝ)) (f : Z → Hyper ℝ → X) : Prop :=
  ∃ F : Z → MCad X, NearlyInternalOn F S ∧ ∀ z ∈ S, ∀ t ∈ u, F z t = f z t

namespace Recording

variable {S : Set Z} {u : Set (Hyper ℝ)} {f : Z → Hyper ℝ → X}

lemma static {x} (h : NearlyInternalOn x S) : Recording S u (fun z _ => x z : Z → Hyper ℝ → X) :=
  ⟨_, MCad.ni_const.after h, fun _ _ _ _ => MCad.const_apply ..⟩

omit [NormedSpace 𝓡 X] [∀ i, NormedSpace ℝ (X₀ i)] [ModelNorm X X₀] in
lemma clip (x : MCad X) : Recording S u (fun _ t => x t) :=
  ⟨_, NearlyInternalOn.const x, fun _ _ _ _ => rfl⟩

lemma pair {g : Z → Hyper ℝ → Y} (h : Recording S u f) (k : Recording S u g) :
    Recording S u (fun z t => (f z t, g z t)) := by
  obtain ⟨_, h, hf⟩ := h
  obtain ⟨_, k, hg⟩ := k
  exact ⟨_, MCad.ni_prod.after (h.prod k), fun z hz t ht => by simp [hf z hz t ht, hg z hz t ht]⟩

lemma mix {g : Z → Hyper ℝ → X} (h : Recording S u f) (k : Recording S u g)
    {r : Z → 𝓡} (n : NearlyInternalOn r S) : Recording S u (fun z t => f z t + r z • g z t) := by
  obtain ⟨_, h, hf⟩ := h
  obtain ⟨_, k, hg⟩ := k
  exact ⟨_, h.add (n.smul k), fun z hz t ht => by simp [hf z hz t ht, hg z hz t ht]⟩

/-- Reading on a half-open segment by an NI operation. For safety pad the
argument with a known good value before going through the operation. -/
lemma capture {a b : Hyper ℝ} (h : Recording S (Ico a b) f)
    {D : Set X} {p : X → Y} (g : NearlyInternalOn p D) (hne : D.Nonempty)
    (e : ∀ z ∈ S, ∀ t ∈ Ico a b, f z t ∈ D) :
    ∃ y : Z → MCad Y, NearlyInternalOn y S ∧
      ∀ z ∈ S, ∀ t, y z t = if t ∈ Ico a b then p (f z t) else 0 := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨x, h, hx⟩ := h
  let m z := MCad.segment a b (x z - MCad.const c) + MCad.const c
  have d z (hz : z ∈ S) t : m z t ∈ D := by
    by_cases ht : t ∈ Ico a b <;> simp [m, ht, hx z hz, e z hz, hc]
  have n := (MCad.niOn_post g).comp (f := m)
    ((NearlyInternalOn.segment (h.sub (.const _)) (.const _) (.const _)).add (.const _))
    (fun _ hz => d _ hz)
  refine ⟨_, NearlyInternalOn.segment n (.const a) (.const b), fun z hz t => ?_⟩
  rw [MCad.segment_apply, MCad.post_apply_of_mem g (d _ hz)]
  by_cases ht : t ∈ Ico a b <;> simp [ht, m, hx z hz]

lemma picture (x : FrameRegistration.Chart.X) : Recording S u (fun _ => sim x) :=
  (clip x.1).pair ((clip x.2.1).pair (clip x.2.2))

include p in
lemma day (x : Day) : Recording S u (fun _ => x.atTime) :=
  ((clip x.1.1).pair ((picture x.1.2.1).pair (picture x.1.2.2))).pair
    ((picture x.2.1).pair ((clip x.2.2.1).pair
      ((clip (SmTime.trace x.main)).pair (clip (SmTime.trace x.far)))))

end Recording
end Memory

open Metric

abbrev hold : Set AsymptoticVector3 := closedBall 0 q
abbrev unit : Set 𝓡 := closedBall 0 1

abbrev Vars := (AsymptoticVector3 × AsymptoticVector3) × 𝓡
abbrev prism (h : House) : Set Vars := (abroad h ×ˢ hold) ×ˢ unit

/-- Joint chart of panels: booking coordinate, cell coordinate and line parameter. -/
def rays (l : Leg) (e : Entry) (h : House) (x y : Day) (t : Hyper ℝ) (z : Vars) : Panel :=
  if t ∈ l.active then Day.panel (x + z.2 • y) e h t z.1.1 z.1.2 else 0

lemma rays_ni [HarmCol] {l : Leg} {e : Entry} {h : House} (he : e.Ok l h)
    {x y : Day} (live : ∀ t ∈ l.active, ∀ r ∈ unit, Sky.Live (x.atTime t + r • y.atTime t)) :
    ∃ F : Vars → MCad Panel, NearlyInternalOn F (prism h) ∧
      ∀ z ∈ prism h, ∀ t, F z t = rays l e h x y t z := by
  obtain ⟨K, n, g⟩ := history he
  have i := NearlyInternalOn.id (S := prism h)
  have a : Recording (prism h) l.active (fun z t => Day.atTime (x + z.2 • y) t) := by
    simp only [Day.mix]
    exact (Recording.day x).mix (Recording.day y) i.snd
  have b : Recording (prism h) l.active (fun z t => kit e h t z.1.1) :=
    ⟨_, n.comp i.fst.fst (fun _ hz => hz.1.1), fun _ hz _ ht =>
      (g _ hz.1.1 _).trans (ite_eq_left ht)⟩
  exact (a.pair (b.pair (.static i.fst.snd))).capture Sky.panel_ni
    ⟨((calm, 0), 0), by change ‖(calm : Vapor 𝓡) - calm‖ < _; simp⟩
    (fun z hz t ht => by simp [Day.mix]; exact live t ht _ hz.2)

/-! ## Pricing -/

abbrev rad : ℝ := Real.exp (-p.B 998)
abbrev bench : ℝ := berth⁻¹
abbrev torqueFee : ℝ := q ^ 3 / ‖pitch‖

abbrev haze : ℝ := Real.exp (-p.B 500)
abbrev viscosityFee : ℝ := Real.exp (-0.60 * Expo.visc)

/-- We look at a segment, with the direction made small in pose.
No condition on pose speeds! -/
structure Lit (l : Leg) (x y : Day) : Prop where
  blue : x.Blue
  blue' : y.Blue
  pose (t) (ht : t ∈ l.active) : ‖(x.atTime t).1 - calm‖ ≤ (q ^ 20)⁻¹
  turn (t) (ht : t ∈ l.active) : ‖(y.atTime t).1‖ ≤ (q ^ 20)⁻¹

abbrev speeds (x y : Day) := max 1 (max ‖x.2.1‖ ‖y.2.1‖)
abbrev readings (x y : Day) := max ‖x‖ ‖y‖
abbrev rain (x y : Day) := max (readings x y) (speeds x y * toll)

structure Slice where
  l : Leg
  e : Entry
  h : House
  t : Hyper ℝ
  x : Day
  y : Day

namespace Slice

variable (s : Slice)

structure Ok : Prop where
  entry : s.e.Ok s.l s.h
  active : s.t ∈ s.l.active
  lit : Lit s.l s.x s.y

abbrev space := prism s.h

abbrev x₀ := s.x.atTime s.t
abbrev y₀ := s.y.atTime s.t
abbrev rush := max 1 (max ‖s.x₀.speed‖ ‖s.y₀.speed‖)

abbrev sky (z : Vars) := s.x₀ + z.2 • s.y₀

abbrev drum (z : Vars) := kit s.e s.h s.t z.1.1
abbrev base (z) := Sky.base (s.drum z) z.1.2
abbrev windPos (z) := (s.sky z).pos (s.drum z) z.1.2

abbrev filmPos (z) := FrameRegistration.unput (s.sky z).film (s.windPos z)
abbrev vel (z) := (s.sky z).vel (s.drum z) z.1.2
abbrev wind (z) := (s.sky z).wind (s.windPos z)
abbrev hazeVel (z) := s.wind z - s.vel z
abbrev inv (z) := (s.sky z).inv (s.drum z)
abbrev drift (z) := s.inv z *ᵥ s.hazeVel z
abbrev g (z) := (s.sky z).g (s.drum z)

end Slice

section Sky

open FrameRegistration

variable {x y : Sky}

lemma Lit.near [HarmonicTransfer.FarApart] {l x y} (h : Lit l x y) (t) (ht : t ∈ l.active)
    (r) (hr : r ∈ unit) :
    ‖(x.atTime t + r • y.atTime t).1 - calm‖ ≤ (q ^ 20)⁻¹ := by
  let : IsUltrametricDist (Vapor 𝓡) := ModelVectorSpace.ultraDist
  have nr := mem_closedBall_zero_iff.mp hr
  show ‖(x.atTime t).1 + r • (y.atTime t).1 - calm‖ ≤ _
  rw [add_sub_right_comm]
  trop [nr, h.pose t ht, h.turn t ht]

lemma Lit.live [HarmonicTransfer.FarApart] {l x y} (h : Lit l x y) (t) (ht : t ∈ l.active)
    (r) (hr : r ∈ unit) : Sky.Live (x.atTime t + r • y.atTime t) :=
  (h.near t ht r hr).trans_lt (by trop)

lemma paint_mix (a b : Cloud) (r : 𝓡) (z) :
    paint (a + r • b) z = paint a z + r • paint b z := by
  unfold paint
  rw [SolX.evalLift_add (by decide), SolX.evalLift_smul (by decide)]

lemma Sky.emit_mix (r : 𝓡) (z) :
    emit (x + r • y) z = x.emit z + r • y.emit z :=
  paint_mix _ _ _ _

lemma Sky.far_mix (r : 𝓡) (z) :
    far (x + r • y) z = x.far z + r • y.far z :=
  paint_mix _ _ _ _

lemma Sky.wide_mix [HarmCol] (r : 𝓡) (z) :
    wide (x + r • y) z = x.wide z + r • y.wide z := by
  simp [wide, evalWide, HarmonicTransfer.Slot.regField, VJet.ceval_add, VJet.ceval_smul]

lemma Sky.wide_jet [HarmCol] [HarmonicTransfer.FarApart]
    (w : Sky) {z} (hz : ‖z‖ ≤ ‖HarmonicTransfer.Rc‖) :
    JetBound (closedBall 0 haze) w.wide z ‖w.2.2.1‖ :=
  HarmonicTransfer.Slot.jet_spread_ball _ hz (by trop)

end Sky

/-! ## Regularity -/

variable [HarmonicTransfer.FarApart]

namespace Slice

variable {s : Slice}

lemma live (h : s.Ok) {z} (hz : z ∈ s.space) : (s.sky z).Live :=
  h.lit.live _ h.active _ hz.2

omit [HarmonicTransfer.FarApart] in
lemma Ok.full (h : s.Ok) : s.t ∈ s.l.full := Ico_subset_Icc_self h.active

omit [HarmonicTransfer.FarApart] in
lemma reg_drum (h : s.Ok) : RegularOn s.drum s.space := by
  have r := h.entry
  exact (((r.reg_pos h.full).prod ((r.reg_arm h.full).prod (r.reg_inv h.full))).prod
    ((r.reg_vel h.active).prod (r.reg_speed h.active))).comp
    RegularOn.id.fst.fst (fun _ hz => hz.1.1)

lemma reg [HarmCol] (h : s.Ok) :
    RegularOn s.hazeVel s.space ∧ RegularOn s.drift s.space ∧ RegularOn s.g s.space := by
  have i := RegularOn.id (S := s.space)
  have r := i.snd
  have u := i.fst.snd
  have pv : RegularOn (fun z => (s.sky z).1) s.space :=
    (RegularOn.const _).add (r.smul (.const _))
  have speed : RegularOn (fun z => (s.sky z).speed) s.space :=
    (RegularOn.const _).add (r.smul (.const _))
  have pose := pv.snd.fst
  have film := pv.snd.snd
  have rate := (RegularOn.const 1).add pv.fst
  have k := reg_drum h
  have b := (k.fst.snd.fst.mulVec u).add k.fst.fst
  have c := (k.snd.snd.mulVec u).add k.snd.fst
  have L := FrameRegistration.regular_lin.after pose
  have y := (L.mulVec b).add pose.snd.snd
  have M := FrameRegistration.regular_lin.after film
  have MI := M.matInv fun _ hz => Sky.sim_det (live h hz).film
  have y' := MI.mulVec (y.sub film.snd.snd)
  have w' : RegularOn (fun z => (s.sky z).2.2.1) s.space :=
    (RegularOn.const _).add (r.smul (.const _))
  have w := HarmonicTransfer.Slot.reg_spread HarmonicTransfer.Rc w' y
  have em := ((h.lit.blue.1.reg s.t).after y').add (r.smul ((h.lit.blue'.1.reg s.t).after y'))
  have f := ((h.lit.blue.2.reg s.t).after y).add (r.smul ((h.lit.blue'.2.reg s.t).after y))

  have vw : RegularOn s.wind s.space := by
    unfold wind Sky.wind sky
    simp only [Sky.emit_mix, Sky.far_mix]
    exact (rate.smul (w.add f)).add (M.mulVec em)
  have V := FrameRegistration.regular_dlin.after (pose.prod speed)
  have vel := ((V.mulVec b).add (L.mulVec c)).add speed.snd.snd
  have j := k.fst.snd.snd.matMul (L.matInv fun _ hz => Sky.sim_det (live h hz).group)
  exact ⟨vw.sub vel, j.mulVec (vw.sub vel), (rate.mul (.const _)).smul (j.matMul j.transpose)⟩

end Slice

/-! ## Jet prices -/

/-- Jet prices on a bigger radius. To read the fields at moving positions we
need the jet there with variation cost down at their radius (`haze`); we get
it by narrowing from this bigger radius. -/
abbrev Big (z : Vars) {X : Type} {X₀} [Model X X₀] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] (f : Vars → X) (c : ℝ) : Prop :=
  JetBound (closedBall 0 bench) f z c

lemma Big.tight {z : Vars} {X : Type} {X₀} [Model X X₀] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] {f : Vars → X} {c} (h : Big z f c) : JetBound (closedBall 0 rad) f z c :=
  h.mono_set (closedBall_subset_closedBall (by trop))

lemma send {z} {f : Vars → AsymptoticVector3} (h : Big z f toll) :
    PositiveOrderJetBound (closedBall 0 rad) f z (closedBall 0 haze) := by
  rw [← um_box_eq (r := haze)]
  exact (h.toOffset.narrow_ball (by trop) (by trop) (by trop)).toMap

omit [HarmonicTransfer.FarApart] in
lemma putInv {z} {f : Vars → Sim 𝓡} (h : Big z f 1) (hf : ‖f z - ident‖ < 1) :
    Big z (fun z' => (FrameRegistration.lin (f z'))⁻¹) 1 := by
  refine ((FrameRegistration.cjet_lin h).matInv (Sky.sim_det hf) ?_).mono (by simp)
  rw [FrameRegistration.lin_det]
  have e : ‖(f z).2.1 - 1‖ < 1 :=
    (max_lt_iff.mp (max_lt_iff.mp hf).2).1
  trop [e]

namespace Slice

/-- Geometry along the segment. We need to stay in the lodgings'
**image**, not just for the posed points but also the coordinates for
reading the emissions. -/
structure Stage (s : Slice) (z : Vars) : Prop where
  film : Big z (fun k => (s.sky k).film) 1
  rate : Big z (fun k => (s.sky k).rate) 1
  y : Big z s.windPos toll
  y' : Big z s.filmPos toll
  mem : s.windPos z ∈ s.e.pos s.t '' abroad s.h
  mem' : s.filmPos z ∈ s.e.pos s.t '' abroad s.h
  motion : Big z s.vel (s.rush * toll)
  inv : Big z s.inv torqueFee

variable {s : Slice} {z : Vars}
variable (h : s.Ok) (hz : z ∈ s.space)

include hz in
lemma param : Big z (fun k => k.2) 1 := by
  have m := CJetOffset.id_closedBall z (show 0 ≤ bench by trop)
  exact (m.snd.mono (by trop)).cjet (mem_closedBall_zero_iff.mp hz.2)

include hz h in
lemma vaporJet : Big z (fun k => (s.sky k).1) 1 := by
  let : IsUltrametricDist (Vapor 𝓡) := ModelVectorSpace.ultraDist
  have n : ‖(calm : Vapor 𝓡)‖ ≤ 1 := by simp [calm, ident, Prod.norm_def]
  have g := (JetBound.const s.x₀.1).add ((param hz).smul (JetBound.const s.y₀.1))
  exact g.mono (by trop [n, h.lit.pose _ h.active, h.lit.turn _ h.active])

include hz in
lemma speedJet : Big z (fun k => (s.sky k).speed) s.rush := by
  have g := (JetBound.const s.x₀.speed).add ((param hz).smul (JetBound.const s.y₀.speed))
  exact g.mono (by
    rw [one_mul]
    exact le_max_right ..)

include h hz

lemma booking :
    Big z s.base toll ∧
    Big z (fun k => Sky.baseVel (s.drum k) k.1.2) toll ∧
    Big z (fun k => (s.drum k).1.2.2) torqueFee := by
  have i := CJetOffset.id_closedBall z (show 0 ≤ bench by trop)
  have m : PositiveOrderJetBound (closedBall 0 bench) (fun k => k.1.1) z (closedBall 0 bench) := by
    rw [← um_box_eq (X := AsymptoticVector3)]
    exact i.fst.fst.toMap
  have m' := m.mono (closedBall_subset_closedBall (show bench ≤ toll⁻¹ by trop))
  have u : Big z (fun k => k.1.2) q :=
    (i.fst.snd.mono (by trop)).cjet (mem_closedBall_zero_iff.mp hz.1.2)

  have a := hz.1.1
  have r := h.entry
  have y := (h.entry.jet _ h.full _ a).comp (x := z) m'
  have v := (h.entry.jet_vel _ h.active _ a).comp (x := z) m'
  have b := (r.jet_arm h.full a).comp (x := z) m
  have c := (r.jet_speed h.active a).comp (x := z) m
  exact ⟨((b.mulVec u).add y).mono (by trop), ((c.mulVec u).add v).mono (by trop),
    ((r.jet_inv h.full a).comp (x := z) m).mono (by trop)⟩

lemma stays (b : ‖s.base z‖ ≤ toll) (v : ‖s.windPos z‖ ≤ toll) :
    s.windPos z ∈ s.e.pos s.t '' abroad s.h ∧ s.filmPos z ∈ s.e.pos s.t '' abroad s.h := by
  have d := h.lit.near _ h.active _ hz.2
  have d' := (max_le_iff.mp d).2
  have dg : ‖(s.sky z).group - ident‖ ≤ (q ^ 20)⁻¹ := (max_le_iff.mp d').1
  have df : ‖(s.sky z).film - ident‖ ≤ (q ^ 20)⁻¹ := (max_le_iff.mp d').2
  have a := live h hz
  have r := h.entry
  have m := r.image h.full hz.1.1
  let cap := ‖ratio‖⁻¹ ^ 5
  have c₁ : ‖s.base z - s.e.pos s.t z.1.1‖ ≤ cap := by
    simp only [base, Sky.base, drum, kit, add_sub_cancel_right]
    refine (norm_mulVec_le ..).trans ?_
    trop [(r.jet_arm h.full hz.1.1).norm, mem_closedBall_zero_iff.mp hz.1.2]
  have c₂ : ‖s.windPos z - s.base z‖ ≤ cap :=
    (FrameRegistration.put_near a.group _).trans (by trop [dg, b])
  have c₃ : ‖s.filmPos z - s.windPos z‖ ≤ cap :=
    (FrameRegistration.unput_near a.film _).trans (by trop [df, v])
  have c₄ := um_trans c₂ c₁
  exact ⟨m (mem_closedBall_iff_norm.mpr c₄), m (mem_closedBall_iff_norm.mpr (um_trans c₃ c₄))⟩

lemma stage : Stage s z := by
  have pv := vaporJet h hz
  have sp := speedJet hz
  have p := pv.snd.fst
  have f := pv.snd.snd
  obtain ⟨b, c, j⟩ := booking h hz
  have l := FrameRegistration.cjet_lin p
  have y : Big z s.windPos toll :=
    ((l.mulVec b).add p.snd.snd).mono (by trop)
  have m := stays h hz b.norm y.norm
  have a := live h hz
  refine ⟨f, ((JetBound.const _).add pv.fst).mono (by simp), y,
    ((putInv f a.film).mulVec (y.sub f.snd.snd)).mono (by trop), m.1, m.2, ?_,
    (j.matMul (putInv p a.group)).mono (by simp)⟩
  exact ((((FrameRegistration.cjet_dlin p sp).mulVec b).add (l.mulVec c)).add sp.snd.snd).mono
    (by trop)

lemma viscosity :
    JetBound (closedBall 0 rad) s.g z viscosityFee := by
  have st := stage h hz
  have i := st.inv.tight
  exact ((st.rate.tight.mul (JetBound.const _)).smul (i.matMul i.transpose)).mono (by trop)

omit hz in
lemma Ok.covered {w : AsymptoticVector3}
    (hw : w ∈ s.e.pos s.t '' abroad s.h) : ‖w‖ ≤ ‖HarmonicTransfer.Rc‖ := by
  obtain ⟨_, hd, rfl⟩ := hw
  exact (h.entry.extent _ h.full _ hd).trans (by trop)

omit h hz in
private lemma readJets [HarmCol] {x : Day} (t) (b : x.Blue) {y y'}
    (m : Big z y toll) (m' : Big z y' toll) (c : ‖y z‖ ≤ ‖HarmonicTransfer.Rc‖) :
    let w := x.atTime t
    JetBound (closedBall 0 rad) (fun k => w.wide (y k)) z ‖x‖ ∧
    JetBound (closedBall 0 rad) (fun k => w.far (y k)) z ‖x‖ ∧
    JetBound (closedBall 0 rad) (fun k => w.emit (y' k)) z ‖x‖ := by
  have a := send m
  have v := (Sky.wide_jet (x.atTime t) c).comp a
  refine ⟨v.mono ((MCad.norm_apply_le ..).trans ?_),
    ((b.2.jet t _).comp a).mono ?_, ((b.1.jet t _).comp (send m')).mono ?_⟩
  · trop []
  · unfold Day.far; trop []
  · unfold Day.main; trop []

variable [HarmCol]

lemma wind_jet :
    JetBound (closedBall 0 rad) s.wind z (readings s.x s.y) := by
  have a := stage h hz
  have c := h.covered a.mem
  obtain ⟨w, f, e⟩ := readJets s.t h.lit.blue a.y a.y' c
  obtain ⟨w', f', e'⟩ := readJets s.t h.lit.blue' a.y a.y' c
  have r := (param hz).tight
  unfold wind Sky.wind sky
  simp only [Sky.emit_mix, Sky.far_mix, Sky.wide_mix]
  exact ((a.rate.tight.smul ((w.add (r.smul w')).add (f.add (r.smul f')))).add
    ((FrameRegistration.cjet_lin a.film.tight).mulVec (e.add (r.smul e')))).mono (by simp [readings])

lemma haze_jet :
    JetBound (closedBall 0 rad) s.hazeVel z (rain s.x s.y) :=
  (wind_jet h hz).sub ((stage h hz).motion.tight.mono (by
    have r : s.rush ≤ speeds s.x s.y :=
      max_le_max le_rfl (max_le_max (FrameRegistration.chartReads.norm_le ..)
        (FrameRegistration.chartReads.norm_le ..))
    exact mul_le_mul_of_nonneg_right r (by trop)))

lemma drift_jet :
    JetBound (closedBall 0 rad) s.drift z (torqueFee * rain s.x s.y) :=
  (stage h hz).inv.tight.mulVec (haze_jet h hz)

end Slice

/-! ## Package for the full prism -/

omit [HarmonicTransfer.FarApart] in
lemma panel_mix (s : Slice) (z : Vars) :
    Day.panel (s.x + z.2 • s.y) s.e s.h s.t z.1.1 z.1.2 = (s.drift z, s.g z) := by
  rw [Day.panel, Day.mix]; rfl

theorem Lit.cheap [HarmCol] {l x y} (h : Lit l x y) {e : Entry} {d : House}
    (he : e.Ok l d) :
    ∃ c, ∀ t : Hyper ℝ, RegularOn (rays l e d x y t) (prism d) ∧
      ∀ z ∈ prism d, JetBound (closedBall 0 rad) (rays l e d x y t) z c := by
  refine ⟨max (torqueFee * rain x y) viscosityFee, fun t => ?_⟩
  let s : Slice := ⟨l, e, d, t, x, y⟩
  unfold rays
  by_cases ht : t ∈ l.active
  · simp only [ht, ite_true]
    have p : (fun z : Vars => Day.panel (x + z.2 • y) e d t z.1.1 z.1.2)
        = fun z => (s.drift z, s.g z) := funext (panel_mix s)
    rw [p]
    have a : s.Ok := ⟨he, ht, h⟩
    obtain ⟨_, r, w⟩ := Slice.reg a
    exact ⟨r.prod w, fun _ hz => (Slice.drift_jet a hz).prod (Slice.viscosity a hz)⟩
  · simp only [ht, ite_false]
    exact ⟨.const 0, fun _ _ => (JetBound.const 0).mono (le_max_of_le_right (by trop))⟩

end Chart

end StableCascade.CascadeTransport

end

end OAI.MathematicalPhysics.NavierStokes
