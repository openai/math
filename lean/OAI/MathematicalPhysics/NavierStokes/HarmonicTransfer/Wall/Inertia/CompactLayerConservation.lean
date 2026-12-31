module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.InertiaOperators
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Bundle
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayoutElasticDrive
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DomainExtensionAndAgreement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Recover
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TransportUniquenessOnStrip
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Back
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Wall.Inertia

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale] [Challenge] {e : Reach}

open TrigonometricField (fst)

/-! ## Moments -/

section
/-- Shadow `x` of a density-weighted moment. -/
def Moment (l : Duo Motion) (f : Duo PhysQ) (x : CY e) : Prop :=
  ∃ p, Shadow e p x ∧ ∀ i, playY (p i) = qBand.total ((l i).m * f i)

variable {l : Duo Motion} {f g : Duo PhysQ} {F : Duo Ypk} {x y : CY e}

namespace Moment

lemma congr (h : Moment l f x) (he : ∀ i, g i = f i) : Moment l g x :=
  (funext he).symm ▸ h

lemma transfer (h : Moment l f x) (k : Moment l g y) (he : ∀ i, f i = g i) : x = y :=
  let ⟨_, hf, hf'⟩ := h
  let ⟨_, hg, hg'⟩ := k.congr he
  hf.transfer hg fun i =>
    (deckY.play_inj (hf.halo.macro i).t (hg.halo.macro i).t).mp
      ((hf' i).trans (hg' i).symm)

lemma zero : Moment l (fun _ => 0) (0 : CY e) :=
  ⟨_, Shadow.zero, fun _ => by simp only [map_zero, mul_zero]⟩

lemma add (h : Moment l f x) (k : Moment l g y) :
    Moment l (fun i => f i + g i) (x + y) :=
  let ⟨_, hf, hf'⟩ := h
  let ⟨_, hg, hg'⟩ := k
  ⟨_, hf.add hg, fun _ => by simp only [map_add, hf', hg', mul_add]⟩

lemma mul (h : Moment l f x) (k : Shadow e F y) :
    Moment l (fun i => f i * fst (playY (F i))) (x * y) :=
  let ⟨_, hf, hf'⟩ := h
  ⟨_, hf.mul k, fun i => by
    rw [deckY.play_mul, hf', ← mul_assoc]
    exact (qBand.integ_mul_fst ..).symm⟩

end Moment

/-- Shadows of horizontal currents with test factor `f`. We name only
the temporal and angular fluxes, since axial derivatives vanish. -/
structure Current (l : Duo Motion) (f : Duo PhysQ) (x y : CY e) : Prop where
  t : Moment l f x
  z : ∃ c : CY e, Moment l (fun i => (l i).u * f i) c
  a : Moment l (fun i => (l i).v * f i) y

namespace Current

lemma mul {b} (h : Current l f x y) (k : Shadow e F b) :
    Current l (fun i => f i * fst (playY (F i))) (x * b) (y * b) where
  t := h.t.mul k
  z :=
    let ⟨_, hz⟩ := h.z
    ⟨_, (hz.mul k).congr fun _ => (mul_assoc ..).symm⟩
  a := (h.a.mul k).congr fun _ => (mul_assoc ..).symm

/-- Test further by the material derivative of a macro field. -/
lemma along {b} (h : Current l f x y) (k : Shadow e F b) :
    Moment l (fun i => f i * (l i).D (fst (playY (F i)))) (x * Dt b + y * Da b) := by
  obtain ⟨_, hz⟩ := h.z
  have ht := ((h.t.mul k.dt).add (hz.mul k.dz)).add (h.a.mul k.da)
  rw [mul_zero, add_zero] at ht
  refine ht.congr fun i => ?_
  have v : Motion.dq (fst (playY (F i)) : PhysQ) = 0 := TrigonometricField.pd_fst_eq_zero _ rfl
  simp only [playY_dt, playY_da, playY_dz, Motion.D, v, mul_zero, add_zero, mul_add,
    mul_left_comm (f i), mul_assoc, TrigonometricField.dt,
      TrigonometricField.dz, Motion.da, TrigonometricField.pd_fst]
  rfl

end Current

/-! ## Conservation -/

structure Conserves (o : Motion) : Prop where
  cruise : o.Cruise
  cont : o.density o.m = 0

namespace Conserves

omit [Challenge]

variable {o : Motion} (h : Conserves o)
include h

lemma boundary (p : PhysQ) : qBand.total (Motion.dq (p * o.w)) = 0 := by
  have hz {u} (hu : u ∈ qBand.dom) (hr : u ∈ qBand.rims) :
      TrigonometricField.slice u (p * o.w) = 0 := by
    ext x hx
    rw [TrigonometricField.slice_apply _ hu hx,
      TrigonometricField.zero_apply, TrigonometricField.mul_apply,
      h.cruise.collar (x, u) ⟨hx, hu⟩ hr, mul_zero]
  rw [Band.total, Motion.dq, Band.integ_vertical _ _ qBand.lo_mem qBand.hi_mem,
    hz qBand.lo_mem (Or.inl (by simpa using qBand.margin_pos.le)),
    hz qBand.hi_mem (Or.inr (by simpa using qBand.margin_pos.le)), sub_zero]

lemma integrated (p : PhysQ) :
    qBand.total (o.m * o.D p) =
      TrigonometricField.dt (qBand.total (o.m * p)) +
        TrigonometricField.dz (qBand.total (o.m * (o.u * p))) +
      PhysY.da (qBand.total (o.m * (o.v * p))) := by
  have law : o.density (o.m * p) = o.m * o.D p := by
    rw [Motion.density_mul, h.cont, zero_mul, zero_add]
  rw [← law]
  simp only [Motion.density_eq, map_add, h.boundary, add_zero,
    mul_comm o.u p, mul_comm o.v p, ← mul_assoc]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (qBand.total_pd Frame.et _) (qBand.total_pd Frame.ez _))
    (qBand.total_pd (((0, 1), 0), 0) _)

end Conserves

/-- Taking the divergence transports the test factor. -/
lemma Current.divergence (h : Current l f x y) (k : ∀ i, Conserves (l i)) :
    Moment l (fun i => (l i).D (f i)) (Dt x + Da y) := by
  obtain ⟨⟨_, ht, et⟩, ⟨_, _, hz, ez⟩, ⟨_, ha, ea⟩⟩ := h
  have s := (ht.dt.add hz.dz).add ha.da
  rw [add_zero] at s
  exact ⟨_, s, fun i => by
    simp only [map_add, playY_dt, playY_dz, playY_da, et, ez, ea, (k i).integrated]⟩

/-! ## Projected momentum laws -/

/-- Physics and corresponding shadows (`j` full axial flux). -/
structure Matches (l : Duo Motion) (rr : Duo PhysQ) (Y Z P : Duo Ypk)
    (n j v y z p r : CY e) : Prop where
  physics (i) : ElasticDrive.Bundle.Physics (l i) (rr i) (fst (playY (Y i))) (fst (playY (Z i)))
    (fst (playY (gz (P i)))) (fst (playY (da (P i))))
  cruise (i) : (l i).Cruise
  unit (i) : IsUnit (2 * fst (playY (Y i)) : PhysQ)
  mass_current : Current l (fun _ => 1) n v
  axial_current : ∃ d : CY e, Current l (fun i => (l i).u) j d
  angular_current : Current l (fun i => (l i).v) v 0
  area : Shadow e Y y
  height : Shadow e Z z
  pressure : Shadow e P p
  raw : Moment l rr (-r)

namespace Matches

variable {rr : Duo PhysQ} {Y Z P : Duo Ypk} {n j v z p r : CY e}
  (h : Matches l rr Y Z P n j v y z p r)
include h

lemma conserves (i) : Conserves (l i) where
  cruise := h.cruise i
  cont := ((l i).density_eq _).trans (h.physics i).cont

lemma mass : Dt n + Da v = 0 :=
  (h.mass_current.divergence h.conserves).transfer .zero fun _ => Motion.D_one _

/-- Momentum source, with a gradient pair `F`, `G` (pressure and height). -/
lemma force {F G : Duo Ypk} {b c} (hF : Shadow e F b) (hG : Shadow e G c)
    {m} (hf : Moment l f m)
    (law : ∀ i, f i = -fst (playY (F i)) - rr i * fst (playY (G i))) :
    m + n * b - r * c = 0 := by
  rw [sub_eq_add_neg, ← neg_mul]
  refine ((hf.add (h.mass_current.t.mul hF)).add (h.raw.mul hG)).transfer .zero fun i => ?_
  rw [law, one_mul, add_right_comm, sub_add_cancel, neg_add_cancel]

lemma axial : ∃ d, Dt j + Da d + n * Mean p = 0 := by
  obtain ⟨d, hd⟩ := h.axial_current
  have law := h.force h.pressure.gz h.height.dz (hd.divergence h.conserves)
    (fun i =>
      by simp only [(h.physics i).z, playY_dz, TrigonometricField.dz, TrigonometricField.pd_fst]; rfl)
  exact ⟨d, by simpa only [mul_zero, sub_zero] using law⟩

lemma double : Shadow e (fun i => Y i + Y i) (2 * y) :=
  two_mul y ▸ h.area.add h.area

omit h [Challenge] in
lemma play_double (p : Ypk) :
    (fst (playY (p + p)) : PhysQ) = 2 * fst (playY p) := by
  simp only [map_add, two_mul]

lemma angular : Dt (2 * y * v) + n * Da p - r * Da z = 0 := by
  have hm := (h.angular_current.mul h.double).divergence h.conserves
  rw [zero_mul, map_zero, add_zero, mul_comm v] at hm
  refine h.force h.pressure.da h.height.da hm fun i => ?_
  simp only [play_double, mul_comm (l i).v, (h.physics i).a,
    playY_da, PhysQ.da, TrigonometricField.pd_fst]
  rfl

/-- Test with the radial speed itself. The current exists thanks to
all quadratic moments being available. -/
lemma vertical :
    Current l (fun i => (l i).D (fst (playY (Z i))))
      (n * Dt z + v * Da z) (v * Dt z) where
  t := (h.mass_current.along h.height).congr fun _ => (one_mul _).symm
  z :=
    let ⟨_, hd⟩ := h.axial_current
    ⟨_, hd.along h.height⟩
  a := by
    have hm := h.angular_current.along h.height
    rw [zero_mul, add_zero] at hm
    exact hm

omit h [Scale] [Challenge] in
private lemma clearing {R : Type*} [CommRing R] {b k u s v : R}
    (hb : IsUnit b) (hk : k = Ring.inverse b * s - (Ring.inverse b * u)^2 - v^2) :
    (k + v * v) * b * b + u * u = s * b := by
  linear_combination b^2 * hk +
    (s * b - (Ring.inverse b * b + 1) * u^2) * Ring.inverse_mul_cancel b hb

/-- Clear denominators in the radial force law (`rr_eq`) and take moments. -/
lemma radial :
    let f := n * Dt z + v * Da z
    let g := v * Dt z;
    -(2 * y) ^ 2 * r = 2 * y * (Dt f + Da g) - (f * Dt z + g * Da z) := by
  intro f g
  let a := 2 * y
  have ht : (-r + 0) * a * a + (f * Dt z + g * Da z) = (Dt f + Da g) * a := by
    refine ((((h.raw.add h.angular_current.a).mul h.double).mul h.double).add
      (h.vertical.along h.height)).transfer ((h.vertical.divergence h.conserves).mul h.double) ?_
    intro i
    rw [play_double]
    exact clearing (h.unit i) (h.physics i).rr_eq
  rw [add_zero, mul_assoc, ← sq, neg_mul, mul_comm r, mul_comm (Dt f + Da g)] at ht
  rw [neg_mul]
  exact eq_sub_of_add_eq ht

end Matches
end

open ElasticDrive Set

/-! ## Vanishing of angular velocity -/

section
omit [Challenge]

lemma dry_da {p : Ypk} (h : Macro .narrow p) {x} (hx : x ∈ physY.dom)
    (hz : x ∈ e.zone) : playY (da p) x = 0 := by
  apply deckY.play_apply_eq_zero hx
  intro i
  exact congrArg (fun q : Pack Label 𝓒 => q i)
    (h.core.da_far (deckY.dom hx) (e.beyond hz))

end

section
variable [ElasticDrive.Base] [Vacuum] [ElasticDrive.Reference]
omit [Challenge]
variable {X : Bundle} {b : Bank} {d : Drive} {w : Width}

lemma cruise (h : Bundle.Good w b d X) : X.motion.Cruise where
  u := congrArg Motion.u h.real
  v := congrArg Motion.v h.real
  w := congrArg Motion.w h.real
  collar x hx hr := by
    have hd : playQ Compact.damp x = 0 := Wake.damp_collar hx hr
    rw [h.physics.drift, TrigonometricField.mul_apply, hd, zero_mul]

lemma dry_momentum (h : Bundle.Good .narrow b d X) {x} (hx : x ∈ physQ.dom)
    (hz : x ∈ e.zone) :
    X.motion.D (2 * fst (d.Y b) * X.motion.v) x = 0 := by
  rw [h.physics.a, TrigonometricField.sub_apply, TrigonometricField.neg_apply,
    TrigonometricField.mul_apply, PhysQ.da, TrigonometricField.pd_fst,
    TrigonometricField.fst_apply _ hx, TrigonometricField.fst_apply _ hx]
  change -playY (da d.p) x.1 - _ * PhysY.da (playY d.dY) x.1 = _
  rw [← playY_da, dry_da h.input.p.macro hx.1 hz, dry_da h.input.dY.macro hx.1 hz,
    neg_zero, mul_zero, sub_zero]

lemma dry_v (h : Bundle.Good .narrow b d X)
    (hu : IsUnit (2 * fst (d.Y b) : PhysQ))
    (hl : ‖X.motion.u‖ ≤ 1) {x} (hx : x ∈ physQ.dom) (hz : x ∈ e.zone) :
    X.motion.v x = 0 := by
  let p : PhysQ := 2 * fst (d.Y b)
  suffices (p * X.motion.v) x = 0 from
    (mul_eq_zero.mp this).resolve_left (hu.map (TrigonometricField.ev x)).ne_zero
  apply (cruise h).zero_at
    (fun y hy hi => by rw [TrigonometricField.mul_apply, h.early_v y hy hi, mul_zero]) hx
  intro y hy _ hz'
  apply dry_momentum h hy
  have hz₀ : ‖Frame.z y - Frame.z x‖ ≤ e.radius :=
    hz'.trans ((mul_le_of_le_one_right (norm_nonneg _) hl).trans
      ((show ‖emissionTimescale‖ ≤ Real.exp 100 by tfast).trans e.large))
  change e.radius < ‖Frame.z y‖
  change e.radius < ‖Frame.z x‖ at hz
  rw [← sub_add_cancel (Frame.z y) (Frame.z x),
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hz₀.trans_lt hz).ne]
  exact hz.trans_le (le_max_right ..)

end

/-! ## Moment bounds and recovery -/

variable {f g : Duo PhysQ} {k : ℝ}

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace 𝓡 A]
  [NormedAddCommGroup B] [NormedSpace 𝓡 B]

/-- Paired norm bound. -/
structure Tight (x : Duo A) (k : ℝ) : Prop where
  bound (i) : ‖x i‖ ≤ k
  diff : ‖duoDiff x‖ ≤ k

lemma Tight.fst {x : Duo (A × B)} (h : Tight x k) : Tight (fun i => (x i).1) k :=
  ⟨fun i => (le_max_left ..).trans (h.bound i),
    duoDiff_fst x ▸ (le_max_left ..).trans h.diff⟩

lemma Tight.snd {x : Duo (A × B)} (h : Tight x k) : Tight (fun i => (x i).2) k :=
  ⟨fun i => (le_max_right ..).trans (h.bound i),
    duoDiff_snd x ▸ (le_max_right ..).trans h.diff⟩

end

namespace Tight

lemma halo {p : Duo Ypk} (hp : Tight p k) (e : Reach) (hm : ∀ i : World, Macro i.width (p i)) :
    Halo e p k := .of_norm hm hp.bound hp.diff

lemma eval (hf : Tight f k) (x) : Tight (fun i => f i x) k :=
  ⟨fun i => ((f i).norm_apply_le x).trans (hf.bound i),
    ((duoDiff f).norm_apply_le x).trans hf.diff⟩

variable {p q : Duo 𝓒}

omit [Challenge] in
private lemma prod {x y : 𝓒} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ k) : ‖x * y‖ ≤ k := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy

lemma mul (hp : Tight p 1) (hq : Tight q k) : Tight (p * q) k := by
  refine ⟨fun i => prod (hp.bound i) (hq.bound i), ?_⟩
  rw [duoDiff_mul]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (prod hp.diff (hq.bound _)) (prod (hp.bound _) hq.diff))

lemma square (hp : Tight p 1) (hd : p .dry = 0) (e : Reach) : Tight (p * p) e.ε := by
  have hw : ‖p .wet‖ ≤ e.ε := by
    rw [wet_eq p, hd, zero_add, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hp.diff).trans e.gap
  refine ⟨fun i => prod (hp.bound i) ?_, ?_⟩
  · rcases i.dry_or_wet with rfl | rfl
    · rw [hd, norm_zero]; exact e.pos.le
    · exact hw
  · rw [duoDiff_mul, hd, mul_zero, zero_add, mul_comm]
    exact prod hp.diff hw

end Tight

/-- Regional paired bound in physical space, including normalized difference. -/
def Light (e : Reach) (f : Duo PhysQ) (k : ℝ) : Prop :=
  ∀ x ∈ physQ.dom, x ∈ e.zone → Tight (fun i => f i x) k

lemma Tight.light (hf : Tight f k) : Light e f k := fun x _ _ => hf.eval x

lemma Light.mul (hf : Light e f 1) (hg : Light e g k) :
    Light e (fun i => f i * g i) k :=
  fun _ hx hz => (hf _ hx hz).mul (hg _ hx hz)

omit [Challenge] in
lemma recovered {p : PhysQ} {P : Ypk} {w} (h : Macro w P) (he : playY P = qBand.total p)
    (hp : ∀ x ∈ physQ.dom, x ∈ e.zone → ‖p x‖ ≤ k) : Bnd w e.zone P k := by
  refine bnd h fun _ hy hz i => deckY.norm_apply_le_of_norm_play h.t hy ?_ i
  intro s _ x hx hx'
  have hz' : x ∈ e.zone := by
    change e.radius < ‖Frame.z (deckY.base x)‖
    rw [hx', map_add, map_smul, Frame.z_et, smul_zero, add_zero]
    exact hz
  rw [show deckY.play P = _ from he]
  exact qBand.point_integ p hx (fun v hv => hp (x, v) ⟨hx, hv⟩ hz') _ _

lemma Light.halo {P : Duo Ypk} (h : Light e f k)
    (hm : ∀ i : World, Macro i.width (P i))
    (he : ∀ i, playY (P i) = qBand.total (f i)) : Halo e P k := by
  refine .build (fun i => recovered (hm i) (he i) (fun _ hx hz => (h _ hx hz).bound i))
    (recovered (P := duoDiff P) (((hm .wet).sub (hm .dry).widen).smul _) ?_
      (fun x hx hz => show ‖duoDiff f x‖ ≤ k from (h _ hx hz).diff)).wide
  rw [← duoDiff_mapC, ← duoDiff_mapC, funext he]

/-! ## Base layer -/

open Compact
open ElasticDrive.Base (m Yref)

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {a : Tile X} [Panel a]

lemma small_shadow {f : Duo (Packet a)} (h : Halo e f tick) :
    ∃ x, Shadow e f x ∧ Deep 1 x :=
  let ⟨_, s⟩ := (h.mono tick_lt.le).exists_shadow
  ⟨_, s, s.deep h⟩

end

variable [ElasticDrive.Base]

/-- The two static base quantities subtracted in the Engine row. -/
structure Rest (b : Bank) (n j : CY e) : Prop where
  mass : Shadow e (fun _ => intQ (m b)) n
  axial : Shadow e (fun _ => intQ (m b * speed)) j
  mean : Mean n = n
  small : Deep 1 n
  mass_dt : Dt n = 0
  axial_dt : Dt j = 0

section
variable [KPop] [DPop] [ElasticDrive.BaseLaw]

lemma rest (e : Reach) (b) : ∃ n j : CY e, Rest b n j := by
  have hm : ‖m b‖ ≤ tick :=
    (BaseLaw.m_norm b).trans (by unfold tick; tfast)
  obtain ⟨m₀, sm, dm⟩ := small_shadow (from_constant (BaseLaw.m_macro b) hm e)
  obtain ⟨u, su⟩ := (from_constant macro_speed norm_speed.le e).exists_shadow
  have du : Dt u = 0 := su.dt.transfer .zero fun _ => dt_speed
  have static : Dt m₀ = 0 := by
    have h := (sm.dt.add (su.mul sm.dz)).transfer .zero fun _ => BaseLaw.m_free b
    rwa [mul_zero, add_zero] at h
  have so : Sole (m b) := (BaseLaw.m_base b).only
  have hn := sm.map (drops vert_intQ)
  exact ⟨_, _, {
    mass := hn
    axial := (sm.mul su).map (drops vert_intQ)
    mean := hn.mean.transfer hn fun _ => by rw [← vert_intQ.mean, so.mean_eq]
    small := Depth.map dm _
    mass_dt := by rw [(vertical vert_intQ).dt, static, map_zero]
    axial_dt := by
      rw [(vertical vert_intQ).dt, Algebraic.dt_mul, du, static,
        zero_mul, mul_zero, add_zero, map_zero]
  }⟩

/-! ## Area -/

lemma ref_close (b) : ‖2 * Yref b - 1‖ ≤ tick :=
  (BaseLaw.Yref_close b).trans (by unfold tick; tfast)

lemma area_unit (b) {f : Ypk} (hf : ‖f‖ ≤ tick) :
    IsUnit (2 * TrigonometricField.fst (playY (Yref b + f)) : PhysQ) := by
  have hz : ‖2 * (Yref b + f) - 1‖ < 1 := by
    rw [mul_add, add_sub_right_comm, two_mul f]
    refine lt_of_le_of_lt ?_ tick_lt
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (ref_close b)
      ((IsUltrametricDist.norm_add_le_max ..).trans (max_le hf hf)))
  have h : ‖(TrigonometricField.fst (playY (2 * (Yref b + f) - 1)) : PhysQ)‖ < 1 := by
    rw [TrigonometricField.norm_fst]
    exact (deckY.norm_play_le _).trans_lt hz
  rw [map_sub, deckY.play_one, map_sub, two_mul, Matches.play_double,
    TrigonometricField.fst, TrigonometricField.pull_one] at h
  exact near_unit h

lemma area_shadow (b) {f : Duo Ypk} {z} (h : Shadow e f z) (hd : Deep 1 z) :
    ∃ y, Shadow e (fun i => Yref b + f i) y ∧ Deep 1 (2 * y - 1) ∧ Dt y = Dt z := by
  obtain ⟨c, hc⟩ :=
    (from_constant (BaseLaw.Yref_macro b) (BaseLaw.Yref_norm b) e).exists_shadow
  have dz := hc.dt.transfer .zero fun _ => BaseLaw.Yref_dt b
  refine ⟨_, hc.add h, ?_, by rw [map_add, dz, zero_add]⟩
  rw [mul_add, add_sub_right_comm]
  refine Algebraic.deep_add ?_ (deep_left hd _)
  have hs := (Shadow.two.mul hc).sub Shadow.one
  exact hs.deep (from_constant (hs.halo.macro .dry) (ref_close b) e)

end

/-! ## Projecting bundles onto the moment system -/

variable [Vacuum] [Reference]

/-- Paired bundles solving the lane equations. -/
structure Profile (b : Bank) (d : Duo Drive) (X : Duo Bundle) : Prop where
  good (i : World) : Bundle.Good i.width b (d i) (X i)
  unit (i) : IsUnit (2 * fst ((d i).Y b) : PhysQ)
  tight : Tight X 1

namespace Profile

variable {b : Bank} {d : Duo Drive} {X : Duo Bundle} (h : Profile b d X)
include h

local notation "lanes" => (fun i => Bundle.motion (X i))
local notation "axial" => (fun i => Motion.u (lanes i))
local notation "angular" => (fun i => Motion.v (lanes i))

lemma u : Light e axial 1 := h.tight.fst.fst.fst.light
lemma v : Light e angular 1 := h.tight.fst.fst.snd.light

lemma moment (hf : Light e f k) (ht : ∀ i, Train i.width (f i)) :
    ∃ p : Duo Ypk, Halo e p k ∧ ∀ i, playY (p i) = qBand.total ((X i).motion.m * f i) := by
  choose p hm hp using fun i => ((h.good i).trains.m.train.mul (ht i)).total
  exact ⟨_, (h.tight.fst.snd.snd.light.mul hf).halo hm hp, hp⟩

lemma exists_moment (hf : Light e f 1) (ht : ∀ i, Train i.width (f i)) :
    ∃ x : CY e, Moment lanes f x :=
  let ⟨_, hm, hp⟩ := h.moment hf ht
  ⟨_, _, hm.shadow, hp⟩

lemma gone {x} (hx : x ∈ physQ.dom) (hz : x ∈ e.zone) : angular .dry x = 0 :=
  dry_v (h.good .dry) (h.unit .dry) (h.tight.fst.fst.fst.bound _) hx hz

/-- The first angular moment is shy (annihilates angular fields). -/
lemma shy {v : CY e} (hv : Moment lanes angular v) : Shy v := by
  obtain ⟨_, hs, he⟩ := hv
  refine ⟨_, hs, recovered hs.halo.dry.macro (he _) fun x hx hz => ?_⟩
  rw [TrigonometricField.mul_apply, h.gone hx hz, mul_zero, norm_zero]
  exact e.pos.le

/-- The second angular moment vanishes in the quotient. -/
lemma square : Moment lanes (fun i => angular i * angular i) (0 : CY e) :=
  let hv : Light e (fun i => angular i * angular i) e.ε :=
    fun _ hx hz => (h.v _ hx hz).square (h.gone hx hz) e
  let ⟨_, hm, hp⟩ := h.moment hv (fun i =>
    (h.good i).trains.v.train.mul (h.good i).trains.v.train)
  ⟨_, Shadow.zero_iff.mpr hm, hp⟩

/-- Moments of degree ≤2 in the velocities build all required currents.
This gives all the data needed by `Matches` to derive the equations. -/
lemma agrees {n₀ j₀ n j y z p : CY e} (h₀ : Rest b n₀ j₀)
    (hn : Shadow e (fun i => (X i).output.n) n)
    (hj : Shadow e (fun i => (X i).output.j) j)
    (hy : Shadow e (fun i => Yref b + (d i).dY) y)
    (hz : Shadow e (fun i => (d i).dY) z)
    (hp : Shadow e (fun i => (d i).p) p) :
    ∃ v r, Shy v ∧ Shadow e (fun i => (X i).output.g) (Ang r) ∧
      Matches lanes (fun i => (X i).rr) (fun i => Yref b + (d i).dY)
        (fun i => (d i).dY) (fun i => (d i).p) (n + n₀) (j + j₀) v y z p r := by
  have tu i := (h.good i).trains.u.train
  have tv i := (h.good i).trains.v.train
  obtain ⟨_, ang⟩ := h.exists_moment (e := e) h.v tv
  obtain ⟨_, uv⟩ := h.exists_moment (e := e) (h.u.mul h.v) fun i => (tu i).mul (tv i)
  obtain ⟨_, hr⟩ := (h.tight.snd.snd.snd.halo e fun i => (h.good i).raw.macro).exists_shadow
  have u : Moment lanes axial (j + j₀) :=
    ⟨_, hj.add h₀.axial, fun i => by
      rw [map_add, (h.good i).j, playY_intQ, map_sub, sub_add_cancel]; rfl⟩
  exact ⟨_, _, h.shy ang, hr.red.congr (fun i => (h.good i).g), {
    physics := fun i => (h.good i).physics
    cruise := fun i => cruise (h.good i)
    unit := h.unit
    mass_current := {
      t := ⟨_, hn.add h₀.mass, fun i => by
        rw [map_add, (h.good i).n, playY_intQ, map_sub, sub_add_cancel, mul_one]⟩
      z := ⟨_, u.congr fun _ => mul_one _⟩
      a := ang.congr fun _ => mul_one _
    }
    axial_current := ⟨_, {
      t := u
      z := h.exists_moment (h.u.mul h.u) (fun i => (tu i).mul (tu i))
      a := uv.congr fun _ => mul_comm .. }⟩
    angular_current := ⟨ang, ⟨_, uv⟩, h.square⟩
    area := hy
    height := hz
    pressure := hp
    raw := ⟨_, hr.neg, fun i => by rw [map_neg, (h.good i).raw_eq, neg_neg]⟩
  }⟩

end Profile

/-! ## Reading a compact layer -/

/-- Match the layer variables to row and drive data in the quotient. -/
public structure Reads (e : Reach) (b : Bank) (o : Duo Mom) (d : Duo Drive)
    (l : Layer (CY e)) : Prop where
  n₀ : Shadow e (fun _ => intQ (m b)) l.n₀
  mass : Shadow e (fun i => (o i).n) l.b
  flux : Shadow e (fun i => (o i).j) l.j
  z : Shadow e (fun i => (d i).dY) l.z
  p : Shadow e (fun i => (d i).p) l.p
  g : Shadow e (fun i => (o i).g) l.g

variable [KPop] [DPop] [ElasticDrive.BaseLaw]

lemma Profile.reads {b d X} (h : Profile b d X)
    (ho : Tight (fun i => (X i).output) tick)
    (hd : Halo e (fun i => (d i).dY) tick) (hp : Halo e (fun i => (d i).p) tick) :
    ∃ l, Reads e b (fun i => (X i).output) d l := by
  obtain ⟨n₀, _, h₀⟩ := rest e b
  obtain ⟨n, hn, dn⟩ := small_shadow (ho.fst.halo e fun i => (h.good i).output.n.macro)
  obtain ⟨j, hj, _⟩ := small_shadow (ho.snd.fst.halo e fun i => (h.good i).output.j.macro)
  obtain ⟨z, hz, dz⟩ := small_shadow hd
  obtain ⟨p, hp, _⟩ := small_shadow hp
  obtain ⟨y, hy, dy, hy'⟩ := area_shadow b hz dz
  obtain ⟨v, r, shy, hg, k⟩ := h.agrees h₀ hn hj hy hz hp
  let l : Layer (CY e) := {
    n₀ := n₀
    n := n + n₀
    j := j
    v := v
    y := y
    z := z
    p := p
    r := r
    area := dy
    density := Algebraic.deep_add dn h₀.small
    density₀ := h₀.small
    vel := fun ha => shy.mul (shy_cm ha)
    area_dt := hy'
    mean₀ := h₀.mean
    dt₀ := h₀.mass_dt
    mass := k.mass
    axial := by simpa only [map_add, h₀.axial_dt, add_zero] using k.axial
    angle := k.angular
    radial := k.radial }
  exact ⟨l, h₀.mass, hn.rewrite (add_sub_cancel_right ..).symm, hj, hz, hp, hg⟩

public abbrev Scan (e : Reach) (s : Duo State) (b : Bank) :=
  Reads e b (fun i => (s i).rows b) (fun i => (s i).drive b)

/-- A compact layer satisfies the abstract equations. -/
public lemma scan [GratingSpectrum] [Ride.Solver] [Wake.Factory] [Capacity] [Playbook]
    [CastFullLaw] [FullBounds]
    (e : Reach) {s} (hs : Full s) (hb : (fun i => (s i).rows) ∈ rowBox) (b : Bank) :
    ∃ l, Scan e s b l := by
  have hx := FullBounds.bounds hs
  have k : Real.exp (-0.30) ≤ tick := by unfold tick; tfast
  have k' : Real.exp (-0.4) ≤ tick := by unfold tick; tfast
  have hy := (hx.dY b).fits
  have h : Profile b (fun i => (s i).drive b) (fun i => (s i).active b) := {
    good := fun i => CastFullLaw.good hs i b
    unit := fun i => area_unit b ((hy.bound.all i).norm_const.trans k)
    tight := ⟨fun i => (CastFullLaw.good hs i b).norm, CastFullLaw.diff hs b⟩ }
  have eq := funext fun i => CastFullLaw.output hs i b
  unfold Scan
  rw [← eq]
  refine h.reads ?_ ((from_fits hy e).mono k) ((from_fits (hx.p b).fits e).mono k)
  rw [eq]
  exact ⟨fun i => (hb.1 i b).norm.trans k', (hb.2 b).norm.trans k'⟩

end HarmonicTransfer.Wall.Inertia

end

end OAI.MathematicalPhysics.NavierStokes
