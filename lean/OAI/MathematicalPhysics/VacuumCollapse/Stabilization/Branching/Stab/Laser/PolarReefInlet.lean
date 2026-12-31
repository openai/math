module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.PolarReefCove
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayTailPolar
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polarization
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

/-!
# Apertures, overlap and incoming section in a patch

Lanes here are *local*, simply from point-polar coordinates of a cove.
In particular phases are already available on the whole off-axis patch on
each side, and we do not need to stitch them. Labels use the local clock
normalization (time at the vertex in the local chart). Section and overlap
are in the patch's Eulerian coordinates.

`Inlet` is single-scale data; `Harbor` a family over a pier. `FluxOK`
is an independent hypothesis enabling Lorenz/TT propagation. This file
also gives basic geometric facts not requiring radial ODEs.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section
open scoped SmoothBranching.Ultra.Grow

section
namespace Polar.Reef
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

open SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg GlobalK SmoothBranching.Ultra Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open SmoothBranching.Stab.Port MeasureTheory

structure Inlet where
  c : Cove
  /-- Time aperture width. -/
  tw : ℝ
  spread : ℝ
  flux : V 4 → ℝ

/-! ## Operators -/

namespace Cove

variable (c : Cove)

def k (s : Half) := grad (c.φ s)

def tc (s : Half) (x : V 4) := (c.lc x).tc (c.k s x)
def velocity (s : Half) (x : V 4) := (c.lc x).vel (c.k s x)
def rate (s : Half) (x : V 4) := (c.lc x).phaseRate (jCov (c.φ s) x)

end Cove

namespace Inlet

variable (q : Inlet)

def size (l : Label) : ℝ :=
  (l.1 / q.tw) ^ 2 + (rad l.2 / q.spread) ^ 2

def labels := {l | q.size l < 16}

structure Core : Prop extends q.c.Core where
  tw_pos : 0 < q.tw
  tw_small : 4 * q.tw ≤ q.c.L / 100
  spread_pos : 0 < q.spread
  spread_small : 4 * q.spread ≤ 1 / 8

def hole := q.c.chart '' {z | |z 0| ≤ q.c.L ∧ rz z ≤ 2 * q.c.L}

def overlap (d : ℝ) := q.c.diamond d \ q.hole

def launch (s : Half) (x : V 4) := q.c.origin s (q.c.toChart x)

def label (s : Half) (x : V 4) := skyLabel (q.launch s x)

structure On (s : Half) (l : Label) (x : V 4) : Prop where
  small : l ∈ q.labels
  mem : x ∈ q.c.diamond q.c.maxT
  off_axis : sp (q.c.toChart x) ≠ 0
  eq : q.launch s x = domePoint l

def lane (s : Half) (w : ℝ) : Set (V 4) := {x | ∃ l, q.On s l x ∧ q.size l < w}

def aperture (d : ℝ) := {x | x ∈ q.overlap d ∧ ∃ s, x ∈ q.lane s 10}

open Classical in
/-- Eulerian point at a given Eulerian time on the spoke labeled `l`.
Only specified when the point is in the patch, including the vertex. -/
def point (l : Label) (t : ℝ) : V 4 :=
  if t = q.c.clock l.1 then q.c.center l.1
  else Classical.epsilon fun x => x 0 = t ∧ ∃ s, q.On s l x

def stamp (s : Half) := q.c.clock (s.sign * (2 * q.c.L))

def seam (s : Half) (l : Label) := q.point l (q.stamp s)

/-! ## Flux and short reading -/

/-- Regularized flux on signed radial coordinate. -/
def density (p : Label × ℝ) : ℝ :=
  if p.2 = 0 then skyDir p.1.2 2
  else p.2 ^ 2 * q.flux (q.c.image (q.c.cone.route (p.1.pnt p.2)))

structure FluxOK : Prop where
  cd {s l x} : q.On s l x → ContDiffAt ℝ ∞ q.flux x
  pos {s l x} : q.On s l x → 0 < q.flux x
  rate {s l x} : q.On s l x →
    fderiv ℝ q.flux x (q.c.velocity s x) =
      Reduced.ttRate (q.c.state x) (jCov (q.c.φ s) x) * q.flux x
  density_cd {p l} : p ∈ Fleet.polar q.c.maxT → l ∈ q.labels →
    q.c.cone.launch p = l.pnt p.r → ContDiffAt ℝ ∞ q.density (l, p.r)

open Classical in
/-- Local outgoing emission. -/
def emission (Z : Label → ℝ) : MeanFn := fun x =>
  if q.On .out (q.label .out x) x then
    (q.flux x * Z (q.label .out x)) • Reduced.emit (q.c.base x) (q.c.k .out x)
  else 0

/-- Rate of forced phase reading. -/
def rhs (w : MeanFn) (x : V 4) : ℝ :=
  q.c.h (q.c.φ .back) w x / q.c.tc .back x

/-- Short reading from the incoming section to the vertex. -/
def readShort (w : MeanFn) (l : Label) :=
  ∫ t in q.stamp .back..q.c.clock l.1, q.rhs w (q.point l t)

def Edible (w : MeanFn) (l : Label) :=
  IntervalIntegrable (fun t => q.rhs w (q.point l t)) volume (q.stamp .back) (q.c.clock l.1)

end Inlet

/-! ## Family -/

structure Harbor where
  q : Hy Inlet
  L : ℝ
  «ω» : Scale

/-- Jet budget on varying domains; additionally, internal boundedness
(include even unbounded degrees, no uniformity then). -/
structure Fenced {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (β : Budget) (U : Hy (Set X)) (f : Hy (X → Y)) : Prop where
  jet (x : Hy X) : Ev (x ∈ U) → AllJetAt β 1 f x
  smooth : Ev (∀ x ∈ U, ContDiffAt ℝ ∞ f x)
  bounded : Ev (∀ k : ℕ, ∃ C : ℝ, ∀ x ∈ U, jnorm k f x ≤ C)

namespace Harbor

variable (h : Harbor)

def pier : Pier := ⟨h.q.c, h.L, h.q.spread, h.ω⟩

def Range (d : ℝ) := RangeOf h.L d

structure Core : Prop where
  core : Ev h.q.Core
  pier : h.pier.Core
  tw_lower : 1 ≲ h.q.tw

def FluxOK := Ev h.q.FluxOK

/-- A wave on the overlap. -/
structure WaveAt (d : ℝ) (n : ℕ) (β : Budget) (s : Half) (B : Hy WaveFn) : Prop where
  regular : Fenced β {z | z.1 ∈ h.q.overlap d} B
  musical : ∃ m : ℕ, Ev (∀ x ∈ h.q.overlap d, Musical m n (fun t => B (x, t)))
  support (z : Hy (V 4 × ℝ)) : Ev (z.1 ∈ h.q.overlap d) → Ev (B z ≠ 0) →
    ∃ l : Hy Label, Near (𝓝 0) (h.q.size l) ∧ Ev (h.q.On s l z.1)

end Harbor

private theorem cast_inf (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)

namespace Fenced
open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.JGrow

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {β : Budget} {U T : Hy (Set X)} {f g : Hy (X → Y)}

lemma tame (h : Fenced β U f) (x : Hy X) (hx : Ev (x ∈ U)) : TameAt β f x :=
  ⟨h.jet x hx, fun _ => (h.smooth.and hx).mono fun h => h.1 _ h.2⟩

lemma of_tame (h : ∀ x : Hy X, Ev (x ∈ U) → TameAt β f x)
    (b : Ev (∀ k : ℕ, ∃ C : ℝ, ∀ x ∈ U, jnorm k f x ≤ C)) :
    Fenced β U f :=
  ⟨fun x hx => (h x hx).jet, ev_forall.mpr fun x => ev_imp.mpr fun hx => (h x hx).sm, b⟩

lemma compact (h : ∀ x : Hy X, Ev (x ∈ U) → TameAt β f x) (c : Ev (IsCompact U)) :
    Fenced β U f := by
  have s : Ev (∀ x ∈ U, ContDiffAt ℝ ∞ f x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (h x hx).sm
  apply of_tame h
  filter_upwards [s, c] with i s c k
  obtain ⟨C, hC⟩ := c.exists_bound_of_continuousOn (f := jnorm k f)
    (fun _ hx => ((s _ hx).of_le (cast_inf _)).continuousAt_jnorm.continuousWithinAt)
  exact ⟨C, fun x hx => (le_abs_self _).trans (hC x hx)⟩

lemma mono (h : Fenced β U f) (he : Ev (T ⊆ U)) : Fenced β T f := by
  apply of_tame (fun x hx => h.tame x ((he.and hx).mono fun a => a.1 a.2))
  filter_upwards [he, h.bounded] with i he b k
  obtain ⟨C, h⟩ := b k
  exact ⟨C, fun _ hx => h _ (he hx)⟩

lemma mono_budget {γ : Budget} (h : Fenced β U f) (he : β ≤ γ) : Fenced γ U f :=
  of_tame (fun x hx => (h.tame x hx).mono_budget he) h.bounded

lemma congr (h : Fenced β U f) (he : Ev (∀ x ∈ U, g =ᶠ[𝓝 x] f)) :
    Fenced β U g := by
  apply of_tame (fun x hx => (h.tame x hx).congr ((he.and hx).mono fun a => a.1 _ a.2))
  filter_upwards [he, h.bounded] with i he b k
  obtain ⟨C, h⟩ := b k
  exact ⟨C, fun _ hx => le_trans (jnorm_congr (he _ hx)).le (h _ hx)⟩

lemma zero : Fenced (Y := Y) β U 0 :=
  of_tame (fun _ _ => .zero) (.of_forall fun _ => ⟨0, fun _ _ => jnorm_zero_fun.le⟩)

lemma add (h : Fenced β U f) (k : Fenced β U g) : Fenced β U (f + g) := by
  apply of_tame (fun x hx => (h.tame x hx).add (k.tame x hx))
  filter_upwards [h.bounded, k.bounded, h.smooth, k.smooth] with i b c m n j
  obtain ⟨C, hC⟩ := b j
  obtain ⟨D, hD⟩ := c j
  refine ⟨C + D, fun x hx => ?_⟩
  exact (jnorm_add ((m _ hx).of_le (cast_inf j)) ((n _ hx).of_le (cast_inf j))).trans
    (add_le_add (hC x hx) (hD x hx))

lemma smul {a : Hy ℝ} (h : Fenced β U f) (ha : a ≲[β] 1) :
    Fenced β U (a • f) := by
  refine of_tame (fun x hx => ?_) ?_
  · change TameAt β (fun y => a • f y) x
    jgrow [ha, h.tame x hx]
  filter_upwards [h.bounded, h.smooth] with i b m j
  obtain ⟨C, hC⟩ := b j
  refine ⟨‖a‖*C, fun x hx => ?_⟩
  rw [jnorm_const_smul _ ((m _ hx).of_le (cast_inf j))]
  exact mul_le_mul_of_nonneg_left (hC _ hx) (norm_nonneg _)

lemma neg (h : Fenced β U f) : Fenced β U (-f) := by
  simpa using h.smul (a := -1) (by ugrow [])

lemma sub (h : Fenced β U f) (k : Fenced β U g) : Fenced β U (f - g) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

end Fenced

/-! ## Inlet geometry -/

namespace Inlet

variable (q : Inlet)

lemma cd_size : ContDiff ℝ ∞ q.size := by
  have h : ContDiff ℝ ∞ (fun l : Label => (rad l.2 / q.spread) ^ 2) := by
    simp only [div_pow]
    exact (contDiff_sq_rad.comp contDiff_snd).div_const _
  exact ((contDiff_fst.div_const _).pow 2).add h

lemma labels_open : IsOpen q.labels := isOpen_lt q.cd_size.continuous continuous_const

lemma zero_label : 0 ∈ q.labels := by
  change q.size 0 < 16
  norm_num [size]

lemma overlap_mono {d d' : ℝ} (hd : d ≤ d') : q.overlap d ⊆ q.overlap d' :=
  fun _ h => ⟨q.c.diamond_mono hd h.1, h.2⟩

lemma lane_mono {a b : ℝ} (s) (h : a ≤ b) : q.lane s a ⊆ q.lane s b := by
  rintro _ ⟨l, hl, he⟩; exact ⟨l, hl, he.trans_le h⟩

variable {q} {s : Half} {l : Label} {x z : V 4}

lemma On.label (h : q.On s l x) : q.label s x = l := by
  rw [Inlet.label, h.eq, Chart.skyLabel_domePoint]

lemma On.phase (h : q.On s l x) : q.c.φ s x = l.1 := congrArg Prod.fst h.eq

lemma emission_on (Z : Label → ℝ) (h : q.On .out l x) :
    q.emission Z x = (q.flux x * Z l) • Reduced.emit (q.c.base x) (q.c.k .out x) := by
  rw [emission, h.label, ite_eq_left h]

namespace Core

variable (g : q.Core) {d : ℝ}
include g

theorem short (hl : l ∈ q.labels) : |l.1| < q.c.L / 100 := by
  have e : (|l.1| / q.tw) ^ 2 < (4 : ℝ) ^ 2 := by
    change (l.1 / q.tw) ^ 2 + (rad l.2 / q.spread) ^ 2 < _ at hl
    rw [div_pow, sq_abs, ← div_pow]
    linarith only [hl, sq_nonneg (rad l.2 / q.spread)]
  exact ((div_lt_iff₀ g.tw_pos).mp (lt_of_pow_lt_pow_left₀ _ (by norm_num) e)).trans_le g.tw_small

theorem narrow (hl : l ∈ q.labels) : rad l.2 < 1 / 8 := by
  have e : (rad l.2 / q.spread) ^ 2 < (4 : ℝ) ^ 2 := by
    change (l.1 / q.tw) ^ 2 + (rad l.2 / q.spread) ^ 2 < _ at hl
    linarith only [hl, sq_nonneg (l.1 / q.tw)]
  exact ((div_lt_iff₀ g.spread_pos).mp
    (lt_of_pow_lt_pow_left₀ _ (by norm_num) e)).trans_le g.spread_small

theorem dome (hd : 8 * q.c.L ≤ d) (hl : l ∈ q.labels) : Dome d (domePoint l) :=
  ⟨(g.short hl).trans_le (by linarith only [hd, g.L_pos]),
    rad_skyDir ((g.narrow hl).trans (by norm_num)).le⟩

theorem punct (h : q.On s l x) (hd : d ≤ q.c.maxT) (hx : x ∈ q.c.diamond d) :
    Polar.punct d (q.c.toChart x) :=
  ⟨g.toChart_mem hd hx, rad_pos_iff.mpr h.off_axis⟩

theorem north (h : q.On s l x) : 0.99 < (q.launch s x).2 2 := by
  rw [h.eq]
  change 0.99 < √(1 - rad l.2 ^ 2)
  apply (Real.lt_sqrt (by norm_num)).mpr
  have hl := pow_lt_pow_left₀ (g.narrow h.small) (rad_nonneg _) (by decide : 2 ≠ 0)
  linarith only [hl]

theorem sight_north (h : q.On s l x) :
    0.98 < (sight s (q.c.toChart x)).2 2 := by
  have ht : (q.launch s x).2 2 - (sight s (q.c.toChart x)).2 2 < 0.01 :=
    lt_of_le_of_lt ((le_abs_self _).trans
      ((norm_le_pi_norm ((q.launch s x).2 - (sight s (q.c.toChart x)).2) 2).trans (norm_le_rad _)))
      (g.toCore.sight_close le_rfl (g.punct h le_rfl h.mem))
  linarith only [g.north h, ht]

theorem unique {s' : Half} {l' : Label} (h : q.On s l x) (h' : q.On s' l' x) :
    s = s' ∧ l = l' := by
  have e : s = s' := by
    have a := g.sight_north h
    have b := g.sight_north h'
    cases s <;> cases s' <;> try rfl
    all_goals simp [sight, Half.sign] at a b; linarith only [a, b]
  cases e; exact ⟨rfl, h.label.symm.trans h'.label⟩

theorem launch_cd (h : q.On s l x) : ContDiffAt ℝ ∞ (q.launch s) x :=
  (g.origin_cd le_rfl (g.punct h le_rfl h.mem)).comp _ (g.toChart_cd h.mem)

theorem label_cd (h : q.On s l x) : ContDiffAt ℝ ∞ (q.label s) x :=
  Chart.skyLabel_cd.comp_contDiffAt _ (g.launch_cd h)

theorem near_on (h : q.On s l x) : ∀ᶠ y in 𝓝 x, q.On s (q.label s y) y := by
  have c := (g.launch_cd h).continuousAt
  have v : q.label s x ∈ q.labels := h.label.symm ▸ h.small
  have w : 0 < (q.launch s x).2 2 := (by norm_num : (0 : ℝ) < 0.99).trans (g.north h)
  filter_upwards [(g.diamond_open le_rfl).mem_nhds h.mem,
    (continuous_sp.continuousAt.comp (g.toChart_cd h.mem).continuousAt).eventually_ne h.off_axis,
    (g.label_cd h).continuousAt (q.labels_open.mem_nhds v),
    ((continuous_apply 2).continuousAt.comp c.snd) (Ioi_mem_nhds w)]
    with y hy o m n
  change 0 < (q.launch s y).2 2 at n
  have hp := g.origin_dome (s := s) le_rfl ⟨g.toChart_mem le_rfl hy, rad_pos_iff.mpr o⟩
  exact ⟨m, hy, o, (Chart.domePoint_skyLabel hp.2 n.le).symm⟩

theorem lane_open (s w) : IsOpen (q.lane s w) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨l, h, n⟩
  rw [← h.label] at n
  filter_upwards [g.near_on h, (q.cd_size.continuous.continuousAt.comp
    (g.label_cd h).continuousAt) (Iio_mem_nhds n)] with y h n using ⟨_, h, n⟩

theorem on_iff (hd : d ≤ q.c.maxT) (hz : Polar.punct d z) (hl : l ∈ q.labels) :
    q.On s l (q.c.chart z) ↔ q.c.origin s z = domePoint l := by
  have hm := dia_mono hd hz.1
  have e : q.launch s (q.c.chart z) = q.c.origin s z := by rw [launch, g.left_inv hm]
  rw [← e]
  exact ⟨On.eq, fun he => ⟨hl, ⟨_, hm, rfl⟩, by rw [g.left_inv hm]; exact rad_pos_iff.mp hz.2, he⟩⟩

theorem hole_diamond : q.hole ⊆ q.c.diamond (8 * q.c.L) := by
  apply image_mono
  rintro z ⟨h, k⟩
  change |z 0| + 2 * rz z < _
  linarith only [h, k, g.L_pos]

theorem overlap_iff (hd : d ≤ q.c.maxT) (hx : x ∈ q.c.diamond d) :
    x ∈ q.overlap d ↔ q.c.L < |q.c.toChart x 0| ∨ 2 * q.c.L < rz (q.c.toChart x) := by
  have he : x ∈ q.hole ↔ |q.c.toChart x 0| ≤ q.c.L ∧ rz (q.c.toChart x) ≤ 2 * q.c.L := by
    constructor
    · rintro ⟨z, ⟨h, k⟩, rfl⟩
      have hz : |z 0| + 2 * rz z < 16 * q.c.L := by linarith only [h, k, g.L_pos]
      rw [g.left_inv hz]
      exact ⟨h, k⟩
    · exact fun h => ⟨_, h, g.right_inv (q.c.diamond_mono hd hx)⟩
  rw [overlap, Set.mem_sdiff, he, not_and_or, not_le, not_le, and_iff_right hx]

theorem overlap_open (hd : d ≤ q.c.maxT) : IsOpen (q.overlap d) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x h
  have c := (g.toChart_cd (q.c.diamond_mono hd h.1)).continuousAt
  have a := ((continuous_apply 0).continuousAt.comp c).abs
  have b := continuous_rad.continuousAt.comp (continuous_sp.continuousAt.comp c)
  rcases (g.overlap_iff hd h.1).mp h with ht|hr
  · filter_upwards [(g.diamond_open hd).mem_nhds h.1, a (Ioi_mem_nhds ht)]
      with y hy h using (g.overlap_iff hd hy).mpr (.inl h)
  · filter_upwards [(g.diamond_open hd).mem_nhds h.1, b (Ioi_mem_nhds hr)]
      with y hy h using (g.overlap_iff hd hy).mpr (.inr h)

/-- Separation from axis inside overlap on either lane. -/
theorem overlap_radius (hd : d ≤ q.c.maxT) (hx : x ∈ q.overlap d) (h : q.On s l x) :
    q.c.L / 2 < rz (q.c.toChart x) := by
  rcases (g.overlap_iff hd hx.1).mp hx with ht|hr
  · let z := q.c.toChart x
    have e : |z 0 - (q.launch s x).1| ≤ 1.05 * |s.sign * rz z| :=
      g.star.launch_time (signed_mem s (g.toChart_mem le_rfl h.mem) h.off_axis)
    rw [h.eq, abs_mul, s.abs_sign, abs_of_nonneg (show 0 ≤ rz z from rad_nonneg _)] at e
    change |z 0 - l.1| ≤ _ at e
    have e' := abs_sub_abs_le_abs_sub (z 0) l.1
    linarith only [e, e', ht, g.short h.small, g.L_pos]
  · linarith only [hr, g.L_pos]

end Core
end Inlet

namespace Harbor.Core

variable {h : Harbor} (G : h.Core)
include G

lemma range {d} (hd : h.Range d) : Ev (h.q.c.Range d) := G.pier.range hd

lemma top {d} (hd : h.Range d) : Ev (d < h.q.c.maxT) := G.pier.top hd

lemma L_pos : 0 < h.L := G.pier.L_pos

lemma tw_order : h.q.tw ≐ 1 := by
  refine ⟨Bound.of_le (G.core.mono fun g => g.tw_pos.le) ?_, G.tw_lower⟩
  filter_upwards [G.core] with i g
  have e := g.small
  unfold Cove.maxT at e
  linarith only [g.tw_small, e]

lemma spotted_domePoint (l : Hy Label) :
    h.pier.Spotted (domePoint l) ↔ Near (𝓝 0) (h.q.size l) := by
  rw [G.pier.spotted_domePoint, near_zero_iff]
  change _ ∧ rad l.2 ≺ h.q.spread ↔ _
  have e : Ev (0 < h.q.spread) := G.pier.spread_pos
  unfold Inlet.size
  constructor
  · rintro ⟨a, b⟩; ugrow [a, b, e, G.tw_order]
  · intro a; constructor <;> ugrow [a, e, G.tw_order]

lemma spotted_iff {u : Hy SkyPt} (hu : Ev (rad u.2 = 1)) :
    h.pier.Spotted u ↔ ∃ l : Hy Label, Near (𝓝 0) (h.q.size l) ∧ Ev (u = domePoint l) := by
  rw [G.pier.spotted_iff hu]
  refine exists_congr fun l => ?_
  rw [← and_assoc, ← G.pier.spotted_domePoint, G.spotted_domePoint]

lemma active_iff {z : Hy (V 4)} (s : Half)
    (hz : Ev (punct h.q.c.maxT z)) :
    h.pier.Active s z ↔ ∃ l : Hy Label, Near (𝓝 0) (h.q.size l) ∧
      Ev (h.q.On s l (h.q.c.chart z)) := by
  rw [Pier.Active, G.spotted_iff]
  · refine exists_congr fun l => and_congr_right fun hl => ?_
    have hm : Ev (l ∈ h.q.labels) := hl.mem (Iio_mem_nhds (show (0 : ℝ) < 16 by norm_num))
    constructor
    · intro e
      filter_upwards [e, hz, G.core, hm] with i e hz g hl using (g.on_iff le_rfl hz hl).mpr e
    · intro e
      filter_upwards [e, hz, G.core, hm] with i e hz g hl using (g.on_iff le_rfl hz hl).mp e
  · filter_upwards [G.core, hz] with i g hz using (g.origin_dome le_rfl hz).2

end Harbor.Core

namespace Harbor.WaveAt

variable {h : Harbor} {d : ℝ} {n : ℕ} {β : Budget} {s : Half}
    {B C : Hy WaveFn}

lemma zero : h.WaveAt d n β s 0 where
  regular := .zero
  musical := ⟨0, .of_forall (fun _ _ => .zero)⟩
  support _ _ hn := by
    obtain ⟨i, hn⟩ := hn.exists_point; exact (hn rfl).elim

lemma mono {d' : ℝ} (hb : h.WaveAt d n β s B) (hd : d' ≤ d) :
    h.WaveAt d' n β s B where
  regular := hb.regular.mono (.of_forall (fun hx => h.q.overlap_mono hd hx))
  musical :=
    let ⟨m, e⟩ := hb.musical
    ⟨m, e.mono fun e _ hx => e _ (h.q.overlap_mono hd hx)⟩
  support z hz := hb.support z (hz.mono fun hx => h.q.overlap_mono hd hx)

lemma add (hb : h.WaveAt d n β s B) (hc : h.WaveAt d n β s C) :
    h.WaveAt d n β s (B + C) where
  regular := hb.regular.add hc.regular
  musical := by
    obtain ⟨m, b⟩ := hb.musical
    obtain ⟨m', c⟩ := hc.musical
    refine ⟨max m m', ?_⟩
    filter_upwards [b, c] with i b c x hx
    exact ((b x hx).mono (le_max_left ..)).add ((c x hx).mono (le_max_right ..))
  support z hz hn := by
    by_cases e : Ev (B z = 0)
    · apply hc.support z hz
      filter_upwards [hn, e] with i hn e
      rwa [Pi.add_apply, e, zero_add] at hn
    · exact hb.support z hz (ev_not.mpr e)

lemma smul {a : Hy ℝ} (hb : h.WaveAt d n β s B) (ha : a ≲[β] 1) :
    h.WaveAt d n β s (a • B) where
  regular := hb.regular.smul ha
  musical :=
    let ⟨m, e⟩ := hb.musical
    ⟨m, e.mono fun e _ hx => (e _ hx).const_smul a⟩
  support z hz hn := hb.support z hz (hn.mono fun h e => h (by rw [Pi.smul_apply, e, smul_zero]))

lemma neg (hb : h.WaveAt d n β s B) : h.WaveAt d n β s (-B) := by
  simpa using hb.smul (a := -1) (by ugrow [])

lemma sub (hb : h.WaveAt d n β s B) (hc : h.WaveAt d n β s C) :
    h.WaveAt d n β s (B - C) := by
  simpa only [sub_eq_add_neg] using hb.add hc.neg

end Harbor.WaveAt

namespace Inlet

variable {q : Inlet} {w v : MeanFn} {l : Label}

lemma rhs_add (q : Inlet) (w v : MeanFn) (x) : q.rhs (w + v) x = q.rhs w x + q.rhs v x := by
  unfold rhs Cove.h
  rw [Pi.add_apply, map_add, ← add_div]
  simp only [symb, boxJet, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

lemma rhs_smul (q : Inlet) (a : ℝ) (w : MeanFn) (x) :
    q.rhs (a • w) x = a * q.rhs w x := by
  unfold rhs Cove.h
  rw [Pi.smul_apply, map_smul, symb_smul, mul_div_assoc]

lemma Edible.add (hw : q.Edible w l) (hv : q.Edible v l) : q.Edible (w + v) l := by
  simp only [Edible, rhs_add]
  exact IntervalIntegrable.add hw hv

lemma Edible.smul (hw : q.Edible w l) (a : ℝ) : q.Edible (a • w) l := by
  simp only [Edible, rhs_smul]
  exact IntervalIntegrable.const_mul hw _

lemma readShort_add (hw : q.Edible w l) (hv : q.Edible v l) :
    q.readShort (w + v) l = q.readShort w l + q.readShort v l := by
  simp only [readShort, rhs_add]
  exact intervalIntegral.integral_add hw hv

lemma readShort_smul (q : Inlet) (a : ℝ) (w : MeanFn) (l : Label) :
    q.readShort (a • w) l = a * q.readShort w l := by
  simp only [readShort, rhs_smul]
  exact intervalIntegral.integral_const_mul a _

end Inlet

lemma Harbor.WaveAt.off {h : Harbor} {d : ℝ} {n : ℕ} {β : Budget} {s : Half}
    {w : Hy WaveFn} (hw : h.WaveAt d n β s w) {a : ℝ} (ha : 0 < a) :
    Ev (∀ z : V 4 × ℝ, z.1 ∈ h.q.overlap d → z.1 ∉ h.q.lane s a → w z = 0) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun hn => ?_
  by_contra he
  obtain ⟨l, hl, hm⟩ := hw.support z hz (ev_not.mpr he)
  apply ev_not.mp hn
  filter_upwards [hm, hl.mem (Iio_mem_nhds ha)] with i hm h using ⟨l, hm, h⟩

/-! ## Spoke geometry at the incoming or outgoing aperture -/

class Tram : Prop where
  seam_on {q : Inlet} {l : Label} (g : q.Core) (s) (hl : l ∈ q.labels) :
    q.On s l (q.seam s l)
  seam_overlap {q : Inlet} {l : Label} (g : q.Core) (s)
      {d} (hd : q.c.Range d) (hl : l ∈ q.labels) :
    q.seam s l ∈ q.overlap d
  seam_time {q : Inlet} {l : Label} (g : q.Core) (s) (hl : l ∈ q.labels) :
    q.seam s l 0 = q.stamp s
  seam_cd {q : Inlet} {l : Label} (g : q.Core) (s) (hl : l ∈ q.labels) :
    ContDiffAt ℝ ∞ (q.seam s) l
  seam_tame {h : Harbor} (g : h.Core) (s) (β : Budget) {l : Hy Label}
      (hl : Ev (l ∈ h.q.labels)) :
    TameAt β (h.q.seam s) l
  point {q : Inlet} (g : q.Core) {s l x} (h : q.On s l x) :
    q.point l (x 0) = x
  point_deriv {q : Inlet} (g : q.Core) {s l x} (h : q.On s l x) :
    HasDerivAt (q.point l) (q.c.velocity s x) (x 0)
  side {q : Inlet} (g : q.Core) {s l x} (h : q.On s l x) :
    0 < s.sign * (x 0 - q.c.clock l.1)
  segment {q : Inlet} (g : q.Core) {s l x} (h : q.On s l x)
      {d} (hd : d ≤ q.c.maxT) (hx : x ∈ q.c.diamond d)
      {t} (ht : t ∈ uIcc (q.c.clock l.1) (x 0)) (hne : t ≠ q.c.clock l.1) :
    q.On s l (q.point l t) ∧ q.point l t 0 = t ∧ q.point l t ∈ q.c.diamond d
  overlap_segment {q : Inlet} (g : q.Core) {s l x} (h : q.On s l x)
      {d} (hd : q.c.Range d) (hx : x ∈ q.overlap d)
      {t} (ht : t ∈ uIcc (q.stamp s) (x 0)) :
    q.On s l (q.point l t) ∧ q.point l t 0 = t ∧ q.point l t ∈ q.overlap d

  phase_unique {h : Harbor} (G : h.Core) {d} (hd : h.Range d) {β γ : Budget} {s : Half}
      {f g : Hy PhaseFn}
      (hf : Fenced β (h.q.overlap d ∩ h.q.lane s 12) f)
      (hg : Fenced γ (h.q.overlap d ∩ h.q.lane s 12) g)
      (he : Ev (∀ x ∈ h.q.overlap d ∩ h.q.lane s 10,
        h.q.c.D (h.q.c.φ s) f x = h.q.c.D (h.q.c.φ s) g x))
      (hs : Ev (∀ l, h.q.size l < 10 → f (h.q.seam s l) = g (h.q.seam s l))) :
    Ev (EqOn f g (h.q.overlap d ∩ h.q.lane s 10))
  wave_unique {h : Harbor} (G : h.Core) {d} (hd : h.Range d) {β γ : Budget} {s : Half}
      {n m : ℕ} {v w : Hy WaveFn}
      (hv : h.WaveAt d n β s v) (hw : h.WaveAt d m γ s w)
      (he : Ev (∀ z : V 4 × ℝ, z.1 ∈ h.q.overlap d ∩ h.q.lane s 10 →
        h.q.c.W (h.q.c.φ s) v z = h.q.c.W (h.q.c.φ s) w z))
      (hs : Ev (∀ l, h.q.size l < 10 →
        ∀ θ, v (h.q.seam s l, θ) = w (h.q.seam s l, θ))) :
    Ev (EqOn v w {z | z.1 ∈ h.q.overlap d})

/-! ## ExteriorTT

We will use Lorenz and TT propagation through a vertex on a patch. It
is useful also on regular, nonfocused lane segments; we expose the form
with arbitrary background and phase fields here.
-/

structure Surround where
  base : MeanFn
  param : V 4 → Reduced.Param
  φ : PhaseFn
  flux : V 4 → ℝ

open EAlg.Reduced

namespace Surround

variable (c : Surround)

def k := grad c.φ

def state (x : V 4) := (c.param x, j2 c.base x)

def lc (x : V 4) := form.lin (c.state x)

def velocity (x : V 4) := (c.lc x).vel (c.k x)
def rate (x : V 4) := (c.lc x).phaseRate (jCov c.φ x)

structure Works (x : V 4) : Prop where
  base_good : Good (c.base x)
  base_cd : ContDiffAt ℝ ∞ c.base x
  param_cd : ContDiffAt ℝ ∞ c.param x
  φ_cd : ContDiffAt ℝ ∞ c.φ x
  cov : c.k x ≠ 0
  eik : ∀ᶠ y in 𝓝 x, bil (psym (c.base y)) (c.k y) (c.k y) = 0
  flux_cd : ContDiffAt ℝ ∞ c.flux x
  pos : 0 < c.flux x
  flux_rate : fderiv ℝ c.flux x (c.velocity x) =
    ttRate (c.state x) (jCov c.φ x) * c.flux x

def Amplitude (I : Set ℝ) (p : ℝ → V 4) (A : ℝ → Ten ℂ) :=
  ∀ t ∈ I, HasDerivWithinAt A (cmul (c.rate (p t)) (A t)) I t

end Surround

class TTAPI : Prop where
  propagate (c : Surround) (p : ℝ → V 4) {I : Set ℝ} (hi : IsPreconnected I)
      (hp : ∀ t ∈ I, c.Works (p t))
      (cd : ∀ t ∈ I, ContDiffAt ℝ ∞ p t)
      (dp : ∀ t ∈ I, HasDerivAt p (c.velocity (p t)) t)
      {A B : ℝ → Ten ℂ} (ha : c.Amplitude I p A) (hb : c.Amplitude I p B)
      {t u : ℝ} (ht : t ∈ I) (hu : u ∈ I) :
    let x := p t
    let y := p u
    let r := c.flux y / c.flux x
    lorOK (c.base x) (c.k x) (A t) → lorOK (c.base x) (c.k x) (B t) →
      lorOK (c.base y) (c.k y) (A u) ∧ lorOK (c.base y) (c.k y) (B u) ∧
      pairTT (c.base y) (A u) (B u) = r • pairTT (c.base x) (A t) (B t) ∧
      intensity (c.base y) (A u) (B u) = r * intensity (c.base x) (A t) (B t)

end Polar.Reef
end

/-! ## Fixed key specialization -/

namespace GlobalK.Key
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray Branching.Stab.Laser.Polar SmoothBranching.Stab.Laser.Polar Polar.Reef

def inlet (K : Key) (i : Fin K.count) : Inlet :=
  ⟨K.cove i, K.fleet.width, K.fleet.width, K.fleet.flux i⟩

def harbor (K : Key) (i : Fin K.count) : Harbor :=
  ⟨K.inlet i, K.fleet.L, K.ω⟩

lemma inlet_size (K : Key) (i : Fin K.count) (l : Label) :
    (K.inlet i).size l = K.fleet.size l := by
  rw [Inlet.size, Fleet.size, div_pow, div_pow, add_div]; rfl

lemma inlet_labels (K : Key) (i : Fin K.count) :
    (K.inlet i).labels = K.fleet.labels := by
  simp only [Inlet.labels, Fleet.labels, inlet_size]

namespace Core

variable {K : Key} (G : K.Core) {i : Fin K.count} {s : Half} {l : Label} {x : V 4}
include G

lemma inlet (i : Fin K.count) : (K.inlet i).Core where
  toCore := G.cove i
  tw_pos := G.geometry.width_pos
  tw_small := G.width_bound
  spread_pos := G.geometry.width_pos
  spread_small := G.width_small.le

lemma harbor (i : Fin K.count) : (K.harbor i).Core where
  core := .of_forall (G.inlet i)
  pier := G.pier i
  tw_lower := by change 1 ≲ K.fleet.width; ugrow [G.geometry.width_pos]

lemma inlet_on (hx : x ∈ K.fleet.diamond i K.fleet.maxT) :
    (K.inlet i).On s l x ↔ K.fleet.On i s l x := by
  let z := K.fleet.toChart i x
  let p := signed s z
  have hz := G.geometry.toChart_mem le_rfl hx
  have e : K.fleet.image i p = x := by
    rw [Fleet.image, point_signed, G.geometry.right_inv hx]
  constructor
  · intro h
    have hp := signed_mem s hz h.off_axis
    have hn := signed_pos s (show sp z ≠ 0 from h.off_axis)
    rw [←e]
    apply ((G.geometry.star i).on_iff hp hn (K.inlet_labels i ▸ h.small)).mpr
    have a := congrArg Prod.fst h.eq
    have b := congrArg Prod.snd h.eq
    exact Prod.ext a
      (Prod.ext ((G.geometry.star i).launch_r hp) b)
  · intro h
    have ho := G.geometry.off_axis h hx
    refine ⟨(K.inlet_labels i).symm ▸ h.small, hx, ho, ?_⟩
    have hr := ((G.geometry.star i).on_iff (signed_mem s hz ho) (signed_pos s ho)
      h.small).mp (by rw [e]; exact h)
    exact congrArg (fun p : Pnt => (p.t, p.u)) hr

lemma inlet_lane (hx : x ∈ K.fleet.diamond i K.fleet.maxT) (s) (w) :
    x ∈ (K.inlet i).lane s w ↔ x ∈ K.lane i s w :=
  exists_congr fun _ => and_congr (G.inlet_on hx) (by rw [inlet_size])

lemma inlet_overlap {d} (hd : d ≤ K.fleet.maxT) :
    (K.inlet i).overlap d = K.overlap i d := by
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨hx, fun j k h => ?_⟩
    have h' := K.fleet.diamond_mono j G.geometry.eight (G.geometry.hole_diamond j h)
    have hm : x - K.fleet.step 0 ∈ K.fleet.diamond i K.fleet.maxT := by
      rw [Fleet.step_zero, sub_zero]
      exact K.fleet.diamond_mono i hd hx
    obtain ⟨rfl, rfl⟩ := G.geometry.diamond_unique hm h'
    rw [Fleet.step_zero, sub_zero] at h
    exact hn h
  · rintro ⟨hx, he⟩
    exact ⟨hx, by change x ∉ K.fleet.hole i; simpa only [Fleet.step_zero, sub_zero] using he i 0⟩

lemma size_near (i : Fin K.count) (l : Hy Label) :
    Near (nhds 0) ((K.inlet i).size l) ↔ Near (nhds 0) l :=
  ((G.harbor i).spotted_domePoint l).symm.trans
    ((G.spotted i _).trans (Chart.domePoint_near l))

lemma inlet_wave {d n β} (hd : d ≤ K.fleet.maxT) (B : Hy WaveFn) :
    (K.harbor i).WaveAt d n β s B ↔ K.WaveAt i d n β s B := by
  have e := G.inlet_overlap (i := i) hd
  unfold Key.harbor
  constructor
  · rintro ⟨⟨r, c, t⟩, m, h⟩
    dsimp only at r c t m h
    rw [e] at r c t m h
    refine ⟨⟨r, c, t⟩, m, ?_⟩
    intro z hz hn
    obtain ⟨l, hl, on⟩ := h z hz hn
    refine ⟨l, (G.size_near i l).mp hl, ?_⟩
    filter_upwards [hz, on] with j hz ha using (G.inlet_on (K.fleet.diamond_mono i hd hz.1)).mp ha
  · rintro ⟨⟨r, c, t⟩, m, h⟩
    rw [← e] at r c t m h
    refine ⟨⟨r, c, t⟩, m, ?_⟩
    intro z hz hn
    obtain ⟨l, hl, ha⟩ := h z hz hn
    refine ⟨l, (G.size_near i l).mpr hl, ?_⟩
    filter_upwards [hz, ha] with j hz ha using (G.inlet_on (K.fleet.diamond_mono i hd hz.1)).mpr ha

end Core
end GlobalK.Key

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
