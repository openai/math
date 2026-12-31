module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Fringe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlLightLantern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlLightHalf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankZoomAPI

/-!
# Matching the slot and exterior solutions

* Polarization. Extend the TT laws from the slot seeds and outgoing wave messages to
the **untapered** free solution, there and on the whole lane. Thus
the first harmonic solves amplitude transport all the way. Use the
TT law for this canonical form and for the through-ray flux: the
ratio to that flux is preserved. Tapering both waves thus gives exactly
the required pair of cutoff factors, even near the far edge of the beam.

* Ordinary geometry for matching (`Ticket`). Reading the exercised lane inequalities in a through-focus slot.
Tagged aperture of either leg and fast-variable wave cutoff there.
Transfer of the slot polarization observations to exterior untapered values.

* Matching with the equations (under zoom compatibility; `Cut`).
Abstract the edge equations and seam value matching from the launch;
they suffice for matching on the entire relevant region of the slot.

* Priced versions (`Tent`). Bring slot data to exterior launch strips and
vice versa, and check the leading wave `lantern` (`Primed`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg WJ Stab.Laser Stab.Laser.Ray
open Stab.Laser.GlobalK (WaveFn PhaseFn)
open Optic
open Ultra Set Filter Topology

open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section Polarization

open EAlg.Reduced Micro Stab.Laser.Polar.Reef

abbrev Song := ℝ → Ten ℝ

variable {s : Site} {c : Bool} {p : Leg} {i : UnitID} {l : Label} {t : ℝ}

/-! ## Canonical wave geometry -/

def milieu (s : Site) (c : Bool) : Surround :=
  ⟨s.mint.base c, s.mint.canon c, s.carrier ∘ putAt c, s.way.flux c⟩

structure Glazed (s : Site) : Prop extends Walk s, RayAligned s where
  domain : s.mint.Domain
  smooth (x) : x ∈ s.exterior → ContDiffAt ℝ ∞ s.carrier x
  k {p : Leg} {l : Label} {t : ℝ} (h : Clear s p l t) :
    (milieu s p.c).k (place s p l t) = (s.way.ζ p.i)⁻¹ • s.way.k p.c (place s p l t)

lemma Clear.glazed_lane (h : Clear s p l t) : place s p l t ∈ s.way.lanes p.c := h.on.lanes

namespace Glazed
variable (G : Glazed s)
include G

lemma bank {y} (hy : y ∈ Way.field) (c) : s.mint.Here c y :=
  ⟨G.domain, (show rad (sp y) < 0.138 from hy).le.trans (by norm_num)⟩

lemma decode_base {y} (hy : y ∈ Way.field) (c) :
    decode ((milieu s c).base y) = s.way.met c y :=
  decode_encode_sliced (G.domain.chamber _ _ (G.bank hy c).radius)

lemma eik (h : Clear s p l t) :
    let m := milieu s p.c
    let y := place s p l t
    bil (psym (m.base y)) (m.k y) (m.k y) = 0 := by
  dsimp only
  rw [G.k h, bil_smul_smul, psym_decode, G.decode_base h.field, bil, Matrix.smul_mulVec,
    dotProduct_smul, ← bil, G.k_null h.glazed_lane, smul_zero, mul_zero]

lemma velocity_deriv (h : Clear s p l t) :
    HasDerivAt (place s p l) ((milieu s p.c).velocity (place s p l t)) t := by
  have := G.place_deriv h
  rw [G.vel h] at this
  exact this

/-- Current in canonical coordinates at the fast phase. -/
def tide (m : Surround) (y : V 4) : V 4 :=
  (Real.exp (House.sigma y) * Real.sqrt |(decode (m.base y)).det| * m.flux y) •
    (-((decode (m.base y))⁻¹ *ᵥ m.k y))

lemma tide_eq (h : Clear s p l t) : tide (milieu s p.c) (place s p l t) =
    (s.way.ζ p.i)⁻¹ • s.way.current p.c (place s p l t) := by
  rw [tide, G.k h, G.decode_base h.field, Matrix.mulVec_smul, ← smul_neg, smul_comm]
  rfl

lemma tide_div (h : Clear s p l t) :
    ∑ j, pd j (tide (milieu s p.c)) (place s p l t) j = 0 := by
  have eq : tide (milieu s p.c) =ᶠ[𝓝 (place s p l t)]
      (s.way.ζ p.i)⁻¹ • s.way.current p.c := by
    filter_upwards [G.near_clear h] with y ⟨k, e⟩
    rw [← e]; exact G.tide_eq k
  simp only [pd, eq.fderiv_eq, fderiv_const_smul_field, Pi.smul_apply,
    smul_apply, ← Finset.smul_sum]
  exact smul_eq_zero.mpr (Or.inr (G.current_div h.glazed_lane))

variable [PolarAPI] [Bank.API]

lemma works (h : Clear s p l t) : (milieu s p.c).Works (place s p l t) := by
  have b := (G.bank h.field p.c).laws
  have ph : ContDiffAt ℝ ∞ (milieu s p.c).φ (place s p l t) :=
    (G.smooth (putAt p.c (place s p l t)) h.cartesian).comp _ (contDiff_putAt _).contDiffAt
  have k : (milieu s p.c).k (place s p l t) ≠ 0 := by
    rw [G.k h]
    exact smul_ne_zero (inv_ne_zero (G.ζ_pos h.has).ne') (G.k_ne h.glazed_lane)
  refine ⟨b.good, b.base_cd, ?_, ph, k, ?_, G.flux_cd h.glazed_lane, G.flux_pos h.glazed_lane, ?_⟩
  · have a : ContDiffAt ℝ ∞ (fun y => (s.mint.par p.c y).val) _ := b.par_cd
    exact a.snd.snd
  · filter_upwards [G.near_clear h] with y ⟨k, e⟩
    rw [← e]; exact G.eik k
  · refine ttRate_flux (b.base_cd.of_le (by decide)) (ph.of_le (by decide))
      b.good k (G.eik h) (σ := House.sigma) ?_
      ((G.flux_cd h.glazed_lane).differentiableAt (by decide)) rfl (G.tide_div h)
    exact (differentiableAt_pi.mp differentiableAt_id 0).const_mul _

end Glazed

/-! ## First harmonic -/

local notation "N" => Matrix SymIx SymIx ℝ

lemma harmon_matrix (L : N) {v : Song} (hv : Continuous v) :
    harmon 1 (fun θ => L *ᵥ v θ) = cmul L (harmon 1 v) := by
  funext i
  simp only [cmul_coord, harmon, Matrix.mulVec, dotProduct, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.real_smul]
  rw [harm_sum]
  · simp only [harm_const_mul]
  · exact fun j _ => continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_apply j).comp hv))

lemma carrier_cmul {ι : Type} (L : Matrix ι SymIx ℝ) (z : Ten ℂ) (θ : ℝ) :
    carrier 1 (cmul L z) θ = L *ᵥ carrier 1 z θ := by
  change (2 : ℝ) • reVec (oscK 1 θ • cmul L z) = L *ᵥ ((2 : ℝ) • reVec (oscK 1 θ • z))
  rw [← map_smul (cmul L), reVec_cmul, Matrix.mulVec_smul]

def MonoSong (v : Song) : Prop :=
  ∀ θ, v θ = carrier 1 (harmon 1 v) θ

lemma MonoSong.zero : MonoSong 0 := by
  intro θ
  change (0 : Ten ℝ) = carrier _ (harmon 1 (fun _ => 0)) θ
  rw [harmon_zero, carrier_zero]

lemma MonoSong.continuous {v : Song} (h : MonoSong v) : Continuous v := by
  rw [funext h]
  exact (trig_carrier ..).continuous

lemma MonoSong.map {v : Song} (h : MonoSong v) (L : N) :
    MonoSong (fun θ => L *ᵥ v θ) := by
  intro θ
  rw [harmon_matrix L h.continuous, carrier_cmul, ← h]

lemma MonoSong.smul {v : Song} (h : MonoSong v) (a : ℝ) :
    MonoSong (fun θ => a • v θ) := by
  intro θ
  rw [harmon_smul, carrier_smul, ← h]

section
variable (s c) (y : V 4)

def note (v : Song) : Ten ℂ := cmul (s.mint.T c y) (harmon 1 v)

lemma note_zero : note s c y 0 = 0 :=
  (congrArg _ (harmon_zero _)).trans (map_zero _)

lemma note_smul (v : Song) (a : ℝ) :
    note s c y (fun θ => a • v θ) = a • note s c y v := by
  rw [note, harmon_smul, ← Complex.coe_smul, map_smul, Complex.coe_smul]; rfl

structure Glow (v : Song) : Prop where
  mono : MonoSong v
  circle : circular (s.mint.base c y) ((milieu s c).k y) (note s c y v)

structure Cross (v w : Song) (z : ℝ) : Prop where
  lor : lorOK (s.mint.base c y) ((milieu s c).k y) (note s c y w)
  press : intensity (s.mint.base c y) (note s c y v) (note s c y w) = s.way.flux c y * z

variable {s c y} {v w : Song}

lemma Glow.zero : Glow s c y 0 :=
  ⟨.zero, by rw [note_zero]; exact .zero⟩

lemma Glow.smul (h : Glow s c y v) (a : ℝ) :
    Glow s c y (fun θ => a • v θ) :=
  ⟨h.mono.smul a, by rw [note_smul]; exact h.circle.real_smul _⟩

lemma Cross.smul {z : ℝ} (h : Cross s c y v w z) (a : ℝ) :
    Cross s c y (fun θ => a • v θ) (fun θ => a • w θ) (a ^ 2 * z) := by
  constructor
  · rw [note_smul]; exact h.lor.real_smul _
  · rw [note_smul, note_smul, intensity_smul_left, intensity_smul_right, h.press]
    ring

variable [Bank.API]

lemma Glow.cart (h : Glow s c y v) (G : Glazed s)
    (hy : y ∈ Way.field) (hx : putAt c y ∈ s.exterior) (θ : ℝ) :
    EAlg.lorenz (s.mint.g (putAt c y)) (Render.rj1 s.carrier (putAt c y)).2 *ᵥ v θ = 0 := by
  have hn : cmul (sC (s.mint.base c y) (grad (s.carrier ∘ putAt c) y))
      (cmul (s.mint.T c y) (harmon 1 v)) = 0 := h.circle.1
  rw [h.mono θ, (G.bank hy c).laws.lorenz_cart (G.smooth _ hx), ← carrier_cmul,
    ← carrier_cmul, hn, carrier_zero]

lemma Glow.merge (h : Glow s c y v) (G : Glazed s)
    (hy : y ∈ Way.field) (hx : putAt c y ∈ s.exterior)
    {c' z} (hz : z ∈ Way.field) (e : putAt c y = putAt c' z) : Glow s c' z v := by
  have M := (G.bank hy c).merge (G.bank hz c') e
  exact ⟨h.mono, (M.lorOK (G.smooth _ hx) _).mp h.circle.1,
    (M.pairTT _ _).symm.trans h.circle.2⟩

end

/-! ## The uncut field -/

structure Flash where
  plan : Plan
  start : Start

section
variable (s) (f : Flash) (p l)

def Flash.showing : WaveFn := paint s f.plan 0 f.start

structure Flash.Active : Prop extends Casting s f.plan 0 f.start where
  voice : f.plan.voice = .wave

def Flash.run (t : ℝ) : Song :=
  fun θ => raw s f.plan 0 f.start p l θ t

def Flash.mode (t : ℝ) : Ten ℂ :=
  note s p.c (place s p l t) (f.run s p l t)

/-- Multipliers for untapered wave transport on a leg. -/
def gen (t : ℝ) : N := (line s .wave p l t).A

def filterFrame (t : ℝ) : N := (line s .wave p l t).F

end

namespace Flash.Active
variable {f : Flash} (A : f.Active s) {u : ℝ}
include A

lemma seen (h : Clear s p l t) :
    (fun θ => f.showing s (cart s p l t, θ)) =
      fun θ => taper s .wave p l t • f.run s p l t θ := by
  rw [← A.voice]; exact funext (A.painted h)

lemma first (h : Fits s i l) (k : Half) :
    f.run s (here i k) l (born s f.plan (here i k) l) = f.start i k l :=
  funext (A.start_here h k)

lemma continuous (h : Clear s p l t) : Continuous (f.run s p l t) := by
  unfold Flash.run
  simp only [← A.pane _ _ _ h]
  exact continuous_iff_continuousAt.mpr fun θ =>
    (A.pane_sm h θ).continuousAt.comp' (continuousAt_const.prodMk_nhds continuousAt_id)

lemma thru (ht : Clear s p l t) (hu : Clear s p l u) (θ : ℝ) :
    filterFrame s p l u *ᵥ f.run s p l u θ =
      ampAlong (gen s p l) t u *ᵥ (filterFrame s p l t *ᵥ f.run s p l t θ) := by
  have D := A.net .wave p l
  refine (ampAlong_mulVec D.conn D.contA
    (g := fun r => filterFrame s p l r *ᵥ f.run s p l r θ) ?_ ht hu).symm
  intro r hr
  have h := A.signal hr θ
  simp only [A.voice, Signal, Pi.zero_apply, Wire.inject, Matrix.mulVec_zero, smul_zero,
    add_zero] at h
  exact h.hasDerivWithinAt

lemma mono (ht : Clear s p l t) (hu : Clear s p l u)
    (h : MonoSong (f.run s p l t)) : MonoSong (f.run s p l u) := by
  have det : (filterFrame s p l u).det ≠ 0 := (A.net _ _ _).det _ hu
  have eq := (((h.map (filterFrame s p l t)).map (ampAlong (gen s p l) t u)).map
    (filterFrame s p l u)⁻¹)
  simpa only [← A.thru ht hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr det), Matrix.one_mulVec] using eq

lemma mode (ht : Clear s p l t) (hu : Clear s p l u) :
    f.mode s p l u = cmul (ampAlong (gen s p l) t u) (f.mode s p l t) := by
  change cmul (filterFrame s p l u) _ = cmul _ (cmul (filterFrame s p l t) _)
  rw [← cmul_mul, ← harmon_matrix _ (A.continuous hu), ← harmon_matrix _ (A.continuous ht)]
  simp only [A.thru ht hu, Matrix.mulVec_mulVec]

omit A in
private lemma deriv_cmul {w : ℝ → N} {w' : N} {I : Set ℝ}
    (h : HasDerivWithinAt w w' I t) (z : Ten ℂ) :
    HasDerivWithinAt (fun r => cmul (w r) z) (cmul w' z) I t :=
  let L : N →L[ℝ] Ten ℂ :=
    ((ContinuousLinearMap.apply ℂ (Ten ℂ) z).restrictScalars ℝ).comp cmulL
  L.hasFDerivAt.comp_hasDerivWithinAt t h

lemma amplitude (p l) :
    (milieu s p.c).Amplitude (road s p l) (place s p l) (f.mode s p l) := by
  have D := A.net .wave p l
  intro t ht
  have d : HasDerivWithinAt (ampAlong (gen s p l) t)
      (gen s p l t * ampAlong (gen s p l) t t) (road s p l) t :=
    ampAlong_hasDerivWithinAt D.conn D.contA ht ht
  rw [ampAlong_self, mul_one] at d
  exact (deriv_cmul d (f.mode s p l t)).congr (fun r => A.mode ht) (A.mode ht ht)

variable [PolarAPI] [Bank.API] [TTAPI]

lemma glow_step (G : Glazed s) (ht : Clear s p l t) (hu : Clear s p l u)
    (h : Glow s p.c (place s p l t) (f.run s p l t)) :
    Glow s p.c (place s p l u) (f.run s p l u) := by
  obtain ⟨lor, _, eq, _⟩ := TTAPI.propagate _ _ (A.net .wave p l).conn
    (fun _ => G.works) (fun _ => G.road_sm) (fun _ k => G.velocity_deriv k)
    (A.amplitude p l) (A.amplitude p l) ht hu h.circle.1 h.circle.1
  exact ⟨A.mono ht hu h.mono, lor, eq.trans (smul_eq_zero.mpr (.inr h.circle.2))⟩

lemma cross_step {g : Flash} (B : g.Active s) (G : Glazed s)
    (ht : Clear s p l t) (hu : Clear s p l u) {z : ℝ}
    (h : Glow s p.c (place s p l t) (f.run s p l t))
    (k : Cross s p.c (place s p l t) (f.run s p l t) (g.run s p l t) z) :
    Cross s p.c (place s p l u) (f.run s p l u) (g.run s p l u) z := by
  obtain ⟨_, lor, _, eq⟩ := TTAPI.propagate _ _ (A.net .wave p l).conn
    (fun _ => G.works) (fun _ => G.road_sm) (fun _ k => G.velocity_deriv k)
    (A.amplitude p l) (B.amplitude p l) ht hu h.circle.1 k.lor
  exact ⟨lor, eq.trans ((congrArg (_ * ·) k.press).trans ((mul_assoc ..).symm.trans
    (congrArg (· * z) (div_mul_cancel₀ _ (G.flux_pos ht.glazed_lane).ne'))))⟩

/-! ## The rendered field -/

def _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Flash.Starts (s : Site) (f : Flash) : Prop :=
  ∀ i k l, Fits s i l →
    Glow s i.origin (place s (here i k) l (born s f.plan (here i k) l)) (f.start i k l)

lemma glow_raw (G : Glazed s) (h : f.Starts s) (k : Clear s p l t) :
    Glow s p.c (place s p l t) (f.run s p l t) := by
  refine A.walk f.plan (P := fun p t => Glow s p.c (place s p l t) (f.run s p l t))
    ?_ ?_ ?_ k
  · intro i m hi
    rw [A.first hi]
    exact h _ _ _ hi
  · intro i hi glow
    unfold Flash.run
    simp only [A.handoff hi]
    have home := A.meet_here hi f.plan.cue
    exact glow.merge G home.field home.cartesian (A.meet_far hi _).field (A.meet_eq hi _).symm
  · exact fun p t k => A.glow_step G (A.born_clear k _) k

lemma glow (G : Glazed s) (h : f.Starts s) {y} (hy : y ∈ Way.field) :
    Glow s c y (fun θ => f.showing s (putAt c y, θ)) := by
  cases he : aim s (putAt c y) with
  | none =>
    simp only [showing, paint, he]
    exact .zero
  | some e =>
    obtain ⟨k, eq⟩ := at_aim he
    rw [← eq, A.seen k]
    exact ((A.glow_raw G h k).merge G k.field k.cartesian hy eq).smul _

lemma cross_out {g : Flash} (B : g.Active s) (G : Glazed s) (h : f.Starts s)
    (k : Clear s (here i .out) l t) (hn : s.way.size i l < 10)
    {z} (hz : Cross s i.origin (place s (here i .out) l (s.way.seam i .out))
      (f.start i .out l) (g.start i .out l) z) :
    Cross s i.origin (place s (here i .out) l t)
      (fun θ => f.showing s (cart s (here i .out) l t, θ))
      (fun θ => g.showing s (cart s (here i .out) l t, θ))
      (Replay.veil (i.slot + s.wait i) t ^ 2 * z) := by
  have taper_eq : taper s .wave (here i .out) l t = Replay.veil (i.slot + s.wait i) t := by
    rw [taper, here_i, Real.smoothTransition.one_of_one_le (by linarith only [hn]), one_mul]
    rfl
  have fit : Fits s i l := k.fits
  have point := A.seam fit .out
  rw [A.seen k, B.seen k, taper_eq]
  refine (A.cross_step B G point k (A.glow_raw G h point) ?_).smul _
  have aa := A.first fit .out
  have bb := B.first fit .out
  rw [born_here _ _ (.inl rfl)] at aa bb
  rw [aa, bb]
  exact hz

end Flash.Active

end Polarization

open Stab.Laser.GlobalK (firstHarmonic)
open Stab.Laser.Polar.Reef Games

section Ordinary

variable {s : Site} {c : Bool} {i : UnitID} {l : Label} {T : ℝ} {h : Half} {x : V 4}

/-! ## Ordinary geometry -/

structure Ticket (s : Site) : Prop extends Glazed s where
  core (i : UnitID) : s.has i → (s.inlet i).Core
  echo_lamp (i : UnitID) : s.has i → ∀ n : ℤ,
    s.inlet (i.shift (n * s.ticks)) = s.inlet i ∧
    s.lamp (i.shift (n * s.ticks)) = s.lamp i

/-- On the largest zoom overlap. -/
structure Seat (s : Site) (i : UnitID) (x : V 4) : Prop where
  has : s.has i
  overlap : x ∈ (s.inlet i).overlap Way.maxT

lemma Seat.of_mem (ht : Range Way.L T) (hi : s.has i) (hx : x ∈ (s.inlet i).overlap T) :
    Seat s i x := ⟨hi, (s.inlet i).overlap_mono (RangeOf.top ht).le hx⟩

lemma first_range : Range Way.L (8 * Way.L) := ⟨le_rfl, by norm_num [Way.L]⟩

namespace Ticket
variable (G : Ticket s)
include G

lemma receives (k : Seat s i x) :
    s.way.blow i x ∈ s.way.diamond i Way.maxT ∧ s.way.blow i x ∈ s.way.exterior i.origin := by
  apply (G.inlet_overlap k.has (s.way.zoomParam s.T i) le_rfl _).mp
  rw [G.zoom_blow k.has]
  exact k.overlap

lemma here_exterior (k : Seat s i x) : s.way.here i x ∈ s.exterior :=
  ⟨_, _, (G.receives k).2, rfl⟩

lemma in_tile (k : Seat s i x) : s.way.blow i x ∈ s.way.tile i :=
  G.diamond_tile k.has le_rfl (G.receives k).1

lemma low (k : Seat s i x) : rad (sp (s.way.blow i x)) < 0.10 :=
  G.centered _ k.has _ (G.in_tile k)

lemma age (k : Seat s i x) : i.age (s.way.blow i x 0) ∈ Icc 0 1 := by
  obtain ⟨a, b⟩ := G.tile_slot k.has (G.in_tile k)
  constructor
  · exact le_trans (by norm_num) a.le
  · linarith only [b, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma age_lt (k : Seat s i x) : i.age (s.way.blow i x 0) < s.H i :=
  (G.age k).2.trans_lt (lt_of_lt_of_le (by norm_num) (G.large k.has))

lemma norm (k : Seat s i x) : ‖x‖ < 1 := by
  have o := (G.core i k.has).overlap_open (show Way.maxT ≤ _ from le_rfl)
  rw [← dist_zero_right x, ← Metric.mem_ball, ← interior_closedBall _ one_ne_zero,
    mem_interior_iff_mem_nhds]
  exact mem_of_superset (o.mem_nhds k.overlap) fun y hy => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (G.blow_mem_tile_iff k.has y).mp (G.in_tile ⟨k.has, hy⟩)

lemma effective (hi : s.has i) : s.way.Effective s.T i :=
  ⟨G.domain, G.w_pos hi, fun y hy =>
    (G.centered _ hi _ ((G.blow_mem_tile_iff hi y).mpr hy.le)).le.trans (by norm_num)⟩

lemma zoomlaws [Bank.ZoomAPI] (k : Seat s i x) : s.way.ZoomLaws s.T i x :=
  (G.effective k.has).laws (G.norm k)

/-! ## Apertures at a seat -/

lemma from_inlet (k : Seat s i x) (on : (s.inlet i).On h (s.way.zoomLabel i l) x) :
    s.way.On i.origin i l (s.way.blow i x) ∧
      wayHalf s i.origin i l (s.way.blow i x 0) = h := by
  apply (G.inlet_on k.has (s.way.zoomParam s.T i) h l (G.receives k).1).mp
  rw [G.zoom_blow k.has]
  exact on

lemma to_inlet (k : Seat s i x) (on : s.way.On i.origin i l (s.way.blow i x)) :
    (s.inlet i).On (wayHalf s i.origin i l (s.way.blow i x 0)) (s.way.zoomLabel i l) x := by
  have a := (G.inlet_on k.has (s.way.zoomParam s.T i) _ l (G.receives k).1).mpr ⟨on, rfl⟩
  rw [G.zoom_blow k.has] at a
  exact a

lemma all_labels (hi : s.has i) (m : Label) : ∃ l, s.way.zoomLabel i l = m :=
  ⟨_, G.zoomLabel_relabel hi m⟩

lemma side {δ} (k : Seat s i x) (hx : x ∈ (s.inlet i).lane h δ) :
    0.9 * Way.L < h.sign * x 0 := by
  obtain ⟨m, o, _⟩ := hx
  obtain ⟨l, rfl⟩ := G.all_labels k.has m
  obtain ⟨on, rfl⟩ := G.from_inlet k o
  have v := G.exterior_leg on (G.receives k).2
  rw [← G.zoom_time k.has, G.zoom_blow k.has] at v
  exact v

lemma lane_young (k : Seat s i x) (hx : x ∈ (s.inlet i).lane h 10) :
    s.way.here i x ∈ s.young := by
  obtain ⟨m, o, hn⟩ := hx
  obtain ⟨l, rfl⟩ := G.all_labels k.has m
  exact ⟨G.here_exterior k, _, _, _, _, (G.from_inlet k o).1, rfl, hn, G.age_lt k⟩

lemma lane_aperture (k : Seat s i x) (hx : x ∈ (s.inlet i).lane h 10) :
    s.way.here i x ∈ s.aperture := by
  obtain ⟨m, o, hn⟩ := hx
  obtain ⟨l, rfl⟩ := G.all_labels k.has m
  exact ⟨G.here_exterior k, _, _, _, _, (G.from_inlet k o).1, rfl, hn,
    by linarith only [G.age_lt k, G.large k.has]⟩

lemma lane_beam {δ} (k : Seat s i x) (hx : s.way.here i x ∈ s.beam δ) :
    ∃ h, x ∈ (s.inlet i).lane h δ := by
  obtain ⟨_, j, l, o, hn, _⟩ := (G.window
    (age := fun j => 1.5 * s.H j) (fun _ hi => by linarith only [G.large hi])
    (G.receives k).2.1).mp hx
  obtain rfl := G.tile_own k.has rfl (G.in_tile k) o
  exact ⟨_, _, G.to_inlet k o, hn⟩

/-! ## Seam points -/

lemma seam_port (f : Fits s i l) (h : Half) :
    (s.inlet i).seam h (s.way.zoomLabel i l) = port s i h l :=
  G.inlet_seam f.has _ f.small h

lemma port_overlap (f : Fits s i l) (h : Half) (ht : Range Way.L T) :
    port s i h l ∈ (s.inlet i).overlap T := by
  apply (s.inlet i).overlap_mono ht.1
  obtain ⟨_, _, a⟩ := G.diamond_seam_point f.has f.small h
  exact (G.inlet_overlap f.has _ Way.eight_le _).mpr a

lemma port_seat (f : Fits s i l) (h : Half) : Seat s i (port s i h l) :=
  Seat.of_mem first_range f.has (G.port_overlap f h first_range)

lemma port_place (hi : s.has i) (h l) :
    s.way.blow i (port s i h l) = place s (here i h) l (s.way.seam i h) :=
  G.blow_zoom hi _

lemma port_on (f : Fits s i l) (h : Half) :
    (s.inlet i).On h (s.way.zoomLabel i l) (port s i h l) := by
  obtain ⟨on, side, _⟩ := G.diamond_seam_point f.has f.small h
  have hx := (G.receives (G.port_seat f h)).1
  rw [G.port_place f.has] at hx
  exact (G.inlet_on f.has _ h l hx).mpr ⟨on, side⟩

lemma port_lane {δ} (f : Fits s i l) (h : Half) (hn : s.way.size i l < δ) :
    port s i h l ∈ (s.inlet i).lane h δ :=
  ⟨_, G.port_on f h, hn⟩

lemma port_gate (hi : s.has i) (h l) :
    s.way.here i (port s i h l) = gate s i h l :=
  congrArg _ (G.port_place hi h l)

/-! ## Echoes -/

lemma rollover (n : ℤ) : s.way.Repeat (n * s.ticks) := G.repeat_echo n

lemma link_repeat (hi : s.has i) (n : ℤ) (x) :
    s.way.link (i.shift (n * s.ticks)) x = s.way.link i x := by
  have R := G.rollover n
  have g : Cyl.Echo s.ticks s.way.g := G.regular.echo_g
  rw [Way.link, Way.link, Way.H, R.basis hi, R.blow hi, House.outL,
    putJac_shift, putAt_dy, g.int_mul]
  rfl

lemma fits_repeat (f : Fits s i l) (n : ℤ) :
    Fits s (i.shift (n * s.ticks)) l :=
  ⟨f.has, by rw [(G.rollover n).size f.has]; exact f.size⟩

lemma port_repeat (f : Fits s i l) (n : ℤ) (h : Half) :
    port s (i.shift (n * s.ticks)) h l = port s i h l := by
  rw [← G.seam_port (G.fits_repeat f n), ← G.seam_port f, (G.echo_lamp _ f.has n).1,
    (G.rollover n).zoomLabel f.has]

lemma catch_repeat (f : Fits s i l) (n : ℤ) (h v) :
    catchWave s (i.shift (n * s.ticks)) h v l = catchWave s i h v l := by
  funext θ
  rw [catchWave, catchWave, G.port_repeat f, G.link_repeat f.has]

lemma seed_repeat (hi : s.has i) (d : Gain) (n : ℤ) :
    s.seed d (i.shift (n * s.ticks)) = s.seed d i := by
  rw [Site.seed, Site.seed, (G.echo_lamp _ hi n).1, (G.echo_lamp _ hi n).2]

/-! ## Transfer through a seam point -/

section
variable [Bank.ZoomAPI]

lemma catch_back (f : Fits s i l) (h : Half) (v : WaveFn) (θ : ℝ) :
    s.way.link i (port s i h l) *ᵥ catchWave s i h v l θ = v (port s i h l, θ) := by
  rw [catchWave, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (G.zoomlaws (G.port_seat f h)).link_det), Matrix.one_mulVec]

local notation "z" => port s i h l
local notation "y" => place s (here i h) l (s.way.seam i h)

lemma catch_note (f : Fits s i l) {v : WaveFn} (hv : Continuous (fun θ => v (z, θ))) :
    cmul (s.way.H i) (note s i.origin y (catchWave s i h v l)) = firstHarmonic v z := by
  rw [note, ← cmul_mul, ← G.port_place f.has h l]
  change cmul (s.way.link i z) (harmon 1 (fun θ => _ *ᵥ v (z, θ))) = _
  rw [harmon_matrix _ hv, ← cmul_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (G.zoomlaws (G.port_seat f h)).link_det), cmul_one]; rfl

omit [Bank.ZoomAPI] in
lemma port_ray (f : Fits s i l) :
    (s.inlet i).c.k h z = (s.way.basis i)ᵀ *ᵥ s.way.k i.origin y ∧
      (s.inlet i).flux z = s.way.ζ i ^ 2 * s.way.flux i.origin y := by
  have here := G.seam f h
  have hx := (G.receives (G.port_seat f h)).1
  rw [G.port_place f.has] at hx
  have on : s.way.On i.origin i l y := here.on
  have leg : s.way.leg i.origin i l (y 0) = h := here.leg
  have k := G.inlet_k on hx (s.way.zoomParam s.T i)
  rw [leg] at k
  exact ⟨k, G.inlet_flux on hx _⟩

lemma port_lor (f : Fits s i l) {v : WaveFn} (hv : Continuous (fun θ => v (z, θ)))
    (hl : lorOK ((s.inlet i).c.base z) ((s.inlet i).c.k h z) (firstHarmonic v z)) :
    lorOK (s.mint.base i.origin y) ((milieu s i.origin).k y)
      (note s i.origin y (catchWave s i h v l)) := by
  have a : (milieu s i.origin).k y = (s.way.ζ i)⁻¹ • s.way.k i.origin y := G.k (p := here i h) (G.seam f h)
  have e : s.mint.base i.origin y = s.way.base i.origin (s.way.blow i z) := by
    rw [G.port_place f.has]; rfl
  rw [e, a]
  rw [(G.port_ray f).1, ← G.catch_note f hv] at hl
  exact (((G.zoomlaws (G.port_seat f h)).lorOK_basis _ _).mp hl).scale _

lemma port_pair (f : Fits s i l) (a b) :
    pairTT ((s.inlet i).c.base z) (cmul (s.way.H i) a) (cmul (s.way.H i) b) =
      pairTT (s.mint.base i.origin y) a b := by
  rw [← G.port_place f.has h l]
  exact (G.zoomlaws (G.port_seat f h)).pairTT a b

lemma catch_intensity (f : Fits s i l) {v w : WaveFn}
    (hv : Continuous (fun θ => v (z, θ))) (hw : Continuous (fun θ => w (z, θ))) :
    intensity ((s.inlet i).c.base z) (firstHarmonic v z) (firstHarmonic w z) =
      intensity (s.mint.base i.origin y)
        (note s i.origin y (catchWave s i h v l)) (note s i.origin y (catchWave s i h w l)) := by
  rw [intensity, ← G.catch_note f hv, ← G.catch_note f hw, ← cmul_star, G.port_pair f]
  rfl

lemma glow (f : Fits s i l) {v : WaveFn}
    (hv : MonoSong (fun θ => v (z, θ)))
    (hc : circular ((s.inlet i).c.base z) ((s.inlet i).c.k h z) (firstHarmonic v z)) :
    Glow s i.origin y (catchWave s i h v l) :=
  ⟨hv.map _, G.port_lor f hv.continuous hc.1, by
    rw [← G.port_pair f, G.catch_note f hv.continuous]
    exact hc.2⟩

lemma cross (f : Fits s i l) {v w : WaveFn} {a : ℝ}
    (hv : Continuous (fun θ => v (z, θ))) (hw : Continuous (fun θ => w (z, θ)))
    (hp : lorOK ((s.inlet i).c.base z) ((s.inlet i).c.k h z) (firstHarmonic w z) ∧
      intensity ((s.inlet i).c.base z) (firstHarmonic v z) (firstHarmonic w z) =
        (s.inlet i).flux z * a) :
    Cross s i.origin y (catchWave s i h v l) (catchWave s i h w l) (s.way.ζ i ^ 2 * a) := by
  refine ⟨G.port_lor f hw hp.1, ?_⟩
  rw [← G.catch_intensity f hv hw, hp.2, (G.port_ray f).2]
  ring

end
end Ticket

/-! ## The edge equations -/

/-- These two clauses will be supplied by the focus compatibility. -/
structure Cut (s : Site) : Prop extends Ticket s where
  zoomD {i : UnitID} {x : V 4} {h : Half} : Seat s i x → x ∈ (s.inlet i).lane h 10 →
    ∀ p, ContDiffAt ℝ ∞ p (s.way.here i x) →
    (s.inlet i).c.D ((s.inlet i).c.φ h) (s.way.liftPhi i p) x = s.way.liftSe i (s.D p) x
  zoomW {i : UnitID} {x : V 4} {h : Half} : Seat s i x → x ∈ (s.inlet i).lane h 10 →
    ∀ v θ, ContDiffAt ℝ ∞ v (s.way.here i x, θ) →
    (s.inlet i).c.W ((s.inlet i).c.φ h) (s.way.liftV i v) (x, θ) =
      s.way.span i ^ 2 • s.way.liftV i (s.W v) (x, θ)

/-- The equation and fixed-width support properties we need from a
rendered wave for testing against messages. -/
structure Sounds (s : Site) (F v : WaveFn) : Prop where
  cd : ∀ z : V 4 × ℝ, z.1 ∈ s.exterior → ContDiffAt ℝ ∞ v z
  music : ∃ m n, ∀ x ∈ s.exterior, Musical m n (fun θ => v (x, θ))
  solve : ∀ z : V 4 × ℝ, z.1 ∈ s.young → s.W v z = - F z
  thin : Thin s 10 v

section
variable (s i T h)
local notation "q" => s.inlet i

/-- Ordinary phase response on the zoom. -/
structure PE (e ψ : PhaseFn) : Prop where
  cd : ∀ x ∈ laneRegion q T h, ContDiffAt ℝ ∞ ψ x
  solve : ∀ x ∈ laneRegion q T h,
    (q).c.D ((q).c.φ h) ψ x = -s.way.liftSe i e x

/-- Ordinary wave response on the zoom. -/
structure WE (F B : WaveFn) : Prop where
  cd : ∀ z : V 4 × ℝ, z.1 ∈ laneRegion q T h → ContDiffAt ℝ ∞ B z
  music : ∃ m n, ∀ x ∈ laneRegion q T h, Musical m n (fun θ => B (x, θ))
  solve : ∀ z : V 4 × ℝ, z.1 ∈ laneRegion q T h →
    (q).c.W ((q).c.φ h) B z = -(s.way.span i ^ 2 • s.way.liftV i F z)

/-- An incoming or outgoing one-sided wave. -/
structure WSide (F B : WaveFn) : Prop extends WE s i T h F B where
  off : ∀ z : V 4 × ℝ, z.1 ∈ (q).overlap T → z.1 ∉ (q).lane h 10 → B z = 0

end

lemma music_matrix {m n} {v : Song} (h : Musical m n v) (L : Matrix SymIx SymIx ℝ) :
    Musical m n (fun θ => L *ᵥ v θ) :=
  h.clm L.mulVecLin.toContinuousLinearMap

variable {u : Cue} {p e : PhaseFn} {v F B : WaveFn}

namespace Cut
variable (G : Cut s) (hi : s.has i) (ht : Range Way.L T)
include G hi ht

section
open Micro.Extensions
variable [Bank.ZoomAPI]

lemma pe (k : Reads s u e p) (h : Half) :
    PE s i T h e (s.way.liftPhi i p) where
  cd x hx :=
    let a := Seat.of_mem ht hi hx.1
    (k.cd _ (G.here_exterior a)).comp x (G.zoomlaws a).here_cd
  solve x hx := by
    have a := Seat.of_mem ht hi hx.1
    rw [G.zoomD a hx.2 p (k.cd _ (G.here_exterior a)), Way.liftSe, Way.liftSe,
      k.solve _ (G.lane_aperture a hx.2), mul_neg]

lemma we (k : Sounds s F v) (h : Half) :
    WE s i T h F (s.way.liftV i v) where
  cd z hz := by
    have a := Seat.of_mem ht hi hz.1
    apply ((G.zoomlaws a).link_cd.fun_comp z contDiffAt_fst).cmat_vec
    exact (k.cd (_, z.2) (G.here_exterior a)).fun_comp z
      (((G.zoomlaws a).here_cd.comp z contDiffAt_fst).prodMk contDiffAt_snd)
  music := k.music.imp fun _ => Exists.imp fun _ hm x hx =>
    music_matrix (hm _ (G.here_exterior (Seat.of_mem ht hi hx.1))) (s.way.link i x)
  solve z hz := by
    obtain ⟨x, θ⟩ := z
    have a := Seat.of_mem ht hi hz.1
    rw [G.zoomW a hz.2 v θ (k.cd _ (G.here_exterior a)), Way.liftV, Way.liftV,
      k.solve _ (G.lane_young a hz.2), Matrix.mulVec_neg, smul_neg]

end

variable [Bank.ZoomAPI] [TramLite]

lemma edge_phase (k : Reads s u e p) (ψ : Half → PhaseFn)
    (hψ : ∀ h, PE s i T h e (ψ h))
    (hs : ∀ h l, s.way.size i l < 10 → p (gate s i h l) = ψ h (port s i h l)) :
    EqOn (s.way.liftPhi i p) (combine (s.inlet i) (ψ .back) (ψ .out))
      ((s.inlet i).aperture T) := by
  rintro x ⟨hx, h, hl⟩
  have pe := G.pe hi ht k h
  rw [combine_lane (G.core i hi) hl ψ]
  exact TramLite.phase_unique (G.core i hi) ht pe.cd (hψ h).cd
    (fun x hx => (pe.solve x hx).trans ((hψ h).solve x hx).symm)
    (fun m hm => by
      obtain ⟨l, rfl⟩ := G.all_labels hi m
      change s.way.size i l < 10 at hm
      rw [G.seam_port (ten_fit hi hm), Way.liftPhi, G.port_gate hi]
      exact hs h l hm) ⟨hx, hl⟩

end Cut

/-- Exterior value agrees with un-zoomed amplitude on the transverse cut. -/
def Receives (s : Site) (i : UnitID) (h : Half) (v B : WaveFn) : Prop :=
  ∀ l, s.way.size i l < 10 → ∀ θ, v (gate s i h l, θ) = catchWave s i h B l θ

namespace Cut
variable (G : Cut s) (hi : s.has i) (ht : Range Way.L T)
include G hi ht

lemma liftV_off {δ} (k : Thin s δ v) (hx : x ∈ (s.inlet i).overlap T)
    (hoff : ¬∃ h, x ∈ (s.inlet i).lane h δ) (θ) : s.way.liftV i v (x, θ) = 0 := by
  have a := Seat.of_mem ht hi hx
  simp only [Way.liftV, k _ (G.here_exterior a) (mt (G.lane_beam a) hoff), Matrix.mulVec_zero]

variable [Bank.ZoomAPI] [TramLite]

lemma edge_we (k : Sounds s F v) (hB : WE s i T h F B) (hr : Receives s i h v B) :
    EqOn (s.way.liftV i v) B (Prod.fst ⁻¹' laneRegion (s.inlet i) T h) := by
  have we := G.we hi ht k h
  obtain ⟨_, _, hm⟩ := we.music
  obtain ⟨_, _, hm'⟩ := hB.music
  refine TramLite.wave_unique (G.core i hi) ht we.cd hB.cd hm hm'
    (fun z hz => (we.solve z hz).trans (hB.solve z hz).symm) ?_
  intro m hn θ
  obtain ⟨l, rfl⟩ := G.all_labels hi m
  change s.way.size i l < 10 at hn
  simp only [G.seam_port (ten_fit hi hn), Way.liftV, G.port_gate hi, hr l hn,
    G.catch_back (ten_fit hi hn)]

lemma edge_wave (k : Sounds s F v) (hB : ∀ h, WE s i T h F B)
    (ho : ∀ z : V 4 × ℝ, z.1 ∈ (s.inlet i).overlap T →
      (¬∃ h, z.1 ∈ (s.inlet i).lane h 10) → B z = 0)
    (hr : ∀ h, Receives s i h v B) :
    EqOn (s.way.liftV i v) B (Prod.fst ⁻¹' (s.inlet i).overlap T) := by
  intro z hz
  by_cases he : ∃ h, z.1 ∈ (s.inlet i).lane h 10
  · obtain ⟨h, he⟩ := he
    exact G.edge_we hi ht k (hB h) (hr h) ⟨hz, he⟩
  · rw [ho _ hz he]
    exact G.liftV_off hi ht k.thin hz he z.2

lemma edge_swap {A : WaveFn} (k : Sounds s F v)
    (ha : WSide s i T .back F A) (hb : WSide s i T .out F B)
    (hra : Receives s i .back v A) (hrb : Receives s i .out v B) :
    EqOn (s.way.liftV i v) (A + B) (Prod.fst ⁻¹' (s.inlet i).overlap T) := by
  intro z hz
  rw [Pi.add_apply]
  by_cases ha' : z.1 ∈ (s.inlet i).lane .back 10
  · have h : z.1 ∉ (s.inlet i).lane .out 10 := by
      rintro ⟨_, hn, _⟩
      obtain ⟨_, ho, _⟩ := ha'
      cases ((G.core i hi).unique hn ho).1
    rw [hb.off z hz h, add_zero]
    exact G.edge_we hi ht k ha.toWE hra ⟨hz, ha'⟩
  rw [ha.off z hz ha', zero_add]
  by_cases hb' : z.1 ∈ (s.inlet i).lane .out 10
  · exact G.edge_we hi ht k hb.toWE hrb ⟨hz, hb'⟩
  rw [hb.off z hz hb']
  refine G.liftV_off hi ht k.thin hz ?_ z.2
  rintro ⟨_ | _, h⟩
  · exact hb' h
  · exact ha' h

end Cut

/-! ## Incoming wave reading -/

def rear (x : V 4) : ℝ :=
  Real.smoothTransition (-x 0 * (0.9 * Way.L)⁻¹)

lemma rear_cd : ContDiff ℝ ∞ rear :=
  Real.smoothTransition.contDiff.comp ((contDiff_pi.mp contDiff_id 0).neg.mul contDiff_const)

/-- Give a slot only its incoming part, even though the provisional
rendering may have values on both legs. -/
def fetch (s : Site) (i : UnitID) (v : WaveFn) : WaveFn :=
  fun z => rear z.1 • s.way.liftV i v z

lemma fetch_zero : fetch s i 0 = 0 := by
  funext; simp [fetch, Way.liftV]

lemma fetch_music {m n} (hm : Musical m n (fun θ => v (s.way.here i x, θ))) :
    Musical m n (fun θ => fetch s i v (x, θ)) :=
  (music_matrix hm (s.way.link i x)).const_smul (rear x)

namespace Cut
variable (G : Cut s) (hi : s.has i) (ht : Range Way.L T)
include G hi ht

lemma fetch_near {z : V 4 × ℝ} (hz : z.1 ∈ laneRegion (s.inlet i) T .back)
    (v : WaveFn) : fetch s i v =ᶠ[𝓝 z] s.way.liftV i v := by
  have t := G.side (Seat.of_mem ht hi hz.1) hz.2
  rw [Half.sign, neg_one_mul] at t
  filter_upwards [(((continuous_apply 0).comp continuous_fst).neg.continuousAt)
    (lt_mem_nhds t)] with y hy
  have k : 1 ≤ -y.1 0 * (0.9 * Way.L)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (mul_pos (by norm_num) Way.L_pos)]
    exact hy.le
  rw [fetch, rear, Real.smoothTransition.one_of_one_le k, one_smul]

lemma fetch_off {δ} (h : Thin s δ v) (z : V 4 × ℝ) (hz : z.1 ∈ (s.inlet i).overlap T)
    (he : z.1 ∉ (s.inlet i).lane .back δ) : fetch s i v z = 0 := by
  by_cases hn : z.1 ∈ (s.inlet i).lane .out δ
  · have t := G.side (Seat.of_mem ht hi hz) hn
    rw [Half.sign, one_mul] at t
    have p := mul_pos (by norm_num : (0:ℝ) < 0.9) Way.L_pos
    rw [fetch, rear, Real.smoothTransition.zero_of_nonpos, zero_smul]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (p.trans t).le) (inv_pos.mpr p).le
  · rw [fetch, show s.way.liftV i v z = _ from G.liftV_off hi ht h hz (by
      rintro ⟨_ | _, k⟩
      · exact hn k
      · exact he k) z.2, smul_zero]

variable [Bank.ZoomAPI]

lemma fetch_solves (k : Sounds s F v) (z : V 4 × ℝ) (hz : z.1 ∈ laneRegion (s.inlet i) T .back) :
    (s.inlet i).c.W ((s.inlet i).c.φ .back) (fetch s i v) z =
      -(s.way.span i ^ 2 • s.way.liftV i F z) := by
  rw [Cove.W, jFast_congr (G.fetch_near hi ht hz v)]
  exact (G.we hi ht k .back).solve z hz

omit ht in
lemma receives_fetch (v : WaveFn) : Receives s i .back v (fetch s i v) := by
  intro l hn θ
  have f := ten_fit hi hn
  have r := G.fetch_near hi first_range (z := (port s i .back l, θ))
    ⟨G.port_overlap f _ first_range, G.port_lane f _ hn⟩ v
  have d := (G.zoomlaws (G.port_seat f .back)).link_det
  rw [catchWave, r.self_of_nhds, Way.liftV, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr d), Matrix.one_mulVec, G.port_gate hi]

end Cut

end Ordinary

/-! ## Harvesting slot data -/

/-- Sufficient jet price facts for the seam exercises.
Loans: the weights are tame at home slots; there is no time weight
here for all-slot seeds. -/
structure Tent (w : Theater) (r : Ask) : Prop extends Studio w r where
  cut : Ev (Cut w.site)
  port_slide {i : Hy UnitID} {l : Hy Label} : Ev (Fits w.site i l) →
    ∀ h : Half, Slide w.scale.sub (port w.site i h) l
  unhook {i : Hy UnitID} {x : Hy (V 4)} : Ev (Seat w.site i x) →
    Polar.TameAt w.scale.sub (fun y => (w.site.way.link i y)⁻¹) x
  liftP {p : Hy (Duo PhaseFn)} : Phase w r p →
    ∀ {i : Hy UnitID} {x : Hy (V 4)}, Ev (w.site.home i) → Ev (Seat w.site i x) →
    ∀ b : Bool, Polar.TameAt w.scale.sub (w.site.way.liftPhi i (p b)) x
  liftW {v : Hy (Duo WaveFn)} {n : ℕ} : Wave w r n v →
    ∀ {i : Hy UnitID} {z : Hy (V 4 × ℝ)}, Ev (w.site.home i) → Ev (Seat w.site i z.1) →
    ∀ b : Bool, Polar.TameAt w.scale.sub (w.site.way.liftV i (v b)) z

variable (w : Theater) (i : Hy UnitID) (T : ℝ) (n : ℕ) (h : Half)

/-- A wave slot of priced width. Allows waves supported on both lanes. -/
structure Foil (B : Hy WaveFn) : Prop where
  regular : TameOn w.scale.sub {z | z.1 ∈ (w.site.inlet i).overlap T} B
  music : ∃ m, Ev (∀ x ∈ (w.site.inlet i).overlap T, Musical m n (fun θ => B (x, θ)))
  off (δ : ℝ) (hδ : 0 < δ) :
    Ev (∀ z : V 4 × ℝ, z.1 ∈ (w.site.inlet i).overlap T →
      (¬∃ h, z.1 ∈ (w.site.inlet i).lane h δ) → B z = 0)

abbrev Piping (e ψ : Hy PhaseFn) : Prop :=
  PhaseAt (w.venue.harbor i) T (0, w.site.way.liftSe i e, 0) h 0 ψ

abbrev Player (F B : Hy WaveFn) : Prop :=
  WaveDriven (w.venue.harbor i) T n
    (0, 0, w.site.way.span i ^ 2 • w.site.way.liftV i F) h B

variable {w i T n h} {r : Ask} {ψ e : Hy PhaseFn} {F B : Hy WaveFn}

lemma cove_h_zero (c : Cove) (φ : PhaseFn) (x : V 4) : c.h φ 0 x = 0 := by
  simp [Cove.h, symb, boxJet]

lemma Piping.to_pe (p : Piping w i T h e ψ) :
    Ev (PE w.site i T h e ψ) := by
  filter_upwards [p.regular.smooth, p.eqn] with _ sm eq
  exact ⟨fun x hx => sm x ⟨hx.1, (Inlet.lane_mono _ _ (by norm_num)) hx.2⟩,
    fun x hx => by simpa only [cove_h_zero, add_zero] using! eq x hx⟩

lemma Player.foil (p : Player w i T n h F B) : Foil w i T n B :=
  ⟨p.reg.regular, p.reg.musical, fun _ hδ =>
    (p.reg.off hδ).mono fun e z hz hn => e z hz (fun q => hn ⟨_, q⟩)⟩

lemma Player.side (p : Player w i T n h F B) :
    Ev (WSide w.site i T h F B) := by
  obtain ⟨m, hm⟩ := p.reg.musical
  filter_upwards [p.reg.regular.smooth, hm, p.eqn, p.reg.off (by norm_num : (0:ℝ) < 10)]
    with _ hs hm eq o
  exact ⟨⟨fun z hz => hs z hz.1, ⟨m, n, fun x hx => hm x hx.1⟩, eq⟩, o⟩

lemma Player.of_free (p : WaveFree (w.venue.harbor i) T n B) :
    Player w i T n .out 0 B := by
  refine ⟨p.reg, p.eqn.mono fun eq z hz => ?_⟩
  rw [eq z hz]
  simp [Way.liftV]

lemma seed_foil {v : Hy WaveFn} (ht : Range Way.L T) (k : Through.Sharp (w.venue.harbor i) v) :
    Foil w i T 1 v where
  regular := k.regular ht
  music := ⟨_, k.musical ht⟩
  off δ hδ := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun hn => ?_
    by_contra he
    obtain ⟨h, l, hl, hm⟩ := k.support ht z hz (ev_not.mpr he)
    apply ev_not.mp hn
    filter_upwards [hm, hl.mem (gt_mem_nhds hδ)] with _ hm hδ using ⟨h, l, hm, hδ⟩

def taste (s : Site) (i : UnitID) (h : Half) (ψ : PhaseFn) (l : Label) (_ : ℝ) : Ten ℝ :=
  fun _ => ψ (port s i h l)

namespace Tent
variable (P : Tent w r) (ht : Range Way.L T) {l : Hy Label} (f : Ev (Fits w.site i l))
include P ht f

lemma taste_jet (p : Piping w i T h e ψ) (θ : Hy ℝ) :
    SmoothJetAt w.scale.sub 1 (Function.uncurry (taste w.site i h ψ)) (l, θ) := by
  have id : Slide w.scale.sub (fun x : Frame => x) (l, θ) := .id
  apply JAt.pi
  intro j
  apply (id.fst.thenDo (P.port_slide f h)).pre
  refine p.regular _ ?_
  filter_upwards [P.cut, f] with _ G f using
    ⟨G.port_overlap f h ht, G.port_lane f h f.size⟩

lemma catch_jet (fB : Foil w i T n B) (h : Half) (θ : Hy ℝ) :
    SmoothJetAt w.scale.sub 1 (Function.uncurry (catchWave w.site i h B)) (l, θ) := by
  have id : Slide w.scale.sub (fun x : Frame => x) (l, θ) := .id
  have s := id.fst.thenDo (P.port_slide f h)
  have j := P.unhook (i := i) (x := port w.site i h l)
    (by filter_upwards [P.cut, f] with _ G f using G.port_seat f h)
  have b := fB.regular (port w.site i h l, θ)
    (by filter_upwards [P.cut, f] with _ G f using G.port_overlap f h ht)
  exact mv_jet (s.pre j) ((s.pair id.snd).pre b)

lemma catch_narrow (fB : Foil w i T n B) (h : Half) {δ : ℝ} (hδ : 0 < δ)
    (hd : Ev (δ ≤ w.site.way.size i l)) :
    Ev (∀ θ, catchWave w.site i h B l θ = 0) := by
  filter_upwards [P.cut, f, hd, fB.off δ hδ] with _ G f hd off θ
  rw [catchWave, off _ (G.port_overlap f h ht), Matrix.mulVec_zero]
  rintro ⟨h, m, on, hn⟩
  obtain ⟨_, rfl⟩ := (G.core _ f.has).unique on (G.port_on f _)
  exact hn.not_ge hd

lemma catch_music (fB : Foil w i T n B) (h : Half) :
    ∃ m, Ev (Musical m n (catchWave w.site i h B l)) := by
  obtain ⟨m, hm⟩ := fB.music
  refine ⟨m, ?_⟩
  filter_upwards [P.cut, f, hm] with _ G f hm using music_matrix
    (hm _ (G.port_overlap f h ht)) (w.site.way.link i (port w.site i h l))⁻¹

end Tent

/-! ## Giving data to a home slot -/

structure Flow (w : Theater) (r : Ask) (n : ℕ) (F v : Hy (Duo WaveFn)) : Prop where
  wave : Wave w r n v
  solve : Ev (∀ b (z : V 4 × ℝ), z.1 ∈ w.site.young → w.site.W (v b) z = -F b z)

lemma Flow.sounds {F v : Hy (Duo WaveFn)} (k : Flow w r n F v) :
    Ev (∀ b, Sounds w.site (F b) (v b)) := by
  obtain ⟨m, hm⟩ := k.wave.music
  filter_upwards [smooth_fast k.wave.toSoundFast, hm, k.solve, thin k.wave (δ := 10) (by norm_num)]
    with _ sm hm eq th b
  exact ⟨fun z hz => sm z.1 hz b z.2, ⟨m, n, fun x hx => hm x hx b⟩, eq b, th b⟩

namespace Tent
variable (P : Tent w r) (ht : Range Way.L T) (hi : Ev (w.site.home i))
include P ht hi

lemma lift_pipes [Bank.ZoomAPI] {p : Hy (Duo PhaseFn)} {b : Bool} (k : Phase w r p)
    (m : Ev (Reads w.site r.cue e (p b))) :
    Piping w i T h e (w.site.way.liftPhi i (p b)) where
  regular x hx := P.liftP k hi
    (by filter_upwards [hi, hx] with _ hi hx using Seat.of_mem ht hi.1 hx.1) b
  eqn := by
    filter_upwards [hi, P.cut, m] with _ hi G m x hx
    rw [cove_h_zero, add_zero]
    exact (G.pe hi.1 ht m h).solve x hx

lemma fetch_plays [Bank.ZoomAPI] {F v : Hy (Duo WaveFn)}
    (k : Flow w r n F v) (b : Bool) :
    Player w i T n .back (F b) (fetch w.site i (v b)) where
  eqn := by
    filter_upwards [hi, P.cut, k.sounds] with _ hi G h z hz
    exact G.fetch_solves hi.1 ht (h b) z hz
  reg := {
    regular := by
      intro z hz
      have s : Ev (Seat w.site i z.1) := by
        filter_upwards [hi, hz] with _ hi hz using Seat.of_mem ht hi.1 hz
      have a : SmoothJetAt w.scale.sub 1 rear z.1 := by
        refine JAt.of_compact (isCompact_closedBall 0 1) (fun _ _ => rear_cd.contDiffAt) ?_
        filter_upwards [P.cut, s] with _ G s
        rw [Metric.mem_closedBall, dist_zero_right]; exact (G.norm s).le
      have id : Slide w.scale.sub (fun x : V 4 × ℝ => x) z := .id
      exact scale_jet (id.fst.pre a) (P.liftW k.wave hi s b)
    musical := by
      obtain ⟨m, hm⟩ := k.wave.music
      refine ⟨m, ?_⟩
      filter_upwards [hi, P.cut, hm] with _ hi G hm x hx
      exact fetch_music (hm _ (G.here_exterior (Seat.of_mem ht hi.1 hx)) b)
    support := by
      intro z hz he
      have lane (δ : ℝ) (hδ : 0 < δ) : Ev (z.1 ∈ (w.site.inlet i).lane .back δ) := by
        filter_upwards [hi, P.cut, thin k.wave hδ, hz, he] with _ hi G th hz he
        exact not_not.mp fun hn => he (G.fetch_off hi.1 ht (th b) z hz hn)
      obtain ⟨l, hl⟩ : ∃ l : Hy Label, Ev ((w.site.inlet i).On .back l z.1) :=
        ev_exists.mp ((lane 1 one_pos).mono fun ⟨l, h, _⟩ => ⟨l, h⟩)
      have near : Near (𝓝 0) ((w.site.inlet i).size l) := by
        refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
        filter_upwards [lane δ hδ, hl] with _ ⟨l', hl', hd⟩ hl
        rw [← hl.label, hl'.label, Real.dist_eq, sub_zero, abs_of_nonneg]
        · exact hd
        · unfold Inlet.size; positivity
      exact ⟨l, near, hl⟩
  }

end Tent

/-! ## Leading rollout -/

def pilot (s : Site) (d : Gain) : Flash := ⟨seedPlan, seedStart s d⟩

structure Primed (w : Theater) (d : Hy Gain) : Prop extends Tent w .run where
  sharp (i : Hy UnitID) : Ev (w.site.has i) →
    Through.Sharp (w.venue.harbor i) (w.site.seed d i)

namespace Primed

variable {d : Hy Gain} (P : Primed w d)
include P

lemma live : LiveWave w .run false 1 0 (fun _ => seedStart w.site d) where
  toStudio := P.toStudio
  pin h := (Bool.false_ne_true h).elim
  wave := zero_wave
  flickers k := {
    pin := fun h => (Bool.false_ne_true h).elim
    twist := P.cut.mono fun G i l f θ b => by
      rw [show Ask.run.z = (1 : ℂ) from rfl, identity_spin]
      change catchWave w.site _ k (w.site.seed d _) l θ =
        catchWave w.site i k (w.site.seed d i) l θ
      have cp := G.catch_repeat f 1 k (w.site.seed d i)
      have ep := G.seed_repeat f.has d 1
      rw [one_mul] at cp ep
      rw [ep, cp]
    jet := fun b i l θ f => by
      simp only [rowCost, Ask.z, Site.bias, norm_one, Real.log_one, zero_div, zero_mul,
        Real.exp_zero]
      exact P.catch_jet first_range f
        (seed_foil first_range (P.sharp i (f.mono fun h => h.has))) k θ
    narrow := fun _ hδ i l f hd _ => P.catch_narrow first_range f
      (seed_foil first_range (P.sharp i (f.mono fun h => h.has))) k hδ hd
    music := fun i _ f _ => P.catch_music first_range f
      (seed_foil first_range (P.sharp i (f.mono fun h => h.has))) k
  }

omit P in
private lemma one_song {v : Song} (h : Musical 1 1 v) : MonoSong v := by
  intro θ
  have := (h.trig.sum_carrier h.mean θ).symm
  rwa [show Finset.Ioc 0 ((1 : ℕ) : ℤ) = ({1} : Finset ℤ) by decide, Finset.sum_singleton] at this

lemma starts [Bank.ZoomAPI] : Ev ((pilot w.site d).Starts w.site) := by
  refine ev_forall.mpr fun i => eventually_all.mpr fun h => ev_forall.mpr fun l =>
    ev_imp.mpr fun f => ?_
  have a := P.sharp i (f.mono fun h => h.has)
  filter_upwards [P.cut, a.musical first_range, a.equation first_range, f] with _ G m e f
  have k := G.port_overlap f h first_range
  rw [born_here _ _ (Or.inr (show (pilot w.site d).plan.rim = false from rfl))]
  exact G.glow f (one_song (m _ k)) (e _ k _ _ (G.port_on f h)).1

variable [FieldAPI]

lemma flow : Flow w .run 1 0 (fun _ => w.site.lantern d) :=
  ⟨P.live.result, P.live.solves zero_wave (.of_forall fun _ => sound_zero.symm)⟩

lemma active : Ev ((pilot w.site d).Active w.site) :=
  P.live.casting.mono fun h => ⟨h false, rfl⟩

lemma edge [Bank.ZoomAPI] [TramLite] (ht : Range Way.L T) :
    Ev (∀ i, w.site.has i →
      EqOn (w.site.way.liftV i (w.site.lantern d)) (w.site.seed d i)
        (Prod.fst ⁻¹' (w.site.inlet i).overlap T)) := by
  refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
  have k := P.sharp i hi
  filter_upwards [hi, P.cut, P.flow.sounds, P.live.casting, (k.regular ht).smooth,
    k.musical ht, k.equation ht, (seed_foil ht k).off 10 (by norm_num)]
      with _ hi G sound C sm m eq off
  have v : Sounds w.site 0 (w.site.lantern d) := sound false
  refine G.edge_wave hi ht v (fun h => ⟨fun z hz => sm z hz.1,
    ⟨_, _, fun x hx => m x hx.1⟩, ?_⟩) off ?_
  · rintro ⟨x, θ⟩ ⟨hx, l, on, _⟩
    simpa only [Way.liftV, Pi.zero_apply, Matrix.mulVec_zero, smul_zero, neg_zero] using!
      ((eq _ hx _ _ on).2 θ).2
  · exact fun h l hn θ => (C false).at_gate G.toWalk hi hn h (.inr rfl) θ

end Primed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light
