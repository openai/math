module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Dilation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.FrameMasks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdTuneEasyFlight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Clamp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdTuneFlight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

/-!
# Flow estimates on regular sites

This module handles estimates used before and after we know the rays
are staying in the venue.

* The low estimates, through any compact flight, are global.
* The high estimates use the high-cost field estimates from Ambient,
  applied in a venue.
* Both are expressed isotropically and with reciprocal cost and
  drift sizes, so compose with no scale change.

The optical construction starts here as well:

* A **loom** is initial data, at a launch time, for one host optical chart
  covering a prescribed compact time range. We run characteristics to
  **weave** the chart. In this file we reach the intermediate chart `pre`,
  whose time coordinate (slot 1) is physical time. See `Chart` for
  charting with a different clock/tilt and feeding the through-ribbon process.
* The loom uses a labelwise initial axis, taken from the through-ribbon
  machinery or synthetic for a dummy chart. In a small aperture we
  fill out initial data using a quadratic phase. At the extremes in
  the label we clamp the axis and extrapolate
  (outside the clamp cutoff, only the elementary label-linear
  extrapolation, no fine-scale label structure).
* `Hearth` is the basic configuration. We run the true ray from each
  seed. We obtain estimates first without assuming venue membership,
  and through the high derivative ledger once the chart stays in the
  venue.
* `Clear` assumes screen immersion along just the center; that gives
  robust injectivity on the aperture.
* For active charts (those weaving in a ribbon), we establish the hearth
  hypotheses and venue membership from mildness and clearance conditions,
  when using the through-ribbon axis at launch time. The chart generators
  in the ribbon core match this axis evolution at all times up to negligible
  errors. See `Lit` and `Matched`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Event

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance Est Price VDom VPrice

open scoped Accelerate EstAuto
open Ep (K shutter)
open Front Front.Clamp Gauge Set Filter Topology

section

variable {G P : Gauge}
  {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : ℋ E} {f : ℋ (E → F)} {k : ℕ∞}
  {c d : ℋ ℝ}

/-- Change of gauge by an implication of domination estimates. -/
def Gives (G P : Gauge) : Prop :=
  ∀ {Y : Type} [Norm Y] {y : ℋ Y} {r : ℋ ℝ}, G.Dom y r → P.Dom y r

lemma Gives.drift {c : ℋ (ι → ℝ)} {s : ℋ ℝ} {m}
    (r : Gives G P) (h : G.Drift k f x c s m) :
    P.Drift k f x c s m :=
  ⟨h.uc, fun w n l hm => r (h.bound w n l hm)⟩

lemma Gives.sym {c : ℋ (ι → ℝ)} {s : ℋ ℝ} {m}
    (r : Gives G P) (h : G.Sym k f x c s m) :
    P.Sym k f x c s m :=
  (r.drift h.drift).sym (r h.val)

lemma Gives.std : Gives ordinary P := fun h => h.of_ordinary

lemma Gives.refl : Gives G G := fun h => h

lemma Gives.small {S K : Scale} (h : Ev (S.val ≤ K.val)) : Gives S.g K.g := by
  intro _ _ y r h' ε p
  evt [h, h' ε p] with m b
  exact b.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow S.pos.le m p.le) (abs_nonneg _))

/-- A high slope may be paid for by leftover derivative factors. -/
lemma sharpen
    (hi : G.Drift k f x (fun _ => c) c)
    (low : G.Drift 1 f x (fun _ => 1) 1)
    (hc : G.Dom (1 : ℋ ℝ) c)
    (hd : G.Dom (c ^ 3) d) :
    G.Drift k f x (fun _ => d) d⁻¹ := by
  refine ⟨hi.uc, ?_⟩
  rintro (_ | ⟨i, _ | ⟨j, w⟩⟩) ne l -
  · contradiction
  · refine (low.bound [i] ne (by simp) trivial).trans ?_
    simp only [List.map, List.prod_cons, List.prod_nil]
    dominance
  · refine (hi.bound _ ne l trivial).trans ?_
    have a : G.Dom ((w.map fun _ => c).prod) (w.map fun _ => d).prod :=
      Dom.list_prod w fun _ _ => by dominance
    simp only [List.map, List.prod_cons]
    dominance

lemma chord [Fintype ι] {y : ℋ E}
    (h : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) → G.Drift 1 f z (fun _ => 1) 1) :
    G.Dom (f y - f x) ‖y - x‖ := by
  simpa using drift_segment h (r := ‖y - x‖) (fun i => by
    simp only [one_mul]; exact Dom.self_norm.clm (Axes.coord i))

end

/-! ## Flow costs -/

open Ray Ep.Fill

class Engine [Epoch] : Prop where
  sky : Climate

lemma engine : Usually Engine := climate.mono fun h => ⟨h⟩

variable [Epoch]

/-- The host ray field and flow in regular coordinates. -/
abbrev host [Cur] (R : Region) := ER.tensor R.host
abbrev field [Cur] (R : Region) := Ray.rhs (host R) 0
abbrev flow [Cur] (R : Region) := Ray.flow (host R) 0

/-- The spatial momentum has ordinary order one (upper and lower). -/
abbrev Tune := StableAttractors.Lens.Tuneful

section Low

variable [Ladder] [Engine]

omit [Ladder] in
lemma temper (R : Region) : Temper R := Engine.sky.temper R

lemma host_low (R : Region) (x : ℋ (X 4)) :
    ordinary.Sym 64 (host R) x (fun _ => 1) 1 := by
  have n : 64 ≤ temperOrder := by unfold temperOrder; price
  exact (((temper R).low x).clm ER.unpackCLM).lower (by exact_mod_cast n)

omit [Ladder] in
lemma host_temp (R : Region) :
    Ev (∀ x, TemporalAt ⊤ (host R) x) := by
  evt [(temper R).host.smooth, (temper R).host.temporal] with sm t
  exact fun x => ⟨(sm x trivial).clm ER.unpackCLM, .of_forall t⟩

lemma host_size (R : Region) (x : ℋ (X 4)) : ordinary.Dom (size (host R) x) 1 := by
  have d := (host_low R x).drift.fderiv_one (l := 1) (by decide)
  have t : ordinary.Dom (temporalSize (host R x)) 1 := by
    obtain ⟨C, m⟩ := (temper R).host.size
    exact .of_temporalSize_le (C := C) (m.mono fun h => h x)
  exact (t.add d.val.norm).add (d.drift.d1_one le_rfl).norm

variable (R : Region) {z : ℋ (Phase 3)} {s t : ℋ ℝ}

omit [Ladder] in
lemma temp_two (x : ℋ (X 4)) : Ev (TemporalAt 2 (host R) x) :=
  (host_temp R).mono fun h => ⟨(h x).smooth.lower le_top, (h x).eventually_temporal⟩

lemma safe (ht : ordinary.Dom (t-s) 1) (hz : Tune z) :
    StableAttractors.Lens.Safe (host R) s t z :=
  hz.safe (fun x => ⟨temp_two R x, host_size R x⟩) ht

abbrev Runner := ℝ × ℝ × Phase 3
abbrev run [Cur] (R : Region) := fun r : Runner => flow R r.1 r.2.1 r.2.2

lemma run_low (ht : ordinary.Dom (t-s) 1) (hz : Tune z) :
    ordinary.Drift 63 (run R) (s, t, z) (fun _ => 1) 1 := by
  simpa using ((safe R ht hz).low (k := 63) (by decide) (fun _ _ => host_low R _)).pose

lemma run_cat (ht : ordinary.Dom (t-s) 1) (hz : Tune z) :
    Ev (CAt ⊤ (run R) (s, t, z)) := by
  evt [(safe R ht hz).flows, host_temp R] with h g
  exact h.reg_of (fun _ _ => (g _).smooth.lower le_top) (fun _ _ => contDiffAt_const)

lemma field_low (t : ℋ ℝ) (hz : Tune z) :
    ordinary.Sym 1 (Function.uncurry (field R)) (t, z) (fun _ => 1) 1 :=
  sym_one_rhs (temp_two R _) (host_size R _) hz.snd hz.hi

end Low

/-! ### Dictionaries for regular cylinder tasks -/

def Plain (j : Front.Task) := j = .crossing ∨ j = .sweep

namespace Plain

variable [Cur] {j : Front.Task} (h : Plain j) (a t : ℝ) (s : Front.Shape)
include h

omit [Epoch] [Cur] in
lemma tail : j.tail = false := by rcases h with rfl | rfl <;> rfl

omit [Cur] in
lemma d : j.d a = 1 := by simp [Task.d, h.tail]

omit [Cur] in
lemma d_at : j.d a t = 1 := by rw [h.d]; rfl

lemma place : j.place a = id := by simp [Task.place, h.tail]

lemma metric (R : Region) : j.metric a R = host R := by simp [Task.metric, h.place]

lemma field (R : Region) : j.field a R = Function.uncurry (Event.field R) := by
  funext x; rw [Task.field, h.metric]; rfl

lemma ti : j.ti a t = 1 := by simp [Task.ti, h.tail]

lemma N : j.N = 1 := by rcases h with rfl | rfl <;> rfl

lemma V : j.V a t = 1 := by
  rw [Task.V, h.ti, h.N]
  ext i; fin_cases i <;> rfl

lemma cap : j.cap a t = 1 := by
  unfold Task.cap
  split
  · rw [h.ti, inv_one]; ext i; fin_cases i <;> rfl
  · rfl

lemma phaseCap : j.phaseCap a t = 1 := by
  rw [Task.phaseCap, h.cap]
  funext i; rcases i with _ | _ | _ <;> rfl

lemma χ : j.χ a s = 1 := by simp [Task.χ, h.ti]

lemma T : j.T a s t = 1 := by
  unfold Task.T
  split
  · rfl
  · exact h.ti ..

lemma scales (x : X 4) : j.scales a s x = 1 := by
  rw [Task.scales, h.T]; ext i; fin_cases i <;> rfl

lemma uc (x : X 4) : j.uc a s x = 1 := by rw [Task.uc, h.scales, inv_one]

lemma basis : j.basis a s = jac s.q := by
  funext x i k; simp [Task.basis, h.V, h.scales]

end Plain

/-! ### High flow costs -/

section High
variable {R : Region} {j : Front.Task}

/-- Common high cap (reciprocal of high drift size);
same through composition/inversion. -/
abbrev fee (o : Office R j) (τ : Tier) : ℋ ℝ := o.B.loss τ 300
abbrev rank (o : Office R j) (τ : Tier) := o.B.order τ 38

lemma paid (o : Office R j) (τ : Tier) : K.g.Dom (1 : ℋ ℝ) (fee o τ) :=
  o.B.paid τ _

lemma paid100 (o : Office R j) (τ : Tier) : K.g.Dom (1 : ℋ ℝ) (o.B.loss τ 100) :=
  o.B.paid τ _

lemma cushion (o : Office R j) (τ : Tier) :
    K.g.Dom (o.B.loss τ 100 ^ 3) (fee o τ) := by
  refine Dom.trans ?_ ((o.B.wide τ 100).trans (o.B.growth τ (by decide)))
  dominance only [paid100 o τ]

lemma cushion_light {o : Office R j} (vo : Valid o) (τ : Tier) :
    K.g.Dom (light R ^ 3) (fee o τ) :=
  Dom.trans (((o.B.rich τ 0).congr vo.sharp).trans (o.B.growth τ
    (show 0 ≤ 100 by decide)) |>.pow 3) (cushion o τ)

lemma rank_min (o : Office R j) (τ : Tier) : 38 ≤ rank o τ := by
  unfold rank Ledger.order
  split <;> simp

variable [Ladder] [Engine] {o : Office R j} {a t : ℋ ℝ} {z : ℋ (Phase 3)}

lemma field_high (vo : Valid o) (p : Plain j) (τ : Tier) (hz : Tune z)
    (perm : Permit R j a (event t z)) :
    K.g.Drift (rank o τ) (Function.uncurry (field R)) (t, z)
      (fun _ => fee o τ) (fee o τ)⁻¹ := by
  have h := ((vo.ambient.flows a (t, z) perm hz.snd hz.hi
    (by simp [p.tail])).field τ).lower
    (o.B.order_mono τ (show 38 ≤ 60 by decide))
  simp only [Plain.field, Plain.phaseCap, p, p.d_at, Real.one_rpow, Pi.one_apply, mul_one] at h
  exact sharpen h.drift (Gives.std.drift (field_low R _ hz).drift)
    (paid100 o τ) (cushion o τ)

lemma run_high (vo : Valid o) (p : Plain j) (τ : Tier)
    {s : ℋ ℝ} (ht : ordinary.Dom (t-s) 1) (hz : Tune z)
    (perm : ∀ u : ℋ ℝ, Ev (u ∈ uIcc s t) →
      Permit R j a (event u (flow R s u z))) :
    K.g.Drift (rank o τ) (run R) (s, t, z) (fun _ => fee o τ) (fee o τ)⁻¹ :=
  (safe R ht hz).pose_of_rhs ((rank_min o τ).trans' (by decide)) (paid o τ)
    (fun u m => field_high vo p τ ((safe R ht hz).mono m).tune (perm u m))

end High

/-! ## Seed -/

/-! ### Box coordinates -/
section
omit [Epoch]

-- Name these slots merely to economize many fderiv expressions.

def U : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
def slot : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 1
def Y : X 4 →L[ℝ] X 2 := ContinuousLinearMap.pi fun i => .proj i.succ.succ

def put (u t : ℝ) (y : X 2) := X.cons u (X.cons t y)
@[simp] lemma U_put (u t : ℝ) (y : X 2) : U (put u t y) = u := rfl
@[simp] lemma slot_put (u t : ℝ) (y : X 2) : slot (put u t y) = t := rfl
@[simp] lemma Y_put (u t : ℝ) (y : X 2) : Y (put u t y) = y := by
  ext i; fin_cases i <;> rfl

@[simp] lemma put_self (x : X 4) : put (U x) (slot x) (Y x) = x := by
  ext i; fin_cases i <;> rfl

lemma slots_ext {x y} (hu : U x = U y) (ht : slot x = slot y) (hy : Y x = Y y) :
    x = y := by
  rw [← put_self x, hu, ht, hy, put_self]

def tags (i : Fin 4) : Option Unit := if i = 0 then some () else none

lemma U_jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Gauge} {x : ℋ (X 4)} {f : ℋ (ℝ → F)}
    (hl : G.Drift 1 f (U x) (fun _ => 1) 1) (hs : Ev (CAt ⊤ f (U x))) :
    G.Drift ⊤ (fun y => f (U y)) x (fun _ => 1) 1 Frame.oneU := by
  have h : G.Drift ⊤ f (U x) (fun _ => 1) 1 (Mask.limit 1) :=
    ⟨.of_ev hs, fun w n _ m => hl.bound _ n
      (by exact_mod_cast (show w.length ≤ 1 from m)) trivial⟩
  exact h.pullAxes tags (.all (.of_linear U (fun i => by fin_cases i <;> rfl)))
    (fun _ _ _ => .refl) (fun _ hw _ => hw)

lemma oneU_short {w : List (Fin 4)} (l : w.length ≤ 1) : w ∈ Frame.oneU :=
  show (w.filterMap tags).length ≤ 1 from (List.length_filterMap_le ..).trans l

lemma first {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Gauge} {k : ℕ∞} {f : ℋ (X 4 → F)} {x : ℋ (X 4)}
    (h : G.Drift k f x (fun _ => 1) 1 Frame.oneU)
    (n : 1 ≤ k := by simp) : G.Drift 1 f x (fun _ => 1) 1 :=
  ⟨(h.lower n).uc, fun w ne l _ => h.bound _ ne (l.trans n) (oneU_short (by exact_mod_cast l))⟩

end

/-! ### Launch data and estimates on the aperture -/

section Hearth
omit [Epoch]

/-- Data needed to run the host chart construction. The axis is already
normalized so its central spatial momentum has size comparable to 1.
* `s` to `e`: target time window (`s` launch time); we run a little further.
* `ρ`: aperture radius; the square root gives the extra running time.
* `axis`, `μ`: the seed will incorporate these label-dependent phase data
  (in the shutter core) and their contact normalization.
* `b`, `wave`: choose the initial sheets via a transverse vector and
  an isotropic phase plane (see `slip`, `seed`).
* `clock`, `lag`, `span`: the final chart will use this clock, from `lag`
  to `lag + span`. Not used in this file. -/
structure Loom where
  s : ℝ
  e : ℝ
  ρ : ℝ
  axis : ℝ → Phase 3
  μ : ℝ
  b : X 3
  wave : X 2 →L[ℝ] Phase 3
  clock : X 4 → ℝ
  lag : ℝ
  span : ℝ

namespace Loom
variable (l : Loom)

def pad := Real.sqrt l.ρ
def J := Icc (l.s - l.pad) (l.e + l.pad)
def band : Set (X 4) := {x | |U x| ≤ 10 * l.ρ ∧ ‖Y x‖ ≤ 10 * l.ρ}
def runway : Set (X 4) := {x | x ∈ l.band ∧ slot x ∈ l.J}

variable [Cur]

def z (u : ℝ) := l.axis (clamp u)
def row (u : ℝ) := (l.z u).2 ⬝ᵥ l.b
def waveAt (x : X 4) := l.wave (Y x)

def slip (x : X 4) :=
  (((l.z (U x)).2 ⬝ᵥ (l.waveAt x).1) +
    2⁻¹ * ((l.waveAt x).2 ⬝ᵥ (l.waveAt x).1) + l.μ * (U x - clamp (U x))) /
    l.row (U x)

/-- Initial data on the slice, with an exact contact identity even
though the axis itself may match the ribbons only to negligible errors. -/
def seed (x : X 4) : Phase 3 :=
  l.z (U x) + l.waveAt x - (l.slip x • l.b, 0)

end Loom

/-- Scale, geometry, and nondegeneracy conditions to keep through all proofs. -/
structure Mantle (G : Gauge) (l : ℋ Loom) : Prop where
  order : Ev (l.s ≤ l.e)
  compact : ordinary.Dom (l.e - l.s) 1
  room : Margin l.ρ
  thin : ¬ G.Dom (1 : ℋ ℝ) l.pad
  weaken : Gives G K.g
  charge : G.Dom (1 : ℋ ℝ) l.μ
  positive : Ev (0 < l.μ)
  mu : G.Dom l.μ 1
  b : G.Dom l.b 1
  wave : G.Dom l.wave 1
  isotropic : Ev (∀ v w, (l.wave v).2 ⬝ᵥ (l.wave w).1 =
    (l.wave w).2 ⬝ᵥ (l.wave v).1)
  perp : Ev (∀ v, (l.wave v).2 ⬝ᵥ l.b = 0)
  tune : Tune (l.axis 0)
  transverse : G.Dom (1 : ℋ ℝ) ((l.axis 0).2 ⬝ᵥ l.b)

/-- A mantle plus estimates and contact law on the launch axis. -/
structure Hearth (R : Region) (G : Gauge) (l : ℋ Loom) : Prop extends Mantle G l where
  regular (u : ℋ ℝ) : Ev (Front.range u) → Ev (CAt ⊤ l.axis u)
  low (u : ℋ ℝ) : Ev (Front.range u) → G.Drift 1 l.axis u (fun _ => 1) 1
  high (u : ℋ ℝ) : Ev (Front.range u) →
    K.g.Drift ⊤ l.axis u (fun _ => light R) 1
  contact (u : ℋ ℝ) : Ev (Front.range u) →
    K.Negl ((l.axis u).2 ⬝ᵥ (deriv l.axis u).1 + l.μ)

end Hearth

lemma Loom.z_zero [Cur] (l : Loom) : l.z 0 = l.axis 0 :=
  congrArg l.axis clamp_zero

namespace Hearth
variable {R : Region} {G : Gauge} {l : ℋ Loom}
  (h : Hearth R G l) {x : ℋ (X 4)}

include h

lemma z_low (u : ℋ ℝ) : G.Drift 1 l.z u (fun _ => 1) 1 :=
  (h.low _ (.all (clamp_range u))).comp (Gives.std.drift (clamp_drift u)).fits_one

lemma z_cat (u : ℋ ℝ) : Ev (CAt ⊤ l.z u) :=
  (h.regular _ (.all (clamp_range u))).mono fun h => h.comp _ (clamp_cat _)

lemma pad_pos : Ev (0 < l.pad) := h.room.2.mono fun p => Real.sqrt_pos_of_pos p

lemma pad_sq : Ev (l.ρ = l.pad ^ 2) := h.room.2.mono fun p => (Real.sq_sqrt p.le).symm

lemma thin_radius : ¬ G.Dom l.pad l.ρ := by
  dominance only [h.pad_sq, h.thin, h.pad_pos]

lemma tiny_radius : ¬ G.Dom (1 : ℋ ℝ) l.ρ := by dominance only [h.thin, h.thin_radius]

section Narrow
variable (hx : Ev (x ∈ l.band))
include hx

omit [Epoch] h in
lemma label (G : Gauge) : G.Dom (U x) l.ρ := by vdom [hx.mono fun m => m.1]

omit [Epoch] h in
lemma side (G : Gauge) : G.Dom (Y x) l.ρ := by vdom [hx.mono fun m => m.2]

lemma mom_near : G.Dom ((l.z (U x)).2 - (l.axis 0).2) l.ρ := by
  simp_rw [← Loom.z_zero]
  refine ((chord (x := 0) (y := U x) (fun u _ => h.z_low u)).snd).trans ?_
  simpa using (label hx G).norm

lemma mom : G.Dom (l.z (U x)).2 1 := by
  vdom [h.mom_near hx, h.tune.snd, h.tiny_radius]

lemma row : G.Dom (1 : ℋ ℝ) (l.row (U x)) := by
  have a := (h.mom_near hx).dot h.b
  simp_rw [sub_dotProduct] at a
  unfold Loom.row
  dominance! only [a, h.transverse, h.tiny_radius]

lemma row_ne : Ev (l.row (U x) ≠ 0) := by vdom [h.row hx]

lemma ripple : G.Dom (l.waveAt x) l.ρ := by
  unfold Loom.waveAt
  est [h.wave, side hx G]

lemma seed_tune : Tune (l.seed x) := by
  refine h.tune.near (cv_zero_iff.mpr ?_)
  simp only [Loom.seed, Prod.snd_sub, Prod.snd_add, sub_zero]
  vdom [h.mom_near hx, (h.ripple hx).snd, h.tiny_radius]

omit h in
lemma clamp_bd (G : Gauge) : G.Dom (clamp (U x)) l.ρ := by
  have a := chord (x := 0) (y := U x) (fun u _ => clamp_drift u)
  simp only [clamp_zero, sub_zero] at a
  dominance only [a, label hx G]

lemma slip : G.Dom (l.slip x) l.ρ := by
  have t : G.Dom l.ρ 1 := by vdom [h.tiny_radius]
  unfold Loom.slip
  apply (show ∀ z : ℋ ℝ, G.Dom z l.ρ → G.Dom (z / l.row (U x)) l.ρ from
    fun z hz => by dominance only [hz, h.row hx])
  est [h.mom hx, h.ripple hx, label hx G, h.mu, clamp_bd hx G]

/-- Symbol algebra common to the two estimates. -/
lemma seed_jet {P : Gauge} {c : ℋ ℝ} {m}
    (g : Gives G P) (hc : P.Dom (1 : ℋ ℝ) c)
    (hz : P.Drift ⊤ (fun y => l.z (U y)) x (fun _ => c) 1 m)
    (hk : P.Drift ⊤ (fun y => clamp (U y)) x (fun _ => c) 1 m) :
    P.Drift ⊤ l.seed x (fun _ => c) 1 m := by
  have t : G.Dom l.ρ 1 := by vdom [h.tiny_radius]
  have hb := g h.b
  have U' : P.Sym ⊤ (fun y => U y) x (fun _ => c) 1 m :=
    (Drift.of_linear U (fun i => (Dom.const _).trans (by simpa))).sym
      (g ((label hx G).trans t))
  have Y' : P.Sym ⊤ (fun y => Y y) x (fun _ => c) 1 m :=
    (Drift.of_linear Y (fun i => (Dom.const _).trans (by simpa))).sym
      (g ((side hx G).trans t))
  have w : P.Sym ⊤ l.waveAt x (fun _ => c) 1 m := by
    unfold Loom.waveAt
    est [g h.wave]
  have Z := hz.snd.sym (g (h.mom hx))
  have r : P.Sym ⊤ (fun y => l.row (U y)) x (fun _ => c) 1 m := by
    unfold Loom.row
    est
  have s : P.Sym ⊤ l.slip x (fun _ => c) 1 m := by
    unfold Loom.slip
    est [g h.mu, hk.sym (g ((clamp_bd hx G).trans t)), g (h.row hx)]
    exact h.row_ne hx
  refine (hz.add w.drift).sub (Sym.drift ?_)
  est

lemma seed_low : G.Drift ⊤ l.seed x (fun _ => 1) 1 Frame.oneU :=
  h.seed_jet hx Gives.refl .refl
    (U_jet (h.z_low _) (h.z_cat _))
    (Gives.std.drift (U_jet (clamp_drift _) (.all (clamp_cat _))))

end Narrow

end Hearth

lemma light_gap [Ladder] (R : Region) : K.g.Dom (shutter⁻¹ ^ 3) (light R) := by
  unfold light; split <;> dominance

lemma shutter_tiny [Ladder] : ¬ K.g.Dom (1 : ℋ ℝ) shutter := by dominance

lemma lit [Ladder] (R : Region) : K.g.Dom (1 : ℋ ℝ) (light R) :=
  Dom.trans (by dominance) (light_gap R)

lemma Hearth.seed_high [Ladder] {R : Region} {G : Gauge} {l : ℋ Loom}
    (h : Hearth R G l) {x : ℋ (X 4)} (hx : Ev (x ∈ l.band)) :
    K.g.Drift ⊤ l.seed x (fun _ => light R) 1 := by
  have c : K.g.Drift ⊤ clamp (U x) (fun _ => light R) (light R)⁻¹ :=
    sharpen ((Gives.std.drift (clamp_sym _).drift).mono (by dominance))
      (Gives.std.drift (clamp_drift _)) (by dominance) (light_gap R)
  have U' : K.g.Fits ⊤ (fun y => U y) x (fun _ => light R) (fun _ => light R) :=
    .of_linear U (fun i j => by dominance)
  have b := c.comp U'
  exact h.seed_jet hx h.weaken (lit R)
    ((h.high _ (.all (clamp_range _))).comp (f := clamp ∘ U)
      (b.fits fun _ => by dominance))
    (b.mono (by dominance only [lit R]))

/-! ### Exact seed contact law and recoil bound -/

namespace Loom
variable [Cur] (l : Loom) {x : X 4}
  (hz : CAt ⊤ l.z (U x)) (hr : l.row (U x) ≠ 0)
include hz hr

lemma slip_cat : CAt ⊤ l.slip x := by
  unfold slip waveAt row
  est [clamp_cat (U x)]
  exact hr

lemma seed_cat : CAt ⊤ l.seed x := by
  unfold seed waveAt
  est [l.slip_cat hz hr]

/-- Label recoil; a correction to the contact contraction of the
initial data. -/
def recoil (x : X 4) :=
  (l.z (U x)).2 ⬝ᵥ (deriv l.z (U x)).1 + l.μ * deriv clamp (U x)
    + (l.waveAt x).2 ⬝ᵥ (deriv l.z (U x)).1
    - (deriv l.z (U x)).2 ⬝ᵥ ((l.waveAt x).1 - l.slip x • l.b)

lemma seed_var (v : X 4) :
    fderiv ℝ l.seed x v = U v • deriv l.z (U x) + l.wave (Y v) -
      (fderiv ℝ l.slip x v • l.b, 0) := by
  have z := (Moves.clm (x := x) (v := v) U).deriv (hz.diff le_top).hasDerivAt
  have a := ((Moves.of_diff (v := v) ((l.slip_cat hz hr).diff le_top)).smul
    (Moves.const x v l.b)).pair (Moves.const x v (0 : X 3))
  simpa only [smul_zero, zero_add] using!
    ((z.add ((Moves.clm Y).map l.wave)).sub a).velocity

variable
  (hi : ∀ v w, (l.wave v).2 ⬝ᵥ (l.wave w).1 = (l.wave w).2 ⬝ᵥ (l.wave v).1)
  (hp : ∀ v, (l.wave v).2 ⬝ᵥ l.b = 0)
include hi hp

lemma seed_contact (v : X 4) :
    (l.seed x).2 ⬝ᵥ (fderiv ℝ l.seed x v).1 =
      (-l.μ + l.recoil x) * U v := by
  -- Differentiate the equation defining slip, not the quotient.
  have e : (fun y => l.slip y * l.row (U y)) =ᶠ[𝓝 x]
      fun y =>
        (l.z (U y)).2 ⬝ᵥ (l.waveAt y).1
        + 2⁻¹ * ((l.waveAt y).2 ⬝ᵥ (l.waveAt y).1)
        + l.μ * (U y - clamp (U y)) := by
    have c : CAt ⊤ (fun y => l.row (U y)) x := by unfold row; est
    exact (c.continuousAt.eventually_ne hr).mono fun y hy => div_mul_cancel₀ _ hy
  have hz' := (Moves.clm (x := x) (v := v) U).deriv (hz.diff le_top).hasDerivAt
  have hk := (Moves.clm (x := x) (v := v) U).deriv ((clamp_cat _).diff le_top).hasDerivAt
  have hs := (l.slip_cat hz hr).diff le_top
  unfold row waveAt at e
  have a := variation_eq e v
  rw [l.seed_var hz hr]
  unfold seed recoil waveAt
  simp only [zero_mul, add_zero,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    sub_zero, dotProduct_sub, dotProduct_add, add_dotProduct, smul_dotProduct,
    dotProduct_smul, dotProduct_zero, smul_eq_mul, hp] at a ⊢
  -- The screen-screen term uses isotropy.
  linear_combination -a - ((hi (Y v) (Y x)) / 2)

/-- On a label slice the seed differential is just the wave bent to
the contact plane, by sliding positions along b. -/
def bend (p : X 3) (y : X 2) :=
  l.wave y - (((p ⬝ᵥ (l.wave y).1) / (p ⬝ᵥ l.b)) • l.b, 0)

lemma seed_bent (v : X 4) (hu : U v = 0) :
    fderiv ℝ l.seed x v = l.bend (l.seed x).2 (Y v) := by
  have nz : (l.seed x).2 ⬝ᵥ l.b ≠ 0 := by
    simpa only [seed, waveAt, Prod.snd_sub, Prod.snd_add,
      sub_zero, add_dotProduct, hp, add_zero] using! hr
  have a := l.seed_contact hz hr hi hp v
  rw [l.seed_var hz hr, hu, zero_smul, zero_add] at a ⊢
  rw [Prod.fst_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_zero] at a
  rw [bend, sub_eq_zero.mp a, mul_div_cancel_right₀ _ nz]

omit hz hr hi hp

lemma seed_middle (hx : innerRange (U x)) (hy : Y x = 0) :
    l.seed x = l.axis (U x) := by
  simp [seed, z, slip, waveAt, hy, clamp_id hx]

lemma seed_center (t : ℝ) :
    l.seed (put 0 t 0) = l.axis 0 := by
  simp [seed, slip, waveAt, z_zero, clamp_zero]

lemma seed_same {y : X 4} (hu : U y = U x) (hy : Y y = Y x) :
    l.seed y = l.seed x := by
  simp only [seed, slip, waveAt, hy, hu]

end Loom

namespace Hearth

variable {R : Region} {G : Gauge} {l : ℋ Loom}
  (h : Hearth R G l) {x : ℋ (X 4)} (hx : Ev (x ∈ l.band))
include h hx

omit hx in
lemma charge_error (u : ℋ ℝ) :
    K.Negl ((l.z u).2 ⬝ᵥ (deriv l.z u).1 + l.μ * deriv clamp u) := by
  have e : Ev (((l.axis (clamp u)).2 ⬝ᵥ (deriv l.axis (clamp u)).1 + l.μ) * deriv clamp u =
      (l.z u).2 ⬝ᵥ (deriv l.z u).1 + l.μ * deriv clamp u) := by
    evt [h.regular _ (.all (clamp_range u))] with s
    have a := deriv.scomp u (s.diff le_top) ((clamp_cat _).diff le_top)
    unfold Loom.z
    rw [Function.comp_def] at a
    rw [a, Prod.smul_fst, dotProduct_smul, smul_eq_mul]
    ring
  have b : ordinary.Dom (deriv clamp u) 1 := by
    simpa using! (clamp_drift u).p1 le_rfl ()
  dominance only [e, b, h.contact _ (.all (clamp_range u))]

lemma recoil : G.Dom (l.recoil x) l.ρ := by
  have p : G.Dom
      ((l.z (U x)).2 ⬝ᵥ (deriv l.z (U x)).1 + l.μ * deriv clamp (U x)) l.ρ :=
    Gives.std (by vdom [h.charge_error (U x), h.room.1])
  have b : G.Dom (deriv l.z (U x)) 1 := by
    simpa using! (h.z_low (U x)).p1 le_rfl ()
  unfold Loom.recoil
  est [h.ripple hx, h.slip hx, h.b]

end Hearth

/-! ## From seed to runway -/

variable {R : Region} {j : Front.Task}

namespace Loom
variable [Cur] (l : Loom) (R : Region)

/-- The characteristic. -/
def ray (x : X 4) := flow R l.s (slot x) (l.seed x)
def pre (x : X 4) := event (slot x) (l.ray R x)
def velocity (x : X 4) := field R (slot x) (l.ray R x)

/-- Differential calculation independent of estimates. -/
structure Launch (x : X 4) : Prop where
  cat : CAt ⊤ l.seed x
  contact (v : X 4) : taut (l.seed x) (fderiv ℝ l.seed x v) =
      (-l.μ + l.recoil x) * U v
  bent (v : X 4) (hu : U v = 0) : fderiv ℝ l.seed x v = l.bend (l.seed x).2 (Y v)
  smooth : CAt ⊤ (run R) (l.s, slot x, l.seed x)
  flows : Flows (host R) 0 l.s (slot x) (l.seed x)

namespace Launch
variable {l : Loom} {R : Region} {x : X 4} (h : l.Launch R x)
include h

lemma ray_cat : CAt ⊤ (l.ray R) x :=
  h.smooth.chain (f := fun x => (l.s, slot x, l.seed x)) (by est [h.cat])

lemma ray_fd (v : X 4) :
    fderiv ℝ (l.ray R) x v =
      slot v • l.velocity R x +
      fderiv ℝ (flow R l.s (slot x)) (l.seed x) (fderiv ℝ l.seed x v) := by
  have a := ((Moves.const x v l.s).pair
      ((Moves.clm slot).pair (Moves.of_diff (h.cat.diff le_top)))).trans
    (Moves.of_diff (h.smooth.diff le_top))
  refine a.velocity.trans ?_
  simpa using! h.flows.fderiv_all 0 (slot v) (fderiv ℝ l.seed x v)

lemma pre_cat : CAt ⊤ (l.pre R) x := by
  unfold pre event
  est [h.ray_cat]

lemma pre_fd (v : X 4) :
    fderiv ℝ (l.pre R) x v = X.cons (slot v) (fderiv ℝ (l.ray R) x v).1 := by
  exact ((Moves.clm slot).cons (Moves.of_diff (h.ray_cat.diff le_top)).fst).velocity

lemma transport (v : X 4) :
    taut (l.ray R x) (fderiv ℝ (l.ray R) x v - slot v • l.velocity R x)
      = (-l.μ + l.recoil x) * U v := by
  rw [h.ray_fd, add_sub_cancel_left, ← h.contact]
  exact h.flows.contact _

lemma motion (v : X 4) (hu : U v = 0) (hy : Y v = 0) :
    fderiv ℝ (l.ray R) x v = slot v • l.velocity R x := by
  rw [h.ray_fd, h.bent v hu, hy]
  have z : l.bend (l.seed x).2 0 = 0 := by simp [bend]
  rw [z, map_zero, add_zero]

end Launch
end Loom

section
omit [Epoch]

def Loom.withTime (x : X 4) (t : ℝ) := put (U x) t (Y x)

lemma Loom.on {l : Loom} {x : X 4} (hx : x ∈ l.band) {t : ℝ} (ht : t ∈ l.J) :
    withTime x t ∈ l.runway := by
  constructor
  · simp only [Loom.band, mem_ofPred_eq, withTime, U_put, Y_put]; exact hx
  · simpa [withTime]

end

omit [Epoch] in
lemma Loom.ends (l : Loom) (h : l.s ≤ l.e) : l.s ∈ l.J ∧ l.e ∈ l.J := by
  have r : 0 ≤ l.pad := Real.sqrt_nonneg _
  exact ⟨⟨by price, by price⟩, ⟨by price, by price⟩⟩

omit [Epoch] in
lemma Mantle.endpoints {G : Gauge} {l : ℋ Loom} (h : Mantle G l) :
    Ev (l.s ∈ l.J ∧ l.e ∈ l.J) :=
  h.order.mono l.ends

omit [Epoch] in
lemma Mantle.first_time {G : Gauge} {l : ℋ Loom} (h : Mantle G l) :
    Ev (l.s ∈ l.J) :=
  h.endpoints.mono And.left

abbrev Sample (l : ℋ Loom) (x : ℋ (X 4)) := Ev (x ∈ l.runway)

omit [Epoch] in
lemma Sample.band {l : ℋ Loom} {x : ℋ (X 4)} (hx : Sample l x) : Ev (x ∈ l.band) :=
  hx.mono fun m => m.1

omit [Epoch] in
lemma Sample.time {l : ℋ Loom} {x : ℋ (X 4)} (hx : Sample l x) : Ev (slot x ∈ l.J) :=
  hx.mono fun m => m.2

namespace Hearth
variable {G : Gauge} {l : ℋ Loom} (h : Hearth R G l) {t : ℋ ℝ}
include h

lemma time : Ev (t ∈ l.J) → ordinary.Dom (t-l.s) 1 := by
  intro ht
  have m := ht.mono fun m => And.intro m.1 m.2
  vdom [h.thin, h.compact, m]

lemma center (ht : Ev (t ∈ l.J)) : Sample l (put 0 t 0) := by
  unfold Sample
  evt [ht, h.room.2] with m p
  simpa [Loom.runway, Loom.band, p.le]

variable [Ladder] [Engine] {x : ℋ (X 4)} (hx : Sample l x)
include hx

lemma trip : StableAttractors.Lens.Safe (host R) l.s (slot x) (l.seed x) :=
  safe R (h.time hx.time) (h.seed_tune hx.band)

lemma ray_tune : Tune (l.ray R x) := (h.trip hx).tune

lemma launch : Ev (l.Launch R x) := by
  have s := run_cat R (h.time hx.time) (h.seed_tune hx.band)
  evt [h.z_cat (U x), h.row_ne hx.band, h.isotropic, h.perp,
    s, (h.trip hx).flows] with z r i p a b
  exact ⟨l.seed_cat z r, l.seed_contact z r i p, l.seed_bent z r i p, a, b⟩

lemma ray_low : G.Drift 63 (l.ray R) x (fun _ => 1) 1 Frame.oneU :=
  (Gives.std.drift (run_low R (h.time hx.time) (h.seed_tune hx.band))).comp
    (f := fun x => (l.s, slot x, l.seed x)) ((Drift.const _).prodMk
      ((Drift.id.clm slot).prodMk ((h.seed_low hx.band).lower le_top))).fits_one

lemma pre_low : G.Drift 63 (l.pre R) x (fun _ => 1) 1 Frame.oneU :=
  ((Drift.id.clm slot).prodMk (h.ray_low hx).fst).clm
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

end Hearth

/-- The launch has the high resolution permit: all its rays stay in
the venue throughout the flight, so flow estimates are available on
the entire runway. -/
structure Pass (G : Gauge) (l : ℋ Loom) (o : Office R j)
    (v : ℋ Site) (V : ℋ (Set (X 4))) : Prop extends Hearth R G l where
  plain : Plain j
  valid : Valid o
  venue : Venue o v V
  visits (x : ℋ (X 4)) : Sample l x → Ev (l.pre R x ∈ V)

lemma slot_jet (o : Office R j) (τ : Tier) (x : ℋ (X 4)) :
    K.g.Drift (rank o τ) slot x (fun _ => fee o τ) (fee o τ)⁻¹ :=
  .of_linear slot (fun i => (Dom.const _).trans (by dominance only [paid o τ]))

namespace Pass

variable {G : Gauge} {l : ℋ Loom} {o : Office R j} {v : ℋ Site} {V : ℋ (Set (X 4))}
  (h : Pass G l o v V) {x : ℋ (X 4)} (hx : Sample l x)
include h hx

lemma midway (u : ℋ ℝ) (hu : Ev (u ∈ uIcc l.s (slot x))) :
    Permit R j v.a (event u (flow R l.s u (l.seed x))) := by
  have m : Sample l (Loom.withTime x u) := by
    unfold Sample
    evt [hx.band, hx.time, hu, h.endpoints] with b t i e
    exact Loom.on b (ordConnected_Icc.uIcc_subset e.1 t i)
  apply h.venue.permit
  evt [h.visits _ m] with p
  have a : l.seed (Loom.withTime x u) = l.seed x := l.seed_same (U_put ..) (Y_put ..)
  unfold Loom.withTime at a
  simpa only [Loom.pre, Loom.ray, a, Loom.withTime, slot_put] using! p

variable [Ladder] [Engine]

lemma ray_high (τ : Tier) :
    K.g.Drift (rank o τ) (l.ray R) x (fun _ => fee o τ) (fee o τ)⁻¹ := by
  have z := sharpen ((h.seed_high hx.band).mono (lit R))
    (Gives.drift h.weaken (first (h.seed_low hx.band))) (lit R)
    (cushion_light h.valid τ)
  have run := run_high h.valid h.plain τ (h.time hx.time) (h.seed_tune hx.band) (h.midway hx)
  exact run.comp (f := fun x => (l.s, slot x, l.seed x))
    (((Drift.const _).prodMk ((slot_jet o τ x).prodMk (z.lower le_top))).fits
      fun _ => by dominance)

lemma pre_high (τ : Tier) :
    K.g.Drift (rank o τ) (l.pre R) x (fun _ => fee o τ) (fee o τ)⁻¹ :=
  ((slot_jet o τ x).prodMk (h.ray_high hx τ).fst).clm
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

end Pass

/-! ## Secant estimates

Through a narrow aperture, the screen columns of the differential
barely change. The label column needn't have any such continuity.
However its pairing with momentum is negative and essentially constant,
by contact transport. This allows a triangular argument at secant level.
-/

section
omit [Epoch]

lemma runway_convex (l : Loom) : Convex ℝ l.runway := by
  have a : Convex ℝ {z : ℝ | |z| ≤ 10 * l.ρ} := by
    simp only [abs_le]; exact convex_Icc ..
  have b : Convex ℝ {z : X 2 | ‖z‖ ≤ 10 * l.ρ} := by
    simpa [Metric.closedBall] using convex_closedBall (0 : X 2) (10 * l.ρ)
  exact ((a.linear_preimage U.toLinearMap).inter (b.linear_preimage Y.toLinearMap)).inter
    ((convex_Icc _ _).linear_preimage slot.toLinearMap)

lemma Sample.seg {l : ℋ Loom} {x y z : ℋ (X 4)}
    (hx : Sample l x) (hy : Sample l y) (hz : Ev (z ∈ segment ℝ x y)) :
    Sample l z := by
  unfold Sample at *
  evt [hx, hy, hz]
  exact (runway_convex _).segment_subset hx hy hz

lemma norm_slots (v : X 4) : ‖v‖ = max |U v| (max |slot v| ‖Y v‖) := by
  nth_rw 1 [← put_self v]
  simp only [put, X.norm_cons, Real.norm_eq_abs]

def wing : X 2 →L[ℝ] X 4 :=
  (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.prod 0
    ((X.consEquiv 2).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (X 2)))))

lemma wing_eq (v : X 2) : wing v = put 0 0 v := rfl

lemma col {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Gauge} {k p : ℕ∞} {f : ℋ (X 4 → F)} {x : ℋ (X 4)}
    (h : G.Drift k f x (fun _ => 1) 1 Frame.oneU) {i : Fin 4} (hi : i ≠ 0)
    (n : p + 1 ≤ k) :
    G.Sym p (pd i f) x (fun _ => 1) 1 Frame.oneU := by
  simpa only [mul_one] using h.pd_mask i n (Frame.oneU.afterNe hi)

lemma by_slots {G : Gauge} {v : ℋ (X 4)} {r : ℋ ℝ}
    (u : G.Dom (U v) r) (t : G.Dom (slot v) r) (y : G.Dom (Y v) r) : G.Dom v r := by
  dominance only [u, t, y, Ev.all (norm_slots v)]

lemma Sample.offset {l : ℋ Loom} {x : ℋ (X 4)} (hx : Sample l x) {G : Gauge} {t : ℋ ℝ}
    (n : G.Dom (slot x - t) l.ρ) : G.Dom (x - put 0 t 0) l.ρ := by
  apply by_slots
  · simp only [map_sub, U_put, sub_zero]; exact Hearth.label hx.band G
  · simpa only [map_sub, slot_put]
  · simp only [map_sub, Y_put, sub_zero]; exact Hearth.side hx.band G

lemma Sample.center_gap {l : ℋ Loom} {x : ℋ (X 4)} (hx : Sample l x) (G : Gauge) :
    G.Dom (x - put 0 (slot x) 0) l.ρ :=
  hx.offset (by simp only [sub_self]; exact .zero)

end

def Loom.spanAt [Cur] (l : Loom) (R : Region) (x : X 4) :=
  (fderiv ℝ (l.pre R) x).comp wing

namespace Hearth

variable [Ladder] [Engine] {G : Gauge} {l : ℋ Loom} (h : Hearth R G l)
  {x y : ℋ (X 4)} (hx : Sample l x)
include h hx

lemma span_low : G.Sym 1 (l.spanAt R) x (fun _ => 1) 1 Frame.oneU := by
  refine Sym.of_columns (fun i => ?_)
  have a : wing (axis (X 2) i) = axis (X 4) i.succ.succ := by
    ext j; fin_cases j <;> fin_cases i <;> rfl
  simp only [Loom.spanAt, ContinuousLinearMap.comp_apply, a]
  exact col (h.pre_low hx) (Fin.succ_ne_zero _) (by decide)

lemma span_diff (hy : Sample l y) :
    G.Dom (l.spanAt R x - l.spanAt R y) ‖x-y‖ :=
  chord fun _ m => first (h.span_low (hy.seg hx m)).drift

lemma ray_diff (hy : Sample l y) :
    G.Dom (l.ray R x - l.ray R y) ‖x-y‖ :=
  chord fun _ m => first (h.ray_low (hy.seg hx m))

lemma pre_diff (hy : Sample l y) :
    G.Dom (l.pre R x - l.pre R y) ‖x-y‖ :=
  chord fun _ m => first (h.pre_low (hy.seg hx m))

lemma motion_bd : ordinary.Dom (l.velocity R x) 1 :=
  (field_low R _ (h.ray_tune hx)).val

end Hearth

section
omit [Epoch]

/-- A graph bound for an input v and its image w. Momentum at an
aperture center reads the label increment, with small error at fixed
time. With arbitrary label and time increments we charge their full
size, the screen image itself being stable. -/
structure Triangle (G : Gauge) (μ r : ℋ ℝ) (M : ℋ (X 3))
    (A : ℋ (X 2 →L[ℝ] X 4)) (v w : ℋ (X 4)) : Prop where
  scalar : G.Dom (M ⬝ᵥ X.tail w + μ * U v) (|slot v| + r * ‖v‖)
  vector : G.Dom (w - A (Y v)) (|U v| + |slot v| + r * ‖v‖)

variable {G : Gauge} {μ r : ℋ ℝ} {M : ℋ (X 3)} {A : ℋ (X 2 →L[ℝ] X 4)}

lemma Triangle.lower {v w : ℋ (X 4)} (p : Triangle G μ r M A v w)
    (time : G.Dom (slot v) ‖w‖)
    (m : G.Dom M 1) (b : G.Dom (1 : ℋ ℝ) μ)
    (s : ¬ G.Dom (1 : ℋ ℝ) r)
    (n : ∀ y : ℋ (X 2), G.Dom y ‖A y‖) :
    G.Dom v ‖w‖ := by
  by_contra h
  have a : ¬ G.Dom v (U v) := by
    have x : G.Dom (X.tail w) ‖w‖ := Dom.self_norm.clm (X.tailL _)
    dominance! only [h, time, b, s, m.dot x, p.scalar]
  have c : ¬ G.Dom v ‖Y v‖ := by dominance only [h, time, a, s, p.vector, n (Y v)]
  vdom [a, c, h, time, Ev.all (norm_slots v)]

lemma Triangle.mvt {x y : ℋ (X 4)} {f : ℋ (X 4 → X 4)}
    (h : ∀ z : ℋ (X 4), Ev (z ∈ segment ℝ y x) →
      Ev (DifferentiableAt ℝ f z) ∧
      Triangle G μ r M A (x-y) (fderiv ℝ f z (x-y))) :
    Triangle G μ r M A (x-y) (f x - f y) := by
  have aux {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (P : ℋ (X 4 →L[ℝ] F)) (Q : ℋ (X 4 →L[ℝ] F)) {s : ℋ ℝ}
      (b : ∀ z : ℋ (X 4), Ev (z ∈ segment ℝ y x) →
        G.Dom (P (fderiv ℝ f z (x-y)) + Q (x-y)) s) :
      G.Dom (P (f x - f y) + Q (x-y)) s := by
    simp only [map_sub, sub_add_sub_comm]
    apply dom_segment' (f := fun z => P (f z) + Q z)
    intro z hz
    refine ⟨(h z hz).1.mono (fun d => (P.differentiableAt.comp _ d).add Q.differentiableAt),
      (b z hz).congr ?_⟩
    evt [(h z hz).1] with d
    exact (((Moves.of_diff d).map P).add (Moves.clm Q)).velocity.symm
  exact ⟨aux ((dotCLM _ M).comp (X.tailL _)) (μ • U) (fun z hz => (h z hz).2.scalar),
    aux (.id ..) (-(A.comp Y)) (fun z hz => (h z hz).2.vector)⟩

end

variable [Ladder] [Engine] {G : Gauge} {l : ℋ Loom}

lemma Hearth.triangle (h : Hearth R G l) {x c : ℋ (X 4)}
    (hx : Sample l x) (hc : Sample l c) (near : G.Dom (x-c) l.ρ) (v : ℋ (X 4)) :
    Triangle G l.μ l.ρ (l.ray R c).2 (l.spanAt R c) v
      (fderiv ℝ (l.pre R) x v) := by
  have b := (first (h.pre_low hx)).d1_one le_rfl
  have r := h.room.2
  constructor
  case scalar =>
    -- Three errors: charge recoil, time increment, and using momentum at c.
    let p : ℋ (X 3) := (l.ray R x).2
    let w : ℋ (X 3) := X.tail (fderiv ℝ (l.pre R) x v)
    have a : G.Dom w ‖v‖ := by
      refine Dom.clm (y := fderiv ℝ (l.pre R) x v) ?_ (X.tailL _)
      est [Dom.self_norm (G := G) (x := v)]
    have d : G.Dom (p - (l.ray R c).2) l.ρ :=
      (h.ray_diff hx hc).snd.trans near.norm
    have s : G.Dom p 1 := Gives.std (h.ray_tune hx).snd
    have q : G.Dom (l.velocity R x).1 1 := Gives.std (h.motion_bd hx).fst
    have u : G.Dom (U v) ‖v‖ := Dom.self_norm.clm _
    have k : G.Dom (l.recoil x * U v + slot v * (p ⬝ᵥ (l.velocity R x).1)
        - (p - (l.ray R c).2) ⬝ᵥ w) (|slot v| + l.ρ * ‖v‖) := by
      est [h.recoil hx.band, Dom.refl (G := G) (a := slot v)]
    refine k.congr ?_
    unfold p w
    evt [h.launch hx] with m
    rw [m.pre_fd, X.tail_cons, sub_dotProduct]
    have e := m.transport v
    simp only [taut, Prod.fst_sub, Prod.smul_fst, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at e
    linear_combination -e
  case vector =>
    -- Decompose into non-screen part of input and change of screen columns.
    have a := (h.span_diff hx hc).trans near.norm
    have s : G.Dom (Y v) ‖v‖ := Dom.self_norm.clm _
    have u : G.Dom (v - wing (Y v)) (|U v| + |slot v|) := by
      refine .of_le ?_
      evt []
      rw [norm_slots]
      simp only [wing_eq, map_sub, Y_put, U_put, slot_put]
      vprice
    have k : G.Dom
        (fderiv ℝ (l.pre R) x (v - wing (Y v)) + (l.spanAt R x - l.spanAt R c) (Y v))
        (|U v| + |slot v| + l.ρ * ‖v‖) := by est
    refine k.congr (.all ?_)
    intro _
    rw [map_sub, sub_apply]
    simp only [Loom.spanAt, ContinuousLinearMap.comp_apply]
    abel

/-- No caustic on the central characteristic. -/
structure Clear (G : Gauge) (R : Region) (l : ℋ Loom) : Prop extends Hearth R G l where
  immersion (t : ℋ ℝ) : Ev (t ∈ l.J) →
    ∀ y : ℋ (X 2), G.Dom y ‖l.spanAt R (put 0 t 0) y‖

namespace Clear

variable (h : Clear G R l) {x y : ℋ (X 4)} (hx : Sample l x)
include h hx

lemma read {v w : ℋ (X 4)}
    (time : G.Dom (slot v) ‖w‖)
    (a : Triangle G l.μ l.ρ (l.ray R (put 0 (slot x) 0)).2
      (l.spanAt R (put 0 (slot x) 0)) v w) :
    G.Dom v ‖w‖ :=
  a.lower time (Gives.std (h.ray_tune (h.center hx.time)).snd)
    h.charge h.tiny_radius (h.immersion _ hx.time)

lemma fd_lo (v : ℋ (X 4)) :
    G.Dom v ‖fderiv ℝ (l.pre R) x v‖ := by
  refine h.read hx ?_ (h.triangle hx (h.center hx.time) (hx.center_gap G) v)
  refine (Dom.self_norm.clm U).congr ?_
  evt [h.launch hx] with a
  rw [a.pre_fd]; rfl

lemma lower (hy : Sample l y) : G.Dom (x-y) ‖l.pre R x - l.pre R y‖ := by
  have time : G.Dom (slot (x-y)) ‖l.pre R x - l.pre R y‖ :=
    (Dom.self_norm.clm U).congr (.all (by intro; rw [map_sub, map_sub]; rfl))
  rcases Dom.total (G := G) (slot (x-y)) l.ρ with near | far
  · refine h.read hx time (Triangle.mvt fun z hz => ?_)
    have b := hy.seg hx hz
    refine ⟨(first (h.pre_low b)).uc.diff le_rfl, h.triangle b (h.center hx.time) ?_ _⟩
    refine b.offset (near.mono_left ?_)
    evt [hz]
    have m := mem_image_of_mem slot.toLinearMap.toAffineMap hz
    rw [image_segment] at m
    rw [map_sub, ← dist_eq_norm, ← dist_eq_norm, dist_comm (slot x)]
    exact segment_subset_closedBall_right _ _ m
  -- When the time gap dominates the aperture there's nothing to prove.
  · refine Dom.trans (by_slots ?_ .refl ?_) time
    · simp only [map_sub]
      exact ((Hearth.label hx.band G).sub (Hearth.label hy.band G)).trans far
    · simp only [map_sub]
      exact ((Hearth.side hx.band G).sub (Hearth.side hy.band G)).trans far

end Clear

/-! ## Negligible comparison along active ribbons -/

/-- Differentiate the end phase as a function of the intermediate
launch time along an approximate ray. This derivative is negligible,
by flow bounds and cancellation, so conclude by mean value. -/
lemma duhamel (R : Region) {z : ℋ (ℝ → Phase 3)} {s t : ℋ ℝ}
    (dt : ordinary.Dom (t-s) 1)
    (hz : ∀ u : ℋ ℝ, Ev (u ∈ uIcc s t) →
      Tune (z u) ∧ Ev (DifferentiableAt ℝ z u) ∧
        K.Negl (deriv z u - field R u (z u))) :
    K.Negl (flow R s t (z s) - z t) := by
  let f : ℋ (ℝ → Phase 3) := fun u => flow R u t (z u)
  suffices K.Negl (f t - f s) by
    simpa only [neg_sub, f, flow, flow_self] using! this.neg
  intro p
  apply Scale.Bd.of_dom
  refine (dom_segment (s := K.val ^ p) ?_).trans (by dominance only [dt])
  intro u m
  simp only [segment_eq_uIcc] at m
  obtain ⟨a, b, c⟩ := hz u m
  have ut : ordinary.Dom (t-u) 1 := by vdom [dt, m.mono fun e => Real.dist_right_le_of_mem_uIcc e]
  have h : Ev (HasDerivAt f
      (fderiv ℝ (flow R u t) (z u) (deriv z u - field R u (z u))) u) := by
    evt [b, run_cat R ut a, (safe R ut a).flows] with b d e
    have v := ((Moves.id u 1).pair ((Moves.const u 1 t).pair
      (Moves.of_deriv b.hasDerivAt))).trans (Moves.of_diff (d.diff le_top))
    unfold run at v
    rw [e.fderiv_all, zero_smul, zero_add, one_smul] at v
    exact v.to_deriv
  refine ⟨h.mono fun h => h.differentiableAt, fun _ => ?_⟩
  have g : ordinary.Drift 63 (flow R u t) (z u) (fun _ => 1) 1 :=
    (run_low R ut a).comp (f := fun y => (u, t, y))
      ((Drift.const _).prodMk ((Drift.const _).prodMk Drift.id)).fits_one
  have r := ((g.d1_one (by decide)).of_ordinary.clm_apply (c p).dom)
  simp only [one_mul] at r
  exact r.congr (h.mono fun h => h.deriv.symm)

lemma field_close (R : Region) {z y : ℋ (Phase 3)} (t : ℋ ℝ)
    (hy : Tune y) (h : K.Negl (z-y)) :
    K.Negl (field R t z - field R t y) := by
  have a : ordinary.Dom (field R t z - field R t y) ‖z-y‖ := by
    refine chord fun w hw => ?_
    have b : Ev (‖w-y‖ ≤ ‖z-y‖) := by
      evt [hw]
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm z]
      exact segment_subset_closedBall_left _ _ hw
    have c := hy.near (w := w) (cv_zero_iff.mpr (by vdom! [h, b]))
    exact (field_low R t c).drift.comp (f := fun z => (t, z))
      ((Drift.const _).prodMk Drift.id).fits_one
  dominance only [h, a]

/-- Alignment with a site in the ribbon core; in particular this
supplies information for `Hemmed`. -/
structure Matched (l : ℋ Loom) (R : Region) (v : ℋ Site) : Prop where
  unit : Ev (v.ν = 1)
  motion (x : ℋ (X 4)) : Sample l x → Ev (innerRange (U x)) → Ev (Y x = 0) →
    K.Negl (l.ray R x - dil l.μ (v.ray (U x) (slot x))) ∧
    K.Negl (l.velocity R x - dil l.μ (deriv (v.ray (U x)) (slot x)))

/-- An active launch. -/
structure Lit (G : Gauge) (l : ℋ Loom) (o : Office R j)
    (i : ℋ Kit.Lens) (w : ℋ Ruling) (δ r : ℋ ℝ) (v : ℋ Site) : Prop
    extends Mantle G l where
  plain : Plain j
  valid : Valid o
  live : Regular.Live o i w δ r v
  margin : Margin r
  thin_m : ¬ G.Dom r l.pad
  times : Ev (l.J ⊆ Regular.times R w δ r)
  axis : Ev (l.axis = fun u => dil l.μ (v.ray u l.s))
  mild (u t : ℋ ℝ) : Ev (Front.range u) → Ev (t ∈ l.J) → MildAxis v G u t
  /-- For comparison we need ordinary frequency even on the (scaled)
  approximate ray. This follows in the ordinary gauge directly,
  or for a short window by slow variation (`Lit.path_tune`). -/
  short : G = ordinary ∨ Ev (l.e = l.s)

omit [Epoch] [Ladder] [Engine] in
lemma mild_freq {v : ℋ Site} {u t : ℋ ℝ} (m : MildAxis v G u t) :
    G.Dom (freq (v.ray u t)) 1 ∧
    G.Dom (1 : ℋ ℝ) (freq (v.ray u t)) ∧ Ev (0 < freq (v.ray u t)) := by
  have a : G.Dom (1 : ℋ ℝ) (freq (v.ray u t)) := m.2.trans (Dom.of_len .refl).norm
  have p : Ev (0 ≤ freq (v.ray u t)) := .all (len_nonneg _)
  exact ⟨m.1.val.snd.len, a, by dominance only [a, p]⟩

namespace Lit

variable {o : Office R j} {i : ℋ Kit.Lens} {w : ℋ Ruling} {δ r : ℋ ℝ} {v : ℋ Site}
  (h : Lit G l o i w δ r v)

include h
section
omit [Ladder] [Engine]

variable {u t : ℋ ℝ}

lemma inside (ht : Ev (t ∈ l.J)) : Ev (t ∈ Regular.times R w δ r) := by
  evt [ht, h.times] with m n; exact n m

lemma smooth (m : Ev (Front.range u)) (n : Ev (t ∈ l.J)) :
    Ev (CAt ⊤ (fun z => v.ray z t) u) := by
  evt [m, h.inside n, h.live.smooth] with a b c
  exact (c u t a b).chain (f := fun z => (z, t)) (contDiffAt_id.prodMk contDiffAt_const)

lemma hearth : Hearth R G l where
  toMantle := h.toMantle
  regular u m := by
    evt [h.axis, h.smooth m h.first_time] with a b
    rw [a]
    exact b.clm (dilL _)
  low u m := by
    have b : G.Sym 1 (fun z => v.ray z l.s) u (fun _ => 1) 1 :=
      (h.mild _ _ m h.first_time).1.comp (f := fun z => (z, l.s))
        (Drift.id.prodMk (Drift.const _)).fits_one
    have e : G.Sym 1 (fun z => dil l.μ (v.ray z l.s)) u (fun _ => 1) 1 := by
      unfold dil; est [h.mu]
    exact e.drift.congr (h.axis.mono fun a => a.eventuallyEq)
  high u m := by
    have b := h.live.high _ _ m (h.inside h.first_time)
    have e : K.g.Sym ⊤ (fun z => dil l.μ (v.ray z l.s)) u (fun _ => light R) 1 := by
      unfold dil; est [h.weaken h.mu]
    exact e.drift.congr (h.axis.mono fun a => a.eventuallyEq)
  contact u m := by
    have k : K.Negl (l.μ * ((v.ray u l.s).2 ⬝ᵥ (deriv (fun z => v.ray z l.s) u).1 + 1)) := by
      dominance! only [h.live.contact _ _ m (h.inside h.first_time), h.weaken h.mu]
    apply k.congr
    evt [h.axis, h.smooth m h.first_time] with a b
    have e : HasDerivAt l.axis (dil l.μ (deriv (fun z => v.ray z l.s) u)) u := by
      rw [a]; exact (dilL _).hasFDerivAt.comp_hasDerivAt _ (b.diff le_top).hasDerivAt
    rw [e.deriv, a]; simp [dil, smul_dotProduct, mul_add]

def centerline (l : Loom) (v : Site) (u t : ℝ) := dil l.μ (v.ray u t)

lemma path_low (m : Ev (Front.range u)) (n : Ev (t ∈ l.J)) :
    G.Sym 1 (centerline l v u) t (fun _ => 1) 1 := by
  have b : G.Sym 1 (v.ray u) t (fun _ => 1) 1 :=
    (h.mild _ _ m n).1.comp ((Drift.const _).prodMk Drift.id).fits_one
  unfold centerline dil
  est [h.mu]

lemma path_tune (m : Ev (Front.range u)) (ini : Tune (centerline l v u l.s))
    (n : Ev (t ∈ l.J)) : Tune (centerline l v u t) := by
  rcases h.short with rfl | short
  · refine ⟨(h.path_low m n).val.snd.len, Dom.trans ?_ (Dom.of_len .refl).norm⟩
    change ordinary.Dom _ ‖l.μ • (v.ray u t).2‖
    dominance only [h.charge, (h.mild _ _ m n).2]
  · have a : ¬ G.Dom (1 : ℋ ℝ) (t-l.s) := by
      vdom [short, h.thin, n.mono fun m => And.intro m.1 m.2]
    have b := chord (x := l.s) (y := t) (fun z hz => (h.path_low m (t := z) (by
      evt [h.first_time, n, hz] with i j k; exact (convex_Icc ..).segment_subset i j k)).drift)
    exact ini.near (cv_zero_iff.mpr (by dominance! only [a, b.snd]))

lemma path_fd (m : Ev (Front.range u)) (n : Ev (t ∈ l.J)) :
    Ev (deriv (centerline l v u) t = dil l.μ (deriv (v.ray u) t)) := by
  evt [m, h.inside n, h.live.smooth] with a b c
  have d : CAt ⊤ (v.ray u) t := (c _ _ a b).chain (contDiffAt_const.prodMk contDiffAt_id)
  exact ((dilL _).hasFDerivAt.comp_hasDerivAt _ (d.diff le_top).hasDerivAt).deriv

lemma path_err (m : Ev (Front.range u)) (n : Ev (t ∈ l.J)) :
    K.Negl (deriv (centerline l v u) t - field R t (centerline l v u t)) := by
  have k := h.live.flow _ _ (h.live.site.mono fun s => s.1) m (h.inside n)
  simp only [Plain.field, h.plain, Function.uncurry] at k
  let e : ℋ (Phase 3) := deriv (v.ray u) t - field R t (v.ray u t)
  have w : K.Negl (dil l.μ e) := by
    change K.Negl (e.1, l.μ • e.2)
    have b : K.Negl e.2 := fun p => (k p).snd
    have c : K.Negl (l.μ • e.2) := by dominance only [b, h.weaken h.mu]
    exact fun p => (k p).fst.prodMk (c p)
  apply w.congr
  evt [h.positive, h.path_fd m n] with p d
  rw [d]
  rw [centerline, field, rhs_dil _ p]
  exact map_sub (dilL _) _ _

end

lemma matched : Matched l R v where
  unit := h.live.site.mono fun m => m.2.2.2
  motion x hx hm hy := by
    have m : Ev (Front.range (U x)) := hm.mono fun m => outer m
    have e : Ev (l.seed x = centerline l v (U x) l.s) := by
      evt [hm, hy, h.axis] with m n b
      rw [l.seed_middle m n, b]
      rfl
    have ini : Tune (centerline l v (U x) l.s) :=
      (h.hearth.seed_tune hx.band).near
        (cv_zero_iff.mpr (by vdom [e.mono fun q => congrArg Prod.snd q]))
    have k := duhamel R (z := centerline l v (U x)) (h.hearth.time hx.time) (fun z p => by
      have n : Ev (z ∈ l.J) := by
        evt [h.first_time, hx.time, p] with a b c; exact ordConnected_Icc.uIcc_subset a b c
      exact ⟨h.path_tune m ini n, (h.path_low m n).uc.diff le_rfl, h.path_err m n⟩)
    have j : K.Negl (l.ray R x - centerline l v (U x) (slot x)) :=
      k.congr (by evt [e]; rw [Loom.ray, e])
    refine ⟨j, ((field_close R (slot x) (h.path_tune m ini hx.time) j).sub
      (h.path_err m hx.time)).congr ?_⟩
    evt [h.path_fd m hx.time] with b
    rw [Loom.velocity, b]
    abel

lemma center_match {t : ℋ ℝ} (ht : Ev (t ∈ l.J)) :
    K.g.Dom (l.ray R (put 0 t 0) - dil l.μ (v.ray 0 t)) shutter := by
  have a := (h.matched.motion _ (h.hearth.center ht)
    (.all inner_zero) (.all (Y_put ..))).1
  simp only [U_put, slot_put] at a
  dominance only [a]

lemma crest {t : ℋ ℝ} (ht : Ev (t ∈ l.J)) :
    K.g.Dom (l.pre R (put 0 t 0) - w.pt t) shutter := by
  have a : K.g.Dom ((l.ray R (put 0 t 0)).1 - (v.ray 0 t).1) shutter :=
    (h.center_match ht).fst
  have e : K.g.Dom ((l.ray R (put 0 t 0)).1 - w.x t) shutter := by
    vdom [a, (h.live.track 0 t zero_range (h.inside ht)).1]
  exact (e.clm ((X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.prod 0 (.id ℝ _)))).congr (.all (by
      intro; rw [Loom.pre, event, Ruling.pt, slot_put, ← X.cons_sub, sub_self]; rfl))

lemma follows {x : ℋ (X 4)} (hx : Sample l x) :
    G.Dom (l.pre R x - w.pt (slot x)) l.ρ := by
  have a := h.crest hx.time
  have b : G.Dom (l.pre R (put 0 (slot x) 0) - w.pt (slot x)) l.ρ :=
    Gives.std (by dominance only [a, h.room.1, shutter_tiny])
  vdom [b, h.hearth.pre_diff hx (h.hearth.center hx.time), hx.center_gap G]

lemma pass : Pass G l o v (Regular.space R w δ r) where
  toHearth := h.hearth
  plain := h.plain
  valid := h.valid
  venue := h.live.toVenue
  visits x hx := by
    have a : Ev (‖l.pre R x - w.pt (slot x)‖ ≤ r) := by
      vdom [h.follows hx, h.thin_m, h.hearth.thin_radius, h.margin.2]
    evt [a, h.inside hx.time] with b m
    refine ⟨m, ?_⟩
    rw [Loom.pre, event, X.tail_cons, X.cons_zero, dist_eq_norm]
    rw [Loom.pre, event, Ruling.pt, ← X.cons_sub, X.norm_cons] at b
    exact (le_max_right ..).trans b

end Lit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Event
