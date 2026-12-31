module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailPulseBase
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailPulseBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Pulse.Core.SecondTailEmitter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.ScrollEst
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BookAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.Gain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord

/-!
# Emission and longitudinal primitives on the record patch

We sample the phase far in the past (at time `-k`). The exterior
geometry and scroll estimates make the resulting profiles genuinely
oscillatory in their first coordinate. Insert the required moments
by a truncated convolution, growing the patch support only slightly;
the truncation error is negligible by nonstationary phase.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Pulse.Core

set_option autoImplicit false

open ER Veil Tail Wedge Set Filter Topology Gauge
open Source (Profile)
open scoped Accelerate FastAdditive
variable {c : Source.Config} {j : Job c}

variable {v : j.Venue} {K : Scale} {pin : Bool} {u : ℋ (Harp j)} {s : ℋ (Scroll c)}
local notation "k" => (K.val)
local notation "W" => (32 * j.w)

/-! ### Some calculus shorthand for tail estimates -/

theorem a_pos [Cur] : 0 < a k := Real.rpow_pos_of_pos K.pos _

theorem a_small [Cur] : a k ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos K.one_lt.le (by norm_num)

theorem a_pair [Cur] : ‖(a k, (0 : ℝ))‖ ≤ 1 := by
  simp [Prod.norm_def, abs_of_pos a_pos, a_small]

section
variable {E F G ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : ℋ E} {f : ℋ (E → F)} {s : ℋ ℝ} {m : Mask ι}
  {c : ℋ (ι → ℝ)}

theorem id1 (K : Scale) (x : ℋ E) : K.g.Drift ⊤ (fun y => y) x 1 1 := Drift.id

/-- Apply an outer unit-cost symbol to a unit-size drift. -/
@[elab_without_expected_type]
theorem then1 [Axes F κ] [Fintype κ] {g : ℋ (F → G)}
    (hf : K.g.Drift ⊤ f x c 1 m)
    (hg : K.g.Sym ⊤ g (f x) 1 s) :
    K.g.Sym ⊤ (fun y => g (f y)) x c s m := hg.comp hf.fits_one

theorem fast (hf : K.g.Sym ⊤ f x 1 s m) : K.g.Sym ⊤ f x (fun _ => k) s m :=
  hf.cost_iso K.one_dom

theorem fitsFast [Axes F κ] (hf : K.g.Drift ⊤ f x 1 1 m) :
    K.g.Fits ⊤ f x (fun _ => k) (fun _ => k) m :=
  (hf.raise_unit K.one_dom).fits_inv

@[elab_without_expected_type]
theorem thenFast [Axes F κ] [Fintype κ] {g : ℋ (F → G)}
    (hf : K.g.Drift ⊤ f x 1 1 m)
    (hg : K.g.Sym ⊤ g (f x) (fun _ => k) s) :
    K.g.Sym ⊤ (fun y => g (f y)) x (fun _ => k) s m := hg.comp (fitsFast hf)

/-- Insert a carrier. -/
theorem carrier {g : ℋ (E → ℝ)} (hg : K.g.Drift ⊤ g x 1 1 m) :
    K.g.Drift ⊤ (fun z => k * g z) x (fun _ => k) 1 m :=
  (fitsFast hg).scaled ()

theorem elim_one : (Sum.elim 1 1 : ι ⊕ κ → ℝ) = 1 := Sum.elim_const_const _

end

/-! ### Phase control on the rig

Even before `Ground` or `Sound` this follows in flight coordinates.
-/

local notation "Pair" => (ℝ × ℝ)

def rayPhi (v : j.Venue) (s : Scroll c) (i : j.Id) (r : ℤ) (p : Pair) :=
  s.phi p ∘ j.echo r ∘ v.fly i

section
variable (hs : Scroll.Packed v K s)
variable {i : j.Id} {r : ℋ ℤ} {z : ℋ Pt} {p : ℋ (ℝ × ℝ)}

private theorem pd_eval {b : Book ScalF} {z : Pt} (hb : b.OK) (h : ∀ t, CAt 1 (b t) z) (p : Pair) :
    pd 0 (Book.eval p b) =ᶠ[𝓝 z] Book.eval p (fun t => pd 0 (b t)) := by
  obtain ⟨l, hl⟩ := hb.support
  have h₀ : ∀ᶠ x in 𝓝 z, ∀ t ∈ l, CAt 1 (b t) x :=
    (eventually_all_finset l).mpr fun t _ => (h t).eventually (by simp)
  filter_upwards [h₀] with x hx
  apply Book.eval_pd hb
  intro t
  by_cases ht : t ∈ l
  · exact (hx t ht).diff le_rfl
  · rw [hl t ht]; exact differentiableAt_const _

include hs

private theorem eval_map (L : ℋ (ScalF → ScalF)) (hl : Ev (L 0 = 0))
    (hp : Ev (‖p‖ ≤ 1)) {b : ℋ ℝ}
    (h : ∀ t : ℋ Tick, K.g.Sym ⊤ (L (s.phase t)) z 1 b) :
    K.g.Sym ⊤ (fun x : Pair × Pt => Book.eval x.1 (fun t => L (s.phase t)) x.2) (p, z) 1 b := by
  rw [← elim_one]
  refine Book.eval_est ((hs.neat.and hl).mono fun hh => hh.1.phase.map _ hh.2)
    (fun t ht => hs.dom_depth t ?_) h hp
  evt [ht, hl]
  exact Or.inr (Or.inl (fun he => ht ((congrArg L he).trans hl)))

private theorem ray_eq (i : j.Id) (r : ℋ ℤ) :
    Ev (∀ p : Pair, Book.eval p (fun t => s.phase t ∘ j.echo r ∘ v.fly i) = rayPhi v s i r p) := by
  evt [hs.neat] with hn
  intro p
  exact Book.eval_map hn.phase
    { toFun := fun f => f ∘ j.echo r ∘ v.fly i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } p

theorem ray_sym (hp : Ev (‖p‖ ≤ 1)) (hz : Ev (z ∈ v.rig univ i r (4*j.w))) :
    K.g.Sym ⊤ (fun x : Pair × Pt => rayPhi v s i r x.1 x.2) (p, z) 1 1 := by
  have h t := ((hs.inc t).now i r).all z hz
  simp only [Job.Venue.depthSize, Real.rpow_zero] at h
  exact (eval_map hs (fun f => f ∘ j.echo r ∘ v.fly i) (Ev.all rfl) hp h).congr
    ((ray_eq hs i r).mono fun he => Eventually.of_forall fun x => congrFun (he x.1).symm x.2)

theorem incoming (hp : Ev (‖p‖ ≤ 1)) : v.IncPhase K.g univ (s.phi p) := by
  intro i r
  constructor
  · intro z hz
    simp only [Job.Venue.depthSize, Real.rpow_zero]
    exact then1 ((Drift.const p).prodMk (id1 K z)) (ray_sym hs hp hz)
  · intro z hz
    have h := eval_map hs (fun f => pd 0 (f ∘ j.echo r ∘ v.fly i))
      (Ev.all (funext fun _ => pd_const _ 0)) hp (fun t => ((hs.inc t).now i r).time z hz)
    refine (then1 ((Drift.const p).prodMk (id1 K z)) h).congr ?_
    have hd : Ev (∀ t, CAt 1 (s.phase t ∘ j.echo r ∘ v.fly i) z) :=
      Ev.forall_iff.mpr fun t => (((hs.inc t).now i r).all z hz).uc 1 le_top
    evt [hd, hs.neat, ray_eq hs i r] with hd hn he
    change pd 0 (rayPhi v s i r p) =ᶠ[𝓝 z] _
    rw [← he]
    exact pd_eval (hn.phase.map (fun f => f ∘ j.echo r ∘ v.fly i) rfl) hd p

end

/-! ### Taking a sample -/
section
variable (hv : v.Sound)
include hv
variable {i : j.Id}

theorem w32 : j.w ≤ W := by linarith only [hv.pos]

theorem w4 : j.w < 4*j.w := by linarith only [hv.pos]

theorem w432 : 4*j.w ≤ W := by linarith only [hv.pos]

theorem limit_lt {z : Pt} (ht : z 0 ≤ v.cut i) (hz : X.tail z ∈ v.patch i W) :
    z 0 < (v.sail i).limit (X.tail z) := by
  have hx : |(v.sail i).limit (X.tail z) - j.tv i| ≤ W :=
    labels_time (hv.load_mem le_rfl hz)
  unfold Job.Venue.cut at ht
  linarith only [(abs_le.mp hx).1, ht, hv.tiny, hv.half_pos]

theorem flight_hi {z : Pt} (ht : z 0 ≤ v.cut i) (hz : X.tail z ∈ v.patch i W) :
    z 0 ≤ (j.beam i).hi :=
  (limit_lt hv ht hz).le.trans ((hv.beam i).lt_hi (hv.load_mem le_rfl hz)).le

theorem flight_exterior {z : Pt} (ht : z 0 ≤ v.cut i) (hz : X.tail z ∈ v.patch i W) :
    v.fly i z ∈ v.exterior := by
  refine (hv.exterior_clock (hv.fly_tube le_rfl hz (flight_hi hv ht hz))).mpr ⟨?_, ?_⟩
  · exact (hv.beam i).before (hv.load_mem le_rfl hz) (limit_lt hv ht hz).le
  · rw [v.fly_time]
    unfold Job.Venue.cut at ht
    exact le_trans (by linarith only [ht]) (neg_le_abs _)

end

def readPhase (v : j.Venue) (s : Scroll c) (k' : ℝ) :=
  sample v k' (s.phi (a k', 0))

theorem sample_cut {i : j.Id} : Ev (-k ≤ v.cut i) :=
  (K.large _).mono fun h => neg_le.mp h

private theorem sample_zero (hv : v.Sound) (hs : Scroll.Packed v K s)
    {i : j.Id} {ζ : ℋ (X 3)} (hζ : Ev (ζ ∈ v.patch i j.w)) :
    Ev (sample v k (s.phi 0) i =ᶠ[𝓝 ζ] (v.sail i).limit) := by
  evt [hζ, hs.optic, sample_cut (K := K) (v := v) (i := i)] with hζ ho hc
  filter_upwards [mem_interior_iff_mem_nhds.mp (hv.patch_interior (w432 hv) (w4 hv) hζ)] with ξ hξ
  let z := X.cons (-k) ξ
  have ht : z 0 ≤ v.cut i := by simpa [z]
  have hz : X.tail z ∈ v.patch i (4*j.w) := by simpa [z] using hξ
  have hZ := v.patch_mono _ (w432 hv) hz
  have he := ho i 0 _ (flight_exterior hv ht hZ)
  rw [j.echo_zero] at he
  rw [sample, Scroll.phi, Book.eval_origin, he (hv.fly_tube (w432 hv) hz (flight_hi hv ht hZ))]
  have hd := (hv.dec_fly hZ (flight_hi hv ht hZ) (limit_lt hv ht hZ).ne).self_of_nhds
  simpa [Beam.phase, Sail.limit, z] using congrFun hd 0

def consL : ℝ × X 3 →L[ℝ] Pt := (X.consEquiv 3).toContinuousLinearEquiv

section
open StableAttractors.Extensions
variable (hs : Scroll.Packed v K s) {i : j.Id} {ζ : ℋ (X 3)}
include hs

private theorem sample_joint {p : ℋ Pair} (hp : Ev (‖p‖ ≤ 1)) (hζ : Ev (ζ ∈ v.patch i (4*j.w))) :
    K.g.Sym ⊤ (fun z : Pair × X 3 => sample v k (s.phi z.1) i z.2) (p, ζ) 1 1 := by
  have h := id1 K (p, ζ)
  have hz : Ev (consL (-k, ζ) ∈ v.rig univ i 0 (4*j.w)) := by
    evt [hζ, sample_cut (K := K) (v := v) (i := i)] with hζ hc
    change X.cons _ _ ∈ _
    exact ⟨by simpa, by simpa, trivial⟩
  refine (then1 (h.fst.prodMk (((Drift.const (-k)).prodMk h.snd).clm consL))
    (ray_sym hs hp hz)).congr (Ev.all (Eventually.of_forall fun _ => ?_))
  simp only [rayPhi, Function.comp_apply, j.echo_zero]; rfl

theorem read_sym (hζ : Ev (ζ ∈ v.patch i (4*j.w))) :
    K.g.Sym ⊤ (readPhase v s k i) ζ 1 1 :=
  then1 ((Drift.const (a k, (0:ℝ))).prodMk (id1 K ζ))
    (sample_joint hs (Ev.all a_pair) hζ)

variable (hv : v.Sound)
include hv

private theorem read_error (hζ : Ev (ζ ∈ v.patch i j.w)) :
    K.g.Sym ⊤ (fun x => readPhase v s k i x - (v.sail i).limit x) ζ 1 (a k) := by
  refine (Sym.comp_sub_one
    (g := fun x => sample v k (s.phi x.1) i x.2) ?_
    ((Drift.const (a k, (0:ℝ))).prodMk (id1 K ζ))
    ((Drift.const (0 : ℋ Pair)).prodMk (id1 K ζ)) ?_).congr ?_
  · simp only [Prod.mk_sub_mk, sub_zero, sub_self]
    exact Sym.const (Dom.prodMk (Dom.prodMk Dom.refl Dom.zero) Dom.zero)
  · intro y hy
    have hh : Ev (‖y.1‖ ≤ 1 ∧ y.2 ∈ v.patch i (4*j.w)) := by
      evt [hy, hζ]
      have hc := (convex_closedBall (0:Pair) (1:ℝ)).prod (convex_singleton ζ)
      obtain ⟨h₁, h₂⟩ := hc.segment_subset (by simp) (by simp [abs_of_pos a_pos, a_small]) hy
      exact ⟨by simpa using h₁, by rw [mem_singleton_iff.mp h₂]; exact v.patch_mono _ (w4 hv).le hζ⟩
    exact (sample_joint hs (Ev.and_iff.mp hh).1 (Ev.and_iff.mp hh).2).drift.lower le_top
  · exact (sample_zero hv hs hζ).mono fun he =>
      he.mono fun _ hx => congrArg₂ (· - ·) rfl hx.symm

private theorem read_sep (hζ : Ev (ζ ∈ v.patch i j.w)) :
    K.g.Dom (1 : ℋ ℝ) (pd 0 (readPhase v s k i) ζ) := by
  have hζ' := hζ.mono (fun hz => v.patch_mono _ (w32 hv) hz)
  have hl : K.g.Safe (Ioi 0) (pd 0 (v.sail i).limit ζ) :=
    (Safe.of_compact (hv.patch_compact i le_rfl) hζ').map
      (fun _ hx => ((hv.limit_reg hx).pd 0 (l := ⊤) le_top).continuousAt.continuousWithinAt)
      (fun _ hx => (hv.sail i).positive _ hx)
  refine (hl.perturb isOpen_Ioi (fun he => ?_)).dom_one_left
  have hd : K.g.Dom (1 : ℋ ℝ) (a k) := by
    refine he.trans ?_
    simp only [dist_eq_norm]
    have h := (read_error hs hv hζ).bound [0] le_top
    simp only [List.map, Pi.one_apply, List.prod_cons, List.prod_nil, mul_one] at h
    refine (h.congr ?_).norm
    have hm := read_sym hs (hζ.mono fun hz => v.patch_mono _ (w4 hv).le hz)
    evt [hm.uc.diff le_top, hζ'] with hd hz
    exact pd_sub _ hd ((hv.limit_reg hz).diff le_top)
  exact (by norm_num : ¬ (0:ℝ) ≤ -(1/4)) ((K.const_mag one_ne_zero).2.le (Scale.Bd.of_dom hd))

private theorem read_c (i : j.Id) : Ev (COn ⊤ (readPhase v s k i) (v.patch i j.w)) := by
  evt [hs.neat, sample_cut (v := v) (K := K) (i := i)] with hn hc
  intro ζ hζ
  let z := X.cons (-k) ζ
  have ht : z 0 ≤ v.cut i := by simpa [z]
  have hz : X.tail z ∈ v.patch i W := by simpa [z] using v.patch_mono _ (w32 hv) hζ
  have hf := hv.fly_reg hz (flight_hi hv ht hz)
  have hp := hn.phi_c (a k, 0) (flight_exterior hv ht hz)
  have hz' : CAt ⊤ (fun ξ => ((a k, (0:ℝ)), v.fly i (X.cons (-k) ξ))) ζ :=
    contDiffAt_const.prodMk (hf.chain (contDiffAt_const.xcons contDiffAt_id))
  exact hp.comp (f := fun ξ => (_, v.fly i (X.cons (-k) ξ))) ζ hz'

end

/-! ### The oscillatory profile -/

section
variable (hv : v.Sound) (h : Input v K pin u s)
include hv
variable (i : j.Id) (l : Tone)

theorem coeff_supp {u : Harp j} : tsupport (coeff v u i l) ⊆ v.patch i j.w :=
  closure_minimal (support_indicator_subset ..) (hv.patch_compact i (w32 hv)).isClosed

include h

/-- Even on a much larger patch, the definition agrees with loading the harp. -/
theorem coeff_eq : Ev (EqOn (coeff v u i l) (u i l.k ∘ (v.sail i).load) (v.patch i W)) := by
  obtain ⟨b, _, hb, hu⟩ := h.harp
  evt [hu.support i l.k j.w (by linarith only [hb, hv.pos])] with hs
  intro ζ hζ
  unfold coeff
  by_cases hx : ζ ∈ v.patch i j.w
  · exact indicator_of_mem hx _
  rw [indicator_of_notMem hx, Function.comp_apply, eq_comm]
  by_contra he
  have hz := (hv.load_mem le_rfl hζ).1
  obtain ⟨h₁, h₂⟩ := hs _ hz he
  apply hx
  refine ⟨_, ⟨hz, ?_⟩, hv.store_load hζ⟩
  rw [dist_eq_norm, ← X.cons_tail (_ - _), X.norm_cons]
  exact max_le h₁ ((norm_le_len _).trans h₂)

theorem coeff_germ : Ev (∀ ζ ∈ v.patch i (4*j.w),
    coeff v u i l =ᶠ[𝓝 ζ] u i l.k ∘ (v.sail i).load) := by
  evt [coeff_eq hv h i l] with he
  intro ζ hζ
  exact Eventually.mono (mem_interior_iff_mem_nhds.mp
    (hv.patch_interior le_rfl (by linarith only [hv.pos]) hζ)) fun _ hx => he hx

theorem coeff_c : Ev (ContDiff ℝ (⊤ : ℕ∞) (coeff v u i l)) := by
  obtain ⟨_, _, _, hu⟩ := h.harp
  evt [coeff_germ hv h i l, hu.smooth i l.k] with he hc
  refine contDiff_of_tsupport fun ζ hz => ?_
  have hw := coeff_supp hv i l hz
  have hZ := v.patch_mono _ (w32 hv) hw
  exact ((hc _ (hv.load_mem le_rfl hZ).1).chain (hv.load_reg hZ)).congr_of_eventuallyEq
    (he _ (v.patch_mono _ (w4 hv).le hw))

theorem coeff_mean (hl : l.k = 0) : Ev (coeff v u i l = 0) := by
  obtain ⟨_, _, _, hu⟩ := h.harp
  evt [hu.mean i] with he
  funext ζ
  simp only [coeff, indicator, hl, Pi.zero_apply, Function.comp_apply]
  split
  · exact he _ (hv.load_mem (w32 hv) ‹_›).1
  · rfl

theorem coeff_sym (ζ : ℋ (X 3)) : K.g.Sym ⊤ (coeff v u i l) ζ 1 1 := by
  refine Sym.of_tsupport fun hz => ?_
  have hw := hz.mono fun hz => coeff_supp hv i l hz
  have hZ := hw.mono fun hw => v.patch_mono _ (w32 hv) hw
  have hl := (Safe.of_compact (G := K.g) (hv.patch_compact i le_rfl) hZ).sym
    (fun _ hz => hv.load_reg hz)
  obtain ⟨_, _, _, hu⟩ := h.harp
  refine (then1 hl.drift (hu.sym i l.k _ (hZ.mono fun hz => (hv.load_mem le_rfl hz).1))).congr ?_
  evt [coeff_germ hv h i l, hw] with he hw
  exact he ζ (v.patch_mono _ (w4 hv).le hw)

end

def stripe (v : j.Venue) (k' : ℝ) (u : Harp j) (s : Scroll c) (i : j.Id) (l : Tone)
    (ζ : X 3) := l.cis (k' * readPhase v s k' i ζ) • coeff v u i l ζ

def profile (v : j.Venue) (k' : ℝ) (u : Harp j) (s : Scroll c) :=
  raw v k' u (s.phi (a k', 0))

theorem profile_eq (v : j.Venue) (k' : ℝ) (u : Harp j) (s : Scroll c) :
    profile v k' u s = fun ζ => ∑ i, ∑ l ∈ tones j, realVec (stripe v k' u s i l ζ) := rfl

section
variable (hv : v.Sound) (h : Input v K pin u s)
include hv

theorem compact {w : ℝ} (hw : w ≤ W) : IsCompact (patches v w) :=
  isCompact_iUnion fun i => hv.patch_compact i hw

theorem profile_supp (k' : ℝ) (u : Harp j) (s : Scroll c) :
    tsupport (profile v k' u s) ⊆ patches v j.w := by
  refine closure_minimal (fun ζ hζ => by_contra fun hz => hζ ?_) (compact hv (w32 hv)).isClosed
  rw [profile_eq]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ => ?_
  have hn : ζ ∉ v.patch i j.w := fun h => hz (mem_iUnion.mpr ⟨_, h⟩)
  simp [stripe, coeff, hn]

include h

private theorem stripe_c (i : j.Id) (l : Tone) :
    Ev (ContDiff ℝ (⊤ : ℕ∞) (stripe v k u s i l)) := by
  evt [coeff_c hv h i l, read_c h.packed hv i] with hc hr
  refine contDiff_of_tsupport fun ζ hz => ?_
  have hm := hr ζ (coeff_supp hv i l (tsupport_smul_subset_right _ _ hz))
  exact (l.cis_c.contDiffAt.comp _ (contDiffAt_const.mul hm)).smul hc.contDiffAt

private theorem stripe_sym (i : j.Id) (l : Tone) (ζ : ℋ (X 3)) :
    K.g.Sym ⊤ (stripe v k u s i l) ζ (fun _ => k) 1 := by
  refine Sym.of_tsupport fun hz => ?_
  have hr := read_sym h.packed (hz.mono fun hz =>
    v.patch_mono _ (w4 hv).le (coeff_supp hv i l (tsupport_smul_subset_right _ _ hz)))
  have hp := then1 (carrier hr.drift) (Tone.cis_est (i := l) (Dom.const _) _)
  simpa only [one_mul] using! hp.smul (fast (coeff_sym hv h i l ζ))

private theorem stripes_c : Ev (∀ i, ∀ l ∈ tones j, ContDiff ℝ (⊤ : ℕ∞) (stripe v k u s i l)) :=
  eventually_all.mpr fun i => (eventually_all_finset _).mpr fun l _ => stripe_c hv h i l

theorem profile_c : Ev (ContDiff ℝ (⊤ : ℕ∞) (profile v k u s)) := by
  evt [stripes_c hv h] with hc
  rw [profile_eq]
  exact ContDiff.sum fun i _ => ContDiff.sum fun l hl => realVec.contDiff.comp (hc i l hl)

theorem profile_sym (ζ : ℋ (X 3)) :
    K.g.Sym ⊤ (profile v k u s) ζ (fun _ => k) 1 := by
  simp only [profile_eq]
  exact Sym.sum _ fun i _ => Sym.sum _ fun l _ => (stripe_sym hv h i l ζ).clm realVec

end

/-! ### Weak smallness of the profile -/

open MeasureTheory

private theorem shift_c : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry shift) :=
  contDiff_fst.sub (contDiff_snd.smul contDiff_const)

private theorem shift_d {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 3 → E} {x : X 3} {t : ℝ} (hf : DifferentiableAt ℝ f (shift x t)) :
    HasDerivAt (fun s => f (shift x s)) (-pd 0 f (shift x t)) t := by
  have h : HasDerivAt (shift x) (-axis (X 3) 0) t := by
    simpa using! ((hasDerivAt_id' t).smul_const (axis (X 3) 0)).const_sub x
  simpa only [map_neg] using! hf.hasFDerivAt.comp_hasDerivAt _ h

private theorem shift_drift (x : ℋ (X 3)) (t : ℋ ℝ) :
    K.g.Drift ⊤ (shift x) t 1 1 :=
  (Drift.const x).sub ((id1 K t).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight _))

section
variable (hv : v.Sound) (h : Input v K pin u s)
include hv h

private theorem nonstationary {i : j.Id} (l : ℤ) (hl : l ≠ 0) {x : ℋ (X 3)} {t : ℋ ℝ}
    (hz : Ev (shift x t ∈ v.patch i j.w)) :
    let φ : ℋ (ℝ → ℝ) := fun y => (l:ℝ) * (k * readPhase v s k i (shift x y))
    (UCAt ⊤ φ t ∧ K.g.Sym ⊤ (SP.grd φ) t 1 ‖SP.grd φ t‖) ∧ ¬ K.g.Dom (SP.grd φ t) 1 := by
  intro φ
  have hr := read_sym h.packed (hz.mono fun hz => v.patch_mono _ (w4 hv).le hz)
  have hp : K.g.Sym ⊤ φ t 1 k := by
    simpa only [mul_one, one_mul] using (Sym.const (Dom.const (l:ℝ))).mul
      ((Sym.const (Dom.refl (a := k))).mul (then1 (shift_drift x t) hr))
  have hs : K.g.Dom k ‖SP.grd φ t‖ := by
    have hd := (read_sep h.packed hv hz).mul_left k
    rw [show (fun [Cur] => k * 1) = (fun [Cur] => k) by simp] at hd
    refine hd.trans (Dom.of_le ?_)
    evt [hr.uc.diff le_top] with he
    have e : SP.grd φ t () = (l:ℝ) * (k * -pd 0 (readPhase v s k i) (shift x t)) :=
      (((shift_d he).const_mul k).const_mul (l:ℝ)).deriv
    have b : 1 ≤ |(l:ℝ)| := by
      exact_mod_cast (show 1 ≤ |l| from Int.add_one_le_of_lt (abs_pos.mpr hl))
    rw [abs_norm]
    apply le_trans _ (norm_le_pi_norm _ ())
    rw [e, norm_mul (l:ℝ), mul_neg, norm_neg]
    exact le_mul_of_one_le_left (norm_nonneg _) b
  refine ⟨⟨hp.uc, Sym.pi fun j => (hp.pd j le_top).mono ?_⟩, fun hg => ?_⟩
  · simpa using! hs
  · exact one_pos.not_ge (K.val_mag.2.le (Scale.Bd.zero_iff.mpr (hs.trans hg.norm)))

private theorem stripe_weak (i : j.Id) (l : Tone) {δ : ℝ} (hd : 0 < δ) {b : ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hs : Function.support b ⊆ Ioc 0 δ)
    (x : ℋ (X 3)) :
    K.Negl (∫ t in 0..δ, b t • stripe v k u s i l (shift x t)) := by
  by_cases hl : l.k = 0
  · refine Scale.Negl.zero.congr ?_
    evt [coeff_mean hv h i l hl] with he
    simp [stripe, he]
  let φ : ℋ (ℝ → ℝ) := fun t => (l.k:ℝ) * (k * readPhase v s k i (shift x t))
  let f : ℋ (ℝ → Fin 2 → ℂ) := fun t => b t • coeff v u i l (shift x t)
  have hsup [Cur] : tsupport f ⊆ Icc 0 δ :=
    (tsupport_smul_subset_left ..).trans
      (closure_minimal (hs.trans Ioc_subset_Icc_self) isClosed_Icc)
  have hvol : K.g.Dom (volume.real (tsupport f)) 1 :=
    (Dom.const (volume.real (Icc 0 δ))).mono_left (.all (by
      intro
      simp only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono hsup isCompact_Icc.measure_lt_top.ne))
  have hw : K.Negl (SP.osc φ f) := by
    have hs (t : ℋ ℝ) (ht : Ev (t ∈ tsupport f)) : Ev (shift x t ∈ v.patch i j.w) :=
      ht.mono fun ht => coeff_supp hv i l
        (tsupport_comp_subset_preimage (f := shift x) _ (by unfold shift; fun_prop)
          (tsupport_smul_subset_right b _ ht))
    refine SP.negl_osc_iso (.all one_pos)
      (.all (by intro; exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsup))
      (Scale.Bd.zero_iff.mpr hvol).modt (K.const_bd 1).modt ?_
      (fun t ht => (nonstationary hv h _ hl (hs t ht)).1)
      (fun t ht => (nonstationary hv h _ hl (hs t ht)).2)
    intro t ht
    have hc := (Safe.of_compact (G := K.g) isCompact_Icc (ht.mono fun ht => hsup ht)).sym
      (fun _ _ => hb.contDiffAt)
    simpa only [one_mul] using! hc.smul (then1 (shift_drift x t) (coeff_sym hv h i l _))
  refine hw.congr (.all ?_)
  intro
  rw [intervalIntegral.integral_of_le hd.le,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      rw [show b t = 0 from by_contra fun hn => ht (hs hn), zero_smul])]
  unfold SP.osc
  congr 1
  funext t
  simp only [SP.cis, φ, f, stripe, Tone.cis, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc]
  exact smul_comm ..

private theorem profile_weak {δ : ℝ} (hd : 0 < δ) {b : ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hs : Function.support b ⊆ Ioc 0 δ)
    (x : ℋ (X 3)) :
    K.Negl (convolve δ b (profile v k u s) x) := by
  intro N
  let g : ℋ (j.Id → Tone → ℝ → Fin 2 → ℂ) := fun i l t => b t • stripe v k u s i l (shift x t)
  have hw : K.g.Dom (∑ i, ∑ l ∈ tones j, realVec (∫ t in 0..δ, g i l t)) (k ^ N) :=
    Dom.sum _ fun i _ => Dom.sum _ fun l _ => (stripe_weak hv h i l hd hb hs x N).dom.clm _
  refine Scale.Bd.of_dom (hw.congr ?_)
  evt [stripes_c hv h] with hc
  have cg (i) (l) (hl : l ∈ tones j) : Continuous (g i l) :=
    hb.continuous.smul ((hc i l hl).continuous.comp (by unfold shift; fun_prop))
  simp only [convolve, profile_eq, Finset.smul_sum, ← map_smul]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun l hl =>
        (realVec.intervalIntegral_comp_comm ((cg i l hl).intervalIntegrable ..)).symm
    · exact fun l hl => (realVec.continuous.comp (cg i l hl)).intervalIntegrable ..
  · exact fun i _ => (continuous_finsetSum _ fun l hl =>
      realVec.continuous.comp (cg i l hl)).intervalIntegrable ..

end

/-! ### Truncated primitives -/

local notation "Smooth" => (ContDiff ℝ (⊤ : ℕ∞))

section
variable {f : Profile} {b : ℝ → ℝ} {δ : ℝ}

private theorem integrand_c (hf : Smooth f) (hb : Smooth b) :
    Smooth (fun x : X 3 × ℝ => b x.2 • f (shift x.1 x.2)) :=
  (hb.comp contDiff_snd).smul (hf.comp shift_c)

private theorem pd_c {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (hg : Smooth g) (i : ι) : Smooth (pd i g) :=
  contDiff_iff_contDiffAt.mpr fun _ => CAt.pd hg.contDiffAt i le_top

private theorem deriv_c (hb : Smooth b) : Smooth (deriv b) := pd_c hb ()

private theorem diff_ok : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp

private theorem convolve_c (hf : Smooth f) (hb : Smooth b) :
    Smooth (convolve δ b f) :=
  contDiff_iff_contDiffAt.mpr fun _ => cAt_intervalIntegral
    (fun _ _ => (integrand_c hf hb).contDiffAt)

private theorem convolve_pd (hf : Smooth f) (hb : Smooth b) (hδ : b δ = 0) (x : X 3) :
    pd 0 (convolve δ b f) x = b 0 • f x + convolve δ (deriv b) f x := by
  have h : pd 0 (convolve δ b f) x = ∫ t in 0..δ, b t • pd 0 f (shift x t) := by
    change pds [0] (convolve δ b f) x = _
    unfold convolve
    rw [pds_intervalIntegral _ _ le_top]
    · refine intervalIntegral.integral_congr fun t _ => ?_
      have hd := ((hf.differentiable diff_ok (shift x t)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const (t • axis (X 3) 0))).const_smul (b t)
      exact DFunLike.congr_fun hd.fderiv (axis (X 3) 0)
    · exact fun _ _ => (integrand_c hf hb).contDiffAt
  have he := intervalIntegral.integral_smul_deriv_eq_deriv_smul (a := 0) (b := δ)
    (fun t _ => (hb.differentiable diff_ok t).hasDerivAt)
    (fun t _ => shift_d (hf.differentiable diff_ok (shift x t)))
    ((deriv_c hb).continuous.intervalIntegrable ..)
    (((pd_c hf 0).continuous.comp (by unfold shift; fun_prop)).neg.intervalIntegrable ..)
  simp only [smul_neg, intervalIntegral.integral_neg, ← h, hδ, zero_smul,
    show shift x 0 = x from by simp [shift]] at he
  exact neg_inj.mp (he.trans (by rw [neg_add, sub_eq_add_neg, zero_sub]; rfl))

private theorem weight_c (hb : Smooth b) (n : ℕ) : Smooth (weight b n) :=
  hb.mul ((contDiff_id.pow _).div_const _)

private theorem weight_deriv (hb : Smooth b) (n : ℕ) (t : ℝ) :
    deriv (weight b (n+1)) t = weight (deriv b) (n+1) t + weight b n t := by
  have h := ((hb.differentiable diff_ok t).hasDerivAt.mul
    ((hasDerivAt_pow (n+1) t).div_const (n+1).factorial)).deriv
  refine h.trans ?_
  simp only [weight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  congr 2
  field_simp

private theorem integrand_int (hf : Smooth f) (hb : Smooth b) (x : X 3) :
    IntervalIntegrable (fun t => b t • f (shift x t)) volume 0 δ :=
  ((integrand_c hf hb).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..

private theorem cut_c (δ : ℝ) : Smooth (cut δ) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem cut_lo (hd : 0 < δ) {t : ℝ} (ht : t < δ/2) : cut δ t = 1 :=
  Real.smoothTransition.one_of_one_le
    (le_sub_comm.mp ((div_le_iff₀ hd).mpr (by linarith only [ht])))

private theorem cut_zero (hd : 0 < δ) {t : ℝ} (ht : δ ≤ t) : cut δ t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((le_div_iff₀ hd).mpr (by linarith only [ht])))

private theorem prim_c (hf : Smooth f) (n : ℕ) :
    Smooth (prim δ n f) := by
  cases n
  · exact hf
  · exact convolve_c hf (weight_c (cut_c _) _)

private theorem prim_pd (hf : Smooth f) (hd : 0 < δ) (n : ℕ) (x : X 3) :
    pd 0 (prim δ (n+1) f) x =
      prim δ n f x + convolve δ (weight (deriv (cut δ)) n) f x := by
  have h0 : cut δ 0 = 1 := cut_lo hd (half_pos hd)
  have hδ := cut_zero hd le_rfl
  rw [prim, convolve_pd hf (weight_c (cut_c _) _) (by simp [weight, hδ])]
  cases n with
  | zero =>
    have e (b) : weight b 0 = b := by ext; simp [weight]
    rw [e, e, h0, one_smul]; rfl
  | succ n =>
    rw [show weight (cut δ) (n+1) 0 = 0 by simp [weight], zero_smul, zero_add, prim]
    unfold convolve
    simp only [weight_deriv (cut_c _), add_smul]
    rw [intervalIntegral.integral_add (integrand_int hf (weight_c (deriv_c (cut_c _)) _) x)
      (integrand_int hf (weight_c (cut_c _) _) x), add_comm]

private theorem error_support (hd : 0 < δ) (n : ℕ) :
    Function.support (weight (deriv (cut δ)) n) ⊆ Ioc 0 δ := by
  intro t ht
  have hn (c : ℝ) (he : cut δ =ᶠ[𝓝 t] fun _ => c) : False := ht (by simp [weight, he.deriv_eq])
  exact ⟨lt_of_not_ge fun h => hn 1
      ((eventually_lt_nhds (lt_of_le_of_lt h (half_pos hd))).mono fun _ h => cut_lo hd h),
    le_of_not_gt fun h => hn 0 ((eventually_ge_nhds h).mono fun _ h => cut_zero hd h)⟩

end

private theorem room (hv : v.Sound) : Room v (width v) := by
  apply Classical.epsilon_spec
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ patches v j.w,
      x + t • axis (X 3) 0 ∈ patches v (2*j.w) := by
    refine (compact hv (w32 hv)).eventually_forall_of_forall_eventually ?_
    intro x hx
    obtain ⟨i, hx⟩ := mem_iUnion.mp hx
    have hc : Continuous (fun z : ℝ × X 3 => z.2 + z.1 • axis (X 3) 0) := by fun_prop
    refine hc.continuousAt.eventually (mem_interior_iff_mem_nhds.mp ?_)
    simp only [zero_smul, add_zero]
    exact interior_mono (subset_iUnion _ i)
      (hv.patch_interior (by linarith only [hv.pos]) (by linarith only [hv.pos]) hx)
  obtain ⟨δ, hd, hδ⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds h)
  refine ⟨δ, hd, fun t ht x hx => ?_⟩
  simpa [shift] using hδ ht _ hx

def Sharp (K : Scale) (r : ℋ ℝ) (f : ℋ Profile) : Prop :=
  ∀ x : ℋ (X 3), K.g.Sym ⊤ f x (fun _ => K.val) r

section
variable {r : ℋ ℝ} {f : ℋ Profile} {δ : ℝ}

private theorem Sharp.convolve {b : ℝ → ℝ} (hf : Sharp K r f) (hc : Ev (Smooth f)) (hb : Smooth b) :
    Sharp K r (convolve δ b f) := by
  intro x
  refine (sym_intervalIntegral (r := r) (f := fun x t => b t • f (shift x t))
    (a := 0) (b := δ) ?_ ?_).mono ?_
  · exact fun _ _ _ hn => hc.mono fun hc => CAt.lower (integrand_c hc hb).contDiffAt hn
  · intro t ht
    have hd : K.g.Dom (b t) 1 :=
      (Safe.of_compact isCompact_uIcc ht).dom_of_continuousOn hb.continuous.continuousOn
    simpa only [shift, sub_eq_add_neg, one_mul] using!
      (Sym.const hd).smul (Sym.translate (x := x) (v := -(t • axis (X 3) 0)) (hf _))
  · simpa using (Dom.const (G := K.g) (δ - 0)).mul_right r

private theorem Sharp.prim (hf : Sharp K r f) (hc : Ev (Smooth f)) (n : ℕ) :
    Sharp K r (prim δ n f) := by
  cases n
  · exact hf
  · exact hf.convolve hc (weight_c (cut_c _) _)

private theorem prim_sub {f g : Profile} (hf : Smooth f) (hg : Smooth g) (n : ℕ) :
    prim δ n f - prim δ n g = prim δ n (f - g) := by
  cases n with
  | zero => rfl
  | succ n =>
    ext x : 1
    simp only [prim, Pi.sub_apply, convolve, smul_sub]
    rw [intervalIntegral.integral_sub
      (integrand_int hf (weight_c (cut_c _) _) x) (integrand_int hg (weight_c (cut_c _) _) x)]

private theorem prim_supp (hv : v.Sound) {f : Profile} (hf : tsupport f ⊆ patches v j.w) (n : ℕ) :
    tsupport (prim (width v) n f) ⊆ patches v (2*j.w) := by
  have hr := room hv
  cases n with
  | zero =>
    intro x hx
    simpa [shift] using hr.2 0 ⟨le_rfl, hr.1.le⟩ x (by simpa [shift] using hf hx)
  | succ n =>
    refine closure_minimal (fun x hx => by_contra fun hn => hx ?_)
      (compact hv (by linarith only [hv.pos])).isClosed
    rw [prim, convolve]
    refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans (by simp)
    intro t ht
    rw [uIcc_of_le hr.1.le] at ht
    have he : f (shift x t) = 0 :=
      by_contra fun h => hn (hr.2 t ht x (hf (subset_closure h)))
    simp only [he, smul_zero]

private theorem sharpen (hf : Sharp K 1 f) (hv : ∀ x : ℋ (X 3), K.Negl (f x)) (N : ℝ) :
    Sharp K (k ^ N) f := by
  intro x
  refine renew_box (fun _ => Ev.all K.pos.ne') ⟨-N, fun y _ => ?_⟩ (fun y _ => (hv y N).dom)
  refine (hf y).mono (Dom.refl.congr_right (Ev.all ?_))
  intro
  rw [← Real.rpow_add K.pos, add_neg_cancel, Real.rpow_zero]

theorem long_c {f : Profile} (hf : Smooth f) (n : ℕ) : Smooth (long n f) :=
  contDiff_iff_contDiffAt.mpr fun _ => CAt.pds hf.contDiffAt _ le_top

private theorem long_add (f : Profile) (m n : ℕ) : long m (long n f) = long (m+n) f := by
  simp only [long, List.replicate_add, pds_append]

theorem long_smul {f : Profile} (hf : Smooth f) (n : ℕ) (b : ℝ) :
    long n (b • f) = b • long n f :=
  funext fun x => pds_clm (b • ContinuousLinearMap.id ℝ (X 2)) (List.replicate n 0)
    (CAt.lower (hf.contDiffAt (x := x)) le_top)

private theorem long_supp (f : Profile) (n : ℕ) : tsupport (long n f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx => by_contra fun hn => hx ?_) (isClosed_tsupport _)
  rw [long, pds_congr _ (notMem_tsupport_iff_eventuallyEq.mp hn)]
  exact pds_zero _

end

/-! ### Emitted message -/

private def stack (v : j.Venue) (k' : ℝ) (u : Harp j) (s : Scroll c) (n : ℕ) :=
  prim (width v) n (profile v k' u s)

private theorem msg_eq (v : j.Venue) (k' : ℝ) (n : ℕ) (u : Harp j) (s : Scroll c) :
    msg v k' n u s = pref j k' • long n (stack v k' u s (c.moments+n)) := by
  rfl

section
variable (hv : v.Sound) (h : Input v K pin u s)
include hv h

private theorem stack_c (n : ℕ) : Ev (Smooth (stack v k u s n)) :=
  (profile_c hv h).mono fun hc => prim_c hc n

private theorem stack_sym (n : ℕ) : Sharp K 1 (stack v k u s n) :=
  Sharp.prim (profile_sym hv h) (profile_c hv h) n

private theorem stack_step (n : ℕ) (N : ℝ) :
    Sharp K (k ^ N) (pd 0 (stack v k u s (n+1)) - stack v k u s n) := by
  intro x
  have hd := (room hv).1
  have hb := weight_c (deriv_c (cut_c (width v))) n
  refine (sharpen (Sharp.convolve (profile_sym hv h) (profile_c hv h) hb)
    (profile_weak hv h hd hb (error_support hd n)) N x).congr ?_
  evt [profile_c hv h] with hc
  exact Eventually.of_forall fun y => by simp [stack, prim_pd hc hd]

/-- Iterating, still with negligible error at the carrier costs. -/
private theorem stack_down (m n : ℕ) (N : ℝ) :
    Sharp K (k ^ N) (long n (stack v k u s (m+n)) - stack v k u s m) := by
  induction n generalizing m N with
  | zero =>
    intro
    exact Sym.zero.congr (Ev.all (Eventually.of_forall fun _ => sub_self _))
  | succ n ih =>
    rw [show m + (n+1) = m+1+n by omega]
    intro x
    have h₁ := (ih (m+1) (N-1) x).pd 0 (l := ⊤) le_top
    refine ((h₁.mono ?_).add (stack_step hv h m N x)).congr ?_
    · exact Dom.refl.congr_right (Ev.all (by intro; rw [Real.rpow_sub_one K.pos.ne',
        div_mul_cancel₀ _ K.pos.ne']))
    · evt [stack_c hv h (m+1), stack_c hv h (m+1+n)] with hc hc'
      refine Eventually.of_forall fun y => ?_
      have hd := pd_sub 0 ((long_c hc' n).differentiable diff_ok y) (hc.differentiable diff_ok y)
      exact ((congrArg₂ (· + ·) hd rfl).trans (sub_add_sub_cancel _ _ _)).symm

private theorem stack_size (m n : ℕ) : Sharp K 1 (long n (stack v k u s (m+n))) := by
  intro x
  have h₁ := stack_down hv h m n 0 x
  simp only [Real.rpow_zero] at h₁
  exact (h₁.add (stack_sym hv h m x)).congr (Ev.all (Eventually.of_forall fun _ =>
    (sub_add_cancel _ _).symm))
end

theorem pref_dom : K.g.Dom (pref j k) (a k ^ j.order) :=
  Dom.of_le (Ev.all (by
    intro
    rw [pref, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr K.pos)]
    exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ K.one_lt.le)))

theorem a_dom : K.g.Dom (a k ^ j.order) 1 :=
  Dom.of_le (Ev.all (by
    intro
    simpa [abs_of_pos a_pos] using pow_le_one₀ (a_pos (K := K)).le a_small (n := j.order)))

section
variable (hv : v.Sound)

include hv

private theorem field_support (k' : ℝ) (u : Harp j) (s : Scroll c) (m n : ℕ) :
    tsupport (pref j k' • long n (stack v k' u s m)) ⊆ patches v (2*j.w) :=
  (tsupport_smul_subset_right (fun _ => pref j k') _).trans
    ((long_supp ..).trans (prim_supp hv (profile_supp hv k' u s) m))

theorem msg_support (k' : ℝ) (n : ℕ) (u : Harp j) (s : Scroll c) :
    tsupport (msg v k' n u s) ⊆ patches v (2*j.w) := by
  rw [msg_eq]; exact field_support hv ..

variable (h : Input v K pin u s)
include h

private theorem field_reg (m n : ℕ) :
    Regular j v K (pref j k • long n (stack v k u s (m+n))) := by
  have hw : 2*j.w ≤ W := by linarith only [hv.pos]
  have hw' : patches v (2*j.w) ⊆ patches v W :=
    iUnion_mono fun _ => v.patch_mono _ hw
  constructor
  · evt [stack_c hv h (m+n)] with hc
    have hs := field_support hv k u s (m+n) n
    refine ⟨fun _ _ => (contDiff_const.smul (long_c hc n)).contDiffAt,
      (compact hv hw).of_isClosed_subset (isClosed_tsupport _) hs, fun x hx => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hw' (hs hx))
    exact (hv.packed x (interior_subset (hv.patch i hi))).1
  · exact Ev.all (fun hx => hw' (field_support hv _ _ _ _ _ hx))
  · intro x
    simpa only [mul_one] using!
      (Sym.const (pref_dom (j := j))).smul (stack_size hv h m n x)

theorem regular (n : ℕ) : Regular j v K (msg v k n u s) := by
  simp only [msg_eq]; exact field_reg hv h _ _

theorem primitive (n : ℕ) :
    ∃ μ : ℋ Profile, Regular j v K μ ∧ Ev (long n μ = msg v k n u s) := by
  refine ⟨pref j k • stack v k u s (c.moments+n), field_reg hv h (c.moments+n) 0, ?_⟩
  evt [stack_c hv h (c.moments+n)] with hc
  rw [msg_eq, long_smul hc]

/-- Back to the raw oscillation. -/
theorem msg_der (n : ℕ) (N : ℝ) :
    Sharp K (k ^ N) (long c.moments (msg v k n u s) - pref j k • profile v k u s) := by
  intro x
  have hd := stack_down hv h 0 (c.moments+n) N x
  rw [Nat.zero_add] at hd
  have hs := (Sym.const ((pref_dom (j := j)).trans a_dom)).smul hd
  simp only [one_mul] at hs
  refine hs.congr ?_
  evt [stack_c hv h (c.moments+n)] with hc
  rw [msg_eq, long_smul (long_c hc n), long_add]
  exact Eventually.of_forall fun y => (smul_sub (pref j k) _ (profile v k u s y)).symm

end

/-! ### Consistency -/

section
variable {u' : ℋ (Harp j)} {s' : ℋ (Scroll c)}
variable (hv : v.Sound) (h : Input v K pin u s)
variable (hu : ∀ (i : j.Id) (l : ℤ) (x : ℋ Pt),
    Ev (Label x) → K.Negl (u i l x - u' i l x))
variable (hf : ∀ x : ℋ Pt, Ev (x ∈ v.exterior) →
    K.Negl (s.phi (a K.val, 0) x - s'.phi (a K.val, 0) x))

private theorem cis_close (l : Tone) {p q : ℋ ℝ} (hc : K.Negl (p - q)) (N : ℝ) :
    K.g.Dom (l.cis (k*p) - l.cis (k*q)) (k ^ N) := by
  have hz : K.Negl (k*p-k*q) := by simp only [← mul_sub]; exact K.val_mag.1.modt.mul_negl hc
  exact (hz N).dom.one_segment fun _ _ => (Tone.cis_est (Dom.const _) _).drift.lower le_top

include hv h hu hf

private theorem stripe_close (i : j.Id) (l : Tone) (ζ : ℋ (X 3)) (N : ℝ) :
    K.g.Dom (stripe v k u s i l ζ - stripe v k u' s' i l ζ) (k ^ N) := by
  by_cases hz : Ev (ζ ∈ v.patch i j.w)
  · have hd : K.g.Dom (coeff v u i l ζ - coeff v u' i l ζ) (k ^ N) :=
      (hu i l.k _ (hz.mono fun hz => (hv.load_mem (w32 hv) hz).1) N).dom.congr
        (hz.mono fun hz => by simp [coeff, hz])
    have hc : K.Negl (readPhase v s k i ζ - readPhase v s' k i ζ) := by
      refine hf _ ?_
      evt [hz, sample_cut (K := K) (v := v) (i := i)] with hz ht
      exact flight_exterior hv (by simpa) (by simpa using v.patch_mono _ (w32 hv) hz)
    have ha := (cis_close l hc N).smul (coeff_sym hv h i l ζ).val
    have hb := (Tone.cis_est (i := l) (Dom.const _) (k*readPhase v s' k i ζ)).val.smul hd
    simp only [mul_one, one_mul] at ha hb
    exact (ha.add hb).congr (Ev.all (by intro; rw [sub_smul, smul_sub, sub_add_sub_cancel]; rfl))
  · exact Dom.zero.congr ((Ev.not_iff.mpr hz).mono fun hz => by simp [stripe, coeff, hz])

theorem consistent (h' : Input v K pin u' s') (x : ℋ (X 3)) :
    K.Negl (msg v k 0 u s x - msg v k 0 u' s' x) := by
  intro N
  have he : Sharp K (k ^ N) (profile v k u s - profile v k u' s') := by
    refine sharpen (fun y => (profile_sym hv h y).sub (profile_sym hv h' y)) (fun y M => ?_) N
    apply Scale.Bd.of_dom
    simp only [profile_eq, ← Finset.sum_sub_distrib, ← map_sub]
    exact Dom.sum _ fun i _ => Dom.sum _ fun l _ => (stripe_close hv h hu hf i l y M).clm _
  have hc := (profile_c hv h).and (profile_c hv h')
  have hd := (he.prim (δ := width v) (hc.mono fun hc => hc.1.sub hc.2) c.moments x).val
  have hw := ((pref_dom (j := j)).trans a_dom).smul hd
  simp only [one_mul] at hw
  refine Scale.Bd.of_dom (hw.congr ?_)
  evt [hc]
  rw [← prim_sub hc.1 hc.2, Pi.sub_apply, smul_sub, msg_eq, msg_eq]
  rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Pulse.Core
