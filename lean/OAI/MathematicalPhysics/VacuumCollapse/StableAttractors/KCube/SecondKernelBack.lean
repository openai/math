module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube.SecondKernelCircuit
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Cv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Adjoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Z
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Venue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEMargin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Deck.SecondKernelClearWedge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Ear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube.SecondKernelEnsemble
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Listening
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.PairDual
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.StringClean
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelTape
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationCommit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPullSmooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff

/-!
# Adjoint continuation estimates

`Circuit.back_music` gives stringing and signal estimates on the adjoint side:
`Station.BackMusic` (statement and hypotheses in Concert). Variable `s` is the central station of a two-probe
cube `q`.

Two transpositions to get control on a patch of rays escaping within
the open wedge:

1. `Circuit.adjoint`: Whisper (quiet finite differences after testing)
   for the adjoint field, via a retarded-response estimate from Circuit.
2. For its ray transform, transmit tests forward along a **finite** arc
   (`Conductor`). See `Circuit.passage` for choosing arc duration and patch
   uniformly for the varying stations. This yields `rear_ensemble`,
   i.e. the estimates for the common finish in Ensemble: they allow us
   to continue the constraints cutting out the dark spaces, as well as to
   produce the signals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube

set_option autoImplicit false
open Filter Set
open scoped Topology

noncomputable section

open Station Beat Wedge ER Kernel Veil Weak MeasureTheory
open scoped Accelerate FastAdditive Aug.SpectralMemo

variable {τ : Gap}

variable {c : Source.Config} {s : Station c} {D : Drum} {R : ℝ}
  {K : Scale} {δ : ℋ ℝ} {q : ℋ (Cube (Station c))}

/-! ## The adjoint field

The basic estimate is for the back kernel. Testing it reduces to
computing the retarded response to corresponding inputs. Thus to get a Whisper
we need our tests, transformed by the coordinate change, to remain
brushes; then we can use `Circuit.ret`. -/

abbrev DualU (s : Station c) := s.U →L[ℝ] ℝ

namespace RearMemo
memo_spectral_space (DualU s)
end RearMemo
open scoped RearMemo

/-- Transpose of `down`. -/
def higher (s r : Station c) : DualU s →ₗ[ℝ] DualU r :=
  ((down s r).precomp ℝ).toLinearMap

/-- More basic than `adjointField`: the unstable covector paired with the
back kernel. The adjoint field just applies a smooth coefficient to it.
Cf. `Listener.field` for the bass listener (`some v`). -/
def bassField (s : Station c) (v : DualU s) : 𝒲 TenF :=
  fun x i => v (s.back x i)

lemma bassField_valid [c.Ready] (hs : s.Good) (v : DualU s) : Weak.Valid s.clear (bassField s v) :=
  (pw_packReg (hs.bass_param v) isOpen_univ isOpen_interior).slice () (mem_univ 0)

lemma bassField_pair [c.Ready] (hs : s.Good) (v : DualU s) {φ} (ht : Test s.clear φ) :
    pair (bassField s v) φ = fun k => v (s.orbit.retU (s.labForce (fun x => Pi.single k (φ x)))) :=
  pair_packReg (hs.bass_param v) isOpen_interior () (mem_univ 0) ht

namespace Circuit

variable [c.Ready] (C : Circuit s D R K δ q) (r : Rest K δ)
include C

lemma charts (x) :
    Chord r.τ ⊤ (fun i j => (q i j).orbit.phi) x s.orbit.phi ∧
    Chord r.τ ⊤ (fun i j => (q i j).orbit.psi) x s.orbit.psi := by
  have h := r.chord (C.slots (x 0))
    (C.center.mono (congrArg (fun s : Station c => s.orbit.slots)))
  have t := Chord.fixed (τ := r.τ) (k := ⊤) (contDiffAt_apply ℝ ℝ 0 x)
  have v := (t.seq (l := ⊤) h).fst.fst.prod (Chord.id.clm (X.tailL 3))
  have p := C.good.chart_full.pose_valid (x 0)
  let L := (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap
  exact ⟨(t.prod (v.post (l := ⊤) (p.smooth_fwd _))).clm L,
    (t.prod (v.post (l := ⊤) (p.smooth_back _))).clm L⟩

lemma phi_cv (i j) {x : Pt} {y : ℋ Pt} (h : Cv y x) :
    Cv ((q i j).orbit.phi y) (s.orbit.phi x) :=
  ((C.charts (resting C.step).some x).1.eval h).corner i j

lemma inlet {φ : ℋ (Cube (Pt → ℝ))} (ht : Brush r.τ (interior D.wedge) φ)
    (L : ℝ →L[ℝ] Ten ℝ) :
    Brush r.τ univ (fun i j => (q i j).labForce (L ∘ φ i j)) where
  compact := by
    obtain ⟨S, hc, _, he⟩ := ht.compact
    obtain ⟨T, hT, hi, -⟩ := exists_compact_between
      (hc.image C.good.chart_full.homeo.continuous) isOpen_univ (subset_univ _)
    refine ⟨T, hT, subset_univ _, cubeAll fun i j => ?_⟩
    have hm : Ev (MapsTo (q i j).orbit.phi S T) := by
      refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
      obtain ⟨x, hx, h⟩ := exists_cv_mem hc hy
      exact C.phi_cv i j h (mem_interior_iff_mem_nhds.mp (hi (mem_image_of_mem _ hx)))
    evt [hm, C.corner i j, he] with hm hd he
    exact (hd.1.good.lab_test ((he i j).clm L)).mono hm.image_subset
  chord x := by
    have a := (C.charts r x).2
    have h := (a.jac'.post (l := ⊤) smooth_pullSym.contDiffAt).apply (k := ⊤)
      ((a.seq (l := ⊤) (ht.chord _)).clm L)
    refine (h.ref ?_).congr (fun y _ i j => .all (pullTen_eq ..))
    exact Eventually.of_forall fun _ => by simp

lemma bass {b : ℋ (Cube (DualU s))} {x} (h : Chime r.τ b x) :
    Whisper r.τ (interior D.wedge)
      (fun i j => bassField (q i j) (higher s (q i j) (b i j))) where
  valid := C.corners.mono fun hd i j =>
    (bassField_valid (hd i j).1.good _).mono (hd i j).1.clear_wedge
  chime {φ} ht := by
    refine Chime.pi fun k => ?_
    have hh := h.apply (C.ret (C.soft r) (C.inlet r ht (.single ℝ (fun _ => ℝ) k)))
    rw [map_zero] at hh
    refine hh.congr fun i j => ?_
    evt [C.corner i j, ht.test] with hd ht
    rw [bassField_pair hd.1.good _ ((ht i j).mono hd.1.clear_wedge)]
    rfl

def gain (s : Station c) (x : Pt) := dualOp (s.orbit.pull x) (x 0)

lemma gain_gloss :
    Gloss r.τ (interior D.wedge) (fun i j => gain (q i j)) (gain s) where
  smooth := C.corners.mono fun hd i j x hx =>
    let hc := (hd i j).1.clear_wedge hx
    (dualOp_reg (temporal_clear hc).temporal (x 0)).comp
      (f := fun x => ((q i j).orbit.pull x, x 0)) x
      ((Console.clear_pull x hc).prodMk (contDiffAt_apply ℝ ℝ 0 x))
  chord x hx := by
    have h := (C.pull_chord r hx).prod (Chord.fixed (contDiffAt_apply ℝ ℝ 0 x))
    exact (h.post (l := ⊤) (dualOp_reg (temporal_clear (C.base.1.clear_wedge hx)).temporal _) :)

theorem adjoint {b : ℋ (Cube (DualU s))} {x} (h : Chime r.τ b x) :
    Whisper r.τ (interior D.wedge)
      (fun i j => (q i j).adjointField (higher s (q i j) (b i j))) :=
  ((C.bass r h).act (C.gain_gloss r)).congr isOpen_interior
    (C.corners.mono fun hd i j _ _ hx =>
      dualOp_apply (temporal_clear ((hd i j).1.clear_wedge hx)).temporal _ _)

end Circuit

/-! ## Weak transport

Here is the device for carrying the estimates down finite ray segments
back to a test patch. Instead of estimating the varying transform
pointwise (or on a particular choice of representatives), use the
weak transport equation on a specially chosen family of tests.

The dual problem is just integration over a fixed duration on
characteristics. Provided the duration moves the test support to an
exterior patch, one can pair the field with this solution instead of
pairing the transform with the original test.

We use that the ray field is divergence-free. For working with the flow
globally we cut off smoothly (constant 1 on the region of interest);
away from that region we don't care about divergence anymore.
-/

namespace Conductor

open Ode
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FDReal E]
  {v : E → E} {U : Set E} {φ : E → ℝ} {d : ℝ}

def move (v : E → E) (x : E) (t : ℝ) := flow (fun _ => v) 0 t x

/-- Forward transmission of test, integrated up to time d. -/
def send (v : E → E) (d : ℝ) (φ : E → ℝ) (x : E) :=
  ∫ t in Icc (-d) 0, φ (move v x t)

section
variable (hv : Test univ v)
include hv

lemma flows (s t x) : Flows (fun _ => v) s t x := by
  obtain ⟨A, hA⟩ := hv.compact.exists_bound_of_continuous hv.smooth.continuous
  have h := hv.smooth.comp (contDiff_snd (E := ℝ))
  exact (flows_continue isClosed_univ
    (fun _ _ => regular_of_contDiffAt h.contDiffAt (by simp)) trivial
    (fun _ _ _ _ => ⟨hA _, Eventually.of_forall fun _ => trivial⟩)).1

lemma smooth : ContDiff ℝ ∞ (Function.uncurry (move v)) :=
  contDiff_iff_contDiffAt.mpr fun z =>
    ((flows hv 0 z.2 z.1).contDiffAt (fun _ _ => (hv.smooth.comp contDiff_snd).contDiffAt)).comp
      z (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst))

lemma shift (x s t) : move v (move v x s) t = move v x (s+t) := by
  have e := (flows hv 0 s x).flow_trans (flows hv s (t+s) _)
  have h := flow_shift (v := fun _ => v) (w := fun _ => v)
    (c := s) (s := 0) (t := t) (fun _ => rfl)
  rw [zero_add] at h
  rw [h, add_comm t s] at e
  exact e

variable (ht : Test U φ)
include ht

lemma send_reg (d x) : CAt ⊤ (send v d φ) x := by
  let := Axes.ofBasis (Module.finBasis ℝ E)
  exact cAt_integral_compact (f := fun z t => φ (move v z t)) isCompact_Icc
    fun _ _ => (ht.smooth.comp (smooth hv)).contDiffAt

lemma equation (hd : 0 ≤ d) (x) :
    fderiv ℝ (send v d φ) x (v x) = φ x - φ (move v x (-d)) := by
  let f := φ ∘ move v x
  have hf : Continuous f := ht.smooth.continuous.comp
    ((smooth hv).continuous.comp (continuous_const.prodMk continuous_id))
  have shift_eq : send v d φ ∘ move v x = fun s => ∫ t in (s + -d)..s, f t := by
    funext s
    simpa only [f, Function.comp_apply, send, shift hv, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (neg_nonpos.mpr hd), add_zero]
      using intervalIntegral.integral_comp_add_left (a := -d) (b := 0) f s
  have hs := ((send_reg hv ht d _).diff le_top).hasFDerivAt.comp_hasDerivAt
    (f := move v x) 0 (flows hv 0 0 x).hasDerivAt
  rw [shift_eq] at hs
  have hi := hasDerivAt_id' (0 : ℝ)
  have h := (intervalIntegral.integral_hasFDerivAt
    (hf.intervalIntegrable (0 + -d) 0) (hf.stronglyMeasurableAtFilter _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt hf.continuousAt).comp_hasDerivAt
      (f := fun s => (s + -d, s)) 0 ((hi.add_const (-d)).prodMk hi)
  simpa [f, move] using hs.unique h

variable {S : Set E}

lemma sweep {I : Set ℝ} (hI : IsCompact I)
    (hg : ∀ x ∈ U, ∀ t ∈ I, move v x t ∈ S)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hz : ∀ x, (∀ t ∈ I, φ (move v x (-t)) = 0) → ψ x = 0) :
    Test S ψ := by
  refine Test.of_supp hψ ((ht.compact.prod hI).image (smooth hv).continuous)
    (image_subset_iff.mpr fun p hp => hg _ (ht.supp hp.1) _ hp.2) (fun x hx => ?_)
  obtain ⟨t, h, he⟩ : ∃ t ∈ I, φ (move v x (-t)) ≠ 0 := by
    by_contra! hall
    exact hx (hz x hall)
  refine ⟨(move v x (-t), t), ⟨subset_closure he, h⟩, ?_⟩
  rw [Function.uncurry_apply_pair, shift hv, neg_add_cancel]
  exact flow_self

lemma send_test (hg : ∀ x ∈ U, ∀ t ∈ Icc 0 d, move v x t ∈ S) :
    Test S (send v d φ) :=
  sweep hv ht isCompact_Icc hg (contDiff_iff_contDiffAt.mpr (send_reg hv ht d))
    fun x hx => setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
      simpa using hx (-t) ⟨neg_nonneg.mpr ht.2, neg_le.mpr ht.1⟩

lemma end_test (hg : ∀ x ∈ U, move v x d ∈ S) :
    Test S (fun x => φ (move v x (-d))) :=
  sweep hv ht (I := {d}) isCompact_singleton (by rintro x hx _ rfl; exact hg x hx)
    (ht.smooth.comp ((smooth hv).comp (contDiff_id.prodMk contDiff_const)))
    fun _ hy => hy d rfl

end

variable {S T K : Set E} {w : E → E}

def adv (v : E → E) (f : E → ℝ) (x : E) := fderiv ℝ f x (v x)

variable {ι : Type} [Axes E ι] [Fintype ι]

def div (v : E → E) (x : E) := ∑ i, pd i (Axes.coord i ∘ v) x

variable [MeasureSpace E]

/-- Pairing transfer for tests on U, sending to tests on K. -/
structure Sends (d : ℝ) (U K : Set E) (v : E → E) (y src : 𝒲 (E → ℝ)) : Prop where
  valid : Weak.Valid U y
  transfer {φ : E → ℝ} : Test U φ → Test K (send v d φ) ∧ pair y φ = pair src (send v d φ)

/-- Sufficient conditions for sending: the flow stays in a region on which
the transport equation holds and the uncut vector field has zero divergence;
and at time d it hits an exit region where y vanishes. -/
lemma sends [BorelSpace E] [IsAxesVolume E]
    (hd : 0 ≤ d) (hv : Test univ v) (hw : COn ⊤ w S)
    (he : EqOn v w S) (hdiv : ∀ x ∈ S, div w x = 0)
    (hk : S ⊆ K)
    (hg : ∀ x ∈ U, (∀ t ∈ Icc 0 d, move v x t ∈ S) ∧ move v x d ∈ T)
    {y src : 𝒲 (E → ℝ)} (hy : Weak.Valid S y)
    (eqn : WEqOn (adv w y) (-src) S)
    (exit : WEqOn y 0 (S ∩ T)) :
    Sends d U K v y src := by
  have hu : U ⊆ S := fun x hx => by simpa [move] using (hg x hx).1 0 ⟨le_rfl, hd⟩
  refine ⟨hy.mono hu, fun {φ} ht => ?_⟩
  let θ := send v d φ
  let φ' x := φ (move v x (-d))
  have hθ : Test S θ := send_test hv ht fun x hx => (hg x hx).1
  refine ⟨hθ.mono hk, ?_⟩
  have ht' : Test (S ∩ T) φ' := end_test hv ht fun x hx =>
    ⟨(hg x hx).1 d ⟨hd, le_rfl⟩, (hg x hx).2⟩
  -- Formal transpose applied to θ is exactly the difference of tests.
  let b i := Axes.coord i ∘ w
  have hb i : COn ⊤ (b i) S := fun x hx => (hw x hx).clm _
  obtain ⟨-, ha, hp⟩ := hy.adjoint_first hb hθ
  have hs := ht'.mono inter_subset_left
  have fd (f : E → ℝ) x : ∑ i, b i x * pd i f x = adv w f x :=
    (fderiv_eq_sum ..).symm
  have a : adjFirst b θ = φ - φ' := by
    funext x
    by_cases hx : x ∈ S
    · have hzero : ∑ i, pd i (b i) x = 0 := hdiv x hx
      rw [adjFirst, hzero, zero_mul, zero_add, fd, adv, ← he hx]
      exact equation hv ht hd x
    · have h := (ht.mono hu).sub hs
      exact (not_not.mp (mt ha.mem hx)).trans (not_not.mp (mt h.mem hx)).symm
  have hz := (exit.pair_eq ht').trans (pair_zero _)
  simp only [fd] at hp
  calc
    pair y φ = pair y (adjFirst b θ) := by
      rw [a, hy.pair_linear.sub (ht.mono hu) hs, hz, sub_zero]
    _ = -pair (adv w y) θ := by rw [hp, neg_neg]
    _ = -pair (-src) θ := congrArg Neg.neg (eqn.pair_eq hθ)
    _ = pair src θ := by simpa using (eqn.right.valid.pair_neg hθ).symm

/-- Given transfer at each vertex, transmit Whisper bounds from src back to y. -/
lemma transmit {u : ℋ (Cube (E → E))} {y src : ℋ (𝒲 (Cube (E → ℝ)))}
    (hk : IsCompact K) (hv : Test univ v) (hu : ∀ x, Chord τ ⊤ u x v)
    (hs : Ev (∀ i j, Sends d U K (u i j) (y i j) (src i j)))
    (hf : Whisper τ K src) : Whisper τ U y where
  valid := hs.mono fun h i j => (h i j).valid
  chime {φ} ht := by
    have hb : Brush τ K (fun i j => send (u i j) d (φ i j)) := by
      refine ⟨⟨K, hk, subset_rfl, ?_⟩, fun x => ?_⟩
      · evt [hs, ht.test] with h ht
        exact fun i j => ((h i j).transfer (ht i j)).1
      refine Chord.integrate_zero (u := fun i j z => φ i j (move (u i j) z.1 z.2))
        isCompact_Icc (fun t _ => ?_)
      have hr := ride (k := ⊤) (v := fun i j _ => u i j) (flows hv 0 t x)
        (fun _ _ => (Chord.fixed contDiffAt_snd).seq (l := ⊤) (hu _))
      have hm := (Chord.fixed (x := (x, t)) (contDiffAt_const.prodMk
        (contDiffAt_snd.prodMk contDiffAt_fst))).seq (l := ⊤) hr
      exact hm.seq (l := ⊤) (ht.chord _)
    refine (hf.chime hb).congr fun i j => ?_
    evt [hs, ht.test] with h ht
    exact ((h i j).transfer (ht i j)).2

end Conductor

/-! ### Ray divergence -/

lemma ray_div {G : Pt → Mat 4} {z : Z}
    (h : ∀ᶠ y in 𝓝 z, TemporalAt ⊤ G y.1 ∧ y.2 ≠ 0) :
    Conductor.div (Z.ray G) z = 0 := by
  unfold Conductor.div
  rw [Fintype.sum_sum_type, Fin.sum_univ_succ, add_assoc, ← Finset.sum_add_distrib]
  have h0 : pd (hx 0) (Axes.coord (hx 0) ∘ Z.ray G) z = 0 := pd_const ..
  rw [h0, zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  have ha : Axes.coord (hx i.succ) ∘ Z.ray G =ᶠ[𝓝 z] pd (vp i) (Beat.hamilton G) :=
    h.mono fun _ h => (ray_coords h.1 h.2 i).1
  have hb : Axes.coord (vp i) ∘ Z.ray G =ᶠ[𝓝 z] fun y => -pd (hx i.succ) (Beat.hamilton G) y :=
    h.mono fun _ h => (ray_coords h.1 h.2 i).2
  obtain ⟨hg, hn⟩ := h.self_of_nhds
  rw [pd_congr _ ha, pd_congr _ hb, pd_neg, pd_comm _ _ ((Beat.ham_reg hg hn).lower le_top),
    add_neg_cancel]

/-! ## Stability of the finite ray geometry -/

variable {χ : Z → ℝ} {d : ℝ}

/-- West: an exterior endpoint can be reached staying in the open wedge. -/
def west (D : Drum) (s : Station c) : Set Z := s.BackSky D

lemma west_exit (hc : interior D.wedge ⊆ s.clear) {z} (hz : z ∈ west D s) :
    ∃ t, s.Exit (z.sky s.glass) t :=
  exit_sky_iff.mpr (Away.subset hz hc)

lemma west_base : west D s ⊆ skyBase D := by
  rintro z ⟨_, _, h, _⟩
  exact ⟨h.start, h.ne⟩

lemma sky_open : IsOpen (skyBase D) := isOpen_interior.prod isOpen_compl_singleton

/-- Finite ray passage to exterior, in χ = 1. -/
structure Passage (D : Drum) (χ : Z → ℝ) (d : ℝ) (s : Station c) (z : Z) : Prop where
  can : z.can s.glass (interior D.wedge) (z.time+d)
  one {t} : t ∈ uIcc z.time (z.time+d) → χ (z.atTime s.glass t) = 1
  outside : 0 < hgap s (z.atTime s.glass (z.time+d)).1

lemma Passage.in_west (hd : 0 < d) {z} (h : Passage D χ d s z) : z ∈ west D s :=
  ⟨_, lt_add_of_pos_right _ hd, h.can, h.outside⟩

variable [c.Ready]

namespace Circuit
open Ray Cyl

variable (C : Circuit s D R K δ q)
include C

lemma exterior_cv (i j) {x : Pt} {y : ℋ Pt} (hy : Cv y x) (hx : 0 < hgap s x) :
    Ev (0 < hgap (q i j) y) := by
  have h := C.phi_cv i j hy
  have hr := ((C.good.geo.horizon .inner).height_pos_univ _).trans (sub_pos.mp hx)
  have hgood := (C.corner i j).mono fun h => h.1.good
  have hq := HorCmp.cv ((C.cvg i j).hor C.good hgood .inner) _ _ h hr
  exact (h.post continuous_rad.continuousAt).sub hq (lt_mem_nhds hx)

lemma arc_cv (i j) {z : Z} {y : ℋ Z} (hy : Cv y z) {t} {u : ℋ ℝ} (hu : Cv u t)
    (hg : z.can s.glass (interior D.wedge) t) :
    Ev (Flows (q i j).glass 0 y.time u y.phase) ∧
      Cv (y.atTime (q i j).glass u) (z.atTime s.glass t) := by
  obtain ⟨r⟩ := resting C.step
  have hf : FlowCv ⊤ (q i j).glass 0 y.time u y.phase s.glass 0 z.time t z.phase := by
    refine flowCv_near hg.seg.flows (hy.post Z.cont_time) hu (hy.post Z.cont_phase)
      (fun v hv => ?_)
    refine (isOpen_interior.eventually_mem (hg.seg.stays _ hv)).mono fun x hx b hb => ?_
    refine ⟨?_, ((C.pull_chord r hx).clm ER.unpackCLM).corner i j b hb, .const cv_const⟩
    evt [C.corner i j, hb.ev (isOpen_interior.eventually_mem hx)] with h hb
    have ht := temporal_clear (h.1.clear_wedge hb)
    exact ⟨⟨ht.smooth.lower le_top, ht.eventually_temporal⟩, contDiffAt_const⟩
  exact ⟨hf.seq, Cv.post (hu.prodMk_nhds hf.flow.val) (Z.reg_out ⊤).continuousAt⟩

/-- Around each western launch choose a fixed time-to-exit and cutoff, working
simultaneously throughout the varying cube. -/
lemma passage {z} (hz : z ∈ west D s) :
    ∃ d > 0, ∃ χ, Test (skyBase D) χ ∧
      ∃ U ∈ 𝓝 z, Ev (∀ y ∈ U, ∀ i j, Passage D χ d (q i j) y) := by
  obtain ⟨t, ht, hg, he⟩ := hz
  obtain ⟨d, hd, rfl⟩ : ∃ d > 0, t = z.time + d := ⟨_, sub_pos.mpr ht, (add_sub_cancel ..).symm⟩
  -- Cut off around the limiting arc.
  have hc := isCompact_uIcc.image_of_continuousOn
    (fun _ h => (hg.mono h).cont_t.continuousWithinAt)
  have hbase v (hv : v ∈ uIcc z.time (z.time+d)) : z.atTime s.glass v ∈ interior (skyBase D) :=
    sky_open.interior_eq.ge ⟨(hg.mono hv).mem, (hg.mono hv).joins.symm.can.ne⟩
  obtain ⟨χ, hχ, h1⟩ := exists_test_one hc (image_subset_iff.mpr hbase)
  refine ⟨d, hd, χ, hχ, Spillover.uniform _ fun y hy => cubeAll fun i j => ?_⟩
  have h0 := Cv.post hy Z.cont_time
  have hu := h0.add_const d
  obtain ⟨hf, hend⟩ := C.arc_cv i j hy hu hg
  have hall : Ev (∀ t ∈ uIcc y.time (y.time+d), χ (y.atTime (q i j).glass t) = 1) := by
    refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
    obtain ⟨v, hv, h⟩ := exists_cv_uIcc h0 hu ht
    exact (C.arc_cv i j hy h (hg.mono hv)).2.ev (h1 _ (mem_image_of_mem _ hv))
  evt [hf, hall, C.exterior_cv i j hend.fst_nhds he] with hf ha he
  exact ⟨⟨hf, fun t ht => (hχ.mem (ne_zero_of_eq_one (ha t ht))).1⟩, ha _, he⟩

end Circuit

/-! ## Coefficients -/

open Ray

lemma ray_reg (hd : s.Deck D) : COn ⊤ (Z.ray s.glass) (skyBase D) :=
  fun _ hz => Z.reg_ray (temporal_clear (hd.clear_wedge hz.1)) hz.2

namespace Circuit
open CAt.Extensions
variable (C : Circuit s D R K δ q) (r : Rest K δ)
include C

lemma ray_chord {z} (hz : z ∈ skyBase D) :
    Chord r.τ ⊤ (fun i j => Z.ray (q i j).glass) z (Z.ray s.glass) := by
  have h := (C.gloss (p := fun z => ham z.1 0 z.2) (by
    intro g y hg hy
    simpa only [neg_neg] using (Listening.hamilton hg hy).neg) r).chord z hz
  rw [← Z.ofPhase_phase (z := z)] at h
  have hh := (Chord.fixed (x := (z.time, z.phase)) (Z.reg_out _)).seq (l := ⊤) h
  have hr := hh.hamilton (l := ⊤) le_top
  have h' := (Chord.fixed (Z.reg_in z)).seq (l := ⊤) hr
  exact (((Chord.fixed contDiffAt_const).prod h').post (l := ⊤) (Z.reg_out _) :)

lemma whisper_source {w : ℋ (𝒲 (Cube TenF))} (hw : Whisper r.τ (interior D.wedge) w) :
    Whisper r.τ (skyBase D) (fun i j => varH (q i j).orbit.pull (w i j)) := by
  have := IsAxesVolume.haar (X 3)
  have h := hw.fst.mono (S := skyBase D) (fun _ hz => ⟨hz.1, trivial⟩)
  have hc := C.gloss (p := fun z => ear (vel z.1 0 z.2)) (by
    intro g y hg hy
    have hp := (radicand_zero_pos hg).mpr hy
    have hv := (vel_reg hg hp).comp (f := fun z => (z.1, (0 : ℝ), z.2)) (g, y)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
    exact hv.thenPost (ear_reg (vel_pos hg hp).ne')) r
  exact h.act hc

end Circuit

/-! ## Apply transmission -/

def cut (χ : Z → ℝ) (s : Station c) (z) := χ z • z.ray s.glass

lemma cut_test (hd : s.Deck D) (ht : Test (skyBase D) χ) :
    Test univ (cut χ s) :=
  (ht.smul_right (ray_reg hd)).mono (subset_univ _)

lemma Circuit.cut_chord (C : Circuit s D R K δ q) (r : Rest K δ)
    (ht : Test (skyBase D) χ) (z) :
    Chord r.τ ⊤ (fun i j => cut χ (q i j)) z (cut χ s) := by
  by_cases hz : z ∈ tsupport χ
  · exact (((Chord.fixed ht.smooth.contDiffAt).prod (C.ray_chord r (ht.supp hz))).post
      (l := ⊤) (g := fun x => x.1 • x.2) (contDiffAt_fst.smul contDiffAt_snd) :)
  · have he := notMem_tsupport_iff_eventuallyEq.mp hz
    refine ((Chord.fixed contDiffAt_const).ref (f := fun _ => (0 : Z))
      (he.mono fun x h => by simp [cut, h])).congr ?_
    exact fun y hy _ _ => (hy.ev he).mono fun h => by simp [cut, h]

open Conductor

omit [c.Ready] in
lemma Passage.route {z} (p : Passage D χ d s z)
    (hg : s.Good) (hv : Test univ (cut χ s)) (hd : 0 < d) :
    (∀ t ∈ Icc 0 d, move (cut χ s) z t ∈ west D s ∩ {y | χ y = 1}) ∧
    0 < hgap s (move (cut χ s) z d).1 := by
  have mem {t} (ht : t ∈ Icc 0 d) : z.time + t ∈ uIcc z.time (z.time+d) :=
    mem_uIcc_of_le (le_add_of_nonneg_right ht.1) (by simpa using ht.2)
  have eqn {t} (ht : t ∈ Icc 0 d) :
      move (cut χ s) z t = z.atTime s.glass (z.time+t) := by
    refine (flows hv 0 t z).flow_of_sol (z := fun u => z.atTime s.glass (z.time+u))
      (fun u hu => ?_) (by simp)
    rw [uIcc_of_le ht.1] at hu
    have h := mem (Icc_subset_Icc_right ht.2 hu)
    rw [cut, p.one h, one_smul]
    exact ((p.can.mono h).hasDerivAt.comp_const_add _ _).hasDerivWithinAt
  rw [eqn (right_mem_Icc.mpr hd.le)]
  refine ⟨fun t ht => ?_, p.outside⟩
  rw [eqn ht]
  have j := (p.can.mono (mem ht)).joins.symm.trans p.can.joins
  exact ⟨Away.of_join hg isOpen_interior j (by simpa using ht.2) p.outside, p.one (mem ht)⟩

/-- Apply transmission at one vertex. -/
lemma scene (hg : s.Deck D) (hl : s.Lobby R)
    (ht : Test (skyBase D) χ) (hd : 0 < d)
    {U} (hp : ∀ z ∈ U, Passage D χ d s z) (x) :
    Sends d U (tsupport χ) (cut χ s)
      (s.backward x).y (varH s.orbit.pull (s.adjointField x)) := by
  have rf := hg.good.rayFields hl
  let S := west D s ∩ {z | χ z = 1}
  have hv := cut_test hg ht
  have h {z} (hz : z ∈ S) := rf.backward_valid x (west_exit hg.clear_wedge hz.1)
  refine sends (S := S) (T := {z | 0 < hgap s z.1}) hd.le hv
    (fun _ hz => ray_reg hg _ (west_base hz.1)) ?_ ?_ ?_
    (fun z hz => (hp z hz).route hg.good hv hd)
    (WOn.valid fun _ hz => (h hz).transform) (fun _ hz => (h hz).eqn)
    (fun _ hz => rf.backward_zero x (west_exit hg.clear_wedge hz.1.1) hz.2)
  · intro z hz
    have he : χ z = 1 := hz.2
    rw [cut, he, one_smul]
  · intro z hz
    exact ray_div ((sky_open.eventually_mem (west_base hz.1)).mono fun y hy =>
      ⟨temporal_clear (hg.clear_wedge hy.1), hy.2⟩)
  · exact fun _ hz => subset_closure (ne_zero_of_eq_one hz.2)

/-! ## Adjoint conclusion -/

def rear (s r : Station c) (x : DualU s) := r.backward (higher s r x)

def rearW (s : Station c) (R : ℝ) (r : Station c) :=
  (r.outDark R).comap (higher s r)

lemma higher_self (hg : s.Good) (x) : higher s s x = x :=
  ContinuousLinearMap.ext fun y => congrArg x (down_self hg y)

lemma rear_base (hg : s.Good) : rearW s R s = s.outDark R := by
  ext x
  change higher s s x ∈ s.outDark R ↔ _
  rw [higher_self hg]

lemma rear_audition (hd : s.Deck D) (hl : s.Lobby R) :
    Audition D R s (west D s) s.backward (s.outDark R) (s.inDark R = ⊥) where
  sky := west_base
  reads hz x := ((hd.good.rayFields hl).backward_valid x (west_exit hd.clear_wedge hz)).toReads
  vac hz hp x := (hd.good.rayFields hl).backward_vac hp x (hd.clear_wedge (west_base hz).1)
  lobby hz hr x := (hd.good.rayFields hl).backward_linear (v := x)
    (west_exit hd.clear_wedge hz) hr
  linear _ hz := (hd.rayTests hl).backward_linear hz
  criterion := (hd.rayTests hl).backward

namespace Circuit
variable (C : Circuit s D R K δ q)
include C

lemma rear_ensemble :
    Ensemble C (west D) (rear s) (rearW s R) (fun r => r.inDark R = ⊥) where
  metric _ _ := rfl
  audition {a} hd hl := ((rear_audition hd hl).comap (E := DualU s) (higher s a) :)
  patch z hz := by
    obtain ⟨d, hd, χ, ht, U, hu, hp⟩ := C.passage hz
    have hw : Ev (∀ i j, U ⊆ west D (q i j)) :=
      hp.mono fun p i j z hz => (p z hz i j).in_west hd
    have hs : Prod.fst '' U ⊆ interior D.wedge := by
      obtain ⟨_, h⟩ := hw.exists
      exact image_subset_iff.mpr fun _ hz => (west_base (h none none hz)).1
    refine ⟨U, hu, hw, fun r b _ _ hb => ?_⟩
    have ha := C.adjoint r hb
    refine ⟨ha.mono hs, transmit (d := d) ht.compact (cut_test C.base.1 ht) (C.cut_chord r ht)
      ?_ ((C.whisper_source r ha).mono ht.supp)⟩
    evt [C.corners, hp] with g p
    exact fun i j => scene (g i j).1 (g i j).2.1 ht hd (fun z hz => p z hz i j)
      (higher s _ (b i j))

lemma linear_exterior (b : ℋ (Cube (DualU s))) {z}
    (hz : z ∈ west D s) (he : 0 < hgap s z.1) :
    AllLinear (play (rear s) q b) z := by
  obtain ⟨U, hu, h, -⟩ := C.rear_ensemble.patch z hz
  refine Spillover.uniform _ fun w hw => cubeAll fun i j => ?_
  evt [C.corner i j, h, hw.ev hu, C.exterior_cv i j hw.fst_nhds he] with g h hw he
  refine ⟨0, Eventually.of_forall fun _ => contDiffAt_const, ?_⟩
  rw [show ∀ f, qX f 0 = 0 from fun _ => funext fun _ => by simp [qX]]
  exact (g.1.good.rayFields g.2.1).backward_zero (higher s _ (b i j))
    (west_exit g.1.clear_wedge (h i j hw)) he

public theorem back_music : BackMusic s D R K δ q := by
  have : FiniteDimensional ℝ s.U := C.good.host.dynamics.finite
  refine ⟨(fun i j => rearW s R (q i j)), ?_, fun hp x b hb hx =>
    ⟨play (rear s) q b, Ev.all rfl, fun z hz => ?_⟩⟩
  · rw [← rear_base C.good]
    exact C.rear_ensemble.stringing (cubeAll fun i j =>
      (C.joined i j).mono fun h =>
        comap_rank (h.equiv.arrowCongr (.refl ℝ ℝ)).toLinearEquiv _)
  · rw [show s.backward x = rear s s x by rw [rear, higher_self C.good]]
    obtain ⟨h, g⟩ := C.rear_ensemble.signal hp hb hx hz
    exact ⟨h, fun hr => hr.elim g (C.linear_exterior b hz)⟩

end Circuit

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube
