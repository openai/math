module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.SecondKernelThrough
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelTrack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.SecondKernelTerminal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mic.MicAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Switch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Local microlocal propagation

[V M3–4]. Ordinary transverse arguments run on a fixed short
segment (`Route`). Send a burst by the ticket (`Response`); choose
a time cutoff (`Curtain`) ending it in the terminal monad.

* `reverse_probe`: if the launch hears a cutoff wave operator applied
  to a solution, Green transforms this into non-negligible pairing
  of a new burst with the solution. Send the new burst via formal
  transpose. Green again would contradict this unless the solution
  comes into contact with the terminal monad.
* `direct`: send a wave front test. Cutting off the answer makes the
  terminal commutator a ringing test (since the listener kills the
  total forcing). Extract a wave front direction there. Its detecting
  burst transfers to one against the answer via Green. This forces
  frequency agreement: otherwise slice the pairing along lines,
  applying quietness.
* `transverse` sets up the segment and uses conicity to reduce to
  two fixed signs.
* `crossing`: a ray exiting the wedge after piercing the axis
  loses any approaching wave front, via terminal estimates in
  Kernel.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mic

set_option autoImplicit false

open scoped Dominance

open Set Filter Topology Focus Aug Wave ER Gauge
open scoped Accelerate FastAdditive
variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale}
  {p : ℋ (Play c)} {D : Shade j K p}

open MeasureTheory Pinned.Track Note Operator

/-! ## Working in an ordinary passage -/

def patch (j : Job c) := interior j.arena \ j.nodes
def region (S : Set (X 4)) (d : ℝ) := S ×ˢ {ξ : X 4 | d ≤ ‖ξ‖}

/-- A short segment and designated ticket, directed by the covector of launch,
with distinguished terminal time (which may be in the past). -/
structure Route (j : Job c) (K : Scale) (p : ℋ (Play c)) where
  line : ℝ → Finger
  time (τ) : (line τ).1 0 = τ
  S : Set (X 4)
  compact : IsCompact S
  patch : S ⊆ patch j
  d : ℝ
  pos : 0 < d
  I : Set ℝ
  opens : IsOpen I
  s : ℝ
  t : ℝ
  a : ℝ
  b : ℝ
  start : s ∈ Ioo a b
  stop : t ∈ Ioo a b
  sub : Ioo a b ⊆ I
  short : b < a + j.root.L
  clean : (line s).1 ∈ clean j
  home : S ∈ 𝓝 (line s).1
  ticket : Ticket j K p (region S d) I s line false

namespace Route

variable (q : Route j K p)
def x := (q.line q.s).1
def ξ := (q.line q.s).2
def z := (q.line q.t).1
def η := (q.line q.t).2
def A := Track.area j.D q.I false

theorem zone {y : X 4} (hy : y 0 ∈ Ioo q.a q.b) : y ∈ q.A :=
  ⟨q.sub hy, by simp⟩

theorem zone_nhd : q.A ∈ 𝓝 q.z :=
  mem_of_superset ((continuous_apply _).continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds (by unfold z; rw [q.time]; exact q.stop))) (fun _ => q.zone)

theorem arena : q.S ⊆ j.arena := fun _ h => interior_subset (q.patch h).1

end Route

/-- Field sent by the ticket along the route, with its supporting ride.
The bit `tr` selects formal transpose; the field lives in the corresponding
equation-of-travel frame, *not* necessarily the component representation used
by `D.listen`. -/
structure Response (q : Route j K p) (r : Burst) (tr : Bool) where
  R : Ride
  calm : ℋ (Set Base)
  u : ℋ Field
  pass : R.Pass K j.base j.D r q.A false
  follows : Track.Follows R (region q.S q.d) q.I q.s q.line
  clear : ∀ x ∈ clean j, ∀ y : ℋ Base, Ev (y ∈ R.live) → Cv y.2 x → Ev (y ∈ calm)
  sends : R.Sends K q.A calm (eqn p) r tr ⊤ u

variable {q : Route j K p} {tr : Bool} {r : Burst}

theorem Route.respond (q : Route j K p) (hr : r.Aimed K q.x q.ξ) (tr : Bool) :
    Nonempty (Response q r tr) := by
  obtain ⟨R, calm, u, pass, follows, -, clear, -, sends⟩ :=
    q.ticket q.clean r tr (fun _ => rfl) hr _ univ_mem
  exact ⟨⟨R, calm, u, pass, follows, clear, sends⟩⟩

namespace Response

variable (w : Response q r tr)

theorem confined : Ev (q.A ∩ tsupport w.u ⊆ q.S) := by
  evt [w.sends.support, w.follows.core] with hs hf
  rintro y ⟨hy, hu⟩
  obtain ⟨τ, h, -⟩ := hs _ hy hu
  exact (hf _ h.1).1

theorem arrival {y : ℋ (X 4)} {t : ℝ} (ht : t ∈ q.I) (hc : Cv (y 0) t)
    (hy : Ev (y ∈ tsupport w.u)) :
    order tr q.s t ∧ Cv y (q.line t).1 ∧ (q.line t).2 ≠ 0 := by
  have h : Ev (∃ s, (s, y) ∈ w.R.live ∧ order tr s (y 0)) := by
    evt [w.sends.support, hc.ev (q.opens.mem_nhds ht), hy] with h ht hy
    exact h y ⟨ht, by simp⟩ hy
  obtain ⟨s, hsa⟩ := Ev.exists_iff.mp h
  obtain ⟨hl, ho⟩ := Ev.and_iff.mp hsa
  obtain ⟨hs, hh⟩ := w.follows.live _ hl
  have h := hh t ht hc
  refine ⟨?_, h.fst_nhds, ?_⟩
  · cases tr
    · exact le_of_tendsto_of_tendsto hs hc ho
    · exact le_of_tendsto_of_tendsto hc hs ho
  · have hb := le_of_tendsto_of_tendsto (cv_const (a := q.d)) h.snd_nhds.norm
      ((w.follows.core.and hl).mono fun h => (h.1 _ h.2.1).2)
    exact norm_pos_iff.mp (q.pos.trans_le hb)

theorem reg (n : ℕ) : Ev (COn n w.u q.A) :=
  Ev.forall_imp.mpr fun _ hy => w.sends.smooth _ hy n le_top

end Response

/-- A temporal cutoff on the response. Where it interacts with the solution
it can only make a transition in the terminal monad. -/
structure Curtain (w : Response q r tr) (g : ℋ Cut) : Prop where
  slow : Slow K g
  times : Ev (∀ y ∈ tsupport g, y 0 ∈ Ioo q.a q.b)
  one (y : ℋ (X 4)) : Cv y q.x → Ev (g =ᶠ[𝓝 y] 1)
  edge (y : ℋ (X 4)) : Ev (y ∈ tsupport w.u) → Ev (y ∈ tsupport g) →
    ¬ Ev (g =ᶠ[𝓝 y] 1) → Cv y q.z ∧ q.η ≠ 0

theorem curtain_between (w : Response q r tr) {l h : ℝ}
    (hal : q.a < l) (hm : q.s ∈ Ioo l h) (hhb : h < q.b)
    (htl : order tr q.s l → l = q.t) (hth : order tr q.s h → h = q.t) :
    ∃ g, Curtain w g := by
  obtain ⟨a, i, ha, -, hi⟩ := rise K (cv_const (a := l))
  obtain ⟨b, j, hb, -, hj⟩ := rise K (cv_const (a := h))
  let g : ℋ Cut := i - j
  have hlh := hm.1.trans hm.2
  have hs : Ev (∀ y ∈ tsupport g, y 0 ∈ Ioo a h) := by
    evt [ha.eventually_lt hb hlh, hi.early, hj.early, hi.late, hj.late] with hab i₁ j₁ i₂ j₂
    intro y hy
    have bad {f} (hi : i =ᶠ[𝓝 y] f) (hj : j =ᶠ[𝓝 y] f) : False :=
      notMem_tsupport_iff_eventuallyEq.mpr ((hi.and hj).mono fun _ h =>
        sub_eq_zero.mpr (h.1.trans h.2.symm)) hy
    exact ⟨not_le.mp (fun m => bad (i₁ y m) (j₁ y (m.trans hab.le))),
      not_le.mp (fun m => bad (i₂ y (hlh.le.trans m)) (j₂ y m))⟩
  have ho (y : ℋ (X 4)) (hy : Ev (y 0 ∈ Icc l b)) : Ev (g =ᶠ[𝓝 y] 1) := by
    evt [hi.late, hj.early, hy] with hi hj hy
    simpa only [sub_zero] using (hi _ hy.1).sub (hj _ hy.2)
  refine ⟨g, fun y => (hi.slow y).sub (hj.slow y), ?_, ?_, ?_⟩
  · evt [ha.ev (lt_mem_nhds hal), hs] with ha hs
    exact fun y hy => ⟨ha.trans (hs y hy).1, (hs y hy).2.trans hhb⟩
  · intro y hy
    have hc : Cv (y 0) q.s := q.time q.s ▸ tendsto_pi_nhds.mp hy 0
    exact ho y (((hc.ev (lt_mem_nhds hm.1)).and (hc.eventually_lt hb hm.2)).mono fun h =>
      ⟨h.1.le, h.2.le⟩)
  · intro y hy hg hn
    have hr := (hs.and hg).mono fun h => h.1 _ h.2
    by_cases hl : Ev (y 0 ≤ l)
    · have hc : Cv (y 0) l := cv_mid ha cv_const ((hr.mono fun h => h.1.le).and hl)
      have e := w.arrival (q.sub ⟨hal, hlh.trans hhb⟩) hc hy
      simpa only [htl e.1] using! e.2
    · have hh : Ev (b ≤ y 0) := by
        by_contra hb
        exact hn (ho y (((Ev.not_iff.mpr hl).and (Ev.not_iff.mpr hb)).mono fun h =>
          ⟨le_of_not_ge h.1, le_of_not_ge h.2⟩))
      have hc : Cv (y 0) h := cv_mid hb cv_const (hh.and (hr.mono fun h => h.2.le))
      have e := w.arrival (q.sub ⟨hal.trans hlh, hhb⟩) hc hy
      simpa only [hth e.1] using! e.2

theorem direct_cut (w : Response q r false) (ht : q.s < q.t) : ∃ g, Curtain w g :=
  let ⟨_, ha, hl⟩ := exists_between q.start.1
  curtain_between w ha ⟨hl, ht⟩ q.stop.2 (fun h => (hl.not_ge h).elim) fun _ => rfl

theorem reverse_cut (w : Response q r true) (ht : q.t < q.s) : ∃ g, Curtain w g :=
  let ⟨_, hh, hb⟩ := exists_between q.start.2
  curtain_between w q.stop.1 ⟨ht, hh⟩ hb (fun _ => rfl) fun h => (hh.not_ge h).elim

namespace Curtain
variable {w : Response q r tr} {g : ℋ Cut}

theorem area (hg : Curtain w g) : Ev (tsupport g ⊆ q.A) :=
  hg.times.mono fun h _ hy => q.zone (h _ hy)

theorem safe (hg : Curtain w g) : Ev (tsupport g ∩ tsupport w.u ⊆ q.S) :=
  (hg.area.and w.confined).mono fun h _ hy => h.2 ⟨h.1 hy.1, hy.2⟩

theorem reg (hg : Curtain w g) (n : ℕ) {u : ℋ Field}
    (hu : Ev (COn n u q.A)) : Ev (COn n (g • u) univ) := by
  evt [hu, hg.area, hg.slow.cb n] with hu hs hg
  intro y _
  by_cases hy : y ∈ tsupport (g • u)
  · exact (hg.cAt y).smul (hu y (hs (cut_supp _ _ hy).1))
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy)

end Curtain

/-! ## Pairing and change of components -/

def dint (u v : Field) := ∫ y, u y ⬝ᵥ v y

/-- The pairing survives modulation-scale tests for negligibility
(`K`-negligibility). In particular it is really an integral. -/
def Audible (K : Scale) (u v : ℋ Field) : Prop := ¬ K.Negl (dint u v)

theorem Audible.int {u v : ℋ Field} (h : Audible K u v) :
    Ev (Integrable (fun y => u y ⬝ᵥ v y)) := by
  by_contra hn
  exact h (Scale.Negl.zero.congr
    ((Ev.not_iff.mpr hn).mono fun hg => (integral_undef hg).symm))

theorem Audible.cast {u v : ℋ Field} (h : Audible K u v) (hr : r.Fast K) :
    ¬ K.Negl (tick r ^ 2 * dint u v) := by
  intro hn
  have hb : K.Modt ((tick r ^ 2)⁻¹) := by
    unfold tick
    simp only [← inv_pow, ← Complex.ofReal_inv]
    dominance only [hr.budget]
  exact h ((hb.mul_negl hn).congr ((tick_ne hr).mono fun he =>
    inv_mul_cancel_left₀ (pow_ne_zero _ he) _))

theorem int_negl {n : ℕ} {S : Set (X n)} (hS : IsCompact S) {f : ℋ (X n → ℂ)}
    (hs : Ev (∀ y ∉ S, f y = 0))
    (h : ∀ y : ℋ (X n), Ev (y ∈ S) → K.Negl (f y)) :
    K.Negl (∫ y, f y) := by
  refine (Scale.Negl.setIntegral (Ev.all (hS.measure_lt_top (μ := volume)))
    (Scale.const_m _) h).congr ?_
  exact hs.mono fun hh => setIntegral_eq_integral_of_forall_compl_eq_zero hh

theorem dot_negl {u v : ℋ (Ten ℂ)} (hu : K.Modt u) (hv : K.Negl v) :
    K.Negl (u ⬝ᵥ v) :=
  Scale.Negl.fsum fun i => (hu.fixL (.proj i)).mul_negl (hv.apply i)

abbrev EndT := Ten ℂ →L[ℂ] Ten ℂ

def transpose : EndT →L[ℝ] EndT :=
  let toM : EndT ≃ₗ[ℂ] Matrix IdS IdS ℂ :=
    LinearMap.toContinuousLinearMap.symm.trans LinearMap.toMatrix'
  let e := toM.trans ((Matrix.transposeLinearEquiv ..).trans toM.symm)
  e.toLinearMap.toContinuousLinearMap.restrictScalars ℝ

theorem transpose_dot (L : EndT) (u v : Ten ℂ) :
    u ⬝ᵥ transpose L v = L u ⬝ᵥ v := by
  change u ⬝ᵥ (LinearMap.toMatrix' L.toLinearMap).transpose.mulVec v = _
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
  rfl

def rc : EndT →L[ℝ] (Ten ℂ →L[ℝ] Ten ℂ) :=
  ContinuousLinearMap.restrictScalarsL ℂ (Ten ℂ) (Ten ℂ) ℝ ℝ

def act (L : X 4 → EndT) (u : Field) : Field := fun y => L y (u y)
def dual (L : X 4 → EndT) := transpose ∘ L

theorem act_reg {L : X 4 → EndT} {u : Field} {S} {n : ℕ∞}
    (hL : COn ⊤ L univ) (hu : COn n u S) : COn n (act L u) S :=
  fun y hy => (((hL y trivial).lower le_top).clm rc).clm_apply (hu y hy)

theorem act_supp (L : X 4 → EndT) (u : Field) : tsupport (act L u) ⊆ tsupport u :=
  closure_mono fun y h hz => h ((congrArg (L y) hz).trans (map_zero _))

theorem Note.dual_map {x : X 4} {L : ℋ (X 4 → EndT)} {u : ℋ Field}
    (hu : Note K x r u) (hL : Calm K x L) : Note K x r (act (dual L) u) :=
  hu.map (hL.clm transpose)

theorem Note.cut {x : X 4} {u : ℋ Field} (hu : Note K x r u)
    {g : ℋ Cut} (hg : Calm K x g) : Note K x r (g • u) :=
  hu.mul (hg.clm Complex.ofRealCLM)

variable {F : Frame}

section
variable [c.Ready] (h : D.Valid v)
include h

theorem in_D : Ev (j.arena ⊆ p.D) := by
  evt [h.stage] with hs
  rw [hs]
  exact fun _ hy => hy.1

omit [c.Ready] in
theorem patch_open : IsOpen (patch j) :=
  isOpen_interior.sdiff (h.guard.vertices_closed h.deck
    (mul_nonneg (by norm_num) h.guard.pos.le))

theorem patch_reg (q : Route j K p) : Ev (COn 2 (eqn p) q.S) := by
  refine Ev.forall_imp.mpr fun y hy => ?_
  obtain ⟨x, hx, hc⟩ := exists_cv_mem q.compact hy
  exact (h.poly_eqn hc (q.patch hx).1 (q.patch hx).2).1 2 le_top

end

/-! ## Testing the commutator -/

theorem cut_apply (g : Cut) (u : Field) (y) : (g • u) y = g y • u y := rfl

theorem box {x : X 4} {O} (ho : O ∈ 𝓝 x) :
    ∃ S, IsCompact S ∧ S ∈ 𝓝 x ∧ S ⊆ O :=
  let ⟨S, hS, hSn, hSo⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr ho)
  ⟨S, hS, mem_interior_iff_mem_nhds.mp hSn, hSo.trans interior_subset⟩

theorem Note.minus {x : X 4} {u v : ℋ Field} (hu : Note K x r u)
    (hv : Note K x r v) : Note K x r (u - v) := by
  simp only [sub_eq_add_neg]
  exact Note.pi fun i => (hu.coord i).add (hv.coord i).neg

def dualComm (a : ℂ) (A : Equation) (g : Cut) (v : Field) : Field :=
  g • (a • adjoint A v) - a • adjoint A (g • v)

/-- Green for a commutator, with an extra scalar to absorb derivative growth. -/
theorem test_comm {S} {A : Equation} {u v : Field} {g : Cut}
    (hs : IsCompact S) (ha : COn 2 A S) (hu : COn 2 u S) (hv : COn 2 v S)
    (hsupp : tsupport v ⊆ S) (hg : COn 2 g S) (a : ℂ) :
    a * dint v (comm A g u) = dint u (dualComm a A g v) := by
  have e := Green.ibp (u := g • u) hs ha (fun y hy => (hg y hy).smul (hu y hy)) hv hsupp
  have e' := Green.ibp (v := g • v) hs ha hu (fun y hy => (hg y hy).smul (hv y hy))
    ((tsupport_smul_subset_right g v).trans hsupp)
  have left : dint v (comm A g u) =
      ∫ y, forward A (g • u) y ⬝ᵥ v y - forward A u y ⬝ᵥ (g • v) y := by
    unfold dint
    congr 1
    funext y
    rw [dotProduct_comm, comm, Pi.sub_apply, cut_apply, cut_apply,
      sub_dotProduct, smul_dotProduct, dotProduct_smul]

  rw [left, integral_sub e.left e'.left, e.eq, e'.eq,
    ← integral_sub e.right e'.right, ← integral_const_mul, dint]
  congr 1
  funext y
  simp only [cut_apply, smul_dotProduct, dualComm, Pi.sub_apply, Pi.smul_apply,
    dotProduct_sub, dotProduct_smul]
  rw [smul_comm (g y) a, mul_sub]
  rfl

/-- Scale by two wavelengths and pass both the commutator and the frame
to the testing burst. On the dual side we can work with `Note` since the
observation site itself is clean. Used in both time directions. -/
theorem hear_through [c.Ready] (h : D.Valid v)
    {x ξ : X 4} (hx : x ∈ clean j) (hF : F.Valid K p)
    {g : ℋ Cut} {u f : ℋ Field} {O} (ho : O ∈ 𝓝 x)
    (hu : Ev (COn 2 (act F.leave u) O))
    (hg : Ev (COn 2 g O)) (cg : Calm K x g)
    (he : Ev (EqOn f (comm p.alignedEqn g (act F.leave u)) O))
    (hn : Heard K f x ξ) : Heard K u x ξ := by
  obtain ⟨s, hs, hn⟩ := hn
  replace hn : Audible K s.force f := hn
  let v : ℋ Field := dualComm (tick s ^ 2) p.alignedEqn g s.force
  have ha := clean_calm h hx
  have hf := force_note hs
  have hv : Note K x s v :=
    ((hf.adj hs.toFast ha).cut cg).minus ((hf.cut cg).adj hs.toFast ha)
  obtain ⟨s', hs', he'⟩ := (hv.dual_map (fun _ => hF.leave)).burst hs
  refine ⟨s', hs', fun hn' => hn.cast hs.toFast (hn'.congr ?_)⟩
  obtain ⟨T, hT, hTx, hT'⟩ := box (inter_mem ho (h.clean_open.mem_nhds hx))

  have reg : Ev (COn 2 p.alignedEqn T) := by
    refine Ev.forall_imp.mpr fun y hy => ?_
    obtain ⟨_, hx, hc⟩ := exists_cv_mem hT hy
    exact (clean_calm h (hT' hx).2 y hc).uc 2 le_top
  evt [reg, hu, hf.cb 2, hf.spot.subset hTx, hg, he] with ha hu hf hs hg he
  have hi : dint s.force f = dint s.force (comm p.alignedEqn g (act F.leave u)) := by
    unfold dint
    congr 1
    funext y
    by_cases hz : s.force y = 0
    · simp [hz]
    · rw [he (hT' (hs (subset_closure hz))).1]
  rw [hi, test_comm hT ha (fun y hy => hu y (hT' hy).1) (fun y _ => hf.cAt y) hs
    (fun y hy => hg y (hT' hy).1), he', dint]
  congr 1
  funext y
  rw [dotProduct_comm]
  exact transpose_dot _ _ _

/-! ## Negative-time probes -/

theorem adj_zero {u : Field} {y : X 4} (hy : y ∉ tsupport u) (A : Equation) :
    adjoint A u y = 0 :=
  adjoint_local (notMem_tsupport_iff_eventuallyEq.mp hy)

theorem flat_cut {y : X 4} {g : Cut} (he : g =ᶠ[𝓝 y] 1) : y ∈ tsupport g :=
  subset_closure (fun hz => one_ne_zero (he.self_of_nhds.symm.trans hz))

/-- An audible transpose launch against a moderate solution forces a
contact near the foot. -/
theorem reverse [c.Ready] (h : D.Valid v) {u : ℋ Field}
    (hu : Ev (COn 2 u q.S ∧ EqOn (forward (eqn p) u) 0 q.S))
    (hm : ∀ y : ℋ (X 4), Ev (y ∈ q.S) → K.Modt (u y))
    (ht : q.t < q.s) (hr : r.Aimed K q.x q.ξ) (hn : Audible K u r.force) :
    ∃ y : ℋ (X 4), Cv y q.z ∧ Ev (y ∈ q.S ∧ u y ≠ 0) := by
  obtain ⟨w⟩ := q.respond hr true
  obtain ⟨g, hg⟩ := reverse_cut w ht
  let v : ℋ Field := g • w.u
  have hs : Ev (tsupport v ⊆ q.S) :=
    hg.safe.mono fun h _ hy => h (cut_supp _ _ hy)

  let f : ℋ Profile := fun y => u y ⬝ᵥ (adjoint (eqn p) v y - r.force y)
  have hf : ¬ K.Negl (∫ y, f y) := by
    intro hne
    refine hn (hne.neg.congr ?_)
    evt [hu, patch_reg h q, hg.reg 2 (w.reg 2), hs, hn.int] with hu ha hv hs hi
    have hb := Green.ibp (v := v) q.compact ha hu.1 (fun y _ => hv y trivial) hs
    have hz (y) : forward (eqn p) u y ⬝ᵥ v y = 0 := by
      by_cases hy : v y = 0
      · simp [hy]
      · rw [hu.2 (hs (subset_closure hy)), Pi.zero_apply, zero_dotProduct]
    simp only [f, dotProduct_sub, integral_sub hb.right hi, ← hb.eq, hz,
      integral_zero, zero_sub, neg_neg, dint]
  have hz : Ev (∀ y ∉ q.S, f y = 0) := by
    evt [hs, (force_spot hr).subset q.home] with hs hr
    intro y hy
    have hz : r.force y = 0 := by_contra fun h => hy (hr (subset_closure h))
    unfold f
    rw [adj_zero (mt (@hs y) hy), hz, sub_self, dotProduct_zero]
  obtain ⟨y, hy⟩ := not_forall.mp (mt (int_negl q.compact hz) hf)
  obtain ⟨hy, hf⟩ := Classical.not_imp.mp hy
  have hf' : Ev (f y ≠ 0) := Ev.not_iff.mpr fun he =>
    hf (Scale.Negl.zero.congr (he.mono Eq.symm))
  refine ⟨y, ?_, hy.and (hf'.mono fun h hz => h (by simp [f, hz]))⟩

  have he : ¬ Ev (g =ᶠ[𝓝 y] 1) := by
    intro he
    have hy' := (hg.area.and he).mono fun h => h.1 (flat_cut h.2)
    apply hf
    apply dot_negl (hm y hy)
    have hn : K.Negl (adjoint (eqn p) w.u y - r.force y) :=
      fun b => by
        change K.Bd b ((direction true (eqn p) w.u - r.force) y)
        dominance only [(w.sends.residual y hy' b).val]
    refine hn.congr ?_
    evt [he]
    have e : v =ᶠ[𝓝 y] w.u := cut_done he
    rw [adjoint_congr e]
  have hr0 : Ev (r.force y = 0) := by
    by_contra hr0
    exact he (hg.one y ((force_spot hr) y
      ((Ev.not_iff.mpr hr0).mono fun h => subset_closure h)))
  have hv : Ev (y ∈ tsupport v) := by
    evt [hr0, hf']
    by_contra hn
    exact hf' (by simp [f, adj_zero hn, hr0])
  have hg' := hv.mono fun h => cut_supp g w.u h
  exact (hg.edge y (hg'.mono And.right) (hg'.mono And.left) he).1

theorem reverse_probe [c.Ready] (h : D.Valid v) {U} (hS : q.S ⊆ U) (ht : q.t < q.s) :
    Probe K p U q.x (-q.ξ) q.z := by
  intro u f χ O hu hm ho hc he hn
  obtain ⟨F, hF⟩ := h.frame
  have hl : Ev (act F.leave (act F.enter u) = u) :=
    hF.left.mono fun h => funext fun _ => h _ _
  have hn' : Heard K (act F.enter u) q.x (-q.ξ) := by
    refine hear_through h q.clean hF (g := χ) (inter_mem q.home ho) ?_ ?_ ?_ ?_ hn
    · evt [hl, hu]
      rw [hl]
      exact fun y hy => hu.1 y (hS hy.1)
    · exact .all fun y hy => (hc y hy.2).lower le_top
    · exact fun _ hy => (CvJet.fixed (hc _ (mem_of_mem_nhds ho)) hy).sym.of_ordinary
    · evt [he, hl, hu]
      rw [hl]
      intro y hy
      rw [comm, Pi.sub_apply, cut_apply, hu.2 (hS hy.1), Pi.zero_apply, smul_zero, sub_zero]
      exact he hy.2
  obtain ⟨r, hr, hrn⟩ := hn'
  rw [neg_neg] at hr
  have ha : Audible K (act F.enter u) r.force :=
    fun h => hrn (h.congr (.all (by simp [dint, dotProduct_comm])))
  have hs : Ev (COn 2 (act F.enter u) q.S ∧ EqOn (forward (eqn p) (act F.enter u)) 0 q.S) := by
    evt [hu, hF.intertwine, hF.smooth, in_D h] with hu hi hf hd
    refine ⟨act_reg hf.1 (fun y hy => hu.1 y (hS hy)), fun y hy => ?_⟩
    unfold act
    rw [hi y (hd (q.arena hy)) u (hu.1 y (hS hy)), hu.2 (hS hy), Pi.zero_apply, map_zero]
  have ht' (y : ℋ (X 4)) (hy : Ev (y ∈ q.S)) : K.Modt (F.enter y (u y)) := by
    obtain ⟨_, -, hw⟩ := exists_cv_mem q.compact hy
    have hb := hm y (hy.mono fun h => hS h)
    have hm : Ev (‖F.enter y (u y)‖ ≤ ‖F.enter y‖ * ‖u y‖) :=
      .all (ContinuousLinearMap.le_opNorm ..)
    dominance only [(hF.enter hw).val, hb, hm]
  obtain ⟨y, hc, hy⟩ := reverse h hs ht' ht hr ha
  exact ⟨y, hc, hy.mono fun h => ⟨hS h.1, fun he => h.2 (by rw [act, he, map_zero])⟩⟩

/-! ## Positive-time propagation: terminal commutator -/

theorem Response.poly (w : Response q r tr) (n : ℕ) : ∃ b : ℝ,
    ∀ y : ℋ (X 4), Ev (y ∈ q.A) → K.g.Sym n w.u y 1 (K.val ^ b) := by
  let W := {l : List (Fin 4) // l.length ≤ n}
  have : Finite W := List.finite_length_le _ _
  choose c hc using fun l : List (Fin 4) =>
    Scale.Modt.uniform (f := pds l w.u) (Sat.ev (fun y => y ∈ q.A)) (w.sends.size l le_top)
  obtain ⟨b, hb⟩ := (finite_range (fun l : W => c l)).bddAbove
  refine ⟨b, fun y hy => ⟨(w.sends.smooth y hy).lower le_top, fun l hl _ => ?_⟩⟩
  have hh := hc l y hy
  have hb' : c l ≤ b := hb ⟨⟨l, by exact_mod_cast hl⟩, rfl⟩
  simp only [Pi.one_def, List.map_const', List.prod_replicate, one_pow, mul_one]
  dominance only [hh, hb']

def signal (F : Frame) (r : Burst) [Cur] := act F.leave r.force

namespace Response
variable (w : Response q r false) {g : ℋ Cut}

def answer (F : Frame) [Cur] := act F.leave w.u

theorem answer_supp (F : Frame) [Cur] : tsupport (w.answer F) ⊆ tsupport w.u :=
  act_supp _ _

theorem answer_reg (hF : F.Valid K p) (n : ℕ) : Ev (COn n (w.answer F) q.A) :=
  (hF.smooth.and (w.reg n)).mono fun h => act_reg h.1.2 h.2

/-- The forcing to detect at the terminal time. -/
def echo (F : Frame) [Cur] (g : Cut) : Field :=
  comm p.alignedEqn g (w.answer F)

def noise (F : Frame) [Cur] (g : Cut) : Field :=
  g • act F.leave (forward (eqn p) w.u - r.force)

theorem eqn_answer [c.Ready] (h : D.Valid v) (hF : F.Valid K p) :
    Ev (EqOn (forward p.alignedEqn (w.answer F)) (act F.leave (forward (eqn p) w.u)) q.A) := by
  evt [w.confined, w.answer_reg hF 2, in_D h, hF.intertwine, hF.left, hF.right]
    with hs hw hd hi hl hr
  intro y hy
  by_cases hu : y ∈ tsupport w.u
  · have he : (fun y => F.enter y (w.answer F y)) = w.u := funext fun y => hr y _
    rw [act, ← he, hi y (hd (q.arena (hs ⟨hy, hu⟩))) _ (hw y hy), hl]
  · refine Eq.trans (b := 0) (image_eq_zero_of_notMem_tsupport ?_) ?_
    · exact fun h => hu (w.answer_supp F (fwd_supp _ _ h))
    · exact (image_eq_zero_of_notMem_tsupport
        (fun h => hu (fwd_supp _ _ (act_supp _ _ h)))).symm

/-- After cutoff: echo + the residual noise + launched signal (which
has crossed out of the ticket frame by the same transformation). -/
theorem decomposition [c.Ready] (h : D.Valid v) (hF : F.Valid K p)
    (hr : r.Aimed K q.x q.ξ) (hg : Curtain w g) :
    Ev (forward p.alignedEqn (g • w.answer F) = w.echo F g + (w.noise F g + signal F r)) := by
  have hh : Ev (∀ y, r.force y ≠ 0 → g y = 1) :=
    Ev.forall_imp.mpr fun y hy =>
      (hg.one y (force_spot hr y (hy.mono fun h => subset_closure h))).mono
        fun h => h.self_of_nhds
  evt [w.eqn_answer h hF, hg.area, hh] with he hs hh
  funext y
  have mul : g y • forward p.alignedEqn (w.answer F) y =
      g y • F.leave y (forward (eqn p) w.u y) := by
    by_cases hz : g y = 0
    · simp [hz]
    · rw [he (hs (subset_closure hz))]
      rfl
  have mul' : g y • F.leave y (r.force y) = F.leave y (r.force y) := by
    by_cases hz : r.force y = 0
    · simp [hz]
    · rw [hh _ hz, one_smul]
  simp only [Pi.add_apply, echo, comm, noise, signal, Pi.sub_apply, cut_apply, mul, act, map_sub,
    smul_sub, mul', sub_add_cancel]

theorem sym_act {y : ℋ (X 4)} {L : ℋ (X 4 → EndT)} {u : ℋ Field} {n : ℕ∞} {d}
    (hL : K.g.Sym n L y 1 1) (hu : K.g.Sym n u y 1 d) :
    K.g.Sym n (act L u) y 1 d := by
  simpa only [one_mul] using! (hL.clm rc).eval hu

theorem sym_noise (hF : F.Valid K p) (hr : r.Aimed K q.x q.ξ) (hg : Curtain w g)
    (b : ℝ) (y : ℋ (X 4)) : K.g.Sym ⊤ (w.noise F g) y 1 (K.val ^ b) := by
  refine Gauge.Sym.of_tsupport fun hy => ?_
  have hh : Ev (y ∈ q.A ∧ y ∈ q.S) := by
    unfold noise at hy
    evt [hy, hg.area, hg.safe, (force_spot hr).subset q.home] with hy ha hs hr
    obtain ⟨hg, hw⟩ := cut_supp _ _ hy
    refine ⟨ha hg, ?_⟩
    rcases tsupport_sub (forward (eqn p) w.u) r.force (act_supp _ _ hw) with hu|hu
    · exact hs ⟨hg, fwd_supp _ _ hu⟩
    · exact hr hu
  obtain ⟨x, -, hc⟩ := exists_cv_mem q.compact (hh.mono And.right)
  exact smult (hg.slow y) (sym_act (hF.leave hc) (w.sends.residual y (hh.mono And.left) b))

theorem echo_focus (hg : Curtain w g) (y : ℋ (X 4)) (hy : Ev (y ∈ tsupport (w.echo F g))) :
    Cv y q.z ∧ q.η ≠ 0 := by
  have hh := hy.mono fun h => comm_supp h
  exact hg.edge y (hh.mono fun h => w.answer_supp F h.2.1) (hh.mono And.left)
    (Ev.not_iff.mp (hh.mono fun h => h.2.2))

section
variable [c.Ready] (h : D.Valid v) (hz : q.z ∈ clean j)
  (hF : F.Valid K p) (hg : Curtain w g)
include h hz hF hg

theorem cm_echo (n : ℕ) : Tail.CMod K n (w.echo F g) := by
  obtain ⟨b, hb⟩ := w.poly (n+2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hb
  refine ⟨K.val * K.val ^ b, by dominance, cb_sym (r := K.val ^ b) (fun y => ?_) ?_⟩
  · refine Gauge.Sym.of_tsupport fun hy => ?_
    have hc := (w.echo_focus hg y hy).1
    exact sym_comm ((clean_calm h hz y hc).lower le_top) hg.slow
      (sym_act ((hF.leave hc).lower le_top) (hb y (hc.ev q.zone_nhd)))
  · exact (K.large 0).mono fun h => by positivity

variable (hr : r.Aimed K q.x q.ξ)
include hr

/-- Passing this identity to the functional. The small noise is killed,
as is the operator applied to any sufficiently regular compact packet.
Thus an audible signal cannot fail to produce an audible echo. -/
theorem echo_ring (hn : ¬ K.Negl (D.listen q.a q.b (signal F r))) :
    ¬ K.Negl (D.listen q.a q.b (w.echo F g)) := by
  have hab := fixed (q.start.1.trans q.start.2) q.short
  obtain ⟨e⟩ := ear h hab
  have sig : Note K q.x r (signal F r) := (force_note hr).map (fun _ => hF.leave)
  have hs := sig.cm hr.toFast (height c)
  have he := w.cm_echo h hz hF hg (height c)
  have hd := w.decomposition h hF hr hg
  have cb (b : ℝ) : Ev (CBd (height c) (w.noise F g) (K.val * K.val ^ b)) :=
    cb_sym (fun y => (w.sym_noise hF hr hg b y).lower le_top)
      ((K.large 0).mono fun h => by positivity)
  have nn : K.Negl (e.L (w.noise F g)) := by
    intro b
    obtain ⟨m, hm⟩ := e.cost
    have hle := (e.spec.and (cb (b-m-1))).mono fun h => (h.1 _ _ h.2).2
    dominance only [hle, hm]
  let u : ℋ Field := g • w.answer F
  have hf : Ev (∃ r, CBd (height c) (forward p.alignedEqn u) r) := by
    evt [cm_exists he, cm_exists hs, cb 0, hd] with he hs cb hd
    unfold u
    rw [hd]
    exact ⟨_, he.choose_spec.add (cb.add hs.choose_spec)⟩

  have hsupp : Ev (∀ y ∈ tsupport u, y ∈ j.arena ∧ y 0 ∈ Ioo q.a q.b) := by
    evt [hg.safe, hg.times] with hs ht
    intro y hy
    obtain ⟨hg, hu⟩ := cut_supp _ _ hy
    exact ⟨q.arena (hs ⟨hg, w.answer_supp F hu⟩), ht y hg⟩
  have hz := null_wave h hab e hf (hg.reg _ (w.answer_reg hF _)) hsupp
  intro hn'
  refine hn ((hn'.add nn).neg.congr ?_)
  evt [e.eq he, e.eq hs, hd, hz] with he hs hd hz
  unfold u at hz
  rw [hd, map_add, map_add, he, hs, ← add_assoc] at hz
  exact neg_eq_of_add_eq_zero_right hz

theorem detect (hn : ¬ K.Negl (D.listen q.a q.b (signal F r))) :
    q.η ≠ 0 ∧ ∃ ζ, D.WF q.z ζ ∧ Heard K (w.echo F g) q.z ζ := by
  have hc (y : ℋ (X 4)) (hy : Ev (w.echo F g y ≠ 0)) :=
    w.echo_focus hg y (hy.mono fun h => subset_closure h)
  obtain ⟨-, y, x, ζ, hy, hx, hw, hh⟩ := extract_strong h cv_const cv_const
    (fixed (q.start.1.trans q.start.2) q.short) (w.cm_echo h hz hF hg _)
    (fun y hy => ⟨q.z, interior_subset hz.1, (hc y hy).1,
      by unfold Route.z; rw [q.time]; exact q.stop⟩)
    (w.echo_ring h hz hF hg hr hn)
  obtain rfl := tendsto_nhds_unique hx (hc y hy).1
  exact ⟨(hc y hy).2, ζ, hw, hh⟩

end
end Response

/-! ## Frequency match by coordinate slides

Given an audible terminal test against a response, its negative frequency,
scaled to the launch wavelength, must converge to the terminal covector.
If not, slice the integral into lines in a mismatching coordinate and apply
nonstationary testing.
-/

def slice (i : Fin 4) (x : X 3) (t : ℝ) : X 4 := i.insertNth t x
def unit (i : Fin 4) : X 4 := Pi.single i 1

variable (i : Fin 4)

theorem slice_i (x t) : slice i x t i = t := Fin.insertNth_apply_same ..

theorem slice_line (x) : slice i x = fun t => slice i x 0 + t • unit i := by
  funext t j
  induction j using Fin.succAboveCases i with
  | _ => simp [slice, unit, Fin.succAbove_ne]

theorem slice_cont (x) : Continuous (slice i x) := by rw [slice_line i]; fun_prop

theorem slice_deriv (x t) : deriv (slice i x) t = unit i := by
  rw [slice_line i]
  exact (hasDerivAt_affine ..).deriv

theorem fubini {f : Profile} (hf : Integrable f) :
    (∫ x, f x) = ∫ x, ∫ t, f (slice i x t) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ => (volume : Measure ℝ)) i).symm
  exact (h.integral_comp' f).symm.trans (integral_prod_symm _
    ((h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf))

theorem fubini_negl {S} (hs : IsCompact S) {f : ℋ Profile}
    (hi : Ev (Integrable f)) (hf : Ev (Function.support f ⊆ S))
    (hn : ∀ x : ℋ (X 3), K.Negl (∫ t, f (slice i x t))) :
    K.Negl (∫ y, f y) := by
  let proj : X 4 → X 3 := fun y => y ∘ i.succAbove
  have hc := hs.image (f := proj) (continuous_pi fun _ => continuous_apply _)
  refine (int_negl hc ?_ (fun x _ => hn x)).congr (hi.mono fun h => (fubini i h).symm)
  evt [hf]
  intro x hx
  have hz (t) : f (slice i x t) = 0 :=
    by_contra fun hn => hx ⟨_, hf hn, by funext j; simp [proj, slice]⟩
  simp [hz]

theorem slice_drift (x : ℋ (X 3)) (t : ℋ ℝ) : K.g.Drift ⊤ (slice i x) t 1 1 := by
  conv => arg 3; ext; rw [slice_line i]
  exact (Drift.const _).add (Drift.of_linear
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (unit i)) fun _ => by
      simp only [Pi.one_apply, mul_one]
      exact Dom.const _)

theorem gap_of_ne {x ν : ℋ ℝ} {y} (hx : Cv x y) (hn : ¬ Cv ν y) : K.Lo 0 (x - ν) := by
  have h : ¬ Cv (x - ν) 0 := fun hc => hn (by simpa using hx.sub hc)
  rw [cv_zero_iff, not_not] at h
  dominance only [h]

namespace Response
variable (w : Response q r false) (ht : q.s < q.t) (hz : q.z ∈ clean j)
include ht hz

/-- Any slice of a localized slow test can run the quietness test at a
frequency not asymptotic to the terminal component. In particular the
slice is then nonstationary in the live region above its support: live
inputs must follow the route there, so that the phase derivative in the
test cannot cancel. -/
theorem slide {ν : ℋ ℝ} (hgap : ¬ Cv ν (q.η i)) (x : ℋ (X 3))
    {f : ℋ Profile} (hf : Slow K f) (hs : Spot q.z f) :
    w.R.Slide K q.A w.calm (slice i x) ν (f ∘ slice i x) := by
  have hc (t : ℋ ℝ) (ht : Ev (t ∈ tsupport (f ∘ slice i x))) : Cv (slice i x t) q.z :=
    hs _ (ht.mono fun h => tsupport_comp_subset_preimage _ (slice_cont i x) h)
  have hc' {t : ℋ ℝ} (ht : Ev (t ∈ tsupport (f ∘ slice i x))) :
      Cv (slice i x t 0) q.t := by
    exact q.time q.t ▸ tendsto_pi_nhds.mp (hc t ht) 0
  have hd := slice_drift (K := K) i x
  refine ⟨?_, Ev.forall_imp.mpr (fun t h => (hc t h).ev q.zone_nhd),
    fun t _ => hd t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨|q.z i| + 1, Ev.forall_imp.mpr fun t h => ?_⟩
    have cv : Cv t (q.z i) := by
      simpa only [slice_i] using tendsto_pi_nhds.mp (hc t h) i
    obtain ⟨hl, hr⟩ := abs_lt.mp (lt_add_one |q.z i|)
    exact cv.ev (Icc_mem_nhds hl hr)
  · evt [hf.cb 0] with hf
    exact (continuous_iff_continuousAt.mpr fun y => (hf.cAt y).continuousAt).comp (slice_cont ..)
  · refine ⟨0, fun t _ _ => ?_⟩
    simp only [Real.rpow_zero]
    exact (hf _).comp (hd t).fits_one
  · refine Ev.forall_imp.mpr fun t h => Ev.not_iff.mpr fun hl => ?_
    exact ht.ne (tendsto_nhds_unique (w.follows.live _ hl).1 (hc' h))
  · exact Ev.forall_imp.mpr fun t h =>
      Ev.forall_imp.mpr fun _ hl => w.clear _ hz _ hl (hc t h)
  · intro t s h
    obtain ⟨h, hl⟩ := Ev.and_iff.mp h
    have hh := (w.follows.live _ hl).2 _ (q.sub q.stop) (hc' h)
    have cv := tendsto_pi_nhds.mp hh.snd_nhds i
    simp only [slice_deriv, unit, dotProduct_single, mul_one]
    exact gap_of_ne cv hgap
  · intro t s h j
    have he : Ev (w.R.rad (s, slice i x t) ^ w.R.wt j = 1) := by
      evt [(w.pass.dry rfl).rad, h] with hr h
      rw [hr _ h.2.1.1, Real.one_rpow]
    exact ((hd t).clm (.proj j)).mono (by dominance only [he])

end Response

/-- A terminal burst's negative frequency at launch wavelength. -/
def returned (r s : Burst) [Cur] : X 4 := (r.b / s.b) • (-s.p)

theorem slice_factor [Cur] (s : Burst) (hb : r.b ≠ 0) (x t) (j : IdS) :
    s.force (slice i x t) j =
      Torus.wave (freq s) (slice i x 0) *
        (s.a (slice i x t) j * expi (-(returned r s i * t) / r.b)) := by
  have he : Torus.wave (freq s) (slice i x 0) * expi (-(returned r s i * t) / r.b)
      = Torus.wave (freq s) (slice i x t) := by
    rw [congrFun (slice_line i x) t, Torus.wave_add]
    congr 1
    refine congrArg expi ?_
    simp only [returned, freq, dotProduct_smul, unit, dotProduct_single, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul, mul_one]
    field_simp
  simp only [force, Pi.smul_apply, smul_eq_mul, ← he]
  ring

namespace Response
variable (w : Response q r false) (ht : q.s < q.t) (hz : q.z ∈ clean j)
  (hr : r.Fast K) {ζ : X 4} {s : Burst} (hs : s.Aimed K q.z (-ζ))
include w ht hz hr hs

/-- Applying the slide to individual amplitude components. Factor the
slice modulation into a constant phase times the slide phase. We also prove
integrability so we can reason componentwise. -/
theorem quiet_part (hgap : ¬ Cv (returned r s i) (q.η i))
    (x : ℋ (X 3)) (j : IdS) :
    Ev (Integrable (fun t => s.force (slice i x t) j * w.u (slice i x t) j)) ∧
    K.Negl (∫ t, s.force (slice i x t) j * w.u (slice i x t) j) := by
  let ν : ℋ ℝ := returned r s i
  let γ : ℋ (ℝ → X 4) := slice i x
  let bias : ℋ (ℝ → ℂ) := part s.a j ∘ γ
  have slide : w.R.Slide K q.A w.calm γ ν bias := w.slide i ht hz hgap x
    (f := part s.a j) (fun y => (hs.a y).apply j)
    (Spot.mono hs.pos (.all (by
      intro
      exact closure_mono fun y h he => h (congrFun he j))))
  let f : ℋ (ℝ → Ten ℂ) := fun t => (bias t * expi (-(ν*t) / r.b)) • w.u (γ t)
  have hf : K.Negl (∫ t, f t) := w.sends.quiet [] le_top _ _ _ slide
  obtain ⟨C, hC⟩ := slide.span
  have hi : Ev (Integrable f) := by
    evt [slide.area, slide.bias_continuous, hC, w.reg 0] with ha hb hC hw
    have hf : tsupport f ⊆ tsupport bias :=
      (tsupport_smul_subset_left _ _).trans tsupport_mul_subset_left
    have hc : Continuous f := by
      refine continuous_of_tsupport fun t ht => ?_
      have he : ContinuousAt (fun t => expi (-(ν*t) / r.b)) t := by unfold expi; fun_prop
      exact (hb.continuousAt.mul he).smul
        ((hw _ (ha (hf ht))).continuousAt.comp (slice_cont ..).continuousAt)
    exact hc.integrable_of_hasCompactSupport (isCompact_Icc.of_isClosed_subset
      isClosed_closure (hf.trans hC))
  let z : ℋ ℂ := Torus.wave (freq s) (slice i x 0)
  let π : Ten ℂ →L[ℂ] ℂ := .proj j
  have he : Ev ((fun t => s.force (γ t) j * w.u (γ t) j) = fun t => z * π (f t)) := by
    evt [hr.b] with hb
    funext t
    unfold γ
    rw [slice_factor i s hb.ne', mul_assoc]
    rfl
  have hn : K.Negl (z * π (∫ t, f t)) := by
    have hz : Ev (‖z‖ = 1) := .all (Torus.norm_wave ..)
    exact (show K.Modt z by dominance only [hz]).mul_negl (hf.apply j)
  refine ⟨?_, hn.congr ?_⟩
  · evt [hi, he]
    unfold γ at he
    rw [he]
    exact (π.integrable_comp hi).const_mul _
  · evt [hi, he]
    unfold γ at he
    rw [he, integral_const_mul, π.integral_comp_comm hi]

theorem lock_coord (hn : Audible K s.force w.u) :
    Cv (returned r s i) (q.η i) := by
  by_contra hgap
  obtain ⟨T, hT, hTz, -⟩ := box q.zone_nhd
  refine hn (fubini_negl i hT hn.int ?_ fun x => ?_)
  · evt [(force_spot hs).subset hTz] with hs
    exact fun y hy => hs (subset_closure (fun hy' => hy (by simp [hy'])))
  · have h := w.quiet_part i ht hz hr hs hgap x
    have hi : Ev (∀ j, Integrable (fun t => s.force (slice i x t) j * w.u (slice i x t) j)) :=
      Ev.forall_finite.mpr fun j => (h j).1
    exact (Scale.Negl.fsum fun j => (h j).2).congr
      (hi.mono fun h => (integral_finsetSum Finset.univ (fun j _ => h j)).symm)

end Response

section
variable [c.Ready] (h : D.Valid v)
include h

theorem launch_signal (hF : F.Valid K p) {x ξ : X 4} (hw : D.WF x ξ) {a b : ℝ}
    (ht : x 0 ∈ Ioo a b) (hb : b < a+j.root.L) :
    ∃ r : Burst, r.Aimed K x ξ ∧ ¬ K.Negl (D.listen a b (signal F r)) := by
  obtain ⟨s, hs, hh⟩ := launch h hw
  obtain ⟨r, hr, he⟩ := ((force_note hs).map (fun _ => hF.enter)).burst hs
  refine ⟨r, hr, fun hn => hh a b ht hb (hn.congr ?_)⟩
  evt [hF.left] with hf
  have : signal F r = s.force := by
    rw [signal, he]
    exact funext fun _ => hf _ _
  rw [this]

/-- Propagation along the ordinary route: launch, detect echo,
pull the detection through Green (`hear_through`), lock the frequency
component by component. The wavelengths have not been fixed, so this
determines a positive ray; finish by conicity. -/
theorem direct (ht : q.s < q.t) (hz : q.z ∈ clean j) (hw : D.WF q.x q.ξ) : D.WF q.z q.η := by
  obtain ⟨F, hF⟩ := h.frame
  obtain ⟨r, hr, hn⟩ := launch_signal h hF hw
    (by unfold Route.x; rw [q.time]; exact q.start) q.short
  obtain ⟨w⟩ := q.respond hr false
  obtain ⟨g, hg⟩ := direct_cut w ht
  obtain ⟨hη, ζ, hw, hh⟩ := w.detect h hz hF hg hr hn
  obtain ⟨s, hs, hn⟩ := hear_through h hz hF q.zone_nhd (w.answer_reg hF 2)
    ((hg.slow.cb 2).mono fun h y _ => h.cAt y) (fun y _ => hg.slow y)
    (.all (fun _ => rfl)) hh

  have hl : Cv (returned r s) q.η :=
    tendsto_pi_nhds.mpr fun i => w.lock_coord i ht hz hr.toFast hs hn
  have hc : Cv (-s.p) ζ := by simpa using hs.freq.neg
  have hp := norm_pos_iff.mpr hw.2.1
  have hratio : Cv (r.b / s.b) (‖q.η‖ / ‖ζ‖) := by
    refine (hl.norm.div hc.norm hp.ne').congr' ?_
    show Ev (‖returned r s‖ / ‖-s.p‖ = r.b / s.b)
    evt [hr.b, hs.b, hc.norm.eventually (lt_mem_nhds hp)] with hr hs hc
    rw [returned, norm_smul, Real.norm_of_nonneg (div_pos hr hs).le, mul_div_cancel_right₀ _ hc.ne']
  rw [tendsto_nhds_unique hl (hratio.smul hc)]
  exact wf_scale hw (div_pos (norm_pos_iff.mpr hη) hp)

end

/-! ## Uniform transverse statement -/

open Ray

abbrev Moment := (ℝ × Phase 3) × ℝ

def Step (D : Shade j K p) (U : Set (X 4)) (m : Moment) (σ : ℝ) : Prop :=
  let a := finger j.G σ m.1.1 m.1.2
  let b := path j.G σ m.1.1 m.1.2 m.2
  a.1 ∈ clean j →
    (m.1.1 < m.2 → b.1 ∈ clean j → D.WF a.1 a.2 → D.WF b.1 b.2) ∧
    (m.2 < m.1.1 → Probe K p U a.1 (-a.2) b.1)

variable {σ : ℝ} {U : Set (X 4)} {m : Moment}

theorem Step.scale (h : Step D U m σ) {r : ℝ} (hr : 0 < r) : Step D U m (r*σ) := by
  simp only [Step, path, finger, mul_smul, ← smul_neg] at *
  intro hc
  constructor
  · intro ht hb hw
    apply wf_scale _ hr
    apply (h hc).1 ht hb
    simpa [inv_smul_smul₀ hr.ne'] using wf_scale hw (inv_pos.mpr hr)
  · intro ht u f χ O hu hm ho hc' he hn
    apply (h hc).2 ht u f χ O hu hm ho hc' he
    simpa [inv_smul_smul₀ hr.ne'] using heard_scale hn (inv_pos.mpr hr)

theorem window {t L : ℝ} {I} (hi : I ∈ 𝓝 t) (hL : 0 < L) :
    ∃ a b, t ∈ Ioo a b ∧ b < a+L ∧ Ioo a b ⊆ I := by
  obtain ⟨l, u, ht, hu⟩ := around hL t
  obtain ⟨l', u', ht', hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hi
  refine ⟨_, _, ⟨max_lt ht.1 ht'.1, lt_min ht.2 ht'.2⟩,
    (min_le_left ..).trans_lt (hu.trans_le ?_),
    (Ioo_subset_Ioo (le_max_right ..) (min_le_right ..)).trans hi⟩
  gcongr
  exact le_max_left ..

section
open StableAttractors.Extensions
variable [c.Ready] (h : D.Valid v)
include h

theorem stepping {t : ℝ} {z : Phase 3} (hz : z.2 ≠ 0)
    (ht : Transverse j t z) (hu : U ∈ 𝓝 (event t z)) (hs : σ ≠ 0) :
    ∀ᶠ m in 𝓝 ((t, z), t), Step D U m σ := by
  obtain ⟨S, hS, hSn, hSp⟩ := box (inter_mem ((patch_open h).mem_nhds ht.1) hu)
  let ν := (finger j.G σ t z).2
  have hn : ν ≠ 0 := smul_ne_zero hs (fun he => hz (by
    simpa [Ray.cov] using congrArg X.tail he))
  obtain ⟨d, hd, hdn⟩ := exists_between (norm_pos_iff.mpr hn)
  have hd' : {ξ | d ≤ ‖ξ‖} ∈ 𝓝 ν :=
    (continuousAt_id.norm).preimage_mem_nhds (le_mem_nhds hdn)
  obtain ⟨I, hi, hh⟩ := h.amble hs hz ht (region S d) (prod_mem_nhds hSn hd')

  obtain ⟨a, b, hab, hb, hi'⟩ := window (hi.1.mem_nhds hi.2.2) h.positive
  have hc : Continuous (fun m : Moment => event m.1.1 m.1.2) :=
    continuous_fst.fst.xcons continuous_fst.snd.fst
  filter_upwards [
    continuous_fst.continuousAt.eventually hh,
    hc.continuousAt.eventually (eventually_eventually_nhds.mpr hSn),
    continuous_fst.fst.continuousAt.eventually (isOpen_Ioo.mem_nhds hab),
    continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hab)] with m hh hc ha hb'
  change S ∈ 𝓝 (finger j.G σ m.1.1 m.1.2).1 at hc
  have he : path j.G σ m.1.1 m.1.2 m.1.1 = finger j.G σ m.1.1 m.1.2 := by rw [path, flow_self]
  unfold Step
  rw [← he] at hc ⊢
  dsimp only
  intro hcl
  let q : Route j K p := ⟨path j.G σ m.1.1 m.1.2, fun _ => by simp [path, finger, event], S, hS,
    hSp.trans inter_subset_left, d, hd, I, hi.1, m.1.1, m.2, a, b, ha, hb', hi', hb,
    hcl, hc, hh⟩
  exact ⟨direct (q := q) h, reverse_probe (q := q) h (hSp.trans inter_subset_right)⟩

theorem transverse {t : ℝ} {z : Phase 3} (hz : z.2 ≠ 0)
    (ht : Transverse j t z) (hu : IsOpen U) (hu' : event t z ∈ U) :
    ∀ᶠ szr : (ℝ × Phase 3) × ℝ in 𝓝 ((t, z), t),
    ∀ σ : ℝ, σ ≠ 0 →
      let a := finger j.G σ szr.1.1 szr.1.2
      let b := path j.G σ szr.1.1 szr.1.2 szr.2
      a.1 ∈ clean j →
      (szr.1.1 < szr.2 → b.1 ∈ clean j → D.WF a.1 a.2 → D.WF b.1 b.2) ∧
      (szr.2 < szr.1.1 → Probe K p U a.1 a.2 b.1) := by
  filter_upwards [stepping h hz ht (hu.mem_nhds hu') one_ne_zero,
    stepping h hz ht (hu.mem_nhds hu') (neg_ne_zero.mpr one_ne_zero)] with m hp hn
  have hs {σ : ℝ} (hσ : σ ≠ 0) : Step D U m σ := by
    rcases lt_or_gt_of_ne hσ with h|h
    · simpa using hn.scale (neg_pos.mpr h)
    · simpa using hp.scale h
  dsimp only
  intro σ hσ hc
  refine ⟨(hs hσ hc).1, ?_⟩
  simpa only [path, finger, neg_smul, neg_neg] using (hs (neg_ne_zero.mpr hσ) hc).2

end

/-! ## Axis crossing -/

section
variable [c.Ready] (h : D.Valid v)
include h

private theorem terminal {a b : ℝ} {x : X 4}
    (hs : x 0 ∈ Ioo a b) (hb : b < a+j.root.L)
    {f u : ℋ Field} (hf : Tail.CMod K (workHi c + 500) f) (hp : Spot x f)
    (hr : Rehearsal j.D K a b p (f ∘ p.psi) u) : K.Negl (D.listen a b f) := by
  obtain ⟨s, ha, hs'⟩ := exists_between hs.1
  have ho : Ev (∀ y, y 0 ≤ s → f (p.psi y) = 0) := by
    evt [hp.times ⟨hs', hs.2⟩] with ht
    intro y hy
    by_contra hn
    have hh := (ht _ hn).1
    rw [Play.psi_time] at hh
    exact hh.not_ge hy
  let y : ℋ (Aug.State c) := p.prop true a b (give p f) 0
  have hab := fixed (hs.1.trans hs.2) hb
  have hn : K.Negl (y.norm (workHi c - 1)) :=
    hr.terminal h.toPresented h.fleet (hs.1.trans hs.2) hb.le (h.into_lab hf) ⟨s, ha, ho⟩
  have hy : Test K (workHi c - 1) y :=
    (h.prop workHi_working hf Test.zero hab.short).lower (Nat.sub_le ..)
  obtain ⟨M, hM, hb⟩ := h.bound hab.right

  have hh : Ev (‖D.listen a b f‖ ≤ |M| * y.norm (workHi c - 1)) := by
    have hle : work c ≤ workHi c - 1 := by unfold work workHi; omega
    evt [hb, hy.bd] with hb hy
    have hy' := hy.lower (Nat.cast_le.mpr hle)
    exact (hb y hy'.has).trans
      (mul_le_mul (le_abs_self _) hy'.norm_le ((Aug.level c).norm_nonneg _ _) (abs_nonneg _))
  dominance only [hh, hM, hn]

/-- Use the special ticket through an axis point. A launch on the
approaching path has a rehearsal up to a short time after crossing,
when the path is outside the wedge; hence the terminal reading is negligible,
contradicting the very existence of wave front at launch. -/
theorem crossing {σ t : ℝ} {z : Phase 3} (hs : σ ≠ 0) (hz : z.2 ≠ 0)
    (hi : z.1 = j.D.o) (ht : (finger j.G σ t z).2 0 ≠ 0) :
    ∀ᶠ s in 𝓝[<] t, let a := path j.G σ t z s
      a.1 ∈ clean j → ¬ D.WF a.1 a.2 := by
  obtain ⟨d, hd, hd'⟩ := exists_between (abs_pos.mpr ht)
  let U : Set Finger := {x | d ≤ |x.2 0|}
  have hu : U ∈ 𝓝 (finger j.G σ t z) :=
    ((continuous_apply _).comp continuous_snd).abs.continuousAt.preimage_mem_nhds
      (le_mem_nhds hd')
  let line := path j.G σ t z
  have exit : ∀ᶠ b in 𝓝[>] t, (line b).1 ∉ j.D.wedge :=
    (h.deck.crossing σ t z hi hz ht).2
  obtain ⟨F, hF⟩ := h.frame
  obtain ⟨l, u, hl, hu'⟩ := around h.positive t
  filter_upwards [h.pass hs hz hi ht U hu, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl.1)]

  rintro s ⟨I, hI, his, ticket⟩ (hst : s < t) (hls : l < s)
  dsimp only
  intro hc hw
  obtain ⟨a, ha, hai, hla⟩ := (show ∀ᶠ a in 𝓝[<] s, a < s ∧ a ∈ I ∧ l < a from
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (inter_mem (hI.1.mem_nhds his) (lt_mem_nhds hls)))).exists
  obtain ⟨b, hexit, hb, hbi, hbu⟩ := (exit.and (show ∀ᶠ b in 𝓝[>] t, t < b ∧ b ∈ I ∧ b < u from
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (inter_mem (hI.1.mem_nhds hI.2.2) (gt_mem_nhds hl.2))))).exists
  have hs : s ∈ Ioo a b := ⟨ha, hst.trans hb⟩
  have ht : (line s).1 0 ∈ Ioo a b := by simpa [line, path, finger, event]
  have hb' : b < a+j.root.L := hbu.trans (hu'.trans (by gcongr))
  obtain ⟨r, hr, hn⟩ := launch_signal h hF hw ht hb'
  obtain ⟨R, calm, w, hp, hl, -, -, hc', hw⟩ :=
    ticket hc r false (by simp) hr univ univ_mem
  have hf : Note K (line s).1 r (signal F r) := (force_note hr).map (fun _ => hF.leave)
  refine hn (terminal h ht hb' (hf.cm hr.toFast _) hf.spot
    (through h.soundD hs (hI.2.1.out hai hbi) (interior_subset hc.1).2 hexit
      ⟨d, hd, fun _ h => h⟩ hl (hp.damp rfl) (hc' rfl) hw ?_))

  intro x _
  refine Scale.Negl.zero.congr ?_
  evt [hF.lab, hF.right] with hl hr
  rw [hl, signal, act, hr, sub_self]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mic
