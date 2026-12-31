-- Paper V (rank ≥ 2 per time).
module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Generator
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsFields
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QSecant
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoTensorUpper

/-!
# From approximate profiles to genuine variations

We measure the residuals of candidate variations in classical norms,
then use correction and energy estimates in Sobolev norms.
This is [V] R6, using thin optical pulses to test tidal
readings. We're working with the derivatives of the generator at
one parameter value, but must exhibit pulses usable in a patch
uniform around the base parameter.

Main argument: `Approx.refine_approx`. The candidate data are
periodic and only finitely regular, so first we approximate
by admissible knobs. We do not need precision beyond level
(4,3). Smallness of the constraint residual implies that the
directional constraint corrector only changes this approximation
by a small amount (`reach_low`). Now linear wave energy at level
(4,3) is enough to guarantee that we realize the candidate spacetime
variation with small C² error. It's here that we use a derivative
count adapted to these pulses.

The result needed for R6 is `Steering`. We reduce it to local
approximation tests (`steering_of_packets`). The actual packets
will be constructed in `Pulse`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Extensions
open Correction Torus ER Wave Set _root_.Filter Topology

/-! ## Small errors -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d k : ℕ}

/-- Scale filter for pulses of thickness tending to zero. -/
abbrev thin : Filter ℝ := 𝓝[>] 0

abbrev fadesTo (u : ℝ → X d → E) (x : X d) : Prop :=
  Tendsto (fun z => u z.1 z.2) (thin ×ˢ 𝓝 x) (𝓝 0)

/-- Local uniform convergence to zero through order k. -/
def Faint (k : ℕ) (u : ℝ → X d → E) (x : X d) : Prop :=
  ∀ ⦃r : ℋ ℝ⦄ ⦃y : ℋ (X d)⦄, Follows r thin → Cv y x → CvJet k (u r) y 0 x

namespace Faint
variable {u v : ℝ → X d → E} {x : X d} (h : Faint k u x)
include h

theorem jet (w : List (Fin d)) (hw : w.length ≤ k) : fadesTo (fun r => pds w (u r)) x := by
  refine tendsto_of_follows fun z hz => ?_
  have hh := (h (tendsto_fst.comp hz) (tendsto_snd.comp hz)).cv w (by exact_mod_cast hw)
  rw [show pds w 0 x = (0 : E) from pds_zero _] at hh
  exact hh

theorem val : fadesTo u x := h.jet [] (Nat.zero_le _)

theorem lower {l : ℕ} (hl : l ≤ k) : Faint l u x :=
  fun _ _ hr hx => (h hr hx).lower (by exact_mod_cast hl)

theorem congr (he : ∀ᶠ y in 𝓝 x, ∀ r, u r y = v r y) : Faint k v x := by
  intro r y hr hy
  refine (h hr hy).congr ?_ .rfl
  exact (hy.ev he.eventually_nhds).mono fun he => he.mono fun _ he => (he r).symm

theorem neg : Faint k (-u) x := by
  intro r y hr hy
  simpa only [Pi.zero_apply, neg_zero] using! (h hr hy).neg

theorem add (hv : Faint k v x) : Faint k (u + v) x := by
  intro r y hr hy
  simpa only [Pi.zero_apply, add_zero] using! (h hr hy).add (hv hr hy)

omit h in
theorem zero : Faint k (0 : ℝ → X d → E) x :=
  fun _ _ _ _ => .const cv_const

end Faint

theorem faint_fld [FiniteDimensional ℝ E] {o : X d} {u : ℝ → Fld d k E}
    (h : ∀ x ∈ zone o, Faint k (fun r => (u r).val) x) : Tendsto u thin (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_follows fun r hr => ?_)
  exact hnorm_zone (n := k) (Ev.all (u r).has.per) fun _ _ hx => h _ hx hr

/-! ## Wave energy -/

def Cyclic {B : Type} (u : X 4 → B) : Prop := ∀ t, Per (slice u t)

theorem Cyclic.shift {B : Type} {u : X 4 → B} (h : Cyclic u) (k : Z 3) :
    Function.Periodic u (X.cons 0 (step k)) := by
  intro y
  rw [← X.cons_tail y, ← X.cons_add, add_zero]
  exact h _ _ k

theorem Cyclic.pds {u : X 4 → E} (h : Cyclic u) (w : List (Fin 4)) : Cyclic (pds w u) := by
  intro t x k
  have he := (h.shift k).pds w (X.cons t x)
  rw [← X.cons_add, add_zero] at he
  exact he

section Wave
variable {u : X 4 → T} {a : LinearEq IdS}

private theorem wave_slots (a : Coeff IdS) (u : X 4 → T) (x) :
    a.lhs u x = pds [0, 0] u x - a.rhs (slots u (pd 0 u) x) := by
  rw [Coeff.rhs_slots]; rfl

theorem Cyclic.wave (ha : Cyclic a) (hu : Cyclic u) : Cyclic (fun x => (a x).lhs u x) := by
  intro t x k
  have hj : slice (slots u (pd 0 u)) t (x + step k) = slice (slots u (pd 0 u)) t x := by
    funext i
    rw [slice, slice, Slot.slots_pds, Slot.slots_pds]
    exact congrFun (hu.pds _ t x k) _
  simp only [slice, wave_slots]
  exact congrArg₂ (· - ·) (hu.pds _ t x k) (congrArg₂ Coeff.rhs (ha t x k) hj)

end Wave

section Recovery

private theorem rhs_cont : Continuous (Function.uncurry (Coeff.rhs (ι := IdS))) := by
  unfold Function.uncurry Coeff.rhs Coeff.p Coeff.lower Coeff.low Slot.lower
    WP.rhs WP.c WP.d Slot.hess
  fun_prop

private theorem rhs_zero (a : Coeff IdS) : a.rhs 0 = 0 := by
  funext i
  simp [Coeff.rhs, WP.rhs, Slot.hess, Coeff.lower, Slot.lower]

variable {u : ℋ (X 4 → T)} {x : ℋ (X 4)}

private theorem horizontal (m : ℕ) (hx : Ev (CAt m u x))
    {b : ℋ ℝ} (hs : Ev (Bd (m+2:ℕ) (slice u (x 0)) b)) (hb : Cv b 0)
    (w : List (Fin 3)) (hw : w.length ≤ m) :
    Cv (pds (w.map Fin.succ) u x) 0 := by
  have h := hb.const_mul (embedCost 3 m (m+2:ℕ))
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  change Ev (‖pds _ u x‖ ≤ _ * b)
  evt [hx, hs]
  have he := gt_embed_add (k := m) le_rfl
  have ht := (hs.embed he).bound w hw x.tail
  rw [pds_slice, X.cons_tail] at ht
  · exact ht
  rw [X.cons_tail]
  exact hx.lower (by exact_mod_cast hw)

/-- Vanishing of slice energy + equation give vanishing to second order. -/
private theorem recover {y : X 4} {a : LinearEq IdS}
    (hx : Cv x y) (hr : Ev (CAt 2 u x)) (ha : ContinuousAt a y)
    (hw : Cv ((a x).lhs u x) 0)
    (hh : Ev (YHas 4 (ydata u (x 0)))) (hb : Cv (ynorm 4 (ydata u (x 0))) 0) :
    CvJet 2 u x 0 y := by
  have lo := horizontal 2 hr (hh.mono fun h => ⟨h.1, le_max_left ..⟩) hb
  have hi := horizontal 1 (hr.mono fun h => h.pd 0 (by decide))
    (hh.mono fun h => ⟨h.2, le_max_right ..⟩) hb
  have hv : Cv (u x) 0 := lo [] (by decide)
  have hd (i) : Cv (pd i u x) 0 :=
    Fin.cases (hi [] (by decide)) (fun j => lo [j] (by simp)) i
  have dd (i : Fin 3) (j) : Cv (pds [i.succ, j] u x) 0 :=
    Fin.cases (hi [i] (by simp)) (fun l => lo [i, l] (by simp)) j
  have slot : Cv (slots u (pd 0 u) x) 0 := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simp_rw [Slot.slots_pds]
    rcases i with ⟨(_|i)|⟨i, j⟩, l⟩
    · exact tendsto_pi_nhds.mp hv l
    · exact tendsto_pi_nhds.mp (hd i) l
    · exact tendsto_pi_nhds.mp (dd i j) l
  refine ⟨fun n hn => hr.mono fun h => h.lower hn, contDiffAt_const, fun w hl => ?_⟩
  rw [show pds w 0 y = (0 : T) from pds_zero _]
  rcases w with _|⟨i, _|⟨j, _|w⟩⟩
  · exact hv
  · exact hd i
  · cases i using Fin.cases with
    | succ i => exact dd i j
    | zero =>
      cases j using Fin.cases with
      | succ j => exact (dd j 0).congr_ev (hr.mono fun h => pd_comm _ _ h)
      | zero =>
        have h := hw.add ((rhs_cont.tendsto _).comp ((hx.post ha).prodMk_nhds slot))
        rw [Function.uncurry_apply_pair, rhs_zero, add_zero] at h
        refine h.congr fun _ => ?_
        simp only [Function.comp_apply, Function.uncurry_apply_pair, wave_slots, sub_add_cancel]
  · have := Nat.cast_le (α := ℕ∞) (n := 2) |>.mp hl
    simp at this

end Recovery

variable {o : X 3} {a b t : ℝ}

def Tube (o : X 3) (I : Set ℝ) : Set (X 4) :=
  slab I ∩ X.tail ⁻¹' zone o

structure Regular (u : X 4 → T) (I : Set ℝ) : Prop where
  cyclic : Cyclic u
  reg : COn 5 u (slab I)

theorem Regular.trace {u : X 4 → T} (h : Regular u (Icc a b)) (hab : a < b) (ht : t ∈ Icc a b) :
    YHas 4 (ydata u t) :=
  (yPath_ydata hab (by decide) (h.reg.lower (by decide)) (fun t _ => h.cyclic t)).has _ ht

private theorem forcing_small {f : ℝ → X 4 → T}
    (hc : ∀ r, Cyclic (f r)) (hf : ∀ y ∈ Tube o (Icc a b), Faint 3 f y)
    {r : ℋ ℝ} (hr : Follows r thin) {δ : ℝ} (hd : 0 < δ) :
    Ev (∀ t ∈ Icc a b, hnorm 3 (slice (f r) t) ≤ δ) := by
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
  obtain ⟨s, hs, ht⟩ := exists_cv_mem isCompact_Icc ht
  refine Cv.ev (hnorm_zone (o := o) (n := 3) (Ev.all (hc r t)) ?_) (ge_mem_nhds hd)
  intro x y hy hx
  have hj : CvJet 3 (X.cons t) x (X.cons s) y :=
    (((CvJet.const ht).prodMk (.id hx)).smooth X.contDiff_cons.contDiffAt : _)
  have hu := hf (X.cons s y) ⟨hs, by simpa using hy⟩ hr hj.val
  exact hu.comp hj

/-- Small forcing and small Cauchy data yield local uniform smallness in C². -/
private theorem energy {u f : ℝ → X 4 → T} {L : LinearEq IdS}
    (ht : t ∈ Icc a b)
    (hl : Cyclic L) (hlr : COn 5 L (slab (Icc a b)))
    (hg : ∀ x ∈ slab (Icc a b), (L x).p.Good)
    (hu : ∀ r, Regular (u r) (Icc a b))
    (hc : ∀ r, Cyclic (f r))
    (hf : ∀ y ∈ Tube o (Icc a b), Faint 3 f y)
    (hw : ∀ r x, x ∈ slab (Icc a b) → (L x).lhs (u r) x = f r x)
    (hi : Tendsto (fun r => ynorm 4 (ydata (u r) t)) thin (𝓝 0)) :
    ∀ y ∈ Tube o (Ioo a b), Faint 2 u y := by
  rintro y ⟨⟨ya, yb⟩, hy⟩ r x hr hx
  have hab := ya.trans yb
  have ht' : Ev (x 0 ∈ Icc a b) :=
    (hx.post ((continuous_apply 0).continuousAt)).ev (Icc_mem_nhds ya yb)
  refine recover hx (ht'.mono fun h => ((hu r).reg x h).lower (by decide))
    (hlr y ⟨ya.le, yb.le⟩).continuousAt ?_ (ht'.mono fun h => (hu r).trace hab h) ?_
  · exact (hf y ⟨⟨ya.le, yb.le⟩, hy⟩ hr hx).val.congr_ev
      (ht'.mono fun h => (hw r x h).symm)

  obtain ⟨C, -, est⟩ := LinearEq.classical_energy ℝ L hab (n := 4)
    (by decide) hlr (fun t _ => hl t) hg
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ => h.trans_le (ynorm_nonneg ..),
    fun ε hε => ?_⟩
  obtain ⟨δ, hd, hδ⟩ := exists_pos_mul_lt hε C
  have small := (((hi.comp hr).add_const δ).const_mul C).eventually
    (gt_mem_nhds (by simpa using hδ))
  change Ev (ynorm 4 (ydata (u r) (x 0)) < ε)
  evt [small, ht', forcing_small hc hf hr hd] with hs ht' hforce
  refine (est (hu r).reg (fun t _ => (hu r).cyclic t) ?_ hforce t ht (x 0) ht').trans_lt hs
  exact fun _ h => sub_eq_iff_eq_add'.mp (hw _ _ h)

/-! ## Realizing sufficiently localized variations by knobs -/

variable {n : ℕ} {U : Set (X 3)}

/-- Approximate at higher Sobolev regularity while preserving symmetry and localization.
Use a fixed periodic cutoff and a projection onto symmetric matrices. -/
private theorem raise {m : ℕ} (hm : m ≤ n)
    (u : Fk m M) (hs : ∀ x, (u x).Symm)
    {K : Set (X 3)} (hK : IsCompact K)
    (hz : ∀ x ∈ K, u.val =ᶠ[𝓝 x] 0) {ε : ℝ} (he : 0 < ε) :
    ∃ v : Fk n M, dist (lower hm v) u < ε ∧ (∀ x, (v x).Symm) ∧ ∀ x ∈ K, v x = 0 := by
  have hp := u.has.per.tsupport
  have h : tsupport u.val ⊆ (orbit K)ᶜ := by
    rintro x hx ⟨k, hk⟩
    exact notMem_tsupport_iff_eventuallyEq.mpr (hz _ hk) (Eq.mpr (hp x k) hx)
  obtain ⟨f, pf, cf, _, sf, hf⟩ := exists_per_cutoff hp (isClosed_tsupport _)
    ((per_orbit K).comp Not) (isClosed_orbit hK).isOpen_compl h
  let L (n) : Fk n M →L[ℝ] Fk n M :=
    (Fld.bilin (gt_embed n) (.lsmul ℝ ℝ) ⟨f, has_of_smooth _ pf cf⟩) ∘L Fld.map Mat.mirror
  have val n u x : L n u x = f x • Mat.mirror (u x) := by
    simp only [L, ContinuousLinearMap.comp_apply, Fld.val_bilin]
    rfl
  have lu : L m u = u := by
    refine Fld.ext fun x => ?_
    rw [val, Mat.mirror_eq (hs x)]
    by_cases hx : u x = 0
    · simp [hx]
    rw [hf x (subset_closure hx), one_smul]
  obtain ⟨δ, hd, he⟩ := Metric.continuousAt_iff.mp
    ((L m).continuous.continuousAt (x := u)) ε he
  obtain ⟨g, pg, cg, hg⟩ := u.has.exists_smooth_sub_le (half_pos hd)
  let v : Fk n M := ⟨g, has_of_smooth _ pg cg⟩
  refine ⟨L n v, ?_, fun x => ?_, fun x hx => ?_⟩
  · have hd' : dist (lower hm v) u < δ := by
      rw [dist_comm, dist_eq_norm_sub]
      exact hg.le.trans_lt (half_lt_self hd)
    rw [show lower hm (L n v) = L m (lower hm v) from Fld.ext fun x => by
      rw [val_lower, val, val, val_lower]]
    simpa only [lu] using he hd'
  · rw [val]
    exact (Mat.mirror_symm _).smul _
  · have hf0 : f x = 0 := by_contra fun hn => sf (subset_closure hn) (subset_orbit _ hx)
    rw [val, hf0, zero_smul]

def Localized (v : Correction.Pair 1) (U : Set (X 3)) : Prop :=
  v ∈ symmetric 1 ∧ ∀ x ∈ closure U, ∀ᶠ y in 𝓝 x, atX y v = 0

private theorem reach_knobs (n : ℕ) {v : ℝ → Correction.Pair 1}
    (hl : ∀ᶠ r in thin, Localized (v r) U) (hU : Bornology.IsBounded U) :
    ∃ q : ℝ → Knob n U, Tendsto (fun r => base (q r).val - v r) thin (𝓝 0) := by
  have h : ∀ᶠ r in thin, ∃ q : Knob n U, ‖base q.val - v r‖ ≤ r := by
    filter_upwards [hl, self_mem_nhdsWithin] with r hr hp
    obtain ⟨d, hd, sd, zd⟩ := raise (by omega : 2 ≤ n+2) (v r).1
      (fun x => (hr.1 x).1) hU.isCompact_closure
      (fun x hx => (hr.2 x hx).mono fun _ h => congrArg Prod.fst h) hp
    obtain ⟨e, he, se, ze⟩ := raise (by omega : 1 ≤ n+1) (v r).2
      (fun x => (hr.1 x).2) hU.isCompact_closure
      (fun x hx => (hr.2 x hx).mono fun _ h => congrArg Prod.snd h) hp
    refine ⟨⟨(d, e), mem_knob.mpr
      ⟨fun x => ⟨sd x, se x⟩, fun x hx => Prod.ext (zd x hx) (ze x hx)⟩⟩, ?_⟩
    rw [dist_eq_norm_sub] at hd he
    exact max_le hd.le he.le
  obtain ⟨q, hq⟩ := h.choice
  exact ⟨q, squeeze_zero_norm' hq (tendsto_id'.mpr nhdsWithin_le_nhds)⟩

variable {Λ : ℝ} {p : Knob n U}

private theorem reach_low (A : Generator Λ t n U) (hp : p ∈ A.dom)
    {v : ℝ → Correction.Pair 1} (hl : ∀ᶠ r in thin, Localized (v r) U) (hU : Bornology.IsBounded U)
    (hv : Tendsto (fun r => linearize Λ (A.low p) (v r)) thin (𝓝 0)) :
    ∃ q : ℝ → Knob n U,
      Tendsto (fun r => fderiv ℝ A.low p (q r) - v r) thin (𝓝 0) := by
  obtain ⟨q, hq⟩ := reach_knobs n hl hU
  have ht : Tendsto (fun r => linearize Λ (A.low p) (base (q r).val)) thin (𝓝 0) := by
    have h := (((linearize Λ (A.low p)).continuous.tendsto _).comp hq).add hv
    simpa only [Function.comp_apply, map_sub, sub_add_cancel, map_zero, add_zero] using h
  obtain ⟨B, hB⟩ := (A.working p hp).bound
  have hc := ht.norm.const_mul B
  rw [norm_zero, mul_zero] at hc
  have hd : Tendsto (fun r => fderiv ℝ A.low p (q r) - base (q r).val) thin (𝓝 0) :=
    squeeze_zero_norm (fun r => hB (q r)) hc
  exact ⟨q, by simpa only [sub_add_sub_cancel, add_zero] using hd.add hq⟩

/-! ## Local approximation predicates

The residual hypotheses are local, to ease periodization. The three
setters stand for pointwise coefficients of (1) lower order constraint
terms, (2) placement, and (3) velocity.
-/

structure Setters where
  react : Fiber →L[ℝ] HK.Y
  ini : M →L[ℝ] T
  vel : Fiber →L[ℝ] T

def settings (Λ : ℝ) (z : Fiber) : Setters :=
  ⟨fderiv ℝ (Function.uncurry (HK.N Λ)) z,
    fderiv ℝ place z.1, fderiv ℝ speed z⟩

abbrev Duo := M × M
abbrev PairFn := X 3 → Duo

abbrev parts (v : PairFn) : CData (X 3) :=
  (fun x => (v x).1, fun x => (v x).2)

def traceJet (v : PairFn) (x : X 3) : Fiber := HK.valJet (parts v) x

def test (c : X 3 → Setters) (v : PairFn) (x : X 3) : HK.Y :=
  HK.L (parts v) x + (c x).react (traceJet v x)

def setV (c : X 3 → Setters) (v : PairFn) (x : X 3) : T :=
  (c x).vel (traceJet v x)

def setX (c : X 3 → Setters) (v : PairFn) (x : X 3) : T :=
  (c x).ini (v x).1

def symmetricVal (d : Duo) : Prop := d.1.Symm ∧ d.2.Symm

/-- Local slice test: approximate linearized constraints, and Cauchy compatibility. -/
structure SliceOK (t : ℝ) (c : X 3 → Setters)
    (v : ℝ → PairFn) (u : ℝ → X 4 → T) (x : X 3) : Prop where
  reg : ∀ r, CAt 4 (v r) x
  symm : ∀ r, symmetricVal (v r x)
  residual : Faint 2 (fun r => test c (v r)) x
  position : ∀ r, setX c (v r) x = slice (u r) t x
  velocity : Faint 3 (fun r => setV c (v r) - slice (pd 0 (u r)) t) x

/-- Local spacetime test: approximate linearized reduced equations. -/
structure WaveOK (a : LinearEq IdS) (u : ℝ → X 4 → T) (y : X 4) : Prop where
  reg : ∀ r, CAt 5 (u r) y
  residual : Faint 3 (fun r x => (a x).lhs (u r) x) y

section Local
variable {x : X 3} {y : X 4} {c : X 3 → Setters} {a : LinearEq IdS}
  {v w : ℝ → PairFn} {u u' : ℝ → X 4 → T}

theorem WaveOK.congr (h : WaveOK a u y) (he : ∀ᶠ z in 𝓝 y, ∀ r, u r z = u' r z) :
    WaveOK a u' y :=
  ⟨fun r => (h.reg r).congr_of_eventuallyEq (he.mono fun _ hz => (hz r).symm),
    h.residual.congr (he.eventually_nhds.mono fun _ h r =>
      Coeff.lhs_congr _ (h.mono fun _ h => h r))⟩

theorem WaveOK.zero : WaveOK a 0 y :=
  ⟨fun _ => contDiffAt_const, Faint.zero.congr (by simp [Coeff.lhs_zero])⟩

theorem traceJet_congr {d e : PairFn} (h : d =ᶠ[𝓝 x] e) :
    traceJet d x = traceJet e x :=
  HK.valJet_congr (h.mono fun _ => congrArg Prod.fst) (h.mono fun _ => congrArg Prod.snd)

theorem test_congr {d e : PairFn} (h : d =ᶠ[𝓝 x] e) :
    test c d x = test c e x := by
  unfold test
  rw [traceJet_congr h]
  exact congrArg (· + _) (HK.L_congr
    (h.mono fun _ => congrArg Prod.fst) (h.mono fun _ => congrArg Prod.snd))

theorem SliceOK.congr (h : SliceOK t c v u x)
    (hv : ∀ᶠ z in 𝓝 x, ∀ r, v r z = w r z)
    (hu : ∀ᶠ z in 𝓝 (X.cons t x), ∀ r, u r z = u' r z) :
    SliceOK t c w u' x := by
  refine ⟨fun r => (h.reg r).congr_of_eventuallyEq (hv.mono fun _ hz => (hz r).symm),
    fun r => (hv.self_of_nhds r) ▸ h.symm r,
    h.residual.congr (hv.eventually_nhds.mono fun _ hz r =>
      test_congr (hz.mono fun _ h => h r)), fun r => ?_, h.velocity.congr ?_⟩
  · simpa only [setX, slice, hv.self_of_nhds, hu.self_of_nhds] using h.position r
  · filter_upwards [hv.eventually_nhds,
      (cAt_cons (k := 1) t x).continuousAt.eventually hu.eventually_nhds] with z hz hy r
    have ev : v r =ᶠ[𝓝 z] w r := hz.mono fun _ h => h r
    have eu : u r =ᶠ[𝓝 (X.cons t z)] u' r := hy.mono fun _ h => h r
    simp only [Pi.sub_apply, setV, slice, traceJet_congr ev, pd_congr _ eu]

theorem traceJet_zero : traceJet 0 x = 0 := HK.valJet_zero _

theorem test_zero : test c 0 x = 0 := by
  rw [test, traceJet_zero, (c x).react.map_zero, add_zero]
  exact HK.L_zero _

theorem SliceOK.zero : SliceOK t c 0 0 x := by
  refine ⟨fun _ => contDiffAt_const,
    fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    Faint.zero.congr (by simp [test_zero]), fun _ => (c x).ini.map_zero, Faint.zero.congr ?_⟩
  refine Eventually.of_forall fun y r => ?_
  change 0 = (c y).vel (traceJet 0 y) - pd 0 (fun _ => (0 : T)) (X.cons t y)
  rw [traceJet_zero, (c y).vel.map_zero, pd_const, sub_zero]

end Local

namespace Generator
variable (A : Generator Λ t n U)

abbrev buttons (p : Knob n U) : X 3 → Setters :=
  settings Λ ∘ (valJet (A.low p))

abbrev eqWave (p : Knob n U) : LinearEq IdS :=
  (A.out p).linear Λ

theorem cyclic (p : Knob n U) : Cyclic (A.eqWave p) := ((A.out p).per_linear Λ).xslice

abbrev prep (p : Knob n U) := fderiv ℝ prepare (A.low p)

end Generator

/-! ## Refinement -/

private theorem has_reg [FiniteDimensional ℝ E] {u : X d → E}
    (hp : Per u) (hu : ContDiff ℝ k u) : Torus.Has k u :=
  has_nat_iff.mpr ⟨hp, (COn.hOn (fun _ _ => hu.contDiffAt)
    (isCompact_closedBall ..)).mono Metric.ball_subset_closedBall⟩

/-- A candidate family of variations `v` (of encoded data) and `u` (of the metric).
The local hypotheses are tested on `zone o`, which covers the torus. -/
structure Approx (A : Generator Λ t n U) (p : Knob n U) (o : X 3) (a b : ℝ)
    (v : ℝ → PairFn) (u : ℝ → X 4 → T) : Prop where
  bounded : Bornology.IsBounded U
  mem : p ∈ A.dom
  initial : t ∈ Ioo a b
  sub : Icc a b ⊆ A.I
  per : ∀ r, Per (v r)
  baseOK : ∀ x ∈ zone o, SliceOK t (A.buttons p) v u x
  localized : ∀ᶠ r in thin, ∀ x ∈ closure U, v r =ᶠ[𝓝 x] 0
  cyclic : ∀ r, Cyclic (u r)
  good : ∀ y ∈ Tube o (Icc a b), WaveOK (A.eqWave p) u y

namespace Approx
variable {A : Generator Λ t n U} {v : ℝ → PairFn} {u : ℝ → X 4 → T}
  (h : Approx A p o a b v u)
include h

theorem regular (r) : Regular (u r) (Icc a b) := by
  refine ⟨h.cyclic r, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := zone_shift o x.tail
  refine reg_period ((h.cyclic r).shift k) ((h.good _ ⟨?_, ?_⟩).reg r)
  · simpa [slab] using hx
  · simpa using hk

theorem time : t ∈ Icc a b := Ioo_subset_Icc_self h.initial

theorem has_trace (r) : YHas 4 (ydata (u r) t) :=
  (h.regular r).trace (h.initial.1.trans h.initial.2) h.time

theorem reg_v (r) : ContDiff ℝ 4 (v r) :=
  reg_zone (h.per r) fun _ hx => (h.baseOK _ hx).reg r

/-- Wrapped data at the refinement level. -/
private def input (h : Approx A p o a b v u) (r : ℝ) : Correction.Pair 1 :=
  (⟨_, has_reg (k := 4) ((h.per r).comp Prod.fst) (h.reg_v r).fst⟩,
   ⟨_, has_reg (k := 3) ((h.per r).comp Prod.snd) ((h.reg_v r).snd.of_le (by decide))⟩)

private def target (h : Approx A p o a b v u) (r : ℝ) : YFld 4 T :=
  (⟨_, (h.has_trace r).1⟩, ⟨_, (h.has_trace r).2⟩)

private theorem reach :
    ∃ q : ℝ → Knob n U, Tendsto
      (fun r => fderiv ℝ A.low p (q r) - h.input r) thin (𝓝 0) := by
  refine reach_low A h.mem (h.localized.mono fun r hr => ⟨fun x => ?_, hr⟩) h.bounded ?_
  · change symmetricVal (v r x)
    obtain ⟨k, hk⟩ := zone_shift o x
    rw [← h.per r x k]
    exact (h.baseOK _ hk).symm r
  · apply faint_fld (o := o) (k := 2)
    simp_rw [val_linearize Λ (A.low_good h.mem).safe]
    exact fun x hx => (h.baseOK x hx).residual

/-- The low approximation yields the desired Cauchy data to small error. -/
private theorem deliver :
    ∃ q : ℝ → Knob n U, Tendsto
      (fun r => A.prep p (fderiv ℝ A.low p (q r)) - h.target r) thin (𝓝 0) := by
  have close : Tendsto (fun r => A.prep p (h.input r) - h.target r) thin (𝓝 0) := by
    let w := fun r => A.prep p (h.input r)
    have d r := (preparation (A.low_good h.mem)).deriv (h.input r)
    have position r : (w r).1 = (h.target r).1 := by
      refine Fld.ext fun x => ?_
      obtain ⟨k, hk⟩ := zone_shift o x
      rw [← (w r).1.has.per x k, ← (h.target r).1.has.per x k]
      exact (d r _).1.trans ((h.baseOK _ hk).position r)
    have velocity r : (w r).2.val = setV (A.buttons p) (v r) := funext fun x => (d r x).2
    change Tendsto (fun r => ((w r).1 - (h.target r).1, (w r).2 - (h.target r).2)) _ _
    simp_rw [position, sub_self]
    refine tendsto_const_nhds.prodMk_nhds (faint_fld (k := 3) (o := o) ?_)
    simp_rw [Fld.val_sub, velocity]
    exact fun x hx => (h.baseOK x hx).velocity
  obtain ⟨q, hq⟩ := h.reach
  have lim := (((A.prep p).continuous.tendsto _).comp hq).add close
  refine ⟨q, ?_⟩
  simpa only [Function.comp_apply, (A.prep p).map_sub, sub_add_sub_cancel,
    (A.prep p).map_zero, add_zero] using lim

/-- Refine approximate variations in a slab to genuine variations,
with local C² errors vanishing. -/
theorem refine_approx :
    ∃ q : ℝ → Knob n U, ∀ y ∈ Tube o (Ioo a b),
      Faint 2 (fun r => (A.vary p (q r)).val - u r) y := by
  obtain ⟨q, hq⟩ := h.deliver
  have ha y (hy : y ∈ slab (Icc a b)) := (A.ready p h.mem y (h.sub hy)).temp
  have rr r y : CAt 5 (A.vary p (q r)) y :=
    (A.vary p (q r)).reg.contDiffAt.of_le (by decide)
  have hw r := (h.regular r).reg
  refine ⟨q, energy h.time (A.cyclic p)
    (fun y hy => ((A.out p).reg_linear Λ y (ha y hy)).lower (by decide))
    (fun y hy => (ha y hy).wpOf_good)
    (fun r => ⟨fun t => ((A.vary p (q r)).has.per.xslice t).sub (h.cyclic r t),
      fun y hy => (rr r y).sub (hw r y hy)⟩)
    (f := fun r x => -(A.eqWave p x).lhs (u r) x)
    (fun r t => ((A.cyclic p).wave (h.cyclic r) t).neg)
    (fun y hy => (h.good y hy).residual.neg) ?_ ?_⟩
  · intro r y hy
    rw [Coeff.lhs_sub _ ((rr r y).lower (by decide)) ((hw r y hy).lower (by decide))]
    have ew := A.vary_wave h.mem (q r) y (h.sub hy)
    rw [show Coeff.lhs _ _ y = 0 from sub_eq_zero.mpr ew, zero_sub]
  · refine (tendsto_zero_iff_norm_tendsto_zero.mp hq).congr fun r => ?_
    have e : ydata ((A.vary p (q r)).val - u r) t =
        (A.prep p (fderiv ℝ A.low p (q r)) - h.target r).val := by
      change _ = (fderiv ℝ prepare _ _).val - (h.target r).val
      rw [← A.vary_seam h.mem]
      exact Prod.ext rfl (funext fun x =>
        pd_sub 0 ((rr r _).diff (by decide)) ((hw r (X.cons t x) h.time).diff (by decide)))
    rw [e]
    rfl

end Approx

/-! ## Target statement about optical pulses

This is what the rank argument needs from geometric optics. Only
the plus phase is used for targeting; the back phase is needed
to meet the initial data, and is harmless along observation paths.
We index variations by a real thickness tending to zero.
-/

/-- Monotonicity properties furnished by a future-increasing
optical function. -/
structure Rising (g : X 4 → Mat 4) (f : X 4 → ℝ) (y : X 4) : Prop where
  diff : DifferentiableAt ℝ f y
  light : ∀ v, Lightlike (g y) dtCov v → 0 ≤ fderiv ℝ f y v
  time : ∀ v, Timelike (g y) dtCov v → 0 < fderiv ℝ f y v

/-- Second derivative symbol at the plus wavefront. -/
def symbol (f : X 4 → ℝ) (a : X 4 → T) (s : ℝ) (y : X 4) (i j : Fin 4) :=
  if f y = s then (pd i f y * pd j f y) • a y else 0

structure Beam where
  plus : X 4 → ℝ
  back : X 4 → ℝ
  amplitude : X 4 → T

structure Beam.Clear (B : Beam) (g : X 4 → Mat 4) (y : X 4) : Prop where
  up : Rising g B.plus y
  down : Rising g (fun z => -B.back z) y

/-- Asymptotics of the pulse targeted at s. -/
structure Beam.Flash (B : Beam) (s : ℝ) (u : ℝ → X 4 → T) (y : X 4) : Prop where
  faint : Faint 1 u y
  limit : B.back y ≠ s → ∀ i j, Tendsto (fun r => pds [i, j] (u r) y)
    thin (𝓝 (symbol B.plus B.amplitude s y i j))

structure Signal (A : Generator Λ t n U) (p : Knob n U) (W : Set (X 4)) (B : Beam) : Prop where
  clear : ∀ y ∈ W, B.Clear (A.out p).g y
  send : ∀ s > 0, ∃ q : ℝ → Knob n U, ∀ y ∈ W,
    B.Flash s (fun r => A.vary p (q r)) y

lemma Signal.mono {A : Generator Λ t n U} {p : Knob n U} {B : Beam} {V W : Set (X 4)}
    (h : Signal A p W B) (sub : V ⊆ W) : Signal A p V B := by
  refine ⟨fun y hy => h.clear y (sub hy), fun s hs => ?_⟩
  obtain ⟨q, hq⟩ := h.send s hs
  exact ⟨q, fun y hy => hq y (sub hy)⟩

/-- Independence on the kernel of the phase differential,
witnessed by two quadratic-form evaluations. -/
def Polar (f : X 4 → ℝ) (a a' : X 4 → T) (y : X 4) : Prop :=
  let A := Mat.bil (unpack (a y))
  let A' := Mat.bil (unpack (a' y))
  ∃ b c, fderiv ℝ f y b = 0 ∧ fderiv ℝ f y c = 0 ∧
    A b b * A' c c - A c c * A' b b ≠ 0

structure Stereo (A : Generator Λ t n U) (p : Knob n U) (W : Set (X 4)) (B B' : Beam) :
    Prop where
  left : Signal A p W B
  right : Signal A p W B'
  plus : B'.plus = B.plus
  back : B'.back = B.back
  polar : ∀ y ∈ W, Polar B.plus B.amplitude B'.amplitude y

def Steering (A : Generator Λ t n U) (c : X 3 → ℝ) (x : X 3) : Prop :=
  ∃ W ∈ 𝓝 (X.cons t x), ∀ᶠ p in 𝓝 0, ∃ B B', Stereo A p W B B' ∧
    ∀ y, X.cons t y ∈ W → B.plus (X.cons t y) = c y ∧ B.back (X.cons t y) = c y

/-! ## How to prove steering

It suffices to exhibit periodic packets (indexed first by target s then by thickness r),
solving approximately on the zone. There are extra observation conditions near x.
-/

structure Packet extends Beam where
  v : ℝ → ℝ → PairFn
  u : ℝ → ℝ → X 4 → T
  per (s r : ℝ) : Per (v s r)
  cyclic (s r : ℝ) : Cyclic (u s r)

structure Launch (U : Set (X 3)) (t : ℝ) (f : X 3 → Setters) (P : Packet) (y : X 3) : Prop where
  ok : ∀ s, SliceOK t f (P.v s) (P.u s) y
  off : y ∈ closure U → ∀ s r, 0 < r → r < s → P.v s r =ᶠ[𝓝 y] 0

def Airborne (a : LinearEq IdS) (P : Packet) (z : X 4) : Prop :=
  ∀ s, WaveOK a (P.u s) z

structure Sight (t : ℝ) (c : X 3 → ℝ) (g : X 4 → Mat 4) (P : Packet) (z : X 4) : Prop where
  clear : P.toBeam.Clear g z
  flash : ∀ s, P.toBeam.Flash s (P.u s) z
  phases : z 0 = t → P.plus z = c z.tail ∧ P.back z = c z.tail

private theorem realize {g : X 4 → Mat 4} {P : Packet} {c : X 3 → ℝ} {z : X 4}
    (hs : Sight t c g P z) {s : ℝ} {f : ℝ → Shape}
    (hr : ∀ r, CAt 5 (P.u s r) z)
    (h : Faint 2 (fun r => (f r).val - P.u s r) z) :
    P.toBeam.Flash s (fun r => f r) z := by
  have h1 : Faint 1 (fun r => (f r).val) z :=
    ((h.lower (show 1 ≤ _ by decide)).add ((hs.flash s).faint)).congr
      (Eventually.of_forall fun _ _ => sub_add_cancel ..)
  refine ⟨h1, fun ne i j => ?_⟩
  have hh := ((h.jet [i, j] (by simp)).comp (tendsto_id.prodMk tendsto_const_nhds)).add
    ((hs.flash s).limit ne i j)
  rw [zero_add] at hh
  refine hh.congr fun r => ?_
  have hu := (hr r).lower (by decide : (2:ℕ∞) ≤ 5)
  have hf : CAt 2 (f r).val z := (f r).reg.contDiffAt.of_le (by decide)
  exact (pds_add [i, j] (hf.sub hu) hu).symm.trans (by simp)

open Metric

/-- Produce true variations on a uniform observation neighborhood,
given packets with the correct asymptotics along a slice. -/
theorem steering_of_packets {A : Generator Λ t n U} {c : X 3 → ℝ} {x : X 3}
    (hx : x ∈ ball o 3) (hU : U ⊆ ball o 3)
    (P : Knob n U → Packet)
    (slice : ∀ y ∈ zone o, ∀ᶠ z in 𝓝 (0, y), Launch U t (A.buttons z.1) (P z.1) z.2)
    (air : ∀ y ∈ zone o, ∀ᶠ z in 𝓝 (0, X.cons t y), Airborne (A.eqWave z.1) (P z.1) z.2)
    (view : ∀ᶠ z in 𝓝 (0, X.cons t x), Sight t c (A.out z.1).g (P z.1) z.2) :
    ∃ W ∈ 𝓝 (X.cons t x), ∀ᶠ p in 𝓝 0, Signal A p W (P p).toBeam ∧
      ∀ y, X.cons t y ∈ W → (P p).plus (X.cons t y) = c y ∧ (P p).back (X.cons t y) = c y := by
  have sub := closure_minimal (hU.trans (small_zone o)) (compact_zone o).isClosed
  have base : ∀ᶠ p in 𝓝 0, ∀ y ∈ zone o, Launch U t (A.buttons p) (P p) y :=
    (compact_zone o).eventually_forall_of_forall_eventually slice
  have slab : ∀ᶠ z in 𝓝 (0, t), ∀ y ∈ zone o, Airborne (A.eqWave z.1) (P z.1) (X.cons z.2 y) := by
    apply (compact_zone o).eventually_forall_of_forall_eventually
    have j : Continuous (fun z : (Knob n U × ℝ) × X 3 => (z.1.1, X.cons z.1.2 z.2)) :=
      continuous_fst.fst.prodMk (X.continuous_cons.comp (continuous_fst.snd.prodMk continuous_snd))
    exact fun y hy => (j.tendsto ((0, t), y)).eventually (air y hy)
  obtain ⟨D, hD, J, hJ, slab⟩ := mem_nhds_prod_iff.mp slab
  obtain ⟨a, b, -, ht, hj⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem hJ A.nhds)
  have ht : t ∈ Ioo a b := by simpa [← mem_interior_iff_mem_nhds] using ht
  have tube : Tube o (Ioo a b) ∈ 𝓝 (X.cons t x) :=
    inter_mem (((continuous_apply 0).tendsto _) (isOpen_Ioo.mem_nhds ht))
      ((X.continuous_tail.tendsto _) (by
        rw [X.tail_cons]; exact mem_of_superset (isOpen_ball.mem_nhds hx) (small_zone _)))
  obtain ⟨D', hD', V, hV, look⟩ := mem_nhds_prod_iff.mp view
  refine ⟨_, inter_mem hV tube, ?_⟩
  filter_upwards [base, hD, hD', A.open_dom.mem_nhds A.zero] with p base pd pd' hp
  have watch y (hy : y ∈ V) := @look (p, y) ⟨pd', hy⟩
  refine ⟨⟨fun y hy => (watch _ hy.1).clear, ?_⟩, fun _ hy => by
    simpa using (watch _ hy.1).phases rfl⟩
  intro s hs
  have h : Approx A p o a b ((P p).v s) ((P p).u s) := by
    refine ⟨isBounded_ball.subset hU, hp, ht, hj.trans inter_subset_right, (P p).per s,
      fun y hy => (base y hy).ok s, ?_, (P p).cyclic s, ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hs] with r hr x hx
      exact (base x (sub hx)).off hx s r hr.1 hr.2
    · intro y hy
      rw [← X.cons_tail y]
      exact @slab (p, y 0) ⟨pd, (hj hy.1).1⟩ _ hy.2 s
  obtain ⟨q, hq⟩ := h.refine_approx
  exact ⟨q, fun y hy => realize (watch y hy.1)
    (h.good y ⟨Ioo_subset_Icc_self hy.2.1, hy.2.2⟩).reg (hq y hy.2)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control
