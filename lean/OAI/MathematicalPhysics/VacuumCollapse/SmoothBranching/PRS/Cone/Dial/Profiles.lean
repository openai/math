module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Loc
public import Mathlib.Topology.UnitInterval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Ops
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SystemAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds

/-!
# The adiabatic splice and its profiles

For the stop construction of PRS VI.C:

* Tools for decay and cutoffs at the ends of the cylinder.
* Assembling the attempted solutions from panels drawn along a path,
  and the resulting limit profiles in window coordinates.
* Vacuum defect estimates via the profiles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Dial

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions

/-!
## Tails of cylinder fields

Lower (small-radius) and upper ends, used in the ancient surgery.
`Fades` just asks for pointwise-size decay to zero. We upgrade to
asymptotic decay in higher norms via Ascoli when we have regularity to spare.
-/

section

open Cyl _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff FastInstances

inductive End
| low | high

variable {x : V 4}

namespace End

def turn (d : End) {α} [Neg α] (a : α) : α := match d with
  | low => -a
  | high => a

/-- A logarithmic coordinate increasing toward the end. -/
def coord (d : End) (x : V 4) : ℝ := d.turn (ell x)

/-- Filter of tails. (At zero the logarithm takes a junk value,
but that point drops out once the tail is deep enough.) -/
def tail (d : End) : Filter (V 4) := comap d.coord atTop

def ints : End → Filter ℤ
  | low => atBot
  | high => atTop

instance neBot_ints (d : End) : d.ints.NeBot := by
  cases d <;> unfold ints <;> infer_instance

variable (d : End)

theorem smooth_coord (hx : x ≠ 0) {k : ℕ∞ω} :
    ContDiffAt ℝ k d.coord x := by
  cases d
  · exact (contDiffAt_ell hx).neg
  · exact contDiffAt_ell hx

theorem tendsto_coord : Tendsto d.coord d.tail atTop :=
  tendsto_comap

theorem deep (a : ℝ) : ∀ᶠ y in d.tail, a ≤ d.coord y :=
  d.tendsto_coord.eventually (eventually_ge_atTop a)

theorem deeper (a : ℝ) : ∀ᶠ y in d.tail, a < d.coord y :=
  d.tendsto_coord.eventually (eventually_gt_atTop a)

theorem tail_ne : ∀ᶠ y in d.tail, y ≠ 0 := by
  filter_upwards [d.deeper (d.coord 0)] with y hy
  rintro rfl
  exact hy.false

variable {d} {P : V 4 → Prop}

theorem beyond (h : ∀ᶠ y in d.tail, P y) :
    ∃ a, ∀ ⦃x⦄, a ≤ d.coord x → P x := by
  obtain ⟨a, -, ha⟩ := (atTop_basis.comap d.coord).eventually_iff.mp h
  exact ⟨a, ha⟩

theorem locally (h : ∀ᶠ y in d.tail, P y) : ∀ᶠ y in d.tail, ∀ᶠ z in 𝓝 y, P z := by
  obtain ⟨a, ha⟩ := beyond h
  filter_upwards [d.deeper a, d.tail_ne] with y hy h0
  have hc := (d.smooth_coord (k := 0) h0).continuousAt
  filter_upwards [hc.eventually (le_mem_nhds hy)] with z hz
  exact ha hz

variable (d)

theorem tendsto_turn : Tendsto d.turn d.ints atTop := by
  cases d
  · exact tendsto_neg_atBot_atTop
  · exact tendsto_id

theorem tends_shift : Tendsto (fun i => shift (d.turn i)) d.ints atTop :=
  (tendsto_intCast_atTop_atTop.comp d.tendsto_turn).atTop_mul_const
    (Real.log_pos (by norm_num) : 0 < Real.log 2)

theorem coord_dy (hx : x ≠ 0) (i : ℤ) :
    d.coord (dy i x) = d.coord x + shift (d.turn i) := by
  cases d <;> simp only [coord, turn, ell_dy hx, shift_neg, neg_add]

theorem out (hx : x ≠ 0) : Tendsto (fun i => dy i x) d.ints d.tail := by
  apply tendsto_comap_iff.mpr
  simp only [Function.comp_def, d.coord_dy hx]
  exact tendsto_const_nhds.add_atTop d.tends_shift

theorem translate (i : ℤ) : Tendsto (dy i) d.tail d.tail := by
  apply tendsto_comap_iff.mpr
  refine (d.tendsto_coord.atTop_add (tendsto_const_nhds (x := shift (d.turn i)))).congr' ?_
  exact d.tail_ne.mono fun x hx => (d.coord_dy hx i).symm

theorem int_mul {p : ℤ} (hp : 0 < p) :
    Tendsto (fun i => i * p) d.ints d.ints := by
  have hp' : 1 ≤ p := by omega
  cases d
  · refine tendsto_atBot_mono' _ ?_ tendsto_id
    exact (eventually_le_atBot 0).mono fun i hi =>
      (mul_le_mul_of_nonpos_left hp' hi).trans_eq (mul_one i)
  · refine tendsto_atTop_mono' _ ?_ tendsto_id
    exact (eventually_ge_atTop 0).mono fun i hi => le_mul_of_one_le_right hi hp'

theorem far {P : ℤ → Prop} (h : ∀ᶠ i in d.ints, P i) :
    ∃ a : ℝ, ∀ ⦃i⦄, a ≤ (d.turn i : ℤ) → P i := by
  cases d
  · obtain ⟨a, ha⟩ := eventually_atBot.mp h
    refine ⟨(-a : ℤ), fun i hi => ha i ?_⟩
    exact neg_le_neg_iff.mp (Int.cast_le.mp hi)
  · obtain ⟨a, ha⟩ := eventually_atTop.mp h
    exact ⟨a, fun i hi => ha i (Int.cast_le.mp hi)⟩

theorem by_band {p : ℤ} (hp : 0 < p)
    (h : ∀ᶠ i in d.ints, ∀ x ∈ band 0 (shift p), P (dy (i * p) x)) :
    ∀ᶠ x in d.tail, P x := by
  obtain ⟨a, ha⟩ := d.far h
  filter_upwards [d.deep (shift p + a * shift p), d.tail_ne] with x hx h0
  obtain ⟨m, hm⟩ := exists_dy_mem_band h0 0 hp
  rw [zero_add] at hm
  have he : dy (-m * p) (dy (m * p) x) = x := by rw [neg_mul, dy_neg_dy]
  rw [← he]
  refine ha ?_ _ hm
  rw [← he, d.coord_dy hm.1] at hx
  have hle : d.coord (dy (m * p) x) ≤ shift p := by
    cases d
    · exact (neg_nonpos.mpr hm.2.1).trans (shift_pos hp).le
    · exact hm.2.2
  have hmul : d.turn (-m * p) = d.turn (-m) * p := by cases d <;> simp [turn]
  rw [hmul, shift_mul] at hx
  apply le_of_mul_le_mul_right _ (shift_pos hp)
  exact (add_le_add_iff_left (shift p)).mp (hx.trans (add_le_add_left hle _))

end End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : V 4 → E} {k l : ℕ} {r : ℝ} {d : End}

/-- Shorthand for finite cylinder jet norm. -/
abbrev Cb (k : ℕ) (f : V 4 → E) : Prop := (cdGauge k).mem f

namespace Cb

theorem ball (hf : Cb k f) : CdBall k f ((cdGauge k).norm f) :=
  (cdGauge_valid k).self hf

theorem lower (hf : Cb k f) (hl : l ≤ k) : Cb l f :=
  ⟨_, hf.ball.lower hl⟩

theorem cd (hf : Cb k f) : IsCd k f := hf.ball.isCd

theorem origin (hf : Cb k f) : f 0 = 0 := hf.cd.at_zero

protected theorem zero : Cb k (0 : V 4 → E) := ⟨_, (cdGauge_valid k).zero⟩

theorem add (hf : Cb k f) (hg : Cb k g) : Cb k (f + g) :=
  (cdGauge_valid k).add_mem hf hg

theorem sub (hf : Cb k f) (hg : Cb k g) : Cb k (f - g) :=
  ⟨_, (cdGauge_valid k).sub hf.ball hg.ball⟩

theorem smul {w : V 4 → ℝ} (hw : Cb k w) (hf : Cb k f) : Cb k (w • f) :=
  ⟨_, hw.ball.smul hf.ball⟩

protected theorem recenter (hf : Cb k f) (i : ℤ) : Cb k (recenter i f) :=
  ⟨_, hf.ball.recenter i⟩

end Cb

/-- Decay at an end. -/
def Fades (d : End) (f : V 4 → E) : Prop := Tendsto f d.tail (𝓝 0)

omit [NormedSpace ℝ E] in
theorem Fades.congr (hf : Fades d f) (h : f =ᶠ[d.tail] g) : Fades d g :=
  Tendsto.congr' h hf

omit [NormedSpace ℝ E] in
theorem Fades.add (hf : Fades d f) (hg : Fades d g) : Fades d (f + g) := by
  simpa only [Fades, add_zero] using! Tendsto.add hf hg

protected theorem Fades.recenter (hf : Fades d f) (i : ℤ) : Fades d (recenter i f) :=
  Tendsto.comp (g := f) hf (d.translate i)

theorem Fades.at (hf : Fades d f) (hx : x ≠ 0) :
    Tendsto (fun i => recenter i f x) d.ints (𝓝 0) :=
  Tendsto.comp (g := f) hf (d.out hx)

theorem Fades.pointwise (hf : Fades d f) (h0 : f 0 = 0) :
    Tendsto (fun i => recenter i f) d.ints (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun x => ?_
  by_cases hx : x = 0
  · simp only [hx, recenter_apply, dy_of_zero, h0, Pi.zero_apply]
    exact tendsto_const_nhds
  · exact hf.at hx

theorem Fades.jets [FiniteDimensional ℝ E] (hf : Fades d f) (hc : Cb (k+1) f) :
    TendsCOn k d.ints (fun i => recenter i f) 0 X :=
  cd_ascoli (hf.pointwise hc.origin) (.of_forall hc.ball.recenter)

theorem tail_cnorm {p : ℤ} (hp : 0 < p)
    (h : TendsCOn k d.ints (fun i => recenter (i * p) f) 0 X) (hr : 0 < r) :
    ∀ᶠ x in d.tail, cnorm k f x ≤ r := by
  apply d.by_band hp
  simp only [← cnorm_recenter]
  apply (isCompact_band ..).eventually_all
  intro x hx
  exact (tendsto_cnorm hx.1 tendsto_snd ((h x hx.1).reindex tendsto_fst)).eventually_le_const
    (by rwa [cnorm_zero_fun])

omit [NormedSpace ℝ E] in
theorem fades_iff :
    Fades d f ↔ ∀ ε > 0, ∀ᶠ x in d.tail, ‖f x‖ ≤ ε := by
  constructor
  · intro h ε hε
    exact (Tendsto.norm h).eventually_le_const (by rwa [norm_zero])
  · intro h
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h _ (half_pos hε)] with x hx
    rw [dist_zero_right]
    exact hx.trans_lt (half_lt_self hε)

omit [NormedSpace ℝ E] in
theorem fades_of_approx
    (h : ∀ ε > 0, ∃ g, g =ᶠ[d.tail] 0 ∧ ∀ x, ‖f x - g x‖ ≤ ε) : Fades d f := by
  apply fades_iff.mpr
  intro ε hε
  obtain ⟨g, hg, ha⟩ := h ε hε
  filter_upwards [hg] with x hx
  simpa only [hx, Pi.zero_apply, sub_zero] using ha x

theorem fades_of_jets {p : ℤ} (hp : 0 < p)
    (h : TendsCOn k d.ints (fun i => recenter (i * p) f) 0 X) :
    Fades d f :=
  fades_iff.mpr fun _ hε => (tail_cnorm hp h hε).mono fun x hx =>
    (norm_le_cnorm k f x).trans hx

theorem Fades.tail_cnorm' [FiniteDimensional ℝ E] (hf : Fades d f) (hc : Cb (k+1) f)
    (hr : 0 < r) :
    ∀ᶠ x in d.tail, cnorm k f x ≤ r :=
  tail_cnorm (k := k) (p := 1) one_pos (by simpa only [mul_one] using hf.jets hc) hr

/-! ## Cutoffs -/

theorem cb_of_tails (hf : IsCd k f)
    (h : ∀ d : End, ∃ c, ∀ᶠ x in d.tail, cnorm k f x ≤ c) : Cb k f := by
  obtain ⟨a, ha⟩ := h .low
  obtain ⟨b, hb⟩ := h .high
  obtain ⟨s, hs⟩ := End.beyond ha
  obtain ⟨t, ht⟩ := End.beyond hb
  obtain ⟨c, hc⟩ := hf.bdd_cnorm (isCompact_band (-s) t) (fun h => h.1 rfl)
  refine ⟨max c (max a b), hf, le_max_of_le_left hc.1, ?_⟩
  intro x hx
  rcases le_total (ell x) (-s) with h | h
  · exact le_max_of_le_right (le_max_of_le_left (hs (le_neg.mp h)))
  rcases le_total t (ell x) with h' | h'
  · exact le_max_of_le_right (le_max_of_le_right (ht h'))
  exact le_max_of_le_left (hc.2 x ⟨hx, h, h'⟩)

theorem cb_const_ends (hf : IsCd k f)
    (h : ∀ d : End, ∃ a, f =ᶠ[d.tail] fun _ => a) : Cb k f := by
  apply cb_of_tails hf
  intro d
  obtain ⟨a, ha⟩ := h d
  refine ⟨‖a‖, ?_⟩
  filter_upwards [End.locally ha] with x hx
  rw [cnorm_congr hx]
  exact (jnorm_const k a (dir x)).le

theorem cb_const (a : E) : Cb k (puncture fun _ => a) :=
  cb_const_ends (isCd_puncture (fun _ _ => contDiffAt_const))
    fun d => ⟨a, d.tail_ne.mono (fun _ hx => puncture_eq _ hx)⟩

/-- Smooth cutoff switching from 0 to 1 toward `d`. -/
theorem switch (d : End) {s t : ℝ} (h : s < t) :
    ∃ ψ : V 4 → ℝ, (∀ k, Cb k ψ) ∧
      (∀ ⦃x⦄, d.coord x ≤ s → ψ x = 0) ∧
      (∀ ⦃x⦄, x ≠ 0 → t ≤ d.coord x → ψ x = 1) := by
  let ψ := puncture fun x => Real.smoothTransition ((d.coord x - s) / (t - s))
  have h0 {x} (hx : d.coord x ≤ s) : ψ x = 0 := by
    by_cases hz : x = 0
    · rw [hz]; exact puncture_at_zero _
    rw [show ψ x = _ from puncture_eq _ hz]
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) (sub_nonneg.mpr h.le))
  have h1 {x} (hz : x ≠ 0) (hx : t ≤ d.coord x) : ψ x = 1 := by
    rw [show ψ x = _ from puncture_eq _ hz]
    exact Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr h)).mpr
      (sub_le_sub_right hx s))
  refine ⟨ψ, fun k => cb_const_ends (isCd_puncture ?_) ?_, @h0, @h1⟩
  · intro x hx
    refine ContDiffAt.comp x Real.smoothTransition.contDiff.contDiffAt ?_
    exact ((d.smooth_coord hx).sub contDiffAt_const).div_const _
  · intro d'
    by_cases he : d = d'
    · subst d'
      exact ⟨1, (d.tail_ne.and (d.deep t)).mono fun _ hx => h1 hx.1 hx.2⟩
    · refine ⟨0, (d'.deep (-s)).mono fun x hx => h0 ?_⟩
      suffices d.coord x = -d'.coord x by rw [this]; exact neg_le.mp hx
      cases d <;> cases d' <;>
        simp_all only [End.coord, End.turn, neg_neg, ne_eq, not_true_eq_false]

/-- Localized estimate; `f` needn't be good outside the cutoff. -/
theorem cut_ball {ψ : V 4 → ℝ} {C : ℝ} (hψ : CdBall k ψ C)
    (hr : 0 ≤ r)
    (h : ∀ x, x ≠ 0 →
      ψ =ᶠ[𝓝 x] 0 ∨ (ContDiffAt ℝ k f x ∧ cnorm k f x ≤ r)) :
    CdBall k (ψ • f) (2 ^ k * C * r) := by
  have h2 : 0 ≤ (2 : ℝ) ^ k := by positivity
  have hC := mul_nonneg h2 hψ.nonneg
  have hn := mul_nonneg hC hr
  have good {x} (hx : x ≠ 0) :
      ContDiffAt ℝ k (ψ • f) x ∧ cnorm k (ψ • f) x ≤ 2 ^ k * C * r := by
    rcases h x hx with he | ⟨hc, hl⟩
    · have he' : ψ • f =ᶠ[𝓝 x] 0 := by
        filter_upwards [he] with y hy
        rw [Pi.smul_apply', hy, Pi.zero_apply, zero_smul]
        rfl
      rw [cnorm_congr he', cnorm_zero_fun]
      exact ⟨contDiffAt_const.congr_of_eventuallyEq he', hn⟩
    · refine ⟨(hψ.isCd.contDiffAt hx).smul hc, ?_⟩
      have hu : ContDiffAt ℝ k (fun y => f (rad x • y)) (dir x) := by
        have hc' : ContDiffAt ℝ k f (rad x • dir x) := by rwa [rad_smul_dir]
        have hk : ContDiffAt ℝ k (fun _ => rad x) (dir x) := contDiffAt_const
        exact hc'.comp _ (hk.smul contDiffAt_id)
      exact (jnorm_smul (hψ.isCd.unit hx) hu).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (hψ.bound hx) h2) hl (jnorm_nonneg ..) hC)
  have hz : (ψ • f) 0 = 0 := by rw [Pi.smul_apply', hψ.isCd.at_zero, zero_smul]
  exact ⟨⟨hz, fun hx => (good hx).1⟩, hn, fun hx => (good hx).2⟩

theorem gap {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ > 0, C * δ ≤ ε :=
  have h : 0 < C + 1 := by positivity
  ⟨ε / (C + 1), by positivity, by
    rw [mul_div_assoc', div_le_iff₀ h, mul_comm C]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le⟩

variable [FiniteDimensional ℝ E]

private theorem tail_slice (hf : Fades d f) (hc : Cb (k+1) f) (hr : 0 < r) :
    ∃ ψ : V 4 → ℝ, (∀ m, Cb m ψ) ∧ (∀ᶠ x in d.tail, ψ x = 1) ∧ CdBall k (ψ • f) r := by
  obtain ⟨ψ, hψ, h0, h1⟩ := switch d zero_lt_one
  obtain ⟨C, hC : CdBall _ _ _⟩ := hψ k
  obtain ⟨δ, hδ, hle⟩ := gap (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^k) hC.nonneg) hr
  obtain ⟨a, ha⟩ := End.beyond (hf.tail_cnorm' hc hδ)
  obtain ⟨i, hi⟩ := (d.tends_shift.eventually (eventually_ge_atTop a)).exists
  refine ⟨recenter (-i) ψ, fun m => (hψ m).recenter _, ?_,
    (cut_ball (hC.recenter _) hδ.le ?_).mono hle⟩
  · have hh : ∀ᶠ x in d.tail, ψ x = 1 :=
      (d.tail_ne.and (d.deep 1)).mono fun x hx => h1 hx.1 hx.2
    exact (d.translate (-i)).eventually hh
  · intro x hx
    by_cases hx' : a ≤ d.coord x
    · exact Or.inr ⟨(hc.lower (Nat.le_succ k)).cd.contDiffAt hx, ha hx'⟩
    left
    have hu := (d.smooth_coord (k := 0) hx).continuousAt
    filter_upwards [hu.eventually (ge_mem_nhds (lt_of_not_ge hx')), eventually_ne_nhds hx]
      with y hy hy0
    refine h0 ?_
    have e : d.turn (-i) = - d.turn i := by cases d <;> rfl
    rw [d.coord_dy hy0, e, shift_neg]
    exact sub_nonpos.mpr (hy.trans hi)

/-- Tail-preserving regularization from ordinary regularization. -/
theorem approximate (hf : Fades d f) (hc : Cb (k+1) f)
    (h : ∀ r > 0, ∃ g, Cb l g ∧ CdBall k (g - f) r) (hr : 0 < r) :
    ∃ g, Cb l g ∧ g =ᶠ[d.tail] 0 ∧ CdBall k (g - f) r := by
  obtain ⟨ψ, hψ, htail, hball⟩ := tail_slice hf hc (half_pos hr)
  obtain ⟨C, hC : CdBall _ _ _⟩ := hψ k
  have hn : 0 ≤ 1 + 2 ^ k * C := add_nonneg zero_le_one (mul_nonneg (by positivity) hC.nonneg)
  obtain ⟨δ, hδ, hle⟩ := gap hn (half_pos hr)
  obtain ⟨g, hg, hb⟩ := h δ hδ
  refine ⟨g - ψ • g, hg.sub ((hψ l).smul hg), ?_, ?_⟩
  · filter_upwards [htail] with x hx
    rw [Pi.sub_apply, Pi.smul_apply', hx, one_smul, sub_self, Pi.zero_apply]
  · have e : g - ψ • g - f = ((g - f) - ψ • (g - f)) - ψ • f := by rw [smul_sub]; abel
    rw [e]
    refine (cdGauge_valid k).mono ((cdGauge_valid k).sub
      ((cdGauge_valid k).sub hb (hC.smul hb)) hball) ?_
    linarith only [hle]

/-- Smoothly approximate in a global jet gauge, while arranging an
*exact* zero tail. -/
theorem regularize [DilationAPI] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : V 4 → F} (hf : Fades d f) (hc : Cb (k+4) f) (l : ℕ) (hr : 0 < r) :
    ∃ g, Cb l g ∧ g =ᶠ[d.tail] 0 ∧ CdBall k (g - f) r := by
  refine approximate hf (hc.lower (by omega)) (fun ε hε => ?_) hr
  let t : ℝ := k+3
  have ht : (k:ℝ) + (4:ℕ)/2 < t := by unfold t; norm_num
  obtain ⟨s, hs⟩ := loc_mem_of_cd hc
    (show t+1 ≤ ((k+4 : ℕ):ℝ) from by unfold t; push_cast; linarith)
  obtain ⟨C, -, hb⟩ := trimLoc_bound (E := F) (n := 4) t
  obtain ⟨D, -, hd⟩ := loc_cd_bound (E := F) ht
  have hlim : Tendsto (fun B : ℝ => D * (C * (B ^ (t-(t+1)) * s))) atTop (𝓝 0) := by
    simp only [show t-(t+1) = -1 by ring, Real.rpow_neg_one]
    simpa only [zero_mul, mul_zero] using
      ((tendsto_inv_atTop_zero.mul_const s).const_mul C).const_mul D
  obtain ⟨B, hB, hle⟩ := ((eventually_gt_atTop 0).and
    (hlim.eventually (ge_mem_nhds hε))).exists
  refine ⟨trimLoc B f, ?_, ?_⟩
  · obtain ⟨_, -, h⟩ := trimLoc_bound (E := F) (n := 4) (max (t+1) (l+3))
    apply cd_mem_of_loc ((h hB hs).1 (le_max_left ..)).mem
    exact lt_max_of_lt_right (by norm_num)
  · rw [← neg_sub]
    exact (cdGauge_valid k).neg ((hd ((hb hB hs).2 (lt_add_one t).le)).mono hle)

end

/-!
## Pasting the ancient path

The adiabatic part of PRS VI.C. A path `W` of periodic fields;
a cap `C` joining a (possibly constant) far-left profile `F` to the
path at 1; and an old remainder `e` on the right. We make an evolving
cylinder field from these data. It converges in fixed windows to the old
`W 0 + e`, and we describe all profiles in moving windows.

First we turn `W` into one long panel (`panel`). No smooth variation
in the path coordinate is needed. We run a slow schedule in the index
of the scales in the cylinder partition of unity. This also ensures
an *exact* left end for the panel. A second index controls how far to
the left the cap is set, in `splice`.
-/

section

open Cyl _root_.Filter _root_.Set
open scoped Topology FastInstances _root_.ContDiff

variable {ι : Type*} {l : Filter ι} {a : unitInterval}

def step (j : ℕ) (i : ℤ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (-(i : ℝ) / (j + 1))

variable {n : ι → ℕ}

theorem step_one {j : ℕ} {i : ℤ} (hi : i ≤ -((j:ℤ) + 1)) : step j i = 1 := by
  apply projIcc_eq_one.mpr
  apply (one_le_div (by positivity)).mpr
  exact_mod_cast le_neg.mp hi

theorem step_zero (j : ℕ) : step j 0 = 0 := by
  apply projIcc_eq_zero.mpr; simp

theorem step_dist (hn : Tendsto n l atTop) (i : ι → ℤ) (k : ℤ) :
    Tendsto (fun z => dist (step (n z) (i z + k)) (step (n z) (i z))) l (𝓝 0) := by
  have den : Tendsto (fun z => (n z:ℝ) + 1) l atTop :=
    (tendsto_natCast_atTop_atTop.comp hn).atTop_add tendsto_const_nhds
  refine squeeze_zero (fun _ => dist_nonneg) ?_
    ((tendsto_const_nhds (x := |(k:ℝ)|)).div_atTop den)
  intro z
  rw [Subtype.dist_eq, Real.dist_eq]
  apply (abs_projIcc_sub_projIcc _).trans
  rw [← sub_div, Int.cast_add, abs_div, abs_of_pos (by positivity : 0 < (n z:ℝ)+1)]
  rw [neg_add, add_sub_cancel_left, abs_neg]

theorem step_add (hn : Tendsto n l atTop) {i : ι → ℤ}
    (h : Tendsto (fun z => step (n z) (i z)) l (𝓝 a)) (k : ℤ) :
    Tendsto (fun z => step (n z) (i z + k)) l (𝓝 a) :=
  (tendsto_iff_of_dist (step_dist hn i k)).mpr h

theorem step_fixed (hn : Tendsto n l atTop) (k : ℤ) :
    Tendsto (fun z => step (n z) k) l (𝓝 0) := by
  simpa only [zero_add] using step_add hn (i := fun _ => 0) (a := 0)
    (by simp only [step_zero]; exact tendsto_const_nhds) k

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : unitInterval → V 4 → E} {p k : ℕ}

/-- For motion along the path, sample the fields with a one-step dyadic
schedule (not jumping in periods). -/
def panel (W : unitInterval → V 4 → E) (j : ℕ) : V 4 → E :=
  putSpots (fun i => spot i (W (step j i)))

theorem shift_order : StrictMono shift := fun _ _ h =>
  mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) (Real.log_pos (by norm_num : (1:ℝ) < 2))

theorem panel_low (j : ℕ) (h0 : W 1 0 = 0) :
    panel W j =ᶠ[End.low.tail] W 1 := by
  let N : ℤ := -((j:ℤ) + 1)
  filter_upwards [End.low.tail_ne, End.low.deep (-(shift (-6) + shift N))] with x hx hd
  unfold panel
  refine Eq.trans ?_ (congrFun (putSpots_spot h0) x)
  rw [putSpots_finsum, putSpots_finsum]
  apply finsum_congr
  intro i
  rw [putSpot_spot, putSpot_spot]
  by_cases h : spotMask (dy (-i) x) = 0
  · simp only [h, sq, mul_zero, zero_smul]
  · have hb := (support_spotMask h).2.1
    rw [ell_dy hx, shift_neg i] at hb
    have he : ell x ≤ shift (-6) + shift N := neg_le_neg_iff.mp hd
    have hi : i ≤ N := shift_order.le_iff_le.mp (by linarith only [hb, he])
    rw [step_one hi]

/-- Periodic path through uniformly bounded fields. -/
structure Ribbon (k p : ℕ) (W : unitInterval → V 4 → E) : Prop where
  pos : 0 < p
  echo : ∀ a, Echo p (W a)
  balls : ∃ r, ∀ a, CdBall k (W a) r
  cont : Continuous W

abbrev jump (p : ℕ) (i : ℤ) : (V 4 → E) →ₗ[ℝ] (V 4 → E) := recenter (i*p)

theorem jump_echo {f : V 4 → E} (he : Echo p f) (i : ℤ) :
    jump p i f = f := funext (he.int_mul i)

theorem jump_jump (p : ℕ) (i j : ℤ) (f : V 4 → E) :
    jump p i (jump p j f) = jump p (i+j) f := by
  unfold jump
  rw [add_mul, recenter_add]

namespace Ribbon

theorem lower (h : Ribbon k p W) {k' : ℕ} (hk : k' ≤ k) : Ribbon k' p W where
  pos := h.pos
  echo := h.echo
  cont := h.cont
  balls := h.balls.imp fun _ hb a => (hb a).lower hk

theorem cb (h : Ribbon k p W) (a) : Cb k (W a) := h.balls.imp fun _ hb => hb a

theorem panels (h : Ribbon k p W) : ∃ r, ∀ j, CdBall k (panel W j) r := by
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  obtain ⟨r, hr⟩ := h.balls
  obtain ⟨A, -, hA⟩ := look_cd_bound (E := E) (n := 4) mask_spotIn k
  obtain ⟨B, -, hB⟩ := patchSum_cd_bound (E := E) (n := 4)
    mask_spotOut.annular (mask_spotOut.isCd.of_le hk)
  exact ⟨B * (A*r), fun _ => hB _ _
    (fun i => (hr _).isCd.contDiff_spot hk i)
    (fun i => hA i _ _ (hr _))⟩

theorem profile (h : Ribbon k p W) (hn : Tendsto n l atTop)
    {i : ι → ℤ} (ht : Tendsto (fun z => step (n z) (i z*p)) l (𝓝 a)) :
    Tendsto (fun z => jump p (i z) (panel W (n z))) l (𝓝 (W a)) := by
  let f z m := spot m (W (step (n z) (i z*p + m)))
  have he z : jump p (i z) (panel W (n z)) = putSpots (f z) := by
    rw [jump, panel, recenter_putSpots]
    congr 1
    funext m
    rw [←spot_recenter]
    rw [show recenter _ (W _) = W _ from jump_echo (h.echo _) _]
    rw [add_comm]
  simp only [he]
  rw [← putSpots_spot (h.cb a).origin]
  suffices Tendsto f l (𝓝 (fun m => spot m (W a))) from
    continuous_putSpots_map.tendsto _ |>.comp this
  exact tendsto_pi_nhds.mpr fun m =>
    ((continuous_spot_map m).comp h.cont).tendsto a |>.comp (step_add hn ht m)

end Ribbon

/-- End profiles of a connecting field, both periodic. -/
structure Join (k p : ℕ) (B C F : V 4 → E) : Prop where
  cb : Cb k C
  left_cb : Cb k F
  left_echo : Echo p F
  left : Fades .low (C - F)
  right : Fades .high (C - B)

/-- Splice formula. `e` adds back the (small) discrepancy of the incoming
field, important for convergence on fixed windows. -/
def splice (p : ℕ) (W : unitInterval → V 4 → E) (C e : V 4 → E)
    (j : ℕ) (d : ℤ) : V 4 → E :=
  panel W j + e + jump p d (C - W 1)

/-- The kind of sequence we shall need to analyze. We organize both
raw splices with smoothing and corrected splices into this form. -/
structure Film (k p : ℕ) (W : unitInterval → V 4 → E) (C F e : V 4 → E)
    (l : Filter ι) (n : ι → ℕ) (d : ι → ℤ) (g : ι → V 4 → E) : Prop where
  path : Ribbon k p W
  cap : Join k p (W 1) C F
  old : Cb k e
  fade : ∀ s : End, Fades s e
  slow : Tendsto n l atTop
  delay : ∀ᶠ z in l, 2 * (n z:ℤ) ≤ d z
  approx : ∀ ε > 0, ∀ᶠ z in l, CdBall k (g z - splice p W C e (n z) (d z)) ε

variable {B C F e : V 4 → E} {i d : ι → ℤ} {g : ι → V 4 → E} {s : End}

theorem Ribbon.splice_bound (h : Ribbon k p W) (hC : Cb k C) (he : Cb k e) :
    ∃ r, ∀ j d, CdBall k (splice p W C e j d) r := by
  obtain ⟨r, hr⟩ := h.panels
  exact ⟨_, fun j _ => (cdGauge_valid _).add
    ((cdGauge_valid _).add (hr j) he.ball)
    ((hC.sub (h.cb 1)).ball.recenter _)⟩

theorem Join.lower (h : Join k p B C F) {k' : ℕ} (hk : k' ≤ k) :
    Join k' p B C F :=
  ⟨h.cb.lower hk, h.left_cb.lower hk, h.left_echo, h.left, h.right⟩

theorem Fades.run (h : Fades s e) (he : e 0 = 0) (hp : 0 < p)
    (hi : Tendsto i l s.ints) :
    Tendsto (fun z => jump p (i z) e) l (𝓝 0) :=
  (h.pointwise he).comp ((s.int_mul (Int.natCast_pos.mpr hp)).comp hi)

theorem runs_to (hp : 0 < p) (he : Echo p F) (hf : Fades s (C - F))
    (hz : (C-F) 0 = 0) (hi : Tendsto i l s.ints) :
    Tendsto (fun z => jump p (i z) C) l (𝓝 F) := by
  simpa only [map_sub, jump_echo he, sub_add_cancel, zero_add] using
    (hf.run hz hp hi).add (tendsto_const_nhds (x := F))

namespace Film
variable (h : Film k p W C F e l n d g)
include h

theorem depth : Tendsto d l atTop :=
  tendsto_atTop_mono' _ (h.delay.mono fun z hz => show (n z:ℤ) ≤ d z by omega)
    (tendsto_natCast_atTop_atTop.comp h.slow)

theorem bound : ∃ r, ∀ᶠ z in l, CdBall k (g z) r := by
  obtain ⟨r, hr⟩ := h.path.splice_bound h.cap.cb h.old
  refine ⟨1+r, ?_⟩
  filter_upwards [h.approx _ one_pos] with z hz
  have hb := (cdGauge_valid _).add hz (hr (n z) (d z))
  rwa [sub_add_cancel] at hb

theorem jets [FiniteDimensional ℝ E] [l.NeBot] {m : ℕ} (hm : m < k)
    (ht : Tendsto g l (𝓝 B)) : TendsCOn m l g B X :=
  let ⟨_, hb⟩ := h.bound
  cd_ascoli ht (hb.mono fun _ hz => hz.lower hm)

theorem jets_jump [FiniteDimensional ℝ E] [l.NeBot] {m : ℕ} (hm : m < k)
    (ht : Tendsto (fun z => jump p (i z) (g z)) l (𝓝 B)) :
    TendsCOn m l (fun z => jump p (i z) (g z)) B X :=
  let ⟨_, hb⟩ := h.bound
  cd_ascoli ht (hb.mono fun _ hz => (hz.lower hm).recenter _)

theorem reindex {ι' : Type*} {l' : Filter ι'} {r : ι' → ι} (hr : Tendsto r l' l) :
    Film k p W C F e l' (fun z => n (r z)) (fun z => d (r z)) (fun z => g (r z)) where
  path := h.path
  cap := h.cap
  old := h.old
  fade := h.fade
  slow := h.slow.comp hr
  delay := hr.eventually h.delay
  approx ε hε := hr.eventually (h.approx ε hε)

private theorem assemble {e' C' : V 4 → E}
    (ht : Tendsto (fun z => step (n z) (i z*p)) l (𝓝 a))
    (he : Tendsto (fun z => jump p (i z) e) l (𝓝 e'))
    (hc : Tendsto (fun z => jump p (i z + d z) (C - W 1)) l (𝓝 C')) :
    Tendsto (fun z => jump p (i z) (g z)) l (𝓝 (W a + e' + C')) := by
  have hs : Tendsto (fun z => jump p (i z) (splice p W C e (n z) (d z))) l
      (𝓝 (W a + e' + C')) := by
    simp only [splice, map_add, jump_jump]
    exact ((h.path.profile h.slow ht).add he).add hc
  have herr : Tendsto (fun z => jump p (i z) (g z - splice p W C e (n z) (d z))) l (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h.approx _ (half_pos hε)] with z hz
    rw [Pi.zero_apply, dist_zero_right]
    exact ((hz.recenter _).eval x).trans_lt (half_lt_self hε)
  simpa only [zero_add, map_sub, sub_add_cancel] using herr.add hs

private theorem front (hi : Tendsto i l atTop) :
    Tendsto (fun z => jump p (i z) (C - W 1)) l (𝓝 0) :=
  h.cap.right.run (h.cap.cb.sub (h.path.cb 1)).origin h.path.pos hi

theorem fixed (m : ℤ) :
    Tendsto (fun z => jump p m (g z)) l (𝓝 (jump p m (W 0 + e))) := by
  rw [map_add, jump_echo (h.path.echo _), ← add_zero (W 0 + _)]
  exact h.assemble (step_fixed h.slow _) tendsto_const_nhds
    (h.front (tendsto_const_nhds.add_atTop h.depth))

theorem here : Tendsto g l (𝓝 (W 0 + e)) := by
  simpa only [jump, zero_mul, recenter_zero] using h.fixed 0

/-- In front of the cap, escaping. -/
theorem path_limit (hi : Tendsto i l s.ints)
    (ht : Tendsto (fun z => step (n z) (i z*p)) l (𝓝 a))
    (hu : Tendsto (fun z => i z + d z) l atTop) :
    Tendsto (fun z => jump p (i z) (g z)) l (𝓝 (W a)) := by
  simpa only [add_zero] using
    h.assemble ht ((h.fade s).run h.old.origin h.path.pos hi) (h.front hu)

/-- With no old remainder the same limit applies anywhere in front of the cap. -/
theorem path_clean (he : e = 0)
    (ht : Tendsto (fun z => step (n z) (i z*p)) l (𝓝 a))
    (hu : Tendsto (fun z => i z + d z) l atTop) :
    Tendsto (fun z => jump p (i z) (g z)) l (𝓝 (W a)) := by
  simpa only [add_zero] using
    h.assemble (e' := 0) ht (by simp only [he, map_zero]; exact tendsto_const_nhds) (h.front hu)

/-- With no new cap, we only see path profiles at infinity. -/
theorem path_only (hc : C = W 1) (hi : Tendsto i l s.ints)
    (ht : Tendsto (fun z => step (n z) (i z*p)) l (𝓝 a)) :
    Tendsto (fun z => jump p (i z) (g z)) l (𝓝 (W a)) := by
  simpa only [add_zero] using
    h.assemble (C' := 0) ht ((h.fade s).run h.old.origin h.path.pos hi)
      (by simp only [hc, sub_self, map_zero]; exact tendsto_const_nhds)

private theorem rear {r : ℤ} (hu : ∀ᶠ z in l, i z + d z ≤ r)
    (hc : Tendsto (fun z => jump p (i z + d z) C) l (𝓝 B)) :
    Tendsto (fun z => jump p (i z) (g z)) l (𝓝 B) := by
  have hi : Tendsto i l atBot := by
    refine tendsto_atBot.mpr fun m => ?_
    filter_upwards [hu, h.depth.eventually (eventually_ge_atTop (r-m))] with z huz hd
    omega
  have ht : Tendsto (fun z => step (n z) (i z*p)) l (𝓝 1) := by
    have hn : Tendsto (fun z => (n z:ℤ)) l atTop := tendsto_natCast_atTop_atTop.comp h.slow
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hu, h.delay, hn.eventually (eventually_ge_atTop (r+1))] with z huz hd hnz
    refine (step_one ?_).symm
    have hp : (1:ℤ) ≤ p := by have := h.path.pos; omega
    exact (mul_le_mul_of_nonpos_left hp (by omega : i z ≤ 0)).trans (by omega)
  rw [show B = W 1 + 0 + (B - W 1) by abel]
  refine h.assemble ht ((h.fade .low).run h.old.origin h.path.pos hi) ?_
  simp only [map_sub, jump_echo (h.path.echo _)]
  exact hc.sub tendsto_const_nhds

/-- Recentered at the cap, with a fixed offset. -/
theorem cap_limit {r : ℤ} (hu : ∀ᶠ z in l, i z + d z = r) :
    Tendsto (fun z => jump p (i z) (g z)) l (𝓝 (jump p r C)) :=
  h.rear (hu.mono fun _ h => h.le) (tendsto_const_nhds.congr' (by
    filter_upwards [hu] with z hz
    rw [hz]))

/-- Behind the cap. -/
theorem far_limit (hu : Tendsto (fun z => i z + d z) l atBot) :
    Tendsto (fun z => jump p (i z) (g z)) l (𝓝 F) :=
  h.rear (hu.eventually (eventually_le_atBot 0)) <|
    runs_to h.path.pos h.cap.left_echo h.cap.left
      (h.cap.cb.sub h.cap.left_cb).origin hu

end Film

/-- Separating two tails. -/
theorem overlap {P Q : V 4 → Prop} (hp : 0 < p)
    (hP : ∀ᶠ x in End.high.tail, P x) (hQ : ∀ᶠ x in End.low.tail, Q x) :
    ∀ᶠ d : ℤ in atTop, ∀ x, x ≠ 0 → P (dy (d*p) x) ∨ Q x := by
  obtain ⟨a, ha⟩ := End.beyond hP
  obtain ⟨b, hb⟩ := End.beyond hQ
  have h : Tendsto (fun d : ℤ => shift (d*p)) atTop atTop :=
    End.high.tends_shift.comp (End.high.int_mul (Int.natCast_pos.mpr hp))
  filter_upwards [h.eventually (eventually_ge_atTop (a+b))] with d hd x hx
  by_cases ht : b ≤ -ell x
  · exact Or.inr (hb ht)
  · refine Or.inl (ha (show a ≤ ell (dy _ x) from ?_))
    rw [ell_dy hx]
    linarith only [hd, ht]

/-- Exact agreement to a deep cap. The quantifier on the depth is inside
so the threshold guaranteed here does not move as the cap moves further
left (at fixed schedule and old remainder). -/
theorem Ribbon.before (h : Ribbon k p W) (he : e =ᶠ[End.low.tail] 0)
    (C : V 4 → E) (j : ℕ) :
    ∀ᶠ x in End.low.tail, ∀ d, splice p W C e j d =ᶠ[𝓝 x] jump p d C := by
  filter_upwards [End.locally he, End.locally (panel_low j (h.cb 1).origin)] with x hx hx' d
  rw [splice, map_sub, jump_echo (h.echo 1)]
  filter_upwards [hx, hx'] with y hy hy'
  simp only [Pi.add_apply, Pi.sub_apply, hy, hy', Pi.zero_apply]
  abel

/-! ### Deep subsequences -/

private theorem trichotomy (d : ℕ → ℤ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (Tendsto (d ∘ φ) atTop atTop ∨ Tendsto (d ∘ φ) atTop atBot ∨
      ∃ r, ∀ᶠ z in atTop, d (φ z) = r) := by
  by_cases hu : Tendsto d atTop atTop
  · exact ⟨id, strictMono_id, .inl hu⟩
  obtain ⟨r, hr⟩ := not_forall.mp (mt tendsto_atTop.mpr hu)
  obtain ⟨φ, hφ, hr⟩ := extraction_of_frequently_atTop (not_eventually.mp hr)
  by_cases hv : Tendsto (d ∘ φ) atTop atBot
  · exact ⟨φ, hφ, .inr (.inl hv)⟩
  obtain ⟨s, hs⟩ := not_forall.mp (mt tendsto_atBot.mpr hv)
  obtain ⟨ψ, hψ, hs⟩ := extraction_of_frequently_atTop (not_eventually.mp hs)
  obtain ⟨a, -, χ, hχ, hlim⟩ := (finite_Icc s r).isCompact.tendsto_subseq
    (x := d ∘ φ ∘ ψ) fun z => ⟨le_of_not_ge (hs z), le_of_not_ge (hr (ψ z))⟩
  have he : ∀ᶠ x in 𝓝 a, x = a := by simp
  exact ⟨φ ∘ ψ ∘ χ, hφ.comp (hψ.comp hχ), .inr (.inr ⟨a, hlim.eventually he⟩)⟩

namespace Film

variable {n : ℕ → ℕ} {d i : ℕ → ℤ} {g : ℕ → V 4 → E} {P : (V 4 → E) → Prop}

/-- Sequential compactness behind the path; `P` could assert that we
get a sliced limit regardless of which profiles we see. -/
private theorem subseq_jump (h : Film k p W C F e atTop n d g)
    (hi : Tendsto i atTop atBot)
    (hW : ∀ a, P (W a)) (hC : ∀ r, P (jump p r C)) (hF : P F) :
    ∃ φ : ℕ → ℕ, ∃ A, StrictMono φ ∧ P A ∧
      Tendsto (fun z => jump p (i (φ z)) (g (φ z))) atTop (𝓝 A) := by
  obtain ⟨φ, hφ, ht⟩ := trichotomy (fun z => i z + d z)
  have h' := h.reindex hφ.tendsto_atTop
  rcases ht with ht | ht | ⟨r, ht⟩
  · obtain ⟨a, ψ, hψ, hs⟩ := CompactSpace.tendsto_subseq
      (fun z => step (n (φ z)) (i (φ z)*p))
    have hm := hφ.comp hψ
    exact ⟨φ ∘ ψ, W a, hm, hW a,
      (h.reindex hm.tendsto_atTop).path_limit (s := .low)
        (hi.comp hm.tendsto_atTop) hs (ht.comp hψ.tendsto_atTop)⟩
  · exact ⟨φ, F, hφ, hF, h'.far_limit ht⟩
  · exact ⟨φ, _, hφ, hC r, h'.cap_limit ht⟩

theorem deep [FiniteDimensional ℝ E] (h : Film k p W C F e atTop n d g)
    (hi : Tendsto i atTop atBot) {m : ℕ} (hm : m < k)
    (hP : ∀ A, P A → ∀ j : ℤ, P (recenter j A))
    (hW : ∀ a, P (W a)) (hC : P C) (hF : P F) :
    ∃ φ : ℕ → ℕ, ∃ A, StrictMono φ ∧ P A ∧
      TendsCOn m atTop (fun z => recenter (i (φ z)) (g (φ z))) A X := by
  have hp : 0 < (p:ℤ) := Int.natCast_pos.mpr h.path.pos
  let q z := i z / p
  have hq : Tendsto q atTop atBot := by
    refine tendsto_atBot.mpr fun b => ?_
    filter_upwards [hi.eventually (eventually_lt_atBot (b*p))] with z hz
    exact le_of_lt ((Int.ediv_lt_iff_lt_mul hp).mpr hz)
  obtain ⟨φ, A, hφ, hA, ht⟩ := h.subseq_jump hq hW (fun _ => hP C hC _) hF
  obtain ⟨b, -, ψ, hψ, he⟩ := (finite_Ico 0 (p:ℤ)).isCompact.tendsto_subseq
    (x := fun z => i (φ z) % p) (fun _ => ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩)
  obtain ⟨r, hr⟩ := h.bound
  have hs := hφ.comp hψ
  refine ⟨φ ∘ ψ, _, hs, hP _ hA b, cd_ascoli ?_
    ((hs.tendsto_atTop.eventually hr).mono fun z hz => (hz.lower hm).recenter _)⟩
  have ht' : Tendsto (fun z => recenter b (jump p (q (φ (ψ z))) (g (φ (ψ z))))) atTop
      (𝓝 (recenter b A)) :=
    tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mp (ht.comp hψ.tendsto_atTop) (dy b x)
  apply ht'.congr'
  have hb : ∀ᶠ x in 𝓝 b, x = b := by simp
  filter_upwards [he.eventually hb] with z hz
  change i (φ (ψ z)) % p = b at hz
  simp only [jump, ← hz, q, ← recenter_add, Int.emod_add_ediv_mul, Function.comp_apply]

end Film

end

/-!
## Profile tools

Ultralimits in recentered windows, applied to defect estimates on the
fields assembled above.

* Convenience aliases `Bounded` and `Tiny` are for control in a global
  jet gauge. `Bounded.vanish` improves boundedness to smallness (a step down
  in regularity) in the absence of nonzero limit profiles.
* The pointwise safety test `Safe`, checking even hyperpoints, is an
  elementary way of asking for values in a compact subset of the sliced
  metrics. We can get this by checking profiles
  (`Safe.of_profiles`), even only with window shifts in a fixed lattice.
* The metric `g` in our surgery has vacuum profiles at all escaping
  windows. At the origin we get a fixed standard metric (the extension of
  the incoming field), vacuum except possibly on a bounded range of scales.
  Cutting out its stress and accounting for the Bianchi identity, we are
  left with errors vanishing in global gauges; see `Target.defects`.
-/

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Render _root_.Filter _root_.Set Ultra
open scoped Topology _root_.ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Bounded (k : ℕ) (f : Hy (V 4 → E)) := f ≲g[cdGauge k] 1
abbrev Tiny (k : ℕ) (f : Hy (V 4 → E)) := f ≺₀g[cdGauge k] 1

variable {f g : Hy (V 4 → E)} {k m p : ℕ}

theorem Cb.bounded {a : V 4 → E} (ha : Cb k a) : Bounded k a :=
  (cdGauge_valid _).bound_const ha

namespace Bounded

theorem lower (hf : Bounded k f) (hm : m ≤ k) : Bounded m f :=
  (cdGauge_drop hm).gbound hf

theorem cb (hf : Bounded k f) : Ev (Cb k f) := hf.mem

theorem ball (hf : Bounded k f) : ∃ r > 0, Ev (CdBall k f r) :=
  (cdGauge_valid _).evValid.bound_one.mp hf

theorem of_ball {r : ℝ} (h : Ev (CdBall k f r)) : Bounded k f :=
  (cdGauge_valid _).evValid.bound_one.mpr
    ⟨max 1 r, lt_max_of_lt_left one_pos, h.mono fun hf => hf.mono (le_max_right ..)⟩

theorem add (hf : Bounded k f) (hg : Bounded k g) : Bounded k (f + g) :=
  (cdGauge_valid _).evValid.add hf hg

theorem sub (hf : Bounded k f) (hg : Bounded k g) : Bounded k (f - g) :=
  (cdGauge_valid _).evValid.sub hf hg

protected theorem recenter (hf : Bounded k f) (i : Hy ℤ) : Bounded k (recenter i f) :=
  let ⟨_, _, h⟩ := hf.ball
  of_ball (h.mono fun h => h.recenter _)

theorem smul {w : Hy (V 4 → ℝ)} (hw : Bounded k w) (hf : Bounded k f) :
    Bounded k (w • f) :=
  let ⟨_, _, hw⟩ := hw.ball
  let ⟨_, _, hf⟩ := hf.ball
  of_ball ((hw.and hf).mono fun h => h.1.smul h.2)

end Bounded

theorem tiny_iff : Tiny k f ↔ ∀ ε > 0, Ev (CdBall k f ε) :=
  (cdGauge_valid _).evValid.little_one

namespace Tiny

theorem bounded (hf : Tiny k f) : Bounded k f := hf.bound

theorem lower (hf : Tiny k f) (hm : m ≤ k) : Tiny m f :=
  (cdGauge_drop hm).gbound hf

theorem add (hf : Tiny k f) (hg : Tiny k g) : Tiny k (f + g) :=
  (cdGauge_valid _).evValid.add hf hg

theorem zero : Tiny (E := E) k 0 :=
  (cdGauge_valid _).evValid.zero

protected theorem recenter (hf : Tiny k f) (i : Hy ℤ) : Tiny k (recenter i f) :=
  tiny_iff.mpr fun ε hε => (tiny_iff.mp hf ε hε).mono fun h => h.recenter _

theorem near (hf : Tiny k f) : Near (𝓝 0) f :=
  tendsto_pi_nhds.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => by
    filter_upwards [tiny_iff.mp hf _ (half_pos hε)] with _ h
    rw [Pi.zero_apply, dist_zero_right]
    exact (h.eval x).trans_lt (half_lt_self hε)

theorem perturb {a : V 4 → E} (hg : Tiny k (g - f)) (hf : Near (𝓝 a) f) : Near (𝓝 a) g := by
  simpa only [Near, zero_add, sub_add_cancel] using hg.near.tendsto.add hf

end Tiny

theorem Bounded.vanish [FiniteDimensional ℝ E] (hf : Bounded k f) (hp : 0 < p)
    (hm : m < k) (h : ∀ i : Hy ℤ, Near (𝓝 0) (jump p i f)) : Tiny m f :=
  (cdGauge_localPair hm).vanish_mul cdGauge_solid hf hp h

theorem compact_shadow {A : Type*} [TopologicalSpace A] [CompactSpace A] (x : Hy A) :
    ∃ a, Near (𝓝 a) x :=
  let ⟨a, _, h⟩ := compact_near (x := x) isCompact_univ (.of_forall (mem_univ _))
  ⟨a, h⟩

/-- Integer indices are either standard or run to one of the ends. -/
theorem int_cases (i : Hy ℤ) :
    Near atTop i ∨ Near atBot i ∨ ∃ r : ℤ, Ev (i = r) := by
  by_cases ht : Near atTop i
  · exact Or.inl ht
  by_cases hb : Near atBot i
  · exact Or.inr (Or.inl hb)
  obtain ⟨a, ha⟩ := not_forall.mp (mt tendsto_atBot.mpr hb)
  obtain ⟨b, hb⟩ := not_forall.mp (mt tendsto_atTop.mpr ht)
  have he : Ev (i ∈ Icc a b) := by
    filter_upwards [ev_not.mpr ha, ev_not.mpr hb] with _ ha hb
    exact ⟨le_of_not_ge ha, le_of_not_ge hb⟩
  obtain ⟨r, -, hr⟩ := compact_near (finite_Icc a b).isCompact he
  have h : ∀ᶠ x in 𝓝 r, x = r := by simp
  exact Or.inr (Or.inr ⟨r, hr.tendsto.eventually h⟩)

theorem point_window (hp : 0 < p) {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    ∃ (i : Hy ℤ) (y : V 4), y ≠ 0 ∧ Near (𝓝 y) (dy (-(i*p)) x) := by
  obtain ⟨i, y, hy, ht⟩ := dy_band_near hx (Int.natCast_pos.mpr hp)
  exact ⟨-i, y, hy, by simpa only [neg_mul, neg_neg]⟩

/-- Test a condition at every point of the cylinder by testing in a
recentered window. -/
theorem everywhere (hp : 0 < p) {P : Hy (V 4 → Prop)}
    (h : ∀ (i : Hy ℤ) (y : V 4) (x : Hy (V 4)), y ≠ 0 → Near (𝓝 y) x →
      Ev (P (dy (i*p) x))) :
    Ev (∀ x, x ≠ 0 → P x) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨i, y, hy, ht⟩ := point_window hp hx
  simpa only [dy_dy_neg] using h i y (dy (-(i*p)) x) hy ht

theorem int_cases' (i : Hy ℤ) :
    (∃ s : End, Near s.ints i) ∨ ∃ r : ℤ, Ev (i = r) := by
  rcases int_cases i with h | h | h
  · exact Or.inl ⟨.high, h⟩
  · exact Or.inl ⟨.low, h⟩
  · exact Or.inr h

namespace Film

variable {W : unitInterval → V 4 → E} {C F e : V 4 → E} {s : End}
variable {n : Hy ℕ} {d i : Hy ℤ}
variable (h : Film k p W C F e uf @n @d @g)
include h

theorem bounded : Bounded k g :=
  let ⟨_, hb⟩ := h.bound
  .of_ball hb

theorem escaping {P : (V 4 → E) → Prop} (hi : Near s.ints i)
    (hW : ∀ a, P (W a)) (hC : ∀ r, P (jump p r C)) (hF : P F) :
    ∃ A, P A ∧ Near (𝓝 A) (jump p i g) := by
  rcases int_cases (i+d) with hu | hu | ⟨r, hu⟩
  · obtain ⟨a, ha⟩ := compact_shadow (step n (i*p))
    exact ⟨W a, hW a, h.path_limit (i := @i) hi ha hu⟩
  · exact ⟨F, hF, h.far_limit (i := @i) hu⟩
  · exact ⟨_, hC r, h.cap_limit (i := @i) hu⟩

theorem still {r : ℤ} (hi : Ev (i = r)) : Near (𝓝 (jump p r (W 0 + e))) (jump p i g) := by
  refine (h.fixed r).congr' ?_
  filter_upwards [hi] with _ hi
  rw [hi]

theorem all {P : (V 4 → E) → Prop}
    (hW : ∀ a, P (W a)) (hC : ∀ r, P (jump p r C)) (hF : P F)
    (he : ∀ r, P (jump p r (W 0 + e))) (i : Hy ℤ) :
    ∃ A, P A ∧ Near (𝓝 A) (jump p i g) := by
  rcases int_cases' i with ⟨s, hi⟩ | ⟨r, hi⟩
  · exact h.escaping hi hW hC hF
  · exact ⟨_, he r, h.still hi⟩

end Film

theorem Fades.escape {e : V 4 → E} {s : End} (h : Fades s e) (he : e 0 = 0)
    (hp : 0 < p) {i : Hy ℤ} (hi : Near s.ints i) :
    Near (𝓝 0) (jump p i e) := h.run he hp (i := @i) hi

/-- All values of the hyperfield are limited, uniformly sliced. -/
def Safe (g : Hy Tensor) : Prop :=
  ∀ x : Hy (V 4), Ev (x ≠ 0) → ∃ a, Sliced (EAlg.mat a) ∧ Near (𝓝 a) (g x)

def Margin (g : Tensor) (r : ℝ) : Prop :=
  ∀ x, x ≠ 0 → 1 ≤ r * |(met g x).det|

namespace Safe

variable {g g' : Hy Tensor}

theorem good (h : Safe g) : Ev (Good g) := by
  unfold Good
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨a, ha, ht⟩ := h x hx
  exact (ht.map (EAlg.mat.continuous.tendsto a)).tendsto.eventually_sliced ha
    (.of_forall fun _ => EAlg.isSymm_mat _)

theorem margin (h : Safe g) : ∃ r > 0, Ev (Margin g r) := by
  unfold Margin
  apply uniform_constant
  intro x
  by_cases hx : Ev (x ≠ 0)
  · obtain ⟨a, ha, ht⟩ := h x hx
    have hd := abs_pos.mpr ha.det_ne
    -- As in Render.det_bound_modeled.
    have ht' := ht.map (EAlg.mat.continuous.matrix_det.abs.tendsto a)
    refine ⟨1 / (|(EAlg.mat a).det|/2), ?_⟩
    filter_upwards [ht'.tendsto.eventually (le_mem_nhds (half_lt_self hd))]
      with _ hb r hr _
    exact ((div_le_iff₀ (half_pos hd)).mp hr).trans
      (mul_le_mul_of_nonneg_left hb ((by positivity : (0 : ℝ) ≤ _).trans hr))
  · exact ⟨0, (ev_not.mpr hx).mono fun h _ _ hx => (h hx).elim⟩

theorem of_profiles (hp : 0 < p) (hb : Bounded 1 g)
    (h : ∀ i : Hy ℤ, ∃ A, Good A ∧ Near (𝓝 A) (jump p i g)) :
    Safe g := by
  intro x hx
  obtain ⟨i, y, hy, ht⟩ := point_window hp hx
  obtain ⟨A, hA, hnear⟩ := h i
  have ht' := cd_ascoli_ultra (hb.recenter (i*p)) hnear zero_lt_one y hy
  refine ⟨A y, hA y hy, (ht'.tendsto_apply ht.tendsto).congr' ?_⟩
  exact .of_forall fun _ => by simp only [recenter_apply, dy_dy_neg]

theorem perturb (h : Safe g) (ht : Tiny k (g'-g)) : Safe g' := by
  intro x hx
  obtain ⟨a, ha, hn⟩ := h x hx
  have he : Near (𝓝 0) (g' x - g x) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [tiny_iff.mp ht _ (half_pos hε)] with _ hb
    rw [dist_zero_right]
    exact (hb.eval _).trans_lt (half_lt_self hε)
  exact ⟨a, ha, by simpa only [Near, zero_add, sub_add_cancel] using he.tendsto.add hn⟩

end Safe

theorem ribbon {W : unitInterval → V 4 → E} (hp : 0 < p)
    (he : ∀ a, Echo p (W a)) (hb : ∀ a, Cb k (W a))
    (hc : ∀ a, (cdGauge k).Tendsto W (𝓝 a) (W a)) : Ribbon k p W where
  pos := hp
  echo := he
  balls := by
    have h : (cdGauge k).Compact (W '' univ) :=
      Gauge.compact_image isCompact_univ (fun a _ => hb a)
        (fun a _ => by rw [nhdsWithin_univ]; exact hc a)
    obtain ⟨r, hr⟩ := h.bound (cdGauge_valid k)
    exact ⟨r, fun a => hr _ ⟨a, trivial, rfl⟩⟩
  cont := by
    refine continuous_iff_continuousAt.mpr fun a =>
      tendsto_pi_nhds.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hc a _ (half_pos hε)] with b hb
    rw [dist_eq_norm]
    exact (CdBall.eval hb x).trans_lt (half_lt_self hε)

theorem good_recenter {A : Tensor} (h : Good A) (i : ℤ) : Good (recenter i A) :=
  fun _ hx => h _ ((dy_eq_zero i).not.mpr hx)

theorem safe_echo {A : Tensor} (hp : 0 < p) (he : Echo p A)
    (hb : Cb 1 A) (hg : Good A) : Safe A := by
  refine Safe.of_profiles hp hb.bounded fun i => ⟨A, hg, ?_⟩
  simp only [jump_echo he]
  exact tendsto_const_nhds

/-- Uniformize a guarantee proved for infinitesimal perturbations. -/
theorem threshold {A : V 4 → E} {P : (V 4 → E) → Prop}
    (h : ∀ f : Hy (V 4 → E), Tiny k (f - A) → Ev (P f)) :
    ∃ δ > 0, ∀ f, CdBall k (f - A) δ → P f := by
  suffices ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ f, CdBall k (f - A) δ → P f from
    ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and this).exists
  refine eventually_iff_near.mpr fun δ hδ => ev_forall.mpr fun f => ev_imp.mpr fun hb => ?_
  refine h f (tiny_iff.mpr fun ε hε => ?_)
  filter_upwards [hb, (hδ.tendsto.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds hε)]
    with _ hb hle
  exact hb.mono hle

theorem Safe.threshold {A : Tensor} (h : Safe A) (k : ℕ) :
    ∃ δ > 0, ∀ f, CdBall k (f - A) δ → Good f :=
  Dial.threshold fun _ hf => (h.perturb hf).good

theorem Film.safe {W : unitInterval → Tensor} {C F e : Tensor}
    {n : Hy ℕ} {d : Hy ℤ} {g : Hy Tensor} (h : Film k p W C F e uf @n @d @g)
    (hk : 1 ≤ k) (hW : ∀ a, Good (W a)) (hC : Good C) (hF : Good F)
    (he : Good (W 0 + e)) :
    Safe g :=
  Safe.of_profiles h.path.pos (h.bounded.lower hk)
    (h.all hW (fun _ => good_recenter hC _) hF (fun _ => good_recenter he _))

/-! ## Gravity in windows -/

section

-- Compare jet continuity lemmas in Stat/D/Prox.

variable {ι : Type*} {l : Filter ι} {x : V 4} {n : ℕ∞ω}
variable {f : ι → V 4 → E} {A : V 4 → E}

theorem tends_puncture (hx : x ≠ 0) (hf : TendsCAt n l f A x) :
    TendsCAt n l (fun z => puncture (f z)) (puncture A) x :=
  hf.congr ((tendsto_snd.eventually (eventually_ne_nhds hx)).mono
    fun _ hy => (puncture_eq _ hy).symm) (puncture_ev _ hx).symm

theorem tends_pd (hf : TendsCAt (n+1) l f A x) (i) :
    TendsCAt n l (fun z => pd i (f z)) (pd i A) x :=
  (hf.fderiv_right le_rfl).clm_apply tendsCAt_fixed

theorem tends_rj1 (hx : x ≠ 0) (hf : TendsCAt (n+1) l f A x) :
    TendsCAt n l (fun z => rj1 (f z)) (rj1 A) x :=
  (hf.of_le (le_self_add ..)).prodMk ((contDiffAt_rad hx).tendsCAt.smul
    (TendsCAt.pi fun i => tends_pd hf i))

theorem tends_rj2 (hx : x ≠ 0) (hf : TendsCAt (n+2) l f A x) :
    TendsCAt n l (fun z => rj2 (f z)) (rj2 A) x := by
  rw [← one_add_one_eq_two, ← add_assoc] at hf
  exact (tends_rj1 hx (hf.of_le (le_self_add ..))).prodMk
    (((contDiffAt_rad hx).pow 2).tendsCAt.smul (TendsCAt.pi fun i =>
      TendsCAt.pi fun j => tends_pd (tends_pd hf j) i))

end

section

variable {ι : Type*} {l : Filter ι} {x : V 4} {n : ℕ∞ω}
variable {g t : ι → Tensor} {A T : Tensor}

theorem tends_grav (hx : x ≠ 0) (hA : Sliced (met A x)) (h : TendsCAt (n+2) l g A x) :
    TendsCAt n l (fun z => grav (g z)) (grav A) x := by
  unfold grav
  exact tends_puncture hx ((tends_rj2 hx h).post
    (EAlg.ein_cd contDiffAt_const contDiffAt_id hA.det_ne))

theorem tends_divert (hx : x ≠ 0) (hA : Sliced (met A x)) (h : TendsCAt (n+1) l g A x)
    (ht : TendsCAt (n+1) l t T x) :
    TendsCAt n l (fun z => divert (g z) (t z)) (divert A T) x := by
  unfold divert
  exact tends_puncture hx (((contDiffAt_dir hx).tendsCAt.prodMk
    ((tends_rj1 hx h).prodMk (tends_rj1 hx ht))).post
      (Gravity.dJet_cd contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd hA.det_ne))

end

theorem grav_recenter (A : Tensor) (i : ℤ) :
    grav (recenter i A) = recenter i (grav A) :=
  grav_dilate (by positivity : (0:ℝ) < 2 ^ i) A

theorem divert_recenter (A T : Tensor) (i : ℤ) :
    divert (recenter i A) (recenter i T) = recenter i (divert A T) :=
  divert_dilate (by positivity : (0:ℝ) < 2 ^ i) A T

section
variable {a s : Hy Tensor} {A T : Tensor} {i : Hy ℤ}

theorem near_grav (ha : Bounded 3 a) (hn : Near (𝓝 A) a) (hA : Good A) :
    Near (𝓝 (grav A)) (grav a) := by
  refine tendsto_pi_nhds.mpr fun x => ?_
  by_cases hx : x = 0
  · simp only [hx, grav_at_zero]
    exact tendsto_const_nhds
  · exact (tends_grav (n := 0) hx (hA x hx)
      (cd_ascoli_ultra ha hn (show 2 < 3 from by decide) x hx)).tendsto_apply tendsto_const_nhds

theorem near_divert (ha : Bounded 2 a) (hs : Bounded 2 s)
    (hn : Near (𝓝 A) a) (ht : Near (𝓝 T) s) (hA : Good A) :
    Near (𝓝 (divert A T)) (divert a s) := by
  refine tendsto_pi_nhds.mpr fun x => ?_
  by_cases hx : x = 0
  · simp only [hx, divert_at_zero]
    exact tendsto_const_nhds
  · have h : (1:ℕ) < 2 := by decide
    exact (tends_divert (n := 0) hx (hA x hx) (cd_ascoli_ultra ha hn h x hx)
      (cd_ascoli_ultra hs ht h x hx)).tendsto_apply tendsto_const_nhds

theorem near_jump_grav (ha : Bounded 3 a) (hn : Near (𝓝 A) (jump p i a)) (hA : Good A) :
    Near (𝓝 (grav A)) (jump p i (grav a)) := by
  simp only [jump, ← grav_recenter]
  exact near_grav (ha.recenter _) hn hA

theorem near_jump_divert (ha : Bounded 2 a) (hs : Bounded 2 s)
    (hn : Near (𝓝 A) (jump p i a)) (ht : Near (𝓝 T) (jump p i s)) (hA : Good A) :
    Near (𝓝 (divert A T)) (jump p i (divert a s)) := by
  simp only [jump, ← divert_recenter]
  exact near_divert (ha.recenter _) (hs.recenter _) hn ht hA

protected theorem Bounded.grav (ha : Bounded (k+2) a) (h : Safe a) :
    Bounded k (grav a) := by
  obtain ⟨r, -, hr⟩ := ha.ball
  obtain ⟨d, -, hd⟩ := h.margin
  obtain ⟨C, -, hb⟩ := (grav_controls k).bound r d
  apply Bounded.of_ball (r := C)
  filter_upwards [hr, hd] with _ hr hd
  exact hb hr hd

protected theorem Cb.grav (ha : Cb (k+2) A) {d : ℝ} (h : Margin A d) :
    Cb k (grav A) := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨C, -, hb⟩ := (grav_controls k).bound r d
  exact ⟨C, hb hr h⟩

protected theorem Bounded.divert (ha : Bounded (k+1) a) (hs : Bounded (k+1) s)
    (h : Safe a) : Bounded k (divert a s) := by
  obtain ⟨r, -, hr⟩ := ha.ball
  obtain ⟨t, -, ht⟩ := hs.ball
  obtain ⟨d, -, hd⟩ := h.margin
  obtain ⟨C, -, hb⟩ := (divert_controls k).bound (max r t) d
  apply Bounded.of_ball (r := C)
  filter_upwards [hr, ht, hd] with _ hr ht hd
  exact hb (a := (a,s)) ⟨hr.mono (le_max_left ..), ht.mono (le_max_right ..)⟩ hd

protected theorem Cb.divert (ha : Cb (k+1) A) (ht : Cb (k+1) T)
    {d : ℝ} (h : Margin A d) : Cb k (divert A T) := by
  obtain ⟨r, hr : CdBall _ _ _⟩ := ha
  obtain ⟨t, ht : CdBall _ _ _⟩ := ht
  obtain ⟨C, -, hb⟩ := (divert_controls k).bound (max r t) d
  exact ⟨C, hb (a := (A,T)) ⟨hr.mono (le_max_left ..), ht.mono (le_max_right ..)⟩ h⟩

end

/-- Any bounded sequence with zero as its profile at the origin tends
to zero in norm after multiplying by a fixed fading cutoff. -/
theorem Bounded.localized [FiniteDimensional ℝ E] {ψ : V 4 → ℝ} (hf : Bounded k f)
    (h0 : Near (𝓝 0) f) (hm : m < k) (hψ : Cb k ψ) (he : ∀ s, Fades s ψ) :
    Tiny m (ψ • f) := by
  refine (hψ.bounded.smul hf).vanish (p := 1) one_pos hm fun i => ?_
  rcases int_cases' i with ⟨s, hi⟩ | ⟨r, hi⟩
  · obtain ⟨b, -, hb⟩ := (cdGauge_localPair hm).extract (hf.recenter (i * (1:ℕ)))
    have hw := (he s).escape hψ.origin (p := 1) one_pos hi
    refine tendsto_pi_nhds.mpr fun x => ?_
    simpa only [jump, recenter_apply, Pi.smul_apply', Pi.zero_apply, zero_smul] using
      (tendsto_pi_nhds.mp hw x).smul (tendsto_pi_nhds.mp hb x)
  · refine tendsto_pi_nhds.mpr fun x => ?_
    let y := dy (r * (1:ℕ)) x
    have h := (tendsto_const_nhds (x := ψ y)).smul (tendsto_pi_nhds.mp h0 y)
    rw [Pi.zero_apply, smul_zero] at h
    refine h.congr' ?_
    filter_upwards [hi] with _ hi
    rw [hi]; rfl

/-- Geometric parts of a vacuum splice. `ψ` is the fixed cutoff onto a
defect annulus. -/
structure Target (ψ : V 4 → ℝ) (W : unitInterval → Tensor) (C F e : Tensor) : Prop where
  path : ∀ a, Good (W a) ∧ grav (W a) = 0
  cap : Good C ∧ grav C = 0
  left : Good F ∧ grav F = 0
  old : Good (W 0 + e)
  carry : ψ • grav (W 0 + e) = grav (W 0 + e)
  cb : ∀ k, Cb k ψ
  fade : ∀ s, Fades s ψ

namespace Target

variable {ψ : V 4 → ℝ} {W : unitInterval → Tensor} {C F e : Tensor}
variable (h : Target ψ W C F e)
include h

section
variable {g : Hy Tensor} {d : Hy ℤ} {n : Hy ℕ}
variable (hf : Film k p W C F e uf @n @d @g)
include hf

theorem safe (hk : 1 ≤ k) : Safe g :=
  hf.safe hk (fun a => (h.path a).1) h.cap.1 h.left.1 h.old

theorem profile (hk : 3 ≤ k) (i : Hy ℤ) :
    ∃ A : Tensor, Good A ∧ IsCd 3 A ∧ Near (𝓝 A) (jump p i g) ∧
      Near (𝓝 (grav A)) (jump p i (grav g)) ∧
      Near (𝓝 (grav A)) (jump p i (ψ • grav g)) := by
  -- Find a limit with compatible cutoff; the escaping ones are vacuum.
  obtain ⟨A, θ, hg, hc, ht, hw, he⟩ : ∃ A θ, Good A ∧ Cb k A ∧ Near (𝓝 A) (jump p i g) ∧
      Near (𝓝 θ) (jump p i ψ) ∧ θ • grav A = grav A := by
    rcases int_cases' i with ⟨s, hi⟩ | ⟨r, hi⟩
    · have hC r : grav (jump p r C) = 0 := by rw [jump, grav_recenter, h.cap.2, map_zero]
      obtain ⟨A, ⟨⟨hg, hv⟩, hc⟩, ht⟩ :=
        hf.escaping (P := fun A => (Good A ∧ grav A = 0) ∧ Cb k A) hi
          (fun a => ⟨h.path a, hf.path.cb a⟩)
          (fun r => ⟨⟨good_recenter h.cap.1 _, hC r⟩, hf.cap.cb.recenter _⟩)
          ⟨h.left, hf.cap.left_cb⟩
      exact ⟨A, 0, hg, hc, ht, (h.fade s).escape (h.cb k).origin hf.path.pos hi,
        by rw [hv, smul_zero]⟩
    · refine ⟨jump p r (W 0 + e), jump p r ψ, good_recenter h.old _,
        ((hf.path.cb 0).add hf.old).recenter _, hf.still hi, ?_, ?_⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hi] with _ hi
        rw [hi]
      · simp only [jump, grav_recenter]
        exact congrArg (jump p r) h.carry
  have hs := near_jump_grav (hf.bounded.lower hk) ht hg
  refine ⟨A, hg, (hc.lower hk).cd, ht, hs, ?_⟩
  rw [← he]
  exact tendsto_pi_nhds.mpr fun x =>
    (tendsto_pi_nhds.mp hw x).smul (tendsto_pi_nhds.mp hs x)

variable [Gravity.API]

theorem tiny_defects (hm : m + 4 ≤ k) :
    Tiny m (grav g - ψ • grav g) ∧ Tiny m (divert g (ψ • grav g)) := by
  have hs := h.safe hf (by omega)
  have hb := hf.bounded
  have hr : Bounded (m+2) (grav g) := (hb.lower hm).grav hs
  have hw := (h.cb _).bounded.smul hr
  constructor
  · refine (hr.sub hw).vanish hf.path.pos (by omega) fun i => ?_
    obtain ⟨_, -, -, -, hg, hw⟩ := h.profile hf (by omega) i
    simpa only [Near, map_sub, sub_self] using hg.tendsto.sub hw.tendsto
  · have hd : Bounded (m+1) (divert g (ψ • grav g)) := (hb.lower (by omega)).divert hw hs
    refine hd.vanish hf.path.pos (by omega) fun i => ?_
    obtain ⟨A, hA, hc, ht, -, hn⟩ := h.profile hf (by omega) i
    rw [← Gravity.API.bianchi hA hc]
    exact near_jump_divert (hb.lower (by omega)) (hw.lower (by omega)) ht hn hA

end

/-- After subtracting the cutoff stress both residual and compatibility
error tend to zero *globally*. -/
theorem defects [Gravity.API] {g : ℕ → Tensor} {d : ℕ → ℤ} {n : ℕ → ℕ}
    (hf : Film k p W C F e atTop n d g)
    (hm : m + 4 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in atTop, CdBall m (grav (g z) - ψ • grav (g z)) ε ∧
      CdBall m (divert (g z) (ψ • grav (g z))) ε := by
  refine eventually_iff_near.mpr fun z hz => ?_
  obtain ⟨ha, hb⟩ := h.tiny_defects (n := n z) (d := d z) (g := g z)
    (hf.reindex hz.tendsto) hm
  exact (tiny_iff.mp ha ε hε).and (tiny_iff.mp hb ε hε)

/-- When the old remainder is zero there is also global smallness of the
cutoff stress itself. -/
theorem tiny_stress {g : Hy Tensor} {d : Hy ℤ} {n : Hy ℕ}
    (hf : Film k p W C F e uf @n @d @g) (he : e = 0)
    (hm : m + 3 ≤ k) : Tiny m (ψ • grav g) := by
  have hs := h.safe hf (by omega)
  have hb : Bounded (m+1) (grav g) := (hf.bounded.lower hm).grav hs
  refine hb.localized ?_ (by omega) (h.cb _) h.fade
  have ht := hf.here
  rw [he, add_zero] at ht
  rw [← (h.path 0).2]
  exact near_grav (hf.bounded.lower (by omega)) ht (h.path 0).1

end Target

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Dial
