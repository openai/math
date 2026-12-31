module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.MomentConservationLaws
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frozen.Compare.Passage
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ride.Drive
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.Analysis.AsymptoticField.CIWidth


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.ElasticDrive
open Analysis.AsymptoticField Set Packet Ride Compact
open scoped FastPack

variable [Scale]

/-!
## Bandwidth gain by speed integration

In the compact-speed active populations we can use two centers,
1 and 2, for speed integrals. We gain the factor `qWidth q` under
such an integral. In particular a density majorant $M(q)$ can be
paid for at the total-mass scale, by its support.
-/

def qWidth (q : 𝓡) : ℝ := min ‖q - 1‖ ‖q - 2‖

lemma qWidth_nonneg (q) : 0 ≤ qWidth q := by unfold qWidth; positivity

lemma qWidth_le {b q} (h : majorant b q ≠ 0) :
    qWidth q ≤ ‖D‖ ^ 2 / ‖K‖ := by
  unfold majorant at h
  split_ifs at h with h1 h2
  · exact min_le_of_left_le h1
  · exact min_le_of_right_le h2.1
  · contradiction

lemma width_majorant (b q) :
    qWidth q * majorant b q ≤ ‖D‖ ^ 2 / ‖K‖ * Real.exp (-0.28) := by
  by_cases h : majorant b q = 0
  · rw [h, mul_zero]; positivity
  exact mul_le_mul (qWidth_le h) (majorant_max ..) (majorant_nonneg ..) (by positivity)

lemma width_majorant_off (b) {q} (hq : ¬ ‖q - 1‖ ≤ ‖D‖ ^ 2 / ‖K‖) :
    qWidth q * majorant b q ≤ ‖D‖ ^ 2 / ‖K‖ * Real.exp (-0.287) := by
  by_cases h : majorant b q = 0
  · rw [h, mul_zero]; positivity
  refine mul_le_mul (qWidth_le h) ?_ (majorant_nonneg ..) (by positivity)
  rw [majorant, ite_eq_right hq]
  split
  · exact le_rfl
  · positivity

lemma width_mul {b q r a c} (hm : qWidth q * majorant b q ≤ r)
    (hac : r * a ≤ c) (ha : 0 ≤ a := by positivity) :
    qWidth q * (majorant b q * a) ≤ c := by
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hm ha).trans hac

lemma norm_intQ_width {i x} (hx : x ∈ ySlab.dom) {a : ℝ} {f : Qpkt}
    (h : ∀ q, (x, q) ∈ qSlab.dom → qWidth q * ‖f i (x, q)‖ ≤ a) :
    ‖intQ f i x‖ ≤ a := by
  classical
  rw [intQ_apply f i hx]
  refine norm_intervalIntegral_le_of_centers
    (qBand.ni_interval (f i) hx qBand.lo_mem qBand.hi_mem) {1, 2} ?_
  intro q hq
  specialize h q ⟨hx, qBand.uIcc_dom hq⟩
  rcases le_total ‖q - 1‖ ‖q - 2‖ with le | ge
  · rw [qWidth, min_eq_left le] at h; exact ⟨1, by simp, h⟩
  · rw [qWidth, min_eq_right ge] at h; exact ⟨2, by simp, h⟩

public lemma norm_intQ_majorant {b l x} (hx : x ∈ ySlab.dom) {a : ℝ} (ha : 0 ≤ a) (f : Qpkt)
    (h : ∀ q, (x, q) ∈ qSlab.dom → ‖f l (x, q)‖ ≤ a ∧ (majorant b q = 0 → f l (x, q) = 0)) :
    ‖intQ f l x‖ ≤ ‖D‖ ^ 2 / ‖K‖ * a := by
  refine norm_intQ_width hx fun q hq => ?_
  by_cases hz : majorant b q = 0
  · rw [(h q hq).2 hz, norm_zero, mul_zero]
    positivity
  exact mul_le_mul (qWidth_le hz) (h q hq).1 (norm_nonneg _) (by positivity)

lemma wover_intQ_width {z c} {f : Qpkt}
    (h : ∀ q, ∃ d, WOver f pWeight (QPatch z q) d ∧ qWidth q • d ≤ c) :
    WOver (intQ f) pWeight (ZPatch z) c := by
  intro x hx hr i
  refine norm_intQ_width hx fun q hq => ?_
  obtain ⟨d, hf, le⟩ := h q
  refine (mul_le_mul_of_nonneg_left (hf (x, q) hq ⟨hr, QNear.refl q⟩ i)
    (qWidth_nonneg q)).trans ?_
  rw [mul_left_comm, ← Cost.eval_smul]
  exact mul_le_mul_of_nonneg_left (Cost.monotone_eval le i) ((pWeight x).nonneg_eval i)

/-! ## Global estimates -/

namespace Tick

public abbrev tight : Cost := ‖D‖⁻¹ • njCost

private lemma on_patches {u c} {f : Ypk}
    (h : ∀ z, WOver f u (ZPatch z) c) : WOver f u univ c :=
  fun x hx _ => h (Frame.z x) x hx (mem_zPatch_self x)

public abbrev plateErr := ‖A‖ * Real.exp (-0.145)

abbrev sharper : Cost := { tight with d := plateErr }

variable [Base] [GratingSpectrum]

namespace OK
variable {s : Tick} (hs : s.OK)
include hs

/-! ### Pressure increment and other moments multiplied by mass -/

/-- Conversion from velocity/acceleration scale to a complete-moment budget. -/
lemma over_meas {p} (hp : CompactSym s.w p) {z a}
    (hv : WOver p pWeight (ZPatch z) (.const a)) (ha : 0 ≤ a) :
    WOver (s.meas p) tWeight (ZPatch z) (.const (Real.exp (-0.419) * a)) := by
  refine WOver.toT (wover_intQ_width fun q =>
    ⟨_, (hs.good.m z q).cmul (hv.onQ q), ?_⟩)
    (hs.macro_meas hp).core
  refine Cost.const_le_const (width_mul (width_majorant ..) ?_ ha)
  exact mul_le_mul_of_nonneg_right (by tfast) ha

public abbrev rawCap : Cost := .const (‖D‖ ^ 799 * ‖A‖ * Real.exp (-0.287))

public lemma over_raw :
    WOver s.raw tWeight univ rawCap := by
  refine on_patches fun z => WOver.neg ?_
  refine WOver.toT (wover_intQ_width ?_) (hs.macro_meas hs.good.rr_sym).core
  intro q
  by_cases h : ‖q - 1‖ ≤ ‖D‖ ^ 2 / ‖K‖
  · refine ⟨_, (hs.good.m z q).cmul (hs.good.rr.band z q h), ?_⟩
    exact Cost.const_le_const (width_mul (width_majorant ..) (by tfast))
  · refine ⟨_, (hs.good.m z q).cmul
      ((hs.good.rr.bound z).onQ q), ?_⟩
    exact Cost.const_le_const (width_mul (width_majorant_off _ h) (by tfast))

lemma over_raw_up {z} (hz : ZLeft ‖B‖ z) :
    WOver s.raw tWeight (ZPatch z) (.const (Real.exp (-5.05) * zGain z ^ 2)) := by
  exact ((hs.over_meas hs.good.rr_sym (hs.good.rr.up z hz) (by positivity)).mono
    (by cost_le [zGain_pos z])).neg

lemma g_up {z} (hz : ZLeft ‖B‖ z) :
    WOver s.out.g tWeight (ZPatch z) (.const (Real.exp (-5.05) * zGain z ^ 2)) := by
  rw [out_g]
  exact (hs.over_raw_up hz).red hs.good_raw.macro.z

lemma g_bound (z) :
    WOver s.out.g tWeight (ZPatch z) (‖D‖⁻¹ • gCost s.μ z) := by
  have h := s.out_g
  have hm := hs.good_raw.macro
  have hx := hs.over_raw.restrict (subset_univ (ZPatch z))
  have hy : WOver s.out.g tWeight (ZPatch z) rawCap := h.symm ▸ hx.red hm.z
  unfold gCost maskGain
  split
  · exact hy.mono (by cost_le)
  rename_i ho
  rcases z_trichotomy (norm_nonneg B) z with hl | hz | hr
  · exact (hs.g_up hl).mono (by cost_le [zGain_pos z, zGain_le z])
  · rw [zGain_eq hz]; exact hy.mono (by cost_le)
  · rw [hs.direct (Bool.eq_false_iff.mpr fun hm => ho ⟨hm, hr⟩)] at hm
    rw [h]
    exact (hx.red_far hm hr.1).mono (by cost_le [zGain_pos z])

/-! ### Density and axial current -/

/-- Complete static moments of the scattered mass. -/
lemma scattered {p} (hp : Probe s.w p) :
    WOver (intQ (s.run.dm * p)) tWeight univ sharper := by
  have hm := (hs.good.sym.dm.mul hp.sym).intQ
  refine WOver.toT ?_ hm.core
  intro x hx _ i
  by_cases he : intQ (s.run.dm * p) i x = 0
  · rw [he, norm_zero]
    exact mul_nonneg ((pWeight x).nonneg_eval _) (Cost.eval_nonneg (by cost_le) _)
  refine norm_intQ_width hx fun q hq => ?_
  let z := Frame.z x
  have hpoint : (x, q) ∈ QPatch z q := mem_qPatch_self (x, q)
  suffices ∃ c : Cost, ‖s.run.dm i (x, q)‖ ≤ (pWeight x).eval i * c.eval i ∧
      qWidth q * c.eval i ≤ sharper.eval i by
    obtain ⟨c, ho, hc⟩ := this
    refine (mul_le_mul_of_nonneg_left ((hp.coef ..).trans ho) (qWidth_nonneg q)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hc ((pWeight x).nonneg_eval _)
  have basic := hs.good.dm.bound z q (x, q) hq hpoint i
  have hbase : qWidth q * (majorant s.b q * (‖eps‖ * ‖D‖ ^ 220)) ≤ tight.k :=
    width_mul (width_majorant ..) (by cost_le)
  rcases Label.cases i with hik | hi | hi
  · -- K: the global particle bound is too expensive. Moment support
    -- puts us within the core range instead.
    have hc := hm.core _ _ hx he
    rw [s.w.norm_κ_eq hik.not_low, hik.norm_k] at hc
    have hz : ‖z‖ ≤ ‖D‖ :=
      ((le_div_iff₀ (by tfast : 0 < ‖K‖)).mpr hc).trans (by tfast)
    refine ⟨_, hs.good.dm.core z q (fun h => h.1.not_ge hz) _ hq hpoint i, ?_⟩
    rw [Cost.eval_k _ hik, Cost.eval_k _ hik]
    exact hbase
  · -- D: for plate accuracy, detune in the first band; exploit
    -- the better mass budget in the second.
    by_cases hw : ‖q - 1‖ ≤ ‖D‖ ^ 2 / ‖K‖
    · have hz : ¬ ZRight ‖B‖ z :=
        fun h => hi.not_low (hm.core.low_far hx h.1 he)
      have hd := lt_of_not_ge (Frozen.Compare.plate_off s.w hq.2 hw hi)
      have price := gain_patch hs.good.sym.dm (hs.good.dm.travel z q hz) hq hpoint
        (s.w.zMax_le.trans_lt hd)
      refine ⟨_, (le_mul_of_one_le_left (norm_nonneg _) hd.le).trans price, ?_⟩
      rw [Cost.eval_d _ hi, Cost.eval_d _ hi]
      exact width_mul (width_majorant ..) (by cost_le)
    · refine ⟨_, basic, ?_⟩
      rw [Cost.eval_d _ hi, Cost.eval_d _ hi]
      exact width_mul (width_majorant_off _ hw) (by cost_le)
  · refine ⟨_, basic, ?_⟩
    rw [Cost.eval_low _ hi, Cost.eval_low _ hi]
    exact hbase

variable [GrateGood]

lemma incident {p} (hp : Probe s.w p) :
    WOver (s.signal p) tWeight univ tight := by
  refine WOver.toT ?_ (hs.macro_signal hp).core
  have ho := hp.over (hs.inject.size hs.program.size)
  intro x hx _ i
  refine norm_intQ_width hx fun q hq => ?_
  by_cases he : s.inj i (x, q) = 0
  · rw [mul_comm s.inj, hp.sole.mul_apply,
      TrigonometricField.mul_apply, he, mul_zero, norm_zero, mul_zero]
    exact mul_nonneg ((pWeight x).nonneg_eval _) (Cost.eval_nonneg (by cost_le) _)
  have hd := hs.inject.detune _ _ hq he
  have hw : qWidth q ≤ ‖D‖ / ‖K‖ := by
    rcases hs.inj_label (show s.inj i ≠ 0 from fun h => he (by rw [h]; rfl)) with h | h
    · exact min_le_of_left_le (hd.nearK h)
    · exact min_le_of_right_le ((hd.nearD h).trans (by tfast))
  refine (mul_le_mul hw (ho (x, q) hq trivial i) (norm_nonneg _) (by tfast)).trans ?_
  rw [mul_left_comm, ← Cost.eval_smul]
  exact mul_le_mul_of_nonneg_left (Cost.monotone_eval (by cost_le) _) ((pWeight x).nonneg_eval _)

lemma delta_probe {p} (hp : Probe s.w p) :
    WOver (s.diff p p) tWeight univ tight := by
  rw [diff_signal]
  exact (hs.incident hp).add_same ((hs.scattered hp).mono (by cost_le))

public lemma n_bound :
    WOver s.out.n tWeight univ tight := by
  rw [← diff_one]; exact hs.delta_probe .one

public lemma j_bound :
    WOver s.out.j tWeight univ tight := by
  rw [out_j]
  refine (hs.delta_probe .speed).add_same (on_patches fun z => ?_)
  exact (hs.over_meas hs.good.sym.du (hs.good.du.bound z) (by positivity)).mono (by cost_le)

open IsUltrametricDist

/-- Mass on D labels: accurate comparison with the grating program. -/
public lemma n_plate :
    ‖(s.out.n - if s.b = .core then liftY s.drive.gr else 0).part Label.isD‖ ≤ plateErr := by
  have he : (if s.b = .core then liftY s.drive.gr else 0) = liftY s.prog := by
    unfold prog
    split
    · rfl
    · exact (ContinuousLinearMap.map_zero _).symm
  rw [he, ← diff_one, diff_signal, signal, mul_one, mul_one, add_sub_right_comm]
  refine Packet.norm_le fun i x hx => ?_
  classical
  by_cases hi : i.isD
  · simp only [Pack.part_apply, hi, ite_true, Pack.add_apply, TrigonometricField.add_apply]
    have g := (hs.scattered .one).plain x hx trivial i
    rw [mul_one, Cost.eval_d _ hi] at g
    refine (norm_add_le_max ..).trans (max_le ?_ g)
    have h := (hs.inject.moment hs.program.size).plain x hx trivial i
    rw [Cost.eval_d _ hi] at h
    exact h.trans (by cost_le)
  · simp only [Pack.part_apply, hi, ite_false, TrigonometricField.zero_apply, norm_zero]
    tfast

end OK
end Tick

/-! ## Upstream estimates -/

namespace Tick

private lemma lscale (f : Ypk →L[𝓒] Ypk) (p) : f (D • p) = D • f p :=
  f.map_smul_of_tower _ _

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]

abbrev left : Set X := Column (Iio 0)

lemma left_open : IsOpen (left : Set X) :=
  isOpen_Iio.preimage Frame.z.continuous

lemma left_active (μ) : (left : Set X) ⊆ Column (active μ) := fun _ hx =>
  front_active μ (fun h => h.2.not_gt hx)

end

abbrev upCost (z : 𝓡) (i : ℕ) := Cost.const (Real.exp (-5.05) * zGain z ^ i)

/-- Upstream order, with a separate order for the angular mean. -/
structure Paid (w : Width) (f : Ypk) (i j : ℕ) : Prop where
  sym : Macro w f
  cost {z} : ZLeft ‖B‖ z → WOver f tWeight (ZPatch z) (upCost z i)
  extra {z} : ZLeft ‖B‖ z → WOver (mean f) tWeight (ZPatch z) (upCost z j)

lemma upCost_nonneg (z i) : 0 ≤ upCost z i :=
  Cost.const_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (zGain_pos z).le _))

lemma upCost_next (z i) : zGain z • upCost z i ≤ upCost z (i + 1) :=
  Cost.le_of_eval_le fun l => by
    rw [Cost.eval_smul, Cost.eval_const, Cost.eval_const, pow_succ, mul_comm (zGain z), mul_assoc]

lemma left_near {z z'} (hl : ZLeft ‖B‖ z) (h : ZNear .narrow z z') :
    ZLeft ‖B‖ z' := hl.near Width.narrow.inv_zMax_lt.le h

namespace Paid
variable {w : Width} {f g : Ypk} {i j : ℕ}

lemma single (hs : Macro w f)
    (hc : ∀ z, ZLeft ‖B‖ z → WOver f tWeight (ZPatch z) (upCost z i)) : Paid w f i i :=
  ⟨hs, hc _, fun h => (hc _ h).mean⟩

lemma of_left (hf : Paid w f i j) (hs : Macro w g) (he : Agree left g f) :
    Paid w g i j where
  sym := hs
  cost hl x hx hr l := by rw [he l x hx (left_near hl hr).2]; exact hf.cost hl x hx hr l
  extra hl x hx hr l := by rw [he.mean l x hx (left_near hl hr).2]; exact hf.extra hl x hx hr l

lemma lower (hf : Paid w f (i + 1) j) : Paid w f i j :=
  ⟨hf.sym, fun {z} hl => (hf.cost hl).le (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (zGain_pos z).le (zGain_le z) i.le_succ)
    (Real.exp_pos _).le), hf.extra⟩

lemma add (hf : Paid w f i j) (hg : Paid w g i j) : Paid w (f + g) i j where
  sym := hf.sym.add hg.sym
  cost hl := (hf.cost hl).add_same (hg.cost hl)
  extra hl := by rw [map_add]; exact (hf.extra hl).add_same (hg.extra hl)

lemma neg (hf : Paid w f i j) : Paid w (-f) i j where
  sym := hf.sym.neg
  cost hl := (hf.cost hl).neg
  extra hl := by rw [map_neg]; exact (hf.extra hl).neg

lemma sub (hf : Paid w f i j) (hg : Paid w g i j) : Paid w (f - g) i j := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma dz (hf : Paid w f i j) : Paid w (dz f) (i + 1) (j + 1) where
  sym := hf.sym.dz
  cost hl :=
    ((hf.cost hl).dz_far hf.sym hl.1 (.inr fun h => hl.2.not_gt h.2)).mono (upCost_next _ _)
  extra hl := by
    rw [← pd_mean]
    exact ((hf.extra hl).dz_far hf.sym.mean hl.1 (.inr fun h => hl.2.not_gt h.2)).mono
      (upCost_next _ _)

lemma da (hf : Paid w f i j) (k) : Paid w (da f) i k where
  sym := hf.sym.da
  cost hl := (hf.cost hl).da
  extra _ := by rw [mean_da]; exact WOver.zero.mono (upCost_nonneg _ _)

end Paid

/-! ### Divergence identity for the upstream mass

Costing the mass by the retarded fluxes is why an upstream
iteration is feasible without burning time-rate gains.
-/

lemma free_zero_left {f : Qpkt} (hf : Silent f) (h : Agree left (travel f) 0) :
    Agree left f 0 := by
  rw [← ret_left hf]
  intro i x hx hl
  change _ = 0
  apply norm_le_zero_iff.mp
  exact ret_bound hf.travel hx fun y hy hyx _ _ => by
    rw [h i y hy (hyx.trans_lt hl), Pack.zero_apply,
      TrigonometricField.zero_apply, norm_zero, mul_zero]

variable [Base] [GratingSpectrum]

/-- Retarded mass-weighted primitive at fixed q. -/
def flux (s : Tick) (p) := ret (s.m * p)

namespace OK
variable {s : Tick} (hs : s.OK)
include hs

lemma divergence :
    Agree left s.run.dm (-(dz (s.flux s.run.du) + da (s.flux s.v))) := by
  have hu := hs.good.silent.du.mul_left s.m
  have hv := hs.silent_v.mul_left s.m
  have h : Agree left (s.run.dm + (dz (s.flux s.run.du) + da (s.flux s.v))) 0 := by
    refine free_zero_left (hs.good.silent.dm.add (hu.ret.dz.add hv.ret.da)) ?_
    rw [map_add, map_add, ← dz_travel, ← da_travel, flux, flux, ret_right hu, ret_right hv, s.v_eq]
    have hf := hs.good.ready.old.mass_left s.run
    exact (hf.symm.mono (fun _ hl => lt_trans hl (cpowN_pos _))).trans
      (hs.good.equation.dm.mono (left_active s.μ))
  intro i x hx hz
  exact eq_neg_of_add_eq_zero_left (h i x hx hz)

lemma paid_flux {p} (hp : CompactSym s.w p) (hq : Silent p) (hv : VelBounds p)
    {b} (hb : Probe s.w b) :
    Paid s.w (intQ (s.flux p * b)) 0 0 := by
  have hu := hs.compact_m.mul hp
  have hsu := hq.mul_left s.m
  have hm := ((hu.ret hsu).mul hb.sym).intQ
  refine .single hm fun z hl => WOver.toT (wover_intQ_width ?_) hm.core
  intro q
  refine ⟨.const (majorant s.b q * Real.exp (-4.69)), hb.over ?_, ?_⟩
  · refine (retarded_patch hu hsu ?_).1
    intro b a near le
    have ha := (left_near hl near).of_le le
    refine ⟨_, (hs.good.m a q).cmul ((hv.up a ha).onQ q), Cost.const_le_const ?_⟩
    cost_le [zGain_pos a, zSpan_pos a, zGain_mul_le a, majorant_nonneg s.b q]
  · exact Cost.const_le_const (width_mul (width_majorant ..) (by cost_le [zGain_pos z]))

/-- Derivatives on retarded fluxes, priced *after* taking moments
(which gives the axial gain; angular derivative free after mean). -/
lemma paid_scattered {p} (hp : Probe s.w p) :
    Paid s.w (intQ (s.run.dm * p)) 0 1 := by
  have hu := hs.paid_flux hs.good.sym.du hs.good.silent.du hs.good.du hp
  have hv := hs.paid_flux hs.compact_v hs.silent_v (s.v_eq.symm ▸ hs.good.dv) hp
  have h := Agree.intQ (hs.divergence.mul_right p)
  refine (hu.dz.lower.add (hv.da 1)).neg.of_left
    (hs.good.sym.dm.mul hp.sym).intQ ?_
  rw [← vert_intQ.dz, ← vert_intQ.da, pd_mul, da_mul, hp.axial, hp.sole.da_eq, mul_zero,
    mul_zero, add_zero, add_zero, ← map_add, ← map_neg]
  rwa [neg_mul, add_mul] at h

/-! ### Upstream moment hierarchy -/

lemma paid_signal [GrateGood] {p} (hp : Probe s.w p) :
    Paid s.w (s.signal p) 0 1 := by
  refine Paid.lower (.single (hs.macro_signal hp) ?_)
  intro z hl x hx hr i
  rw [hs.signal_far hp hx (left_near hl hr).1, norm_zero]
  exact mul_nonneg ((tWeight x).nonneg_eval _) (Cost.eval_nonneg (upCost_nonneg _ _) _)

/-- If the integrand is already small enough, no need for integration by parts. -/
lemma paid_direct {p} (hp : CompactSym s.w p) {i : ℕ}
    (ho : ∀ z, ZLeft ‖B‖ z → WOver p pWeight (ZPatch z)
      (.const (Real.exp (-4.7) * zGain z ^ i))) :
    Paid s.w (s.meas p) i i := by
  refine .single (hs.macro_meas hp) fun z hl =>
    (hs.over_meas hp (ho z hl) (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (zGain_pos _).le _))).mono ?_
  rw [← mul_assoc]
  exact Cost.le_of_eval_le fun l => by
    rw [Cost.eval_const, Cost.eval_const]
    exact mul_le_mul_of_nonneg_right (by tfast) (pow_nonneg (zGain_pos _).le _)

lemma over_v {z} (hl : ZLeft ‖B‖ z) :
    WOver s.v pWeight (ZPatch z) (.const (Real.exp (-4.84) * zGain z)) := by
  rw [s.v_eq]; exact hs.good.dv.up z hl

lemma paid_k : Paid s.w (s.meas s.v) 1 1 :=
  hs.paid_direct hs.compact_v fun z hl => (hs.over_v hl).mono (by cost_le [zGain_pos z])

lemma paid_vv : Paid s.w (s.meas (s.v * s.v)) 2 2 :=
  hs.paid_direct (hs.compact_v.mul hs.compact_v) fun z hl =>
    ((hs.over_v hl).mul (hs.over_v hl)).mono (by cost_le [zGain_pos z])

lemma paid_force_z : Paid s.w (s.meas (s.mater s.u)) 2 2 :=
  hs.paid_direct (hs.compact_mater hs.compact_u) fun z hl =>
    (hs.good.up_Du z hl).mono (by cost_le [zGain_pos z])

lemma paid_force_a : Paid s.w (s.meas (s.mater s.v)) 2 2 :=
  hs.paid_direct (hs.compact_mater hs.compact_v) fun z hl =>
    (hs.good.up_Dv z hl).mono (by cost_le [zGain_pos z])

lemma over_u {z} (hl : ZLeft ‖B‖ z) :
    WOver s.u pWeight (ZPatch z) (.const 1) := by
  rw [s.u_eq]
  exact ((over_speed _ _).add (hs.good.du.up z hl)).mono
    (by cost_le [zGain_pos z, zGain_le z])

lemma paid_vu : Paid s.w (s.meas (s.v * s.u)) 1 1 :=
  hs.paid_direct (hs.compact_v.mul hs.compact_u) fun z hl =>
    ((hs.over_v hl).mul (hs.over_u hl)).mono (by cost_le [zGain_pos z])

variable [GrateGood]

lemma paid_static {p} (hp : Probe s.w p) :
    Paid s.w (s.diff p p) 0 1 := by
  rw [diff_signal]; exact (hs.paid_signal hp).add (hs.paid_scattered hp)

lemma paid_n : Paid s.w s.out.n 0 1 := by
  rw [← diff_one]; exact hs.paid_static .one

lemma paid_j : Paid s.w s.out.j 0 1 := by
  rw [out_j]
  refine (hs.paid_static .speed).add ?_
  have h : Paid s.w (s.meas s.run.du) 1 1 :=
    hs.paid_direct hs.good.sym.du fun z hl =>
      (hs.good.du.up z hl).mono (by cost_le [zGain_pos z])
  exact h.lower

lemma paid_uu :
    Paid s.w (s.diff (s.u * s.u) (speed * speed)) 0 1 := by
  have hid : s.u * s.u - speed * speed = (s.u + speed) * s.run.du := by rw [s.u_eq]; ring
  rw [diff_split, hid]
  have h : Paid s.w (s.meas ((s.u + speed) * s.run.du)) 1 1 :=
    hs.paid_direct ((hs.compact_u.add compact_speed).mul hs.good.sym.du) fun z hl =>
      (((hs.over_u hl).add (over_speed _ _)).mul (hs.good.du.up z hl)).mono (by cost_le [zGain_pos z])
  exact (hs.paid_static (.mul .speed .speed)).add h.lower

lemma paid_nt : Paid s.w (dt s.out.n) 1 2 :=
  (hs.paid_j.dz.neg.sub (hs.paid_k.da 2)).of_left hs.paid_n.sym.dt
    (hs.dt_n.mono (left_active _))

lemma paid_jt : Paid s.w (dt s.out.j) 1 2 :=
  ((hs.paid_force_z.lower.sub hs.paid_uu.dz).sub (hs.paid_vu.da 2)).of_left
    hs.paid_j.sym.dt (hs.dt_j.mono (left_active _))

lemma paid_kt : Paid s.w (dt (s.meas s.v)) 2 2 :=
  ((hs.paid_force_a.sub hs.paid_vu.dz).sub (hs.paid_vv.da 2)).of_left
    hs.paid_k.sym.dt (hs.dt_k.mono (left_active _))

lemma paid_ntt : Paid s.w (dt (dt s.out.n)) 2 3 := by
  have h := (hs.dt_n.mono (left_active _)).dt left_open
  rw [map_sub, map_neg, pd_da, pd_comm (w := Frame.ez)] at h
  exact (hs.paid_jt.dz.neg.sub (hs.paid_kt.da 3)).of_left hs.paid_n.sym.dt.dt h

/-! ### Conclusion -/

lemma upstream {z} (hz : ZLeft ‖B‖ z) : Mom.Up z (D • s.out) where
  n := ((hs.paid_n.cost hz).smul D).mono (by cost_le [zGain_pos z])
  nt := by
    rw [show (D • s.out).n = D • s.out.n from rfl, lscale]
    exact ((hs.paid_nt.cost hz).smul D).mono (by cost_le [zGain_pos z])
  ntt := by
    rw [show (D • s.out).n = D • s.out.n from rfl, lscale, lscale]
    exact ((hs.paid_ntt.cost hz).smul D).mono (by cost_le [zGain_pos z])
  j := by
    rw [show (D • s.out).j = D • s.out.j from rfl, lscale]
    exact ((hs.paid_j.extra hz).smul D).mono (by cost_le [zGain_pos z])
  jt := by
    rw [show (D • s.out).j = D • s.out.j from rfl, lscale, lscale, pd_mean]
    exact ((hs.paid_jt.extra hz).smul D).mono (by cost_le [zGain_pos z])
  g := ((hs.g_up hz).smul D).mono (by cost_le [zGain_pos z])

public lemma strict : Mom.Box s.μ s.w (D • s.out) where
  good := ⟨hs.out_good.n.smul D, hs.out_good.j.smul D, hs.out_good.g.smul D⟩
  n := rescale hs.n_bound
  j := rescale hs.j_bound
  g z := rescale (hs.g_bound z)
  up _ := hs.upstream

end HarmonicTransfer.ElasticDrive.Tick.OK

end

end OAI.MathematicalPhysics.NavierStokes
