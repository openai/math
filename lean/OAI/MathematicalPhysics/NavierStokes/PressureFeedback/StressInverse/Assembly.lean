module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Filter
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.VerticalSmoothingByAverage
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Press


open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.StressInverse.ProbeBudget

open MovingDomain Analysis.AsymptoticField Set VerticalFilter Filter Topology
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

set_option autoImplicit false

variable [Scale] [Params]

/-- Workspace in anchor coordinates. -/
def berth (d : ProbeBudget) : MovingDomain.Ledger AsymptoticVector3 where
  clock := d.clock.restrict d.days
  dom := d.days ×ˢ univ
  cap := fun _ => cap d.tier.H d.tier.Z

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-! ## Transport -/

/-- `f` on the berth is `g` transported to anchor coordinates,
extended by zero, with local vanishing outside the spatial chart.
Passes to derivatives. -/
structure Stored (d : ProbeBudget) (f g : ST → E) : Prop where
  reg : RegularOn f d.berth.dom
  agree : ∀ p ∈ d.floorplan, f (d.anchorPoint p) = g p
  blank : ∀ p ∈ d.berth.dom, p.2 ∉ d.omega → f =ᶠ[𝓝 p] (fun _ => 0)

/-- Support safeguard for original (undifferentiated) transport. -/
abbrev Safe (d : ProbeBudget) (f : ST → E) :=
  MovingDomain.Inside univ (d.anchorPoint '' (d.floorplan ∩ d.floor)) f

variable {d : ProbeBudget} {f g : ST → E} {C : ℝ} {p : ST}

namespace Climate

variable (h : d.Climate)
include h

lemma berth_anchor (hp : p ∈ d.floorplan) : d.anchorPoint p ∈ d.berth.dom :=
  ⟨h.days (q := p) hp, mem_univ _⟩

lemma anchor_travel : MovingDomain.Travel d.floorplan (fun z => d.psi z.2) where
  op := h.open_floor
  reg := h.anchorPoint_reg.snd
  det _ hp := h.psi_change.det _ (h.floor_eq.le hp).2
  inj _ _ hx _ hy := h.psi_change.inj (h.floor_eq.le hx).2 (h.floor_eq.le hy).2

lemma store [ModelVectorSpace E E₀] (hg : RegularOn g d.floorplan)
    (hi : MovingDomain.Inside d.floorplan d.floor g) :
    ∃ f, d.Stored f g ∧ d.Safe f := by
  have hb : MovingDomain.Inside d.floorplan (d.days ×ˢ d.body) g :=
    fun _ hp hn => ⟨h.days hp, (hi hp hn).2⟩
  have tr := h.anchor_travel
  refine ⟨_, ⟨tr.reg_put h.body_inlage hg hb, fun _ hp => tr.put_apply hp, ?_⟩,
    tr.inside_put (fun _ hp hn => ⟨hp, hi hp hn⟩)⟩
  intro p hp hw
  apply tr.eventually_put_off h.body_inlage hb hp.1
  rintro ⟨q, hq, rfl⟩
  exact hw (h.psi_mem (h.floor_eq.le hq).2)

lemma dirDerivWithin_agree (hs : d.Stored f g) (hp : p ∈ d.floorplan) (v : ST) :
    dirDerivWithin univ v (fun z => f (d.anchorPoint z)) p = dirDerivWithin univ v g p :=
  MovingDomain.dirDerivWithin_congr (mem_of_superset (h.open_floor.isOpen.mem_nhds hp)
    (fun _ hq => hs.agree _ hq)) v

variable [HarmonicTransfer.FarApart]

lemma berth_ok : d.berth.OK :=
  ledger_ok_const d.tier.H_pos d.tier.H_Z h.day_clock (fun hp => hp.1)
    (fun hp hs => ⟨h.same_days hp.1 hs.1, mem_univ _⟩)

lemma reg_at_anchor (hf : RegularOn f d.berth.dom) (hp : p ∈ d.floorplan) :
    RegularAt f (d.anchorPoint p) :=
  hf.regAt (h.berth_ok.open_dom.mem_nhds (h.berth_anchor hp))

lemma stored_dirDerivWithin (hs : d.Stored f g) (v : ST) {k : ST → E}
    (he : ∀ q ∈ d.floorplan, dirDerivWithin univ v f (d.anchorPoint q) = k q) :
    d.Stored (dirDerivWithin univ v f) k := by
  refine ⟨hs.reg.cds_univ h.berth_ok.open_dom [v], he, fun q hq hw => ?_⟩
  filter_upwards [(hs.blank q hq hw).eventuallyEq_nhds] with r hr
  exact (MovingDomain.dirDerivWithin_congr hr v).trans (dirDerivWithin_const 0 v)

lemma stored_dot (hs : d.Stored f g) : d.Stored (MovingDomain.dot f) (MovingDomain.dot g) :=
  h.stored_dirDerivWithin hs (1, 0) fun _ hq =>
    (h.dot_anchor_comp hq (h.reg_at_anchor hs.reg hq)).symm.trans (h.dirDerivWithin_agree hs hq _)

lemma stored_anchored (hs : d.Stored f g) (i) :
    d.Stored (dirDerivWithin univ (0, asymptoticUnitVec i) f) (d.anchored i g) :=
  h.stored_dirDerivWithin hs _ fun _ hq =>
    (h.anchored_comp hq (h.reg_at_anchor hs.reg hq) i).symm.trans (h.dirDerivWithin_agree hs hq _)

/-! ### Prices -/

omit h [Params] [HarmonicTransfer.FarApart] in
lemma stay {L : MovingDomain.Ledger AsymptoticVector3} (k : L.OK) (hp : p ∈ L.dom)
    {w : 𝓡} (hw : w ∈ L.clock.width p.1) {a : 𝓡} (ha : a ∈ MovingDomain.slit) :
    (p.1 + a * w, p.2) ∈ L.dom :=
  k.time_mem hp (k.clock.same_slit (k.time hp) hw ha)

lemma stored_time (hs : d.Stored f g) (hg : MovingDomain.LineExtensionBound d.daybook g C) :
    MovingDomain.Timely d.berth f C := by
  rintro ⟨t, x⟩ hp w hw
  by_cases hx : x ∈ d.omega
  · obtain ⟨y, hy, rfl⟩ := h.psi_image.ge hx
    have hq := h.day_mem hp.1 hy
    exact (hg.time_fare h.daybook_ok hq hw).congr (fun _ ha =>
      hs.agree _ (stay h.daybook_ok hq hw ha))
  · exact ((LineExtensionBound.zero _).mono hg.nonneg).congr (fun _ ha =>
      (hs.blank _ (stay h.berth_ok hp hw ha) hx).self_of_nhds)

variable [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

lemma stored_slice (hs : d.Stored f g) (hg : MovingDomain.LineExtensionBound d.daybook g C)
    {t} (ht : t ∈ d.days) (x) :
    JetBound {v | ‖v‖ ≤ d.tier.H⁻¹ ∧ v 2 = 0} (MovingDomain.freeze f t) x C := by
  by_cases hx : x ∈ d.omega
  · have hm : SurjOn d.psi d.omega d.omega := h.psi_image.ge
    have hj := (hg.slice h.daybook_ok ht.1).cjet_slice h.daybook_ok ht.1
      (h.day_mem ht (hm.mapsTo_invFunOn hx))
    refine (hj.comp (h.psi_inverse_jet (h.z_lb ht.1) hx)).congr ?_
    filter_upwards [h.psi_change.nhds hx] with z hz
    simpa [anchorPoint, hm.rightInvOn_invFunOn hz] using
      hs.agree _ (h.day_mem ht (hm.mapsTo_invFunOn hz))
  · refine ((JetBound.const 0).mono (by simpa using hg.nonneg)).congr ?_
    exact (hs.blank (t, x) ⟨ht, mem_univ _⟩ hx).comp_tendsto
      (show ContinuousAt (fun y => (t, y)) x by fun_prop)

lemma horizontal (hs : d.Stored f g) (hg : MovingDomain.LineExtensionBound d.daybook g C)
    {t} (ht : t ∈ d.days) :
    Horizontal d.tier.H (MovingDomain.freeze f t) C := by
  intro x v hv
  obtain ⟨c, hc, hv'⟩ := MovingDomain.exists_dilator hv.1
  exact MovingDomain.fare_of_cjet (hs.reg.holdLeft ht) isOpen_univ (fun _ _ => trivial)
    (fun _ _ => h.stored_slice hs hg ht _) hc
    ⟨by rw [norm_smul]; exact hv'.le, by simp [hv.2]⟩

end Climate

/-! ## Filter -/

variable [HarmonicTransfer.FarApart] [ModelVectorSpace E E₀]

abbrev berthFilter (d : ProbeBudget) (f : ST → E) :=
  average stepDot ((0 : 𝓡), up d.tier.Z) f

namespace Climate
variable (h : d.Climate)
include h

omit [ModelVectorSpace E E₀] in
lemma berth_smooth (hr : RegularOn f d.berth.dom) :
    Smoothable d.berth.dom ((0 : 𝓡), up d.tier.Z) f where
  op := h.berth_ok.open_dom
  shift _ hp _ := ⟨by simpa using hp.1, mem_univ _⟩
  reg := hr

variable [FiniteDimensional 𝓡 E]

lemma timely_average {k : 𝓡 → 𝓡} (hk : VerticalFilter.Weight k)
    (hr : RegularOn f d.berth.dom) (hf : MovingDomain.Timely d.berth f C) :
    MovingDomain.Timely d.berth (average k ((0 : 𝓡), up d.tier.Z) f) C := by
  intro p hp w hw
  refine (h.berth_smooth hr).fare_basic hk (by fun_prop)
    (fun _ ha => stay h.berth_ok hp hw ha) (fun t => ?_)
  simpa using hf (p.1, p.2 + t • up d.tier.Z) ⟨hp.1, mem_univ _⟩ w hw

lemma lineExtensionBound_berthFilter (hs : d.Stored f g)
    (hg : MovingDomain.LineExtensionBound d.daybook g C) :
    MovingDomain.LineExtensionBound d.berth (d.berthFilter f) C := by
  refine LineExtensionBound.of_both h.berth_ok hg.nonneg
    ((h.berth_smooth hs.reg).regular_average bump.reg).ni
    (h.timely_average bump hs.reg (h.stored_time hs hg)) ?_
  intro p hp v hv
  have l := lineExtensionBound_smoothed d.tier.H_pos d.tier.H_Z hg.nonneg
    (hs.reg.holdLeft hp.1) (h.horizontal hs hg hp.1)
  simpa [berthFilter, average] using l.fare ((space_ok ..).ray (mem_univ p.2) hv)

lemma dot_berthFilter (hs : d.Stored f g)
    (hg : MovingDomain.LineExtensionBound d.daybook (MovingDomain.dot g) C) :
    MovingDomain.LineExtensionBound d.berth (MovingDomain.dot (d.berthFilter f)) C :=
  (h.lineExtensionBound_berthFilter (h.stored_dot hs) hg).congr fun _ hp =>
    (h.berth_smooth hs.reg).dirDerivWithin_average bump.reg hp (1, 0)

lemma error_berthFilter (hs : d.Stored f g)
    (hg : MovingDomain.LineExtensionBound d.daybook (d.anchored 2 g) C) :
    MovingDomain.Timely d.berth (fun p => d.berthFilter f p - f p) (C / d.tier.Z) := by
  have hv : MovingDomain.Timely d.berth (dirDerivWithin univ (0, up d.tier.Z) f) (C / d.tier.Z) := by
    intro p hp w hw
    have l := (LineExtensionBound.const _ (width d.tier.Z)).smul
      (h.stored_time (h.stored_anchored hs 2) hg p hp w hw)
    simpa only [norm_width (d.tier.H_pos.trans_le d.tier.H_Z), div_eq_inv_mul,
      ← dirDerivWithin_smul_dir, Prod.smul_mk, smul_zero, up] using l
  intro p hp w hw
  have hb := h.berth_smooth hs.reg
  exact (h.timely_average cut (hb.diff _).reg hv p hp w hw).congr fun _ ha =>
    hb.residual (stay h.berth_ok hp hw ha)

/-! ## Pullback -/

lemma paid_comp (hf : MovingDomain.LineExtensionBound d.berth f C) :
    MovingDomain.LineExtensionBound d.paid (fun p => f (d.anchorPoint p)) C := by
  have hb := h.berth_ok
  have hp := h.layout.paidOK
  have hr := (hf.reg hb.sheet).comp h.anchorPoint_reg (fun _ => h.berth_anchor)
  refine LineExtensionBound.of_slice hp hf.nonneg hr.ni ?_
    (fun p hq => hf.timely hb (d.anchorPoint p) (h.berth_anchor hq))
  intro t ht
  refine (LineExtensionBound.slice_of_cjet hp ht hf.nonneg (hr.freeze t) ?_).filed
  intro x hx
  have hm := h.berth_anchor (p := (t, x)) hx
  exact ((hf.slice hb hm.1).cjet_slice hb hm.1 hm).comp
    (h.psi_jet (h.floor_eq.le hx).2)

lemma paid_dot_comp (hr : RegularOn f d.berth.dom)
    (hf : MovingDomain.LineExtensionBound d.berth (MovingDomain.dot f) C) :
    MovingDomain.LineExtensionBound d.paid (MovingDomain.dot (fun p => f (d.anchorPoint p))) C :=
  (h.paid_comp hf).congr fun _ hp => h.dot_anchor_comp hp (h.reg_at_anchor hr hp)

lemma paid_anchored_comp (hf : MovingDomain.LineExtensionBound d.berth f C) (i) :
    MovingDomain.LineExtensionBound d.paid
      (d.anchored i (fun p => f (d.anchorPoint p))) (d.tier.Z * C) := by
  have hz := d.tier.H_pos.le.trans d.tier.H_Z
  have l := label_lineExtensionBound (v := asymptoticUnitVec i) h.berth_ok hf hz
    (fun _ _ => norm_cap_asymptoticUnitVec_le d.tier.H_pos d.tier.H_Z _)
  rw [mul_comm]
  exact (h.paid_comp l).congr fun _ hp => h.anchored_comp hp
    (h.reg_at_anchor (hf.reg h.berth_ok.sheet) hp) i

end Climate

/-! ## Filter pulled back -/

def filterBack (d : ProbeBudget) (f : ST → E) (p) :=
  d.berthFilter f (d.anchorPoint p)

namespace Climate
variable (h : d.Climate)
include h

lemma filter_inside (ho : d.Safe f) : MovingDomain.Inside d.floorplan d.floor (d.filterBack f) := by
  rw [MovingDomain.inside_iff]
  intro p hp hn
  apply average_zero
  intro t ht
  apply ho.eq_zero (mem_univ _)
  rintro ⟨q, ⟨_, hl, hb⟩, eq⟩
  apply hn
  have et : q.1 = p.1 := by simpa [anchorPoint] using congrArg Prod.fst eq
  refine ⟨et ▸ hl, ?_⟩
  have hx := (h.floor_eq.le hp).2
  -- The body's column condition in anchor labels absorbs undoing the shift.
  have hm : d.psi p.2 + t • up d.tier.Z ∈ d.psi '' d.body :=
    ⟨q.2, hb, congrArg Prod.snd eq⟩
  obtain ⟨x, hb, he⟩ := unshift (d.tier.H_pos.trans_le d.tier.H_Z) h.columns.body ht hm
  exact h.psi_change.inj (h.body_omega hb) hx he ▸ hb

variable [FiniteDimensional 𝓡 E]

lemma filter_kernel (hs : d.Stored f g) (ho : d.Safe f)
    (L : E →ₗ[𝓡] E) (hz : ∀ q ∈ d.floorplan, L (g q) = 0)
    (hp : p ∈ d.floorplan) :
    L (d.filterBack f p) = 0 := by
  apply (h.berth_smooth hs.reg).map_zero bump.reg (h.berth_anchor hp) L
  intro x _
  by_cases hx : f x = 0
  · rw [hx, map_zero]
  obtain ⟨q, ⟨hq, _⟩, rfl⟩ := ho (mem_univ _) hx
  rw [hs.agree _ hq, hz q hq]

lemma filter_error {A : ℝ} (hs : d.Stored f g) (hg : MovingDomain.LineExtensionBound d.daybook g C)
    (ha : MovingDomain.LineExtensionBound d.daybook (d.anchored 2 g) A)
    (hp : MovingDomain.LineExtensionBound d.paid (d.filterBack f) C) :
    MovingDomain.LineExtensionBound d.daybook (fun p => d.filterBack f p - g p) (A / d.tier.Z) := by
  -- Already filed; a sharper time price suffices.
  refine ((hp.restrict h.daybook_paid).sub hg).filed.improve h.daybook_ok
    (div_nonneg ha.nonneg (d.tier.H_pos.le.trans d.tier.H_Z)) ?_
  intro p hm w hw
  exact (h.error_berthFilter hs ha _ (h.berth_anchor hm) w hw).congr fun _ ht =>
    congrArg (_ - ·) (hs.agree _ (stay h.daybook_ok hm hw ht)).symm

/-- Vertical filter on a stress. -/
public theorem filter_stress {S : Stress} {C D A : ℝ}
    (hs : MovingDomain.LineExtensionBound d.daybook S C)
    (hd : MovingDomain.LineExtensionBound d.daybook (MovingDomain.dot S) D)
    (hi : MovingDomain.Inside d.floorplan d.floor S)
    (hsymm : ∀ p ∈ d.floorplan, (S p).IsSymm)
    (ha : MovingDomain.LineExtensionBound d.daybook (d.anchored 2 S) A) :
    ∃ T, d.Filtered C D A S T := by
  obtain ⟨f, hf, ho⟩ := h.store (hs.reg h.daybook_ok.sheet) hi
  have hl := h.lineExtensionBound_berthFilter hf hs
  have hp := h.paid_comp hl
  refine ⟨d.filterBack f, hp, ?_, h.filter_inside ho, ?_,
    h.paid_anchored_comp hl, h.filter_error hf hs ha hp⟩
  · exact h.paid_dot_comp (hl.reg h.berth_ok.sheet) (h.dot_berthFilter hf hd)
  · let L : AsymptoticMatrix3 →ₗ[𝓡] AsymptoticMatrix3 :=
      (Matrix.transposeLinearEquiv ..).toLinearMap - LinearMap.id
    exact fun _ hm => sub_eq_zero.mp (h.filter_kernel hf ho L
      (fun q hq => sub_eq_zero.mpr (hsymm q hq)) hm)

end Climate
end PressureFeedback.StressInverse.ProbeBudget

end

end OAI.MathematicalPhysics.NavierStokes
