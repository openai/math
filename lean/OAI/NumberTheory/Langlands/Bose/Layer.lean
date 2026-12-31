module

public import OAI.NumberTheory.Langlands.Bose.Tray

/-! # Filling in layers above a convex homogeneous base -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor
open _root_.MeasureTheory Filter Topology


/-- Frobenius dilation on profiles. -/
def dilation (q : ℝ) (f : Space → ℝ) (z : Space) := q * f (q⁻¹ • z)

theorem dilation_pl (q) {f} (h : IsPL f) : IsPL (dilation q f) :=
  (h.comp_linear (q⁻¹ • LinearMap.id)).const_mul _

theorem dilation_mono {q} (hq : 0 ≤ q) : Monotone (dilation q) :=
  fun _ _ h _ => mul_le_mul_of_nonneg_left (h _) hq

@[simp] theorem dilation_supp {q} (hq : 0 < q) (t) :
    dilation q (suppFun t) = suppFun t := by
  ext z; rw [dilation, suppFun_smul _ (by positivity), mul_inv_cancel_left₀ hq.ne']

theorem supp_affSup {t : Finset Space} (ht : t.Nonempty) :
    IsAffSup (suppFun t) := by
  have : Nonempty (↥t) := ht.to_subtype
  let F := (⟨↥t, fun e => (e, 0)⟩ : Fan Space)
  apply F.convex.congr
  intro z
  obtain ⟨a, ha, e⟩ := suppFun_attain ht z
  have le (i) := Fan.le_prof (F.mem i) z
  refine le_antisymm (Fan.prof_le ?_) ?_
  · rintro _ ⟨⟨b, hb⟩, rfl⟩
    simpa only [F, aff, add_zero, real_inner_comm b z] using le_suppFun hb z
  · rw [e, real_inner_comm]
    simpa only [F, aff, add_zero] using le ⟨a, ha⟩

structure Layer (q : ℝ) (t : Finset Space) where
  one : 1 < q
  mem : 0 ∈ t
  F : Fan Space
  le : suppFun t ≤ F.prof
  near : F.prof =ᶠ[𝓝 0] suppFun t
  dil : dilation q F.prof ≤ F.prof

namespace Layer

variable {q : ℝ} {t : Finset Space} (S : Layer q t)

abbrev U := S.F.prof
def W := dilation q S.U

structure In (f : Space → ℝ) : Prop where
  pl : IsPL f
  ge : suppFun t ≤ f
  le : f ≤ S.U

def cap (c : ℝ) := S.U ⊓ (fun z => suppFun t z + c)

include S in
theorem nes : t.Nonempty := ⟨_, S.mem⟩

include S in
theorem pos : 0 < q := zero_lt_one.trans S.one

include S in
theorem base_pl : IsPL (suppFun t) := (supp_affSup S.nes).isPL

theorem bottom : S.In (suppFun t) := ⟨S.base_pl, le_rfl, S.le⟩
theorem top : S.In S.U := ⟨S.F.pl, S.le, le_rfl⟩

theorem cap_in {c} (hc : 0 ≤ c) : S.In (S.cap c) :=
  ⟨S.F.pl.min (S.base_pl.add (.const _)), le_inf S.le (fun _ => le_add_of_nonneg_right hc),
    inf_le_left⟩

variable {S} {f g : Space → ℝ}

theorem In.join (h : S.In f) (k : S.In g) : S.In (f ⊔ g) :=
  ⟨h.pl.max k.pl, h.ge.trans le_sup_left, sup_le h.le k.le⟩

theorem In.dilate (h : S.In f) : S.In (dilation q f) :=
  ⟨dilation_pl q h.pl, by simpa only [dilation_supp S.pos] using dilation_mono S.pos.le h.ge,
   (dilation_mono S.pos.le h.le).trans S.dil⟩

theorem In.near (h : S.In f) : f =ᶠ[𝓝 0] suppFun t := by
  filter_upwards [S.near] with z e
  exact le_antisymm ((h.le z).trans_eq e) (h.ge _)

theorem In.int (h : S.In f) (k : S.In g) (b) :
    Integrable (fun z => f z - g z) (beta b) :=
  (nu_calls b).integrable_pl (h.pl.sub k.pl)
    ((h.near.trans k.near.symm).mono (fun _ e => sub_eq_zero.mpr e))

variable (S)

theorem win : S.In S.W := S.top.dilate

theorem dil_cap (c) : dilation q (S.cap c) = S.W ⊓ S.cap (q*c) := by
  ext z
  simp only [dilation, cap, Pi.inf_apply]
  rw [mul_min_of_nonneg _ _ S.pos.le, mul_add]
  change min (S.W z) (dilation q (suppFun t) z + _) = _
  rw [dilation_supp S.pos, ← min_assoc, min_eq_left (S.win.le z)]

def due (b) (f : Space → ℝ) :=
  ∫ z, S.U z - (S.W ⊔ f) z ∂beta b

theorem due_nn (b) (h : S.In f) : 0 ≤ S.due b f :=
  integral_nonneg (fun _ => sub_nonneg.mpr (max_le (S.win.le _) (h.le _)))

theorem due_anti (b) (h : S.In f) (k : S.In g) (le : f ≤ g) :
    S.due b g ≤ S.due b f :=
  integral_mono (S.top.int (S.win.join k) _) (S.top.int (S.win.join h) _)
    (fun _ => sub_le_sub le_rfl (max_le_max le_rfl (le _)))

theorem due_step (b) (h : S.In f) {c} (hc : 0 ≤ c) :
    (∫ z, (f ⊔ S.cap (q*c)) z - (f ⊔ dilation q (S.cap c)) z ∂beta b)
       + S.due b (f ⊔ S.cap (q*c)) = S.due b f := by
  have i := h.join (S.cap_in (mul_nonneg S.pos.le hc))
  have j := h.join (S.cap_in hc).dilate
  unfold due
  rw [← integral_add (i.int j b) (S.top.int (S.win.join i) b), S.dil_cap]
  congr 1;ext z
  simp only [Pi.sup_apply, Pi.inf_apply]; grind

def tail (b c) := ∫ z, S.U z - S.cap c z ∂beta b

def foot (b c) := ∫ z, S.cap c z - suppFun t z ∂beta b

theorem tail_zero (b) : Tendsto (S.tail b) atTop (𝓝 0) := by
  rw [show 0 = ∫ _ : Space, (0:ℝ) ∂beta b from integral_zero _ _ |>.symm]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (S.top.int S.bottom b) ?_
  · filter_upwards [eventually_ge_atTop 0] with c hc
    exact (S.top.int (S.cap_in hc) _).1
  · filter_upwards [eventually_ge_atTop 0] with c hc
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (sub_nonneg.mpr ((S.cap_in hc).le z))]
    exact sub_le_sub le_rfl ((S.cap_in hc).ge z)
  · refine ae_of_all _ fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (S.U z - suppFun t z)] with c hc
    exact (sub_eq_zero.mpr (min_eq_left (sub_le_iff_le_add'.mp hc)).symm).symm

theorem foot_zero (b) : Tendsto (S.foot b) (𝓝[>] 0) (𝓝 0) := by
  conv_rhs => rw [show 0 = ∫ _ : Space, (0:ℝ) ∂beta b from integral_zero _ _ |>.symm]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (S.top.int S.bottom b) ?_
  · filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    exact ((S.cap_in hc.le).int S.bottom _).1
  · filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (sub_nonneg.mpr ((S.cap_in hc.le).ge z))]
    exact sub_le_sub ((S.cap_in hc.le).le z) le_rfl
  · refine ae_of_all _ fun z => tendsto_nhdsWithin_of_tendsto_nhds ?_
    have ct : Continuous (fun c => min (S.U z) (suppFun t z + c) - suppFun t z) := by fun_prop
    simpa only [cap, Pi.inf_apply, add_zero, min_eq_right (S.le z), sub_self] using ct.tendsto 0
end Layer
end OAI.NumberTheory.Langlands.Bose
