module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.EngineAPI

/-!
# Disintegration of the retarded pairing

Even at the time diagonal. Only needs step regularity on slots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open SpK Set Filter MeasureTheory

theorem Studio.closed_slot (C : Studio) :
    IsClosed {p : ℝ × ℝ | C.Slot p.1 p.2} := by
  simp only [Studio.Slot, ofPred_and]
  exact (isClosed_le continuous_const continuous_fst).inter <|
    (isClosed_le continuous_fst continuous_snd).inter <|
    (isClosed_le continuous_snd continuous_const).inter
      (isClosed_le (continuous_snd.sub continuous_fst) continuous_const)

namespace Sym

structure Safe (F : Sym) (C : Studio) (m : Band) (X Y : CFld) : Prop
    extends Envelope F 0 where
  x : Foot 0 X
  y : Foot 0 Y
  ret : C.Retards X Y
  regular : ∀ s t, C.Slot s t → F.Regular 0 m s t

namespace Safe

variable {F : Sym} {C : Studio} {m : Band} {X Y : CFld}
  (h : F.Safe C m X Y) (imp : Bool)
include h

local notation "beat" => fun s t => hit (kernel F m imp s t) X Y s t

theorem slot {s t : ℝ} (hst : s ≤ t) (hn : beat s t ≠ 0) : C.Slot s t :=
  h.ret _ _ hst (hit_support hn).1 (hit_support hn).2

theorem hit_on :
    ContinuousOn (Function.uncurry beat) {p : ℝ × ℝ | p.1 ≤ p.2} := by
  intro p hp
  by_cases hw : C.Slot p.1 p.2
  · have hk : SmoothAt 0 (fun z : ℝ × ℝ => F.kernel m imp z.1 z.2) p :=
      fun x y =>
      ((h.regular _ _ hw).kernel imp x y).comp
        (f := fun z => (z.1.1,z.1.2,z.2)) (p,x,y)
        (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
    exact (hk.hit h.x h.y contDiffAt_fst contDiffAt_snd).continuousAt.continuousWithinAt
  · let S := {p : ℝ × ℝ | p.1 ≤ p.2}
    refine continuousWithinAt_const (b := (0 : ℂ)) |>.congr_of_eventuallyEq_of_mem ?_ hp
    filter_upwards [self_mem_nhdsWithin (s := S) (a := p),
      mem_nhdsWithin_of_mem_nhds (C.closed_slot.isOpen_compl.mem_nhds hw)] with q hle hn
    exact by_contra (mt (h.slot imp hle) hn)

local notation "diag" => fun t d => beat (t-|d|) t

theorem continuous_diag :
    Continuous (Function.uncurry diag) :=
  (h.hit_on imp).comp_continuous (f := fun p : ℝ × ℝ => (p.1-|p.2|,p.1))
    ((continuous_fst.sub continuous_snd.abs).prodMk continuous_fst)
    (fun p => sub_le_self p.1 (abs_nonneg p.2))

theorem support_diag {t d : ℝ} (hn : diag t d ≠ 0) :
    t ∈ Icc C.lo C.hi ∧ |d| ≤ C.step :=
  let ⟨hl,hst,hr,hd⟩ := h.slot imp (sub_le_self _ (abs_nonneg _)) hn
  ⟨⟨hl.trans hst, hr⟩, sub_sub_cancel t |d| ▸ hd⟩

theorem inner (t : ℝ) : IntegrableOn (fun s => beat s t) (Iic t) := by
  have hc : Continuous (fun s => diag t (t-s)) :=
    (h.continuous_diag imp).comp (f := fun s => (t,t-s))
      (continuous_const.prodMk (continuous_const.sub continuous_id))
  have hi := hc.integrable_of_hasCompactSupport (μ := volume)
    (.of_support_subset_isCompact (isCompact_Icc (a := t-C.step) (b := t+C.step))
      (fun s hn => by
        have hh := abs_le.mp (h.support_diag imp hn).2
        exact ⟨sub_le_comm.mp hh.2, by linarith [hh.1]⟩))
  refine hi.integrableOn.congr_fun ?_ measurableSet_Iic
  intro s hs
  change beat (t- |t-s|) t = _
  rw [abs_of_nonneg (sub_nonneg.mpr hs), sub_sub_cancel]

theorem inner_diag (t : ℝ) :
    ∫ s in Iic t, beat s t = ∫ d in Icc 0 C.step, diag t d := by
  have : (volume : Measure ℝ).IsNegInvariant := by
    constructor
    change Measure.map (fun x : ℝ => -x) volume = volume
    simpa using Real.map_volume_mul_left (show (-1 : ℝ) ≠ 0 by simp)
  refine Eq.trans ((volume.measurePreserving_sub_left t).setIntegral_preimage_emb
    (Homeomorph.subLeft t).measurableEmbedding (fun s => beat s t) (Iic t)).symm ?_
  have he : (fun d => t-d) ⁻¹' Iic t = Ici 0 :=
    Set.ext fun x => sub_le_self_iff t (b := x)
  rw [he]
  refine Eq.trans (b := ∫ d in Ici (0:ℝ), diag t d)
    (setIntegral_congr_fun measurableSet_Ici (fun d hd => by
      dsimp only
      rw [abs_of_nonneg hd]))
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
      Icc_subset_Ici_self ?_)
  exact fun d hd => by_contra fun hn =>
    hd.2 ⟨hd.1, (le_abs_self d).trans (h.support_diag imp hn).2⟩

theorem continuous :
    Continuous (fun t => ∫ s in Iic t, beat s t) := by
  simp only [h.inner_diag imp]
  exact continuous_parametric_integral_of_continuous (h.continuous_diag imp) isCompact_Icc

theorem integrable_diag :
    Integrable (Function.uncurry diag) (volume.prod (volume.restrict (Icc 0 C.step))) :=
  (h.continuous_diag imp).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact
      ((isCompact_Icc (a := C.lo) (b := C.hi)).prod
        (isCompact_Icc (a := -C.step) (b := C.step)))
      (fun _ hn =>
        let ⟨ht, hd⟩ := h.support_diag imp hn
        ⟨ht, abs_le.mp hd⟩))

theorem integrable :
    Integrable (fun t => ∫ s in Iic t, beat s t) := by
  simp only [h.inner_diag imp]
  exact (h.integrable_diag imp).integral_prod_left

theorem retarded_diag :
    F.retarded m imp X Y = ∫ d in Icc 0 C.step, ∫ t, beat (t-d) t := by
  rw [retarded]
  simp only [h.inner_diag imp]
  rw [integral_integral_swap (h.integrable_diag imp)]
  exact setIntegral_congr_fun measurableSet_Icc (fun d hd => by
    dsimp only
    rw [abs_of_nonneg hd.1])

theorem integrable_line {d : ℝ} (hd : 0 ≤ d) :
    Integrable (fun t => beat (t-d) t) := by
  rw [← abs_of_nonneg hd]
  exact ((h.continuous_diag imp).comp (continuous_id.prodMk continuous_const))
    |>.integrable_of_hasCompactSupport
      (.of_support_subset_isCompact (isCompact_Icc (a := C.lo) (b := C.hi))
        fun _ hn => (h.support_diag imp hn).1)

end Safe
end Sym

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch
