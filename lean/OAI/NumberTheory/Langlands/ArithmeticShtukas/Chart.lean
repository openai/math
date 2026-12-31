module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.DiskChart.Disk
public import OAI.NumberTheory.Langlands.Cyc.Patch
public import OAI.NumberTheory.Langlands.Cyc.Sample
public import OAI.NumberTheory.Langlands.Cyc.Pt.Fog
public import OAI.NumberTheory.Langlands.Cyc.Action

/-!
# The cyclotomic punctured disk as a chart
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Cyc BLine Filter Topology

variable (p : ℕ) [Fact p.Prime]

lemma gauss_mem {c : ℝ} (hc : 0 < c) :
    gauss 0 ((scale p).rad c) ∈ punct p := by
  rw [← band_zero]
  exact (scale p).gauss_mem hc

abbrev chart : DiskChart where
  Pt := Pt p
  val z := v z.val
  pos z := z.prop.vpos
  Close z w q := Contact q z.val w.val
  close_self _ _ := Contact.refl ..
  close_swap := Contact.symm
  close_min z w := z.prop.contact w.prop
  Spin := ℤ_[p]ˣ
  rot g z := ⟨pow g z.val, z.prop.pow g⟩
  rot_one _ := Subtype.ext (pow_one_apply _)
  rot_mul _ _ _ := Subtype.ext (pow_mul_apply ..)
  rot_val _ _ := v_pow ..
  patch := Cyc.patch p
  one_mem _ := one_mem_patch
  gauss c := Pt.fog 0 ((scale p).rad c)
  sample c hc := by
    have h := ((scale p).fog_v c).comp (Pt.fog_tendsto (gauss_mem p hc))
    simpa only [Function.comp_def, scale_v, depth_pt] using h

variable {p} {c : ℝ} {f : Pt p → ℝ}

lemma chart_residual (hc : 0 < c) :
    ((chart p).gauss c).f ≤ residual (Pt p) :=
  Pt.fog_residual (gauss_mem p hc)

lemma chart_tendsto (hc : 0 < c) (hf : Pt.wpsh f) (hc' : Continuous f) :
    Tendsto f ((chart p).gauss c).f
      (𝓝 (extend (f ∘ Pt.at) (gauss 0 ((scale p).rad c)))) :=
  hf.tendsto_fog hc' (gauss_mem p hc)

lemma chart_read (hc : 0 < c) (hf : Pt.wpsh f) (hc' : Continuous f) :
    (chart p).read c f = extend (f ∘ Pt.at) (gauss 0 ((scale p).rad c)) :=
  (chart_tendsto hc hf hc').limUnder_eq

lemma chart_cont (hc : 0 < c) (hf : Pt.wpsh f) (hc' : Continuous f) :
    ContinuousAt (fun t => (chart p).read t f) c := by
  have h : WPSHOn (band p 0) (f ∘ Pt.at) := by rw [band_zero]; exact hf
  exact ((scale p).gauss_cont hc h).congr
    ((eventually_gt_nhds hc).mono fun _ ht => (chart_read ht hf hc').symm)

lemma chart_peak (hc : 0 < c) (hf : Pt.wpsh f) (hc' : Continuous f)
    (hb : ∃ M, ∀ z, f z ≤ M) (z : Pt p) (hz : c ≤ v z.val) :
    f z ≤ (chart p).read c f := by
  have h : WPSHOn (band p 0) (f ∘ Pt.at) := by rw [band_zero]; exact hf
  have gz : pt z.val ∈ band p 0 := by rw [band_zero]; exact z.prop.mem

  rw [chart_read hc hf hc']
  simpa only [Function.comp_apply, Pt.at_val] using
    (scale p).gauss_upper hc h (hb.imp fun _ h _ _ => h _) z.val gz (by simpa)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
