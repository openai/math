module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid.API
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract.Smooth
public import OAI.NumberTheory.Langlands.CubeChart.Cube
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid.Grid
import OAI.NumberTheory.Langlands.TilingProof

/-! Activating the plaid for extraction. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid

open Set Filter MeasureTheory Topology

variable {A : Type} {d : ℕ} [Group A] [TopologicalSpace A] [MeasurableSpace A]
  [IsTopologicalGroup A] {μ : Measure A} {C : CubeChart A d}

lemma gauge {l : A → ℝ} (p : Pitch μ C l) : Nonempty (Detect.Extract.Gauge μ l) := by
  have ratio : Tendsto (fun r => μ.real {x | l x ≤ r} / C.mass r) (𝓝[>] 0) (𝓝 1) := by
    nth_rw 1 [← one_pow d]
    apply p.relative tendsto_id tendsto_id
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact (div_self hr.ne').symm
  have mp (r) (hr : 0 < r) : 0 < C.mass r := mul_pos C.pos (pow_pos hr d)
  obtain ⟨δ,δpos,w⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp <|
    (ratio.eventually (Icc_mem_nhds (by norm_num : (2:ℝ)⁻¹ < 1)
      (by norm_num : (1:ℝ)<2))).and (p.compact.filter_mono nhdsWithin_le_nhds)
  have low (r) (hr : r ≤ δ) (hr' : 0 < r) :
      (2:ℝ)⁻¹ * C.mass r ≤ μ.real {x | l x ≤ r} :=
    (le_div_iff₀ (mp _ hr')).mp (w ⟨hr',hr⟩).1.1
  have K : (4:ℝ) ≤ 4*2^d :=
    le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  refine ⟨{
    nonneg := p.nn
    one := p.one
    cont := p.cont
    basis := fun s hs => (p.basis s hs).imp fun _ h => ⟨h.1,fun _ hx => h.2 hx⟩
    C := 4*2^d
    pos := by linarith
    triangle := ?_
    δ := δ
    δpos := δpos
    compact := fun r hr => (w ⟨δpos,le_rfl⟩).2.of_isClosed_subset
      (isClosed_le p.cont continuous_const) (fun _ hx => le_trans hx hr)
    vol_pos := fun r hr hr' => (mul_pos (by norm_num) (mp _ hr')).trans_le (low r hr hr')
    double := ?_
  }⟩
  · intro g h
    linarith [p.left g⁻¹ h,p.inv g,mul_le_mul_of_nonneg_right K (p.nn g)]
  · intro r hr hr'
    apply le_trans ((div_le_iff₀ (mp _ hr')).mp (w ⟨hr',hr⟩).1.2)
    convert mul_le_mul_of_nonneg_left (low (r/2) (by linarith) (by positivity))
      (by positivity : (0:ℝ) ≤ 4*2^d) using 1
    rw [CubeChart.mass,CubeChart.mass,div_pow]
    field_simp
    ring

variable [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A] [BorelSpace A]
  [μ.IsHaarMeasure]

public lemma smooth (ok : C.OK μ) :
    ∃ l, Nonempty (Detect.Extract.Gauge μ l) ∧ Texture l μ := by
  have := Plaque.tiling
  obtain ⟨l,p⟩ := exists_pitch ok
  exact ⟨l,gauge p,p.texture⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid
