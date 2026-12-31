module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.HotTest

/-! Cups with saturation. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open _root_.MeasureTheory Set TimeGroup
open scoped Pointwise

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]

private theorem core {U : Set (TimeGroup G)} (ho : IsOpen U) (hn : U.Nonempty)
    (hb : IsCompact (closure U)) {e : ℝ} (he : 0 < e) (he' : e ≤ 1) :
    ∃ K ⊆ U, IsCompact K ∧ (1 - e) * (kappa G).real U < (kappa G).real (interior K) := by
  have fin := measure_mono (μ := kappa G) subset_closure |>.trans_lt hb.measure_lt_top
  have pos : 0 < (kappa G).real U := ENNReal.toReal_pos (ho.measure_pos _ hn).ne' fin.ne
  have lt : (1-e) * (kappa G).real U < (kappa G).real U := by
    rw [sub_mul, one_mul]
    exact sub_lt_self _ (mul_pos he pos)
  obtain ⟨K,hK,hc,hk⟩ := inner_kappa ho (mul_nonneg (sub_nonneg.mpr he') pos.le) lt
  obtain ⟨V,hV,hKV,hVU⟩ := normal_exists_closure_subset hc.isClosed ho hK
  refine ⟨_,hVU,hb.of_isClosed_subset isClosed_closure (hVU.trans subset_closure), ?_⟩
  exact hk.trans_le (measureReal_mono (hKV.trans (interior_maximal subset_closure hV))
    ((measure_mono (interior_subset.trans hVU)).trans_lt fin).ne)

theorem pottery {V W : Set (TimeGroup G)} (hv : IsOpen V) (hn : V.Nonempty)
    (hb : IsCompact (closure V)) (hw : IsCompact W)
    (h1 : 1 ∈ W) (mul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W)
    {b e : ℝ} (h : 0 < b) (he : 0 < e) (he' : e ≤ 1) :
    ∃ c : Cup G, c.Full e ∧ c.height = b ∧ c.rim = W * V ∧
      ∀ x ∈ W, ∀ y ∈ c.hot, x * y ∈ c.hot := by
  let U := W * V
  have o : IsOpen U := hv.mul_left
  have n : U.Nonempty := Set.Nonempty.mul ⟨_,h1⟩ hn
  have d : IsCompact (closure U) :=
    (hw.mul hb).closure_of_subset (mul_subset_mul_left subset_closure)
  obtain ⟨K,k,kc,vol⟩ := core o n d (half_pos he) (by linarith)
  have inv (T : Set (TimeGroup G)) (x) (hx : x ∈ W) :
      ∀ y ∈ W * T, x * y ∈ W * T := by
    rintro _ ⟨y,hy,z,hz,rfl⟩
    exact ⟨_,mul x hx y hy,_,hz,mul_assoc ..⟩
  have inside : W * K ⊆ U := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact inv V x hx y (k hy)
  let f := 1 - e/2
  have fp : 0 < f := by unfold f; linarith
  have slack : b*f < b := mul_lt_of_lt_one_right h (by unfold f; linarith)
  let c : Cup G := ⟨U,_,o,n,d,hw.mul kc,inside,_,_,mul_pos h fp,slack⟩
  refine ⟨c,?_,rfl,rfl,inv K⟩
  have kg : K ⊆ c.hot := fun x hx => ⟨_,h1,_,hx,one_mul x⟩
  have hk : f * (kappa G).real U < (kappa G).real (interior c.hot) :=
    vol.trans_le (measureReal_mono (interior_mono kg) (measure_mono interior_subset
      |>.trans_lt c.compact.measure_lt_top).ne)
  rw [Cup.Full,Cup.mass_poured]
  change _ < b*f*_
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hk (mul_pos h fp))
  change (1-e) * (b * (kappa G).real U) ≤ _
  rw [show b*f * (f * (kappa G).real U) = f^2 * (b * (kappa G).real U) by ring]
  exact mul_le_mul_of_nonneg_right (by unfold f; nlinarith) (mul_nonneg h.le measureReal_nonneg)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
