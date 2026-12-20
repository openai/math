module

public import OAI.NumberTheory.BSD.C08.Split.SyncGap
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal
public import OAI.NumberTheory.BSD.C04.RLim.Basic
import OAI.NumberTheory.BSD.Cat.Ultra.Limit

/-!
# Capacity for infinite slots in a rank ultra

To find countably many slots of a given volume-one object, we exhibit
an infinite tower in which it can be peeled off repeatedly (see
`HasTower`). Each stage of the tower still has volume one.

Indeed, take tensor powers with slowly growing exponent, adjusting
at each step.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness ShaFiniteness.Stage Filter Topology

variable {ι : Type*} {u : Ultrafilter ι}

private theorem slow_power [UFree u] (v : ι → ℝ) (hv : Tendsto v u (𝓝 1)) :
    ∃ d : ι → ℕ, Tendsto d u atTop ∧
      ∀ n, Tendsto (fun i => v i ^ (d i - n)) u (𝓝 1) := by
  have h (n : ℕ) : ∀ᶠ i in (u : Filter ι), ∀ k ∈ Set.Iic n,
      dist (v i ^ k) 1 < 1 / (n + 1 : ℝ) := by
    rw [eventually_all_finite (Set.finite_Iic n)]
    intro k _
    have hk : Tendsto (fun i => v i ^ k) u (𝓝 1) := by simpa using hv.pow k
    exact Metric.tendsto_nhds.mp hk _ (by positivity)
  obtain ⟨d, hd, hvd⟩ := UFree.diagonal h
  have he : Tendsto (fun i => 1 / (d i + 1 : ℝ)) u (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hd
  refine ⟨d, hd, fun n => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [hvd, he.eventually (gt_mem_nhds hε)] with i hv' he'
  exact (hv' _ (Nat.sub_le _ n)).trans he'

private def power {C : Stage} [C.Tensor] (X : C.Obj) : ℕ → C.Obj
  | 0 => C.unit
  | n + 1 => X ⊗ₒ power X n

private theorem vol_power {C : Stage} [C.Tensor] [C.TensorVol] (X : C.Obj) (n : ℕ) :
    (power X n).vol = X.vol ^ n := by
  induction n <;> simp [power, *, pow_succ']

/-- Infinite tower in a rank ultra. -/
theorem hasTower_ultra [UFree u]
    {C : ι → Stage} [∀ i, (C i).Tensor] [∀ i, (C i).TensorVol]
    {D : Stage} [D.Tensor] {P : Transport C D} [P.Exact] [P.Monoidal]
    (h : P.Ultra u) :
    HasTower D where
  exists_tower x hx := by
    have := h.strict
    obtain ⟨X, ⟨l⟩⟩ := h.lift x
    have hv : Tendsto (fun i => (X i).vol) u (𝓝 1) := by simpa [hx] using h.tendsto_vol l
    obtain ⟨d, hd, hl⟩ := slow_power _ hv
    let Y (n : ℕ) (i : ι) := power (X i) (d i - n)
    have hy (n) : Tendsto (fun i => (1 : ι → ℝ) i * (Y n i).vol) u (𝓝 1) := by
      simpa [Y, vol_power] using hl n
    have ha (n) : P.adm (Y n) :=
      h.adm ⟨2, (hy n).eventually (ge_mem_nhds (by norm_num))⟩
    refine ⟨fun n => P.obj (ha n), fun n =>
      tendsto_nhds_unique (h.tendsto_obj (ha n)) (hy n), fun n => ?_⟩
    apply h.iso_of_eventually (l.tens (P.root (ha (n+1)))) (P.root (ha n))
    filter_upwards [hd.eventually (eventually_ge_atTop (n+1))] with i hi
    change Nonempty (X i ⊗ₒ power (X i) _ ≅ₒ power (X i) _)
    rw [show d i - n = d i - (n+1) + 1 by omega, power]
    exact ⟨.refl _⟩

end OAI.NumberTheory.BSD.C08.Split
