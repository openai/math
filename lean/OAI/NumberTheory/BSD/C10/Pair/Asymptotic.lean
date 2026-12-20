module
public import OAI.NumberTheory.BSD.C10.Pair.Design
public import OAI.NumberTheory.BSD.C10.Pair.Calibration
public import OAI.NumberTheory.BSD.C09.Vol.Master
import OAI.NumberTheory.BSD.C09.Spread.Properties
import OAI.NumberTheory.BSD.C09.Quaternion.Det

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Pair
open QHerm C09 Function Filter Topology
open scoped Quaternion Matrix Matrix.Norms.Frobenius

variable (N : Numerics) {ε : ℝ}

/-- Required background accuracy. -/
structure Sharp (n : ℕ) (t : Calibration N.a ε) : Prop where
  free : ∀ S ∈ t.box,
    (t.η ^ N.a)^2 * S.det ^ N.a * freeVol N n S ≤ (1 + t.δ) * t.model S
  fixed : (1 - t.δ / 2) * t.model t.upper ≤ fixedVol N n
  short : ∀ S ∈ t.box, ∀ x : QCol Bool, ‖x‖ = 1 →
    (t.η ^ N.a)^2 * S.det ^ N.a * shortVol N n S x ≤ t.c * t.model S

variable [N.Master]

private theorem absorb {I α : Type} [Fintype I] {A : ℕ → WGraph I}
    {D E : QHerm I} {o} {l : Filter α} {n : α → ℕ} {m : α → QHerm I}
    (h : N.Centering atTop o A 0 D) (hn : Tendsto n l atTop)
    (hm : Tendsto m l (𝓝 E)) :
    Tendsto (fun x => N.V (A (n x)) (m x)) l (𝓝 (N.V 0 (D + E))) := by
  simpa only [zero_add] using N.V_absorb 0 (h.comp (u := n) hn) hm

private theorem repeated {D : QHerm Sites4} (h : D.PD) :
    N.V 0 (D.submatrix (Prod.fst : Vertex N → _)) =
      (N.a.factorial : ℝ)^4 * D.det ^ N.a := by
  let P := D.submatrix (Sum.elim (Empty.elim) id)
  have hp : (P.submatrix Sum.inr).PD := h
  have t := N.V_repeatMaster 0 P
  rw [N.mixedV_allSpread 0 hp, ← N.V_reindex _ _ (Equiv.emptySum Empty _).symm,
    show Fintype.card Sites4 = 4 by decide] at t
  exact t

theorem fixed_limit :
    Tendsto (fixedVol N) atTop (𝓝 (installedMass N.a)) := by
  have h := absorb N (centering N) tendsto_id (tendsto_const_nhds (x := fixed N))
  rw [extra_fixed, repeated N installed_pd] at h
  exact h

theorem short_limit {α : Type} {l : Filter α} {n : α → ℕ}
    {m : α → QHerm Bool} {y : α → QCol Bool} {S} {x}
    (hn : Tendsto n l atTop) (hm : Tendsto m l (𝓝 S)) (hy : Tendsto y l (𝓝 x))
    (hs : S.PD) :
    Tendsto (fun z => shortVol N (n z) (m z) (y z)) l (𝓝 0) := by
  have c : N.Centering atTop (Sum.elim 0 (number N))
      (fun n => (0:WGraph Unit).join (background N n)) 0 (block 0 0 (extra N)) := by
    simpa using! ((Numerics.Centering.zero (ord := (0:Unit→ℕ))).join (centering N))
  have h := absorb N c hn (tendsto_short N hs hm hy)
  have h0 := N.V_repeatMaster 0 (test S x)
  rw [Edges.join_zero_zero, N.mixedV_eq_zero 0 (not_pd_test hs x), mul_zero] at h0
  rw [extra_short, h0] at h
  exact h

private theorem uniform {X : Type} [TopologicalSpace X] {K : Set X}
    (hc : IsCompact K) {p : ℕ → X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z in atTop ×ˢ 𝓝 x, p z.1 z.2) :
    ∀ᶠ n in atTop, ∀ x ∈ K, p n x := by
  have h' : ∀ᶠ z in atTop ×ˢ 𝓝ˢ K, p z.1 z.2 := hc.mem_prod_nhdsSet_of_forall h
  exact h'.curry.mono fun _ hy => hy.self_of_nhdsSet

variable (t : Calibration N.a ε)

private theorem free_bound : ∀ᶠ n in atTop, ∀ S ∈ t.box,
    (t.η ^ N.a)^2 * S.det ^ N.a * freeVol N n S ≤ (1 + t.δ) * t.model S := by
  refine uniform t.compact_box fun S h => ?_
  have hs := (t.room_box h).pd
  let l := (atTop (α := ℕ)) ×ˢ 𝓝 S
  have hsnd : Tendsto Prod.snd l (𝓝 S) := tendsto_snd
  have hv := absorb N (centering N) tendsto_fst (tendsto_free N hs hsnd)
  rw [extra_free, repeated N (residual_pd hs)] at hv
  have hm := ((((continuous_det.tendsto _).comp hsnd).pow N.a).const_mul ((t.η ^ N.a)^2)).mul hv
  rw [residualMass _ _ hs] at hm
  exact (hm.eventually_lt (((t.continuous_model.tendsto _).comp hsnd).const_mul _)
    (show t.model S < (1 + t.δ) * t.model S from lt_mul_of_one_lt_left (t.model_pos h)
      (lt_add_of_pos_right _ t.δ_pos))).mono fun _ hz => hz.le

private theorem short_bound : ∀ᶠ n in atTop,
    ∀ z ∈ t.box ×ˢ Metric.sphere (0 : QCol Bool) 1,
    (t.η ^ N.a)^2 * z.1.det ^ N.a * shortVol N n z.1 z.2 ≤ t.c * t.model z.1 := by
  refine uniform (t.compact_box.prod (isCompact_sphere ..)) fun z h => ?_
  have hs := (t.room_box h.1).pd
  let l := (atTop (α := ℕ)) ×ˢ 𝓝 z
  have hsnd : Tendsto Prod.snd l (𝓝 z) := tendsto_snd
  rw [nhds_prod_eq] at hsnd
  have hv := short_limit N tendsto_fst hsnd.fst hsnd.snd hs
  have hm := ((((continuous_det.tendsto _).comp hsnd.fst).pow N.a).const_mul
    ((t.η ^ N.a)^2)).mul hv
  rw [mul_zero] at hm
  exact (hm.eventually_lt (((t.continuous_model.tendsto _).comp hsnd.fst).const_mul _)
    (mul_pos t.c_pos (t.model_pos h.1))).mono fun _ hz => hz.le

theorem sharp : ∀ᶠ n in atTop, Sharp N n t := by
  filter_upwards [free_bound N t, (fixed_limit N).eventually (lt_mem_nhds t.η_small),
    short_bound N t] with n hf hfix hs
  exact ⟨hf, (show _ < _ from hfix).le, fun S h x hx =>
    hs (S,x) ⟨h, mem_sphere_zero_iff_norm.mpr hx⟩⟩

end OAI.NumberTheory.BSD.C10.Pair
