module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Avoidance

/-!
# Transverse touches: triangular access

Auxiliary lemma for etching with finite wall regularity (ADq2).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Triangular

set_option autoImplicit false

noncomputable section

open Set Filter Topology Future

variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Direction invisible to one channel. -/
@[expose] public def Quiet {Z : Type} (read : X → Z) (x v : X) : Prop :=
  ∀ᶠ z in 𝓝 x ×ˢ 𝓝[≠] (0 : ℝ), read (z.1 + z.2 • v) = read z.1

variable [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]

lemma shift (x v : X) :
    Tendsto (fun z => (z.1 + z.2 • v, z.2)) (𝓝 x ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝 x ×ˢ 𝓝[≠] (0 : ℝ)) := by
  refine Tendsto.prodMk ?_ tendsto_snd
  have t : Tendsto Prod.snd (𝓝 x ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  simpa using tendsto_fst.add (t.smul_const v)

def quiet {Z : Type} (read : X → Z) (x : X) : AddSubmonoid X where
  carrier := {v | Quiet read x v}
  zero_mem' := by simp [Quiet]
  add_mem' {a b} h k := by
    filter_upwards [h, (shift x a).eventually k] with z g e
    rw [smul_add, ← add_assoc]
    exact e.trans g

section
variable {F : X → Y} {x : X}

def Tests (F : X → Y) (x : X) (L : Y →L[ℝ] X) : Prop :=
  ∀ d ≠ (0 : Y), ∃ c : ℝ, 0 < c ∧ ∀ᶠ z in 𝓝 x ×ˢ 𝓝[≠] (0 : ℝ),
    c * ‖z.2‖ ≤ dist (F (z.1 + z.2 • L d)) (F z.1)

lemma along {L : Y →L[ℝ] X} (h : Tests F x L) (s : StableAt F x)
    {d} (nd : d ≠ (0 : Y))
    {ι : Type} {l : Filter ι} {p : ι → X} {t r : ι → ℝ} {w : ι → Y}
    (a : Tendsto p l (𝓝 x)) (b : Tendsto t l (𝓝[≠] 0))
    (e : Tendsto w l (𝓝 d)) (g : Tendsto r l (𝓝 0)) :
    ∀ᶠ i in l, r i * ‖t i‖ ≤ dist (F (p i + t i • L (w i))) (F (p i)) := by
  obtain ⟨c, pos, k⟩ := h d nd
  let u i := p i + t i • L (w i)
  let v i := p i + t i • L d
  have tb := b.mono_right nhdsWithin_le_nhds
  have ne : ∀ᶠ i in l, t i ≠ 0 := b self_mem_nhdsWithin
  have te := (L.continuous.tendsto d).comp e
  have tu : Tendsto u l (𝓝 x) := by simpa using a.add (tb.smul te)
  have tv : Tendsto v l (𝓝 x) := by simpa using a.add (tb.smul_const (L d))
  have o : Tendsto (fun i => (t i)⁻¹ • (v i - u i)) l (𝓝 0) := by
    rw [← sub_self (L d)]
    apply (te.const_sub (L d)).congr'
    filter_upwards [ne] with i ni
    rw [show v i - u i = t i • (L d - L (w i)) by simp [u, v, smul_sub], inv_smul_smul₀ ni]
    rfl
  have n := ((s.sec tu tv tb ne o).norm.add g).eventually
    (gt_mem_nhds (show ‖(0:Y)‖ + (0:ℝ) < c by simpa))
  filter_upwards [(a.prodMk b).eventually k, n, ne] with i hi hn ni
  change _ ≤ dist (F (v i)) _ at hi
  change _ ≤ dist (F (u i)) _
  rw [norm_smul, norm_inv, ← dist_eq_norm, ← lt_sub_iff_add_lt, inv_mul_lt_iff₀
    (norm_pos_iff.mpr ni)] at hn
  linarith only [hn, hi, dist_triangle (F (v i)) (F (u i)) (F (p i))]

/-- Compactness of the unit sphere upgrades to a uniform bound,
even though strict slopes are not known for cross-terms. -/
lemma gain [FiniteDimensional ℝ Y] {L : Y →L[ℝ] X}
    (h : Tests F x L) (s : StableAt F x) :
    ∃ k : ℝ, ∀ᶠ z in 𝓝 (x, (0 : Y)), ‖z.2‖ ≤ dist (F (z.1 + k • L z.2)) (F z.1) := by
  have b : ∀ᶠ z in (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x ×ˢ 𝓝[≠] (0 : ℝ)) ×ˢ
      𝓝ˢ (Metric.sphere (0 : Y) 1),
      z.1.1 * ‖z.1.2.2‖ ≤ dist (F (z.1.2.1 + z.1.2.2 • L z.2)) (F z.1.2.1) :=
    (isCompact_sphere _ _).mem_prod_nhdsSet_of_forall fun d hd =>
      along h s (show d ≠ 0 by rintro rfl; simp at hd)
        tendsto_fst.snd.fst tendsto_fst.snd.snd tendsto_snd
        (tendsto_fst.fst.mono_right nhdsWithin_le_nhds)
  obtain ⟨_, I, D, d, hit⟩ := mem_prod_iff.mp b
  obtain ⟨_, o, _, q, r⟩ := mem_prod_iff.mp I
  obtain ⟨ε, i, pos : 0 < ε⟩ := Filter.nonempty_of_mem (inter_mem o self_mem_nhdsWithin)
  obtain ⟨_, m, _, n, g⟩ := mem_prod_iff.mp q
  obtain ⟨_, a, sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp n
  refine ⟨ε⁻¹, ?_⟩
  rw [nhds_prod_eq]
  have t : Tendsto (fun z => ε⁻¹ * ‖z.2‖) (𝓝 x ×ˢ 𝓝 (0 : Y)) (𝓝 0) := by
    simpa using (tendsto_snd (f := 𝓝 x) (g := 𝓝 (0 : Y))).norm.const_mul ε⁻¹
  filter_upwards [tendsto_fst m, t a]
  rintro ⟨p, y⟩ hp hy
  rcases eq_or_ne y 0 with rfl|ne
  · simp
  have n := norm_pos_iff.mpr ne
  have u := mul_pos (inv_pos.mpr pos) n
  have mem : ‖y‖⁻¹ • y ∈ D := subset_of_mem_nhdsSet d (by
    simp [norm_smul, ne])
  have f := hit (a := ((ε, p, ε⁻¹ * ‖y‖), ‖y‖⁻¹ • y))
    ⟨r ⟨i, g ⟨hp, sub ⟨hy, u.ne'⟩⟩⟩, mem⟩
  simp only [mem_ofPred] at f
  rwa [Real.norm_of_nonneg u.le, mul_inv_cancel_left₀ pos.ne', map_smul, mul_smul,
    smul_inv_smul₀ n.ne'] at f

end

variable [FiniteDimensional ℝ Y] {ι : Type} [Fintype ι]

/-- Triangular access. Each channel individually has full reach, while
respecting an order of noninterference between channels. -/
@[expose] public def Lines (B : Submodule ℝ X) (F : X → ι → Y) (x : X) : Prop :=
  ∃ w : ι → ℝ, ∀ i, ∃ C ≤ B,
    (∀ y, Attain C (fun z => F z i) x y) ∧
    ∀ j, w j ≤ w i → j ≠ i → ∀ v ∈ C, Quiet (fun z => F z j) x v

lemma test {B} {F : X → ι → Y} {x}
    (h : Lines B F x) :
    ∃ L : (ι → Y) →L[ℝ] X, (∀ d, L d ∈ B) ∧ Tests F x L := by
  classical
  obtain ⟨w, r⟩ := h
  choose C sub hit protect using r
  choose M m move using fun i =>
    slice_of_span Submodule.span_univ (fun y _ => hit i y)
  refine ⟨∑ i, (M i).comp (ContinuousLinearMap.proj i), fun d => ?_, fun d nd => ?_⟩
  · rw [sum_apply]
    exact sum_mem fun i _ => sub i (m _ _)
  obtain ⟨p, np⟩ := Function.ne_iff.mp nd
  obtain ⟨i, ui, min⟩ := Finset.exists_min_image (Finset.univ.filter fun i => d i ≠ 0) w
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, np⟩⟩
  refine ⟨‖d i‖/2, half_pos (norm_pos_iff.mpr (Finset.mem_filter.mp ui).2), ?_⟩
  rw [sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  let v := ∑ j ∈ Finset.univ.erase i, M j (d j)
  have q : Quiet (fun z => F z i) x v := by
    change v ∈ quiet (fun z => F z i) x
    refine sum_mem fun j hj => ?_
    rcases eq_or_ne (d j) 0 with e|e
    · rw [e, map_zero]
      exact zero_mem _
    exact protect j i (min _ (by simpa)) (Finset.mem_erase.mp hj).1.symm _ (m _ _)
  have t : Tendsto (fun z => (z.1, z.2 • d i)) (𝓝 x ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝 (x, 0)) := by
    have s : Tendsto Prod.snd (𝓝 x ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    exact tendsto_fst.prodMk_nhds (by simpa using s.smul_const (d i))
  filter_upwards [(shift x (M i (d i))).eventually q, t.eventually (move i)] with z eq g
  refine le_trans ?_ (dist_le_pi_dist _ _ i)
  change _ ≤ dist (F (z.1 + z.2 • (M i (d i) + v)) i) _

  rw [smul_add, ← add_assoc, eq, dist_eq_norm]
  rw [map_smul, norm_sub_rev] at g
  have k := le_trans (norm_sub_norm_le _ _) g
  rw [norm_smul] at k
  linarith only [k]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A local bi-Lipschitz-from-below slice, as used in transverse avoidance.
Doesn't require a full Jacobian or even full joint vector attainability. -/
public theorem slice {F : X × P → ι → Y} {c p}
    (s : StableAt F (c, p)) (h : Lines (vertical X P) F (c, p)) :
    ∃ m : (ι → Y) → X, Tendsto m (𝓝 0) (𝓝 c) ∧
    ∀ᶠ z in 𝓝 (((0 : ι → Y), (0 : ι → Y)), p),
      dist z.1.1 z.1.2 ≤ 2 * dist (F (m z.1.1, z.2)) (F (m z.1.2, z.2)) := by
  obtain ⟨L, b, t⟩ := test h
  obtain ⟨k, g⟩ := gain t s
  change ∀ d, (L d).2 = 0 at b
  let m d := c + k • (L d).1
  have a : Tendsto m (𝓝 0) (𝓝 c) := by
    simpa using ((L.continuous.fst.tendsto 0).const_smul k).const_add c
  refine ⟨m, a, ?_⟩
  rw [nhds_prod_eq, nhds_prod_eq]
  have t : Tendsto (fun z => ((m z.1.2, z.2), z.1.1 - z.1.2))
      ((𝓝 (0 : ι → Y) ×ˢ 𝓝 0) ×ˢ 𝓝 p) (𝓝 ((c, p), 0)) := by
    nth_rw 3 [← sub_self (0 : ι → Y)]
    exact ((a.comp tendsto_fst.snd).prodMk_nhds tendsto_snd).prodMk_nhds
      (tendsto_fst.fst.sub tendsto_fst.snd)
  filter_upwards [t.eventually g]
  rintro ⟨⟨u, v⟩, q⟩ lo
  have eq : (m v, q) + k • L (u - v) = (m u, q) := by
    ext
    · simp [m, smul_sub, add_assoc]
    · simp [b]
  dsimp only at lo ⊢
  rw [eq, ← dist_eq_norm] at lo
  exact lo.trans (le_mul_of_one_le_left dist_nonneg (by norm_num))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Triangular
