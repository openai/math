module

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.SpecificLimits.Basic
public import OAI.ArithmeticGeometry.Langlands.FF.Extend.Homogeneous
public import OAI.ArithmeticGeometry.Langlands.Sen.AxAPI
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Descent through endomorphisms

Homogeneity plus the Ax bound descends invariant elements
to any closed subfield containing the finitely or countably many
specified fixed points.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.Extend

open NumberTheory.Langlands

open Filter Topology
open Filter Topology IntermediateField

variable {Ω : Type} [NontriviallyNormedField Ω] [CharZero Ω] [CompleteSpace Ω]
  [IsUltrametricDist Ω] [IsAlgClosed Ω] [Rich Ω]

def Fixes (S : Set Ω) (φ : Ω →+* Ω) : Prop := ∀ x ∈ S, φ x = x


lemma small_move (K : IntermediateField ℚ Ω) [IsAlgClosed K]
    {S : Set Ω} (hs : S.Countable) (hk : S ⊆ K)
    (x : Ω) (hx : x ∉ closure (K : Set Ω)) :
    ∀ᶠ y in 𝓝 x, ∃ φ, Pres φ ∧ Fixes S φ ∧ φ x = y := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hx)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have e (a : K) : dist y (a : Ω) = dist x (a : Ω) := by
    have : r ≤ dist x (a : Ω) := le_of_not_gt (fun ha =>
      h (Metric.mem_ball.mpr ((dist_comm _ _).trans_lt ha)) (subset_closure a.prop))
    have lt := (Metric.mem_ball.mp hy).trans_le this
    rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ lt.ne, max_eq_right lt.le]
  obtain ⟨g,hg,hg',he⟩ := simple K K.val.toRingHom (fun _ => rfl) x y e
  have hS : S ⊆ (K⟮x⟯ : Set Ω) :=
    fun a ha => K⟮x⟯.algebraMap_mem ⟨a,hk ha⟩
  obtain ⟨φ,hφ,hφ'⟩ := homogeneous (K⟮x⟯.restrictScalars ℚ) g hg _ (hs.insert x)
    (Set.insert_subset (mem_adjoin_simple_self K x) hS)
  refine ⟨φ,hφ,fun a ha => (hφ' a (Or.inr ha)).trans (hg' ⟨a,hk ha⟩),
    (hφ' x (Or.inl rfl)).trans he⟩


variable {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω]

omit [NormedAlgebra ℚ_[p] Ω] in
lemma move_nat (K : IntermediateField ℚ Ω) [IsAlgClosed K]
    {S : Set Ω} (hs : S.Countable) (hk : S ⊆ K)
    (x : Ω) (hx : x ∉ closure (K : Set Ω)) (y : Ω)
    (hp : ‖(p : Ω)‖ < 1) :
    ∃ φ, Pres φ ∧ Fixes S φ ∧ ∃ n : ℕ, n ≠ 0 ∧ φ x = x + n * y := by
  have ht : Tendsto (fun k : ℕ => x + ((p^k : ℕ) : Ω)*y) atTop (𝓝 x) := by
    have h : Tendsto (fun k : ℕ => (p:Ω)^k) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp
    simpa using (h.mul_const y).const_add x
  obtain ⟨k, φ, hh, he, he'⟩ := (ht.eventually (small_move K hs hk x hx)).exists
  exact ⟨φ,hh,he,_,pow_ne_zero _ (Fact.out : p.Prime).ne_zero,he'⟩

lemma descent [Sen.AxAPI] (K : IntermediateField ℚ_[p] Ω) (hc : IsClosed (K : Set Ω))
    {S : Set Ω} (hs : S.Countable) (hk : S ⊆ K)
    (x : Ω) (fixed : ∀ φ, Pres φ → Fixes S φ → φ x = x) : x ∈ K := by
  have : CompleteSpace K := hc.completeSpace_coe
  let L := algebraicClosure K Ω
  let L' := (L.restrictScalars ℚ_[p]).restrictScalars ℚ
  have : IsAlgClosed L' := show IsAlgClosed L from IsAlgClosure.isAlgClosed K
  have hL : S ⊆ L' := fun a ha => L.algebraMap_mem ⟨a,hk ha⟩

  have hx : x ∈ closure (L : Set Ω) := by
    by_contra h
    have hmv := (small_move L' hs hL x h).filter_mono
      (show 𝓝[≠] x ≤ 𝓝 x from nhdsWithin_le_nhds)
    obtain ⟨y, ⟨φ,hφ,hφ',rfl⟩, hn⟩ := (hmv.and self_mem_nhdsWithin).exists
    exact hn (fixed φ hφ hφ')
  suffices x ∈ closure (K : Set Ω) from hc.closure_subset this
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨δ,hδ,hδ1,hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ (p : ℝ)^2 * δ < ε := by
    have : ∀ᶠ d in 𝓝[>] (0:ℝ), (p : ℝ)^2 * d < ε :=
      (continuous_const.mul continuous_id).continuousWithinAt.eventually
        (gt_mem_nhds (by simpa))
    exact ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
      (((gt_mem_nhds he).filter_mono nhdsWithin_le_nhds).and this)).exists
  obtain ⟨z,hz,hz'⟩ := Metric.mem_closure_iff.mp hx δ hδ
  let a : L := ⟨z,hz⟩
  have hgal (g : L ≃ₐ[K] L) : ‖g a - a‖ ≤ δ := by
    let f := L.val.toRingHom.comp g.toAlgHom.toRingHom
    have hf (z) : ‖f z‖ = ‖(z : Ω)‖ :=
      (isometry_of_isAlgebraic g.toAlgHom).norm_map_of_map_zero (map_zero _) z

    obtain ⟨φ,hφ,hφ'⟩ := homogeneous L' f hf _ (hs.insert z) (Set.insert_subset hz hL)
    have he := fixed φ hφ (fun b hb => (hφ' b (Or.inr hb)).trans
      (congrArg Subtype.val (g.commutes ⟨b,hk hb⟩)))
    have e : φ z = (g a : Ω) := hφ' z (Or.inl rfl)
    change ‖(g a : Ω) - z‖ ≤ _
    rw [← e, ← dist_eq_norm]
    refine (dist_triangle_max _ x _).trans (max_le ?_ hz'.le)
    rw [← he, dist_comm, dist_eq_norm, ← map_sub, hφ, ← dist_eq_norm]
    exact hz'.le
  let : NormedAlgebra K L := { norm_smul_le := fun x y => (norm_smul x y).le }
  obtain ⟨b,hb⟩ := Sen.AxAPI.general p K (L := L) (x := a) hδ hgal
  refine ⟨(b:Ω), b.prop, (dist_triangle_max _ z _).trans_lt
    (max_lt (hz'.trans hδ1) ?_)⟩
  rw [dist_eq_norm]
  exact hb.trans_lt hδ2

omit [IsUltrametricDist Ω] in
lemma root_move (q : ℕ) (K : IntermediateField ℚ Ω) [IsAlgClosed K]
    {S : Set Ω} (hs : S.Countable) (hk : S ⊆ K)
    (x y : ℕ → Ω) (hx : ∀ n, x (n+1)^q = x n) (hy : ∀ n, y (n+1)^q = y n)
    (e : ∀ n (a : K), dist (y n) a = dist (x n) a) :
    ∃ φ, Pres φ ∧ Fixes S φ ∧ ∀ n, φ (x n) = y n := by
  choose f hf hh he using fun n =>
    simple K K.val.toRingHom (fun _ => rfl) (x n) (y n) (e n)
  let g (n) : K⟮x n⟯ →ₐ[K] Ω := { f n with commutes' := hh n }
  let L (n) : Part Ω := ⟨K⟮x n⟯.restrictScalars ℚ, (f n).toRatAlgHom⟩
  have hm : Monotone L := by
    refine monotone_nat_of_le_succ (fun n => ?_)
    have hle : K⟮x n⟯ ≤ K⟮x (n+1)⟯ :=
      adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (by
        rw [← hx n]
        exact pow_mem (mem_adjoin_simple_self K _) _))
    have h : (g (n+1)).comp (inclusion hle) = g n := by
      apply adjoin_algHom_ext
      rintro _ rfl
      change f (n+1) (inclusion hle (AdjoinSimple.gen K (x n))) = _

      rw [show inclusion hle (AdjoinSimple.gen K (x n)) =
            AdjoinSimple.gen K (x (n+1)) ^ q from Subtype.ext (hx n).symm,
          map_pow, he, hy]
      exact (he n).symm
    exact ⟨hle, fun a => DFunLike.congr_fun h a⟩
  have hc : IsChain (· ≤ ·) (Set.range L) := by
    rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩ -
    exact (le_total m n).imp (fun h => hm h) (fun h => hm h)
  let l := Lifts.union _ hc
  have hl : Good l := good_union _ hc (Set.range_nonempty _) (Set.forall_mem_range.mpr hf)
  have le (n) : L n ≤ l := Lifts.le_union _ hc (Set.mem_range_self _)
  have sub : S ∪ Set.range x ⊆ l.carrier := by
    rintro a (ha|⟨n,rfl⟩)
    · exact (le 0).1 (K⟮x 0⟯.algebraMap_mem ⟨a,hk ha⟩)
    · exact (le n).1 (mem_adjoin_simple_self K _)
  obtain ⟨φ,hφ,hφ'⟩ := homogeneous l.carrier l.emb.toRingHom hl _
    (hs.union (Set.countable_range x)) sub
  refine ⟨φ,hφ,fun a ha => ?_, fun n => ?_⟩
  · let b : K := ⟨a,hk ha⟩
    exact (hφ' _ (Or.inl ha)).trans (((le 0).2 (algebraMap K K⟮x 0⟯ b)).trans (hh 0 b))
  · exact (hφ' _ (Or.inr ⟨n,rfl⟩)).trans (((le n).2 (AdjoinSimple.gen K (x n))).trans (he n))

end OAI.ArithmeticGeometry.Langlands.FF.Extend
