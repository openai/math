module

public import OAI.NumberTheory.Langlands.CAT0Basic
public import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Sequences
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Midpoint criterion and completion

Also a criterion for a complete CAT(0) space to be a cone from properties on a dense subset.
-/

public section

open Set Filter Topology UniformSpace
namespace OAI.NumberTheory.Langlands

open Langlands

section
variable {X : Type*} [PseudoMetricSpace X]

private noncomputable def bnd (a b : X × X × ℝ) : ℝ :=
  let (x,y,t) := a
  let (z,w,s) := b
  (1-t)*((1-s)*dist z x ^ 2 + s*dist w x ^ 2 - s*(1-s)*dist z w ^ 2)
    + t*((1-s)*dist z y ^ 2 + s*dist w y ^ 2 - s*(1-s)*dist z w ^ 2)
    - t*(1-t)*dist x y ^ 2

private lemma bnd_self (a : X × X × ℝ) : bnd a a = 0 := by
  rcases a with ⟨x,y,t⟩
  simp only [bnd, dist_self, dist_comm y x]
  ring

private lemma bnd_le {x y p z w q : X} {t s : ℝ}
    (hp : IsComparisonPoint x y t p) (hq : IsComparisonPoint z w s q)
    (ht : t ∈ Icc 0 1) :
    dist p q ^ 2 ≤ bnd (x,y,t) (z,w,s) := by
  have h := hp q
  rw [dist_comm x q, dist_comm y q] at h
  exact h.trans (sub_le_sub_right (add_le_add
    (mul_le_mul_of_nonneg_left (hq x) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (hq y) ht.1)) _)

variable [CompleteSpace X]

lemma isClosed_existsComparisonPoint :
    IsClosed {a : X × X × ℝ | a.2.2 ∈ Icc 0 1 ∧ ∃ p, IsComparisonPoint a.1 a.2.1 a.2.2 p} := by
  refine IsSeqClosed.isClosed fun a b ha hb ↦ ?_
  choose p hp using fun n ↦ (ha n).2
  have hc : CauchySeq p := by
    have h : Continuous (fun p : (X × X × ℝ) × (X × X × ℝ) ↦ @bnd X _ p.1 p.2) := by
      simp only [bnd]
      fun_prop
    have hlim : Tendsto (fun i : ℕ × ℕ ↦ √(bnd (a i.1) (a i.2)))
        (atTop ×ˢ atTop) (𝓝 √(bnd b b)) :=
      ((h.tendsto _).comp ((hb.comp tendsto_fst).prodMk_nhds (hb.comp tendsto_snd))).sqrt
    rw [bnd_self, Real.sqrt_zero] at hlim
    exact cauchy_map_iff.mpr ⟨inferInstance, tendsto_uniformity_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun i ↦ Real.le_sqrt_of_sq_le (bnd_le (hp i.1) (hp i.2) (ha i.1).1)) hlim)⟩
  obtain ⟨q,hq⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨isClosed_Icc.mem_of_tendsto hb.snd_nhds.snd_nhds (Eventually.of_forall fun n ↦ (ha n).1),
    q, fun z ↦ ?_⟩
  have ht := hb.snd_nhds.snd_nhds
  have hx := hb.fst_nhds
  have hy := hb.snd_nhds.fst_nhds
  exact le_of_tendsto_of_tendsto ((hq.dist tendsto_const_nhds).pow _)
    ((((ht.const_sub _).mul ((hx.dist tendsto_const_nhds).pow _)).add
      (ht.mul ((hy.dist tendsto_const_nhds).pow _))).sub
        ((ht.mul (ht.const_sub _)).mul ((hx.dist hy).pow _)))
    (Eventually.of_forall fun n ↦ hp n z)

private lemma mid {s : Set ℝ} (hc : IsClosed s) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → (a+b)/2 ∈ s) : Icc (0:ℝ) 1 ⊆ s := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨a, ⟨⟨ha,hax⟩,has⟩, A⟩ :=
    (isCompact_Icc.inter_right hc).exists_isMaxOn ⟨0,⟨le_rfl,hx⟩,h0⟩ continuousOn_id
  obtain ⟨b, ⟨⟨hxb,hb⟩,hbs⟩, B⟩ :=
    (isCompact_Icc.inter_right hc).exists_isMinOn ⟨1,⟨hx',le_rfl⟩,h1⟩ continuousOn_id
  have hm := h a has b hbs (hax.trans hxb)
  have : x = a := by
    rcases le_total ((a+b)/2) x with l|l
    · have : (a+b)/2 ≤ a := A ⟨⟨by linarith,l⟩,hm⟩
      linarith
    · have : b ≤ (a+b)/2 := B ⟨⟨l,by linarith⟩,hm⟩
      linarith
  exact this ▸ has

lemma CAT0.of_midpoint (h : ∀ x y : X, ∃ p, IsComparisonPoint x y (1/2) p) : CAT0 X where
  comparison x y t ht ht' := by
    let s := {r : ℝ | r ∈ Icc (0:ℝ) 1 ∧ ∃ p, IsComparisonPoint x y r p}
    have hc : IsClosed s := isClosed_existsComparisonPoint.preimage
      (show Continuous (fun r : ℝ ↦ (x,y,r)) by fun_prop)
    refine (mid hc ⟨⟨le_rfl,zero_le_one⟩,x,?_⟩ ⟨⟨zero_le_one,le_rfl⟩,y,?_⟩ ?_ ⟨ht,ht'⟩).2
    · intro z; simp
    · intro z; simp
    rintro a ⟨⟨ha,ha'⟩,p,hp⟩ b ⟨⟨hb,hb'⟩,q,hq⟩ hab
    obtain ⟨r,hr⟩ := h p q
    refine ⟨⟨by linarith, by linarith⟩,r,fun z ↦ ?_⟩
    have hdist : (b-a)*dist x y ≤ dist p q := by
      have htri := dist_triangle q p x
      rw [hq.dist_left hb hb', hp.dist_left ha ha', dist_comm q p] at htri
      linarith
    have hsq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hab) dist_nonneg) hdist 2
    linear_combination hr z + (hp z + hq z)/2 + hsq/4

lemma CAT0.of_midpoint_dense {A : Type*} {f : A → X} (hd : DenseRange f)
    (h : ∀ a b, ∃ p, ∀ c,
      dist p (f c) ^ 2 ≤ (dist (f a) (f c) ^ 2 + dist (f b) (f c) ^ 2) / 2 -
        dist (f a) (f b) ^ 2 / 4) :
    CAT0 X := by
  apply of_midpoint
  suffices ∀ x y : X, 1/2 ∈ Icc (0:ℝ) 1 ∧ ∃ p, IsComparisonPoint x y (1/2) p from
    fun x y : X ↦ (this x y).2
  intro x y
  refine hd.induction_on₂ ?_ ?_ x y
  · exact isClosed_existsComparisonPoint.preimage
      (show Continuous (fun p : X × X ↦ (p.1,p.2,(1/2:ℝ))) by fun_prop)
  · intro a b
    obtain ⟨p,hp⟩ := h a b
    refine ⟨⟨by norm_num,by norm_num⟩,p, fun x ↦ ?_⟩
    induction x using hd.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih c => linear_combination hp c

lemma CAT0.of_isometry_dense {Y : Type*} [PseudoMetricSpace Y] [CAT0 Y] {f : Y → X}
    (hf : Isometry f) (hd : DenseRange f) : CAT0 X := by
  refine of_midpoint_dense hd fun x y ↦ ⟨f (interp x y (1/2)), fun z ↦ ?_⟩
  simp only [hf.dist_eq]
  linear_combination dist_interp_sq_le x y z (t := 1/2) (by norm_num) (by norm_num)

end

section
variable {X : Type*} [MetricSpace X] [Zero X] [CompleteSpace X]

lemma CAT0Cone.of_dense [CAT0 X] {A : Type*} {f : A → X} (hd : DenseRange f)
    (hs : ∀ a b t, 0 ≤ t → t ≤ 1 →
      dist (interp 0 (f a) t) (interp 0 (f b) t) = t * dist (f a) (f b))
    (hr : ∀ a r, 0 ≤ r → ∃ p, IsRadialPoint (f a) r p) : CAT0Cone X := by
  have hs' (x y : X) (t) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      dist (interp 0 x t) (interp 0 y t) = t * dist x y :=
    hd.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) (fun a b ↦ hs a b t ht ht') x y
  refine ⟨hs', fun x r h ↦ ?_⟩
  rcases le_or_gt r 1 with h' | h'
  · exact ⟨interp 0 x r, by rw [dist_interp_left _ _ h h', dist_comm],
      by rw [dist_interp_right _ _ h h', abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h'),
        dist_comm]⟩
  have hr0 : r ≠ 0 := by linarith
  have ht := inv_nonneg.mpr h
  have ht' : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h'.le
  let g (p : X) := interp 0 p r⁻¹
  have hLip : LipschitzWith ⟨_, ht⟩ g :=
    lipschitzWith_iff_dist_le_mul.mpr fun p q ↦ (hs' p q _ ht ht').le
  have hAnti : AntilipschitzWith ⟨_,h⟩ g :=
    AntilipschitzWith.of_le_mul_dist fun p q ↦ by
      change _ ≤ r * dist (interp 0 p _) _
      rw [hs' p q _ ht ht', mul_inv_cancel_left₀ hr0]
  have hrg : x ∈ range g := by
    refine hd.induction_on x (hAnti.isClosed_range hLip.uniformContinuous) fun a ↦ ?_
    obtain ⟨p,hp,hp'⟩ := hr a r h
    refine ⟨p,(eq_interp ht ht' ?_ ?_).symm⟩
    · rw [dist_comm 0, hp, inv_mul_cancel_left₀ hr0]
    · rw [dist_comm, hp', dist_comm 0, hp, sub_mul, inv_mul_cancel_left₀ hr0,
        abs_of_nonneg (sub_nonneg.mpr h'.le)]
      linarith
  obtain ⟨p, rfl⟩ := hrg
  unfold g
  refine ⟨p,?_,?_⟩
  · rw [dist_interp_left _ _ ht ht', mul_inv_cancel_left₀ hr0, dist_comm]
  · rw [dist_comm, dist_interp_right _ _ ht ht', dist_interp_left _ _ ht ht',
      abs_of_nonneg (sub_nonneg.mpr h'.le), sub_mul r, mul_inv_cancel_left₀ hr0]
    ring

lemma CAT0Cone.of_isometry_dense {Y : Type*} [PseudoMetricSpace Y] [Zero Y] [CAT0Cone Y]
    {f : Y → X} (hf : Isometry f) (hd : DenseRange f) (h0 : f 0 = 0) : CAT0Cone X := by
  have := CAT0.of_isometry_dense hf hd
  refine of_dense hd (fun a b t ht ht' ↦ ?_) (fun a r hr ↦ ?_)
  · rw [← h0, ← hf.interp, ← hf.interp, hf.dist_eq, hf.dist_eq]
    exact CAT0Cone.similar _ _ _ ht ht'
  · obtain ⟨p,hp,hp'⟩ := CAT0Cone.radial a r hr
    exact ⟨f p, by rw [← h0, hf.dist_eq, hf.dist_eq, hp], by rw [← h0, hf.dist_eq, hf.dist_eq, hp']⟩

end

variable {X : Type*} [PseudoMetricSpace X]

instance [CAT0 X] : CAT0 (Completion X) :=
  CAT0.of_isometry_dense (.of_dist_eq Completion.dist_eq) Completion.denseRange_coe

instance [Zero X] [CAT0Cone X] : CAT0Cone (Completion X) :=
  CAT0Cone.of_isometry_dense (.of_dist_eq Completion.dist_eq) Completion.denseRange_coe
    Completion.coe_zero

end OAI.NumberTheory.Langlands
