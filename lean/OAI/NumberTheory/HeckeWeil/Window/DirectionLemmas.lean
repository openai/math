module

public import OAI.NumberTheory.HeckeWeil.Window.Direction

/-!
# Homogeneous PL basics and direction perturbations
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Win.Phys

open OAI.NumberTheory.Transcendence.Tensor Set Filter Prism

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma pl_const (c : ℝ) : IsPL (V := V) (fun _ => c) :=
  (PL.const c).isPL

lemma pl_comp {f : ℝ → ℝ} (hf : IsPL f) {g : V → ℝ} (hg : IsPL g) :
    IsPL (fun x => f (g x)) := by
  induction hf with
  | pair p =>
    convert (hg.smul p.site).add (pl_const p.b)
    simp [Pair.apply_def, mul_comm]
  | sup _ _ h k => exact h.sup k
  | inf _ _ h k => exact h.inf k

lemma pl_plane {f : Orb} (hf : IsPL f) {g h : V → ℝ} (hg : IsPL g) (hh : IsPL h) :
    IsPL (fun x => f !₂[g x, h x]) := by
  induction hf with
  | pair p =>
    convert ((hg.smul (p.site 0)).add (hh.smul (p.site 1))).add (pl_const p.b)
    simp [Pair.apply_def, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  | sup _ _ h k => exact h.sup k
  | inf _ _ h k => exact h.inf k

lemma pl_linear [CompleteSpace V] (f : V →L[ℝ] ℝ) : IsPL f := by
  convert IsPL.pair (Pair.mk ((InnerProductSpace.toDual ℝ V).symm f) 0)
  funext x
  simp

end

lemma pl_coord (i) : IsPL (fun x : Plane => x i) :=
  pl_linear (EuclideanSpace.proj i)

lemma pl_id : IsPL (fun x : ℝ => x) :=
  pl_linear (ContinuousLinearMap.id ℝ ℝ)

variable {D B C : Orb}

namespace HP

variable (hB : HP B) (hC : HP C)

lemma zero : HP 0 := ⟨.zero, by simp⟩

lemma linear (f : Plane →L[ℝ] ℝ) : HP f :=
  ⟨pl_linear f, by intros; simp⟩

lemma coord (i) : HP fun z => z i := linear (EuclideanSpace.proj i)

include hB

lemma continuous : Continuous B := hB.pl.exists_lipschitz.choose_spec.continuous

lemma eq_zero : B 0 = 0 := by simpa using hB.hom (t := 0) le_rfl 0

lemma convex_iff : ConvexOn ℝ univ B ↔ ∀ x y, B (x + y) ≤ B x + B y := by
  constructor
  · intro h x y
    have i := h.2 (mem_univ x) (mem_univ y)
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    rw [← smul_add, hB.hom (by norm_num), smul_eq_mul, smul_eq_mul] at i
    linarith
  · intro h
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb _
    simpa [hB.hom ha, hB.hom hb] using h (a • x) (b • y)

lemma smul (t : ℝ) : HP (t • B) := by
  refine ⟨hB.pl.smul t, ?_⟩
  intro _ h z
  simp [hB.hom h]; ring

lemma neg : HP (-B) := by simpa using hB.smul (-1)

include hC

lemma add : HP (B + C) := by
  refine ⟨hB.pl.add hC.pl, ?_⟩
  intro _ h z
  simp [hB.hom h, hC.hom h, mul_add]

lemma sub : HP (B - C) := by rw [sub_eq_add_neg]; exact hB.add hC.neg

lemma sup : HP (B ⊔ C) := by
  refine ⟨hB.pl.sup hC.pl, ?_⟩
  intro _ h z
  simp [hB.hom h, hC.hom h, mul_max_of_nonneg _ _ h]

end HP

lemma seg_hp : HP seg := (HP.coord 1).sup .zero

lemma seg_nonneg (z) : 0 ≤ seg z := le_max_right ..

lemma seg_add (x y) : seg (x + y) ≤ seg x + seg y :=
  max_le (add_le_add (le_max_left ..) (le_max_left ..))
    (add_nonneg (seg_nonneg _) (seg_nonneg _))

lemma seg_convex : ConvexOn ℝ univ seg := seg_hp.convex_iff.mpr seg_add

namespace Direction

variable (h : Direction D)
include h

lemma nonneg (z) : 0 ≤ D z := (seg_nonneg z).trans (h.le z)

lemma add_le (x y) : D (x + y) ≤ D x + D y := h.convex_iff.mp h.convex x y

lemma defect (x y) :
    seg x + seg y - seg (x + y) ≤ D x + D y - D (x + y) := by
  have i := (h.toHP.sub seg_hp).convex_iff.mp h.remainder x y
  simp at i
  linarith

lemma body_self (t : ℝ) : Body D (t • D) := by
  refine ⟨h.toHP.smul _, ?_⟩
  filter_upwards [eventually_ge_atTop (-t)] with s hs
  rw [← add_smul]
  exact h.convex.smul (by linarith : 0 ≤ s + t)

lemma body_zero : Body D 0 := by simpa using h.body_self 0

lemma body_of_convex (hB : HP B) (hc : ConvexOn ℝ univ B) : Body D B := by
  refine ⟨hB, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (h.convex.smul ht).add hc

lemma body_seg : Body D seg := h.body_of_convex seg_hp seg_convex

lemma body_smul_seg (t : ℝ) : Body D (t • seg) := by
  refine ⟨seg_hp.smul _, ?_⟩
  filter_upwards [eventually_ge_atTop (-t), eventually_ge_atTop 0] with s hs hs0
  have : s • D + t • seg = s • (D - seg) + (s + t) • seg := by module
  rw [this]
  exact (h.remainder.smul hs0).add (seg_convex.smul (by linarith : 0 ≤ s + t))

end Direction

lemma Body.add (hB : Body D B) (hC : Body D C) : Body D (B + C) := by
  refine ⟨hB.toHP.add hC.toHP, ?_⟩
  obtain ⟨t, ht⟩ := hB.convex.exists
  have h : Tendsto (fun s : ℝ => s - t) atTop atTop :=
    tendsto_atTop_add_const_right _ (-t) tendsto_id
  filter_upwards [h.eventually hC.convex] with s hs
  have : s • D + (B + C) = (t • D + B) + ((s - t) • D + C) := by module
  rw [this]; exact ht.add hs

lemma Body.sup (hB : Body D B) (hC : Body D C) : Body D (B ⊔ C) := by
  refine ⟨hB.toHP.sup hC.toHP, ?_⟩
  filter_upwards [hB.convex, hC.convex] with t hb hc
  rw [add_sup]; exact hb.sup hc

lemma Fee.zero (I : Band) : Fee I 0 :=
  ⟨.zero, fun _ => le_rfl, fun _ _ => rfl⟩

lemma OneFee.vertical {I} {f} (h : OneFee I f) : Fee I (vertical f) :=
  ⟨pl_comp h.pl (pl_coord 1), fun _ => h.nonneg _, fun _ => h.supported _⟩

end OAI.NumberTheory.HeckeWeil.Win.Phys
