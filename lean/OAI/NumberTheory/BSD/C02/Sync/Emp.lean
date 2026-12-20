module
public import OAI.NumberTheory.HeckeWeil.G.Stack

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Sync.Emp

open HeckeWeil.AR HeckeWeil.G Web Filter Finset
open scoped Topology BigOperators

variable {J : Type} {F : Frame} {W : J → Web F} {A B : F}

structure Point (W : J → Web F) (A : F) where
  get (i : J) : W i A

theorem Point.ext {x y : Point W A} (h : ∀ i, x.get i = y.get i) : x = y := by
  cases x; cases y; congr; exact funext h

instance : Zero (Point W A) := ⟨⟨fun _ => 0⟩⟩

variable [Fintype J]

instance : Dist (Point W A) :=
  ⟨fun x y => √(𝔼 i, dist (x.get i) (y.get i)^2)⟩

lemma Point.dsq (x y : Point W A) :
    dist x y ^ 2 = 𝔼 i, dist (x.get i) (y.get i)^2 :=
  Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)

lemma Point.deq (x y : Point W A) :
    dist x y = √(𝔼 i, dist (x.get i) (y.get i)^2) := rfl

instance : MetricSpace (Point W A) where
  dist_self x := by simp [Point.deq]
  dist_comm x y := by simp only [Point.deq, dist_comm]
  dist_triangle x y z := by
    have a : 0 ≤ dist x y := Real.sqrt_nonneg _
    have b : 0 ≤ dist y z := Real.sqrt_nonneg _
    have c : (𝔼 i, dist (x.get i) (y.get i) * dist (y.get i) (z.get i))
        ≤ dist x y * dist y z := by
      apply le_of_sq_le_sq _ (mul_nonneg a b)
      rw [mul_pow, Point.dsq, Point.dsq]
      exact expect_mul_sq_le_sq_mul_sq ..
    apply le_of_sq_le_sq _ (add_nonneg a b)
    rw [Point.dsq]
    refine (expect_le_expect fun _ _ => pow_le_pow_left₀ dist_nonneg (dist_triangle _ (y.get _) _) 2).trans ?_
    simp only [add_sq, mul_assoc (2:ℝ), expect_add_distrib, ← mul_expect, ← Point.dsq]
    exact add_le_add_left (add_le_add_right (by gcongr) _) _
  eq_of_dist_eq_zero {x y} h := by
    have t := x.dsq y
    rw [h, zero_pow (by decide)] at t
    exact Point.ext fun i => dist_eq_zero.mp (sq_eq_zero_iff.mp
      ((expect_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp t.symm i (mem_univ i)))

/-- Empirical product; the web structure only needs `Fintype J`.
Nonempty index is needed to transport the normalized lattice structure. -/
@[implicit_reducible] def prod (W : J → Web F) : Web F where
  Pt := Point W
  act g x := ⟨fun i => g ▷ᵍ x.get i⟩
  ten x y := ⟨fun i => x.get i ⊗ᵍ y.get i⟩
  act_id _ := Point.ext fun _ => Web.act_id ..
  act_seq _ _ _ := Point.ext fun _ => Web.act_seq ..
  act_par _ _ _ _ := Point.ext fun _ => Web.act_par ..
  act_swap _ _ := Point.ext fun _ => Web.act_swap ..
  act_assoc _ _ _ := Point.ext fun _ => Web.act_assoc ..
  act_unitor _ := Point.ext fun _ => Web.act_unitor ..
  act_zero _ := Point.ext fun _ => Web.act_zero ..
  dist_act g x y := by simp only [Point.deq, Web.dist_act]
  ten_zero _ _ := Point.ext fun _ => Web.ten_zero ..
  dist_ten_r _ _ _ := by simp only [Point.deq, Web.dist_ten_r]

/-- Projection. -/
def pr (i : J) (x : prod W A) : W i A := x.get i

def put (f : ∀ i, W i A) : prod W A := ⟨f⟩

lemma ext {x y : prod W A} (h : ∀ i, pr i x = pr i y) : x = y :=
  Point.ext h

@[simp] lemma pr_put (i : J) (f : ∀ i, W i A) : pr i (put f) = f i := rfl
@[simp] lemma pr_zero (i : J) : pr i (0 : prod W A) = 0 := rfl
@[simp] lemma pr_act (i : J) (e : A ⟶ᵍ B) (x : prod W A) :
    pr i (e ▷ᵍ x) = e ▷ᵍ pr i x := rfl
@[simp] lemma pr_ten (i : J) (x : prod W A) (y : prod W B) :
    pr i (x ⊗ᵍ y) = pr i x ⊗ᵍ pr i y := rfl

lemma dist_sq (x y : prod W A) : dist x y ^ 2 = 𝔼 i, dist (pr i x) (pr i y) ^ 2 :=
  Point.dsq ..
lemma size_sq (x : prod W A) : size x ^ 2 = 𝔼 i, size (pr i x) ^ 2 := dist_sq x 0

lemma lipschitz_pr (i : J) :
    LipschitzWith (Real.sqrt (Fintype.card J)).toNNReal (pr i : prod W A → W i A) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  apply le_of_sq_le_sq _ (by positivity)
  let : Nonempty J := ⟨i⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), dist_sq, Fintype.expect_eq_sum_div_card,
    mul_div_cancel₀ _ (show (Fintype.card J : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)]
  exact single_le_sum (fun j _ => sq_nonneg (dist (pr j x) (pr j y))) (mem_univ i)

lemma continuous_pr (i : J) : Continuous (pr i : prod W A → W i A) :=
  (lipschitz_pr i).continuous

lemma tendsto_of_pr {α : Type*} {l : Filter α} {f : α → prod W A} {x}
    (h : ∀ i, Tendsto (fun a => pr i (f a)) l (𝓝 (pr i x))) :
    Tendsto f l (𝓝 x) := by
  have t := (tendsto_avg fun i => (tendsto_iff_dist_tendsto_zero.mp (h i)).pow 2).sqrt
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, expect_const_zero,
    Real.sqrt_zero] at t
  exact tendsto_iff_dist_tendsto_zero.mpr t

instance [∀ i, CompleteCat (W i)] : CompleteCat (prod W) where
  comparison A := by
    constructor
    intro x y t
    refine ⟨put (fun i => chord (pr i x) (pr i y) t), fun z => ?_⟩
    simp only [dist_sq, pr_put, mul_expect, ← expect_add_distrib, ← expect_sub_distrib]
    exact expect_le_expect fun _ _ => cn ..
  complete A := by
    apply Metric.complete_of_cauchySeq_tendsto
    intro f hf
    choose x hx using fun i => cauchySeq_tendsto_of_complete
      ((lipschitz_pr i).uniformContinuous.comp_cauchySeq hf)
    exact ⟨put x, tendsto_of_pr hx⟩

variable [∀ i, Lat (W i)]

section Lat

local instance : Lattice (prod W A) where
  le x y := ∀ i, pr i x ≤ pr i y
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k i := (h i).trans (k i)
  le_antisymm _ _ h k := ext (fun i => (h i).antisymm (k i))
  inf x y := put (fun i => pr i x ⊓ pr i y)
  sup x y := put (fun i => pr i x ⊔ pr i y)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  le_inf _ _ _ h k i := le_inf (h i) (k i)
  sup_le _ _ _ h k i := sup_le (h i) (k i)

local instance : Len (prod W A) := ⟨fun x => 𝔼 i, len (pr i x)⟩

local instance : Shift (prod W A) := ⟨fun x t => put (fun i => shift (pr i x) t), 1⟩

private lemma len_formula (x : prod W A) : len x = 𝔼 i, len (pr i x) := rfl

local instance : ValLat (prod W A) where
  len_mono _ _ h := expect_le_expect (fun i _ => len_mono (h i))
  len_val x y := by
    simp only [len_formula, ← expect_add_distrib]
    exact expect_congr rfl (fun i _ => len_val (pr i x) (pr i y))

variable [Nonempty J]

local instance : ShiftLat (prod W A) where
  rate_nonneg := zero_le_one
  shift_zero _ := ext (fun i => shift_zero (pr i _))
  shift_shift _ _ _ := ext (fun i => shift_shift (pr i _) _ _)
  len_zero := by simp [len_formula]
  len_shift x t := by
    rw [len_formula, len_formula, ← expect_const (univ_nonempty (α := J))
      (rate (prod W A) * t), ← expect_add_distrib]
    exact expect_congr rfl fun i _ => (len_shift (pr i x) t).trans (by rw [Lat.rate_one]; rfl)
  shift_mono _ _ _ h i := shift_mono _ (h i)
  monotone_shift _ _ _ h i := monotone_shift (pr i _) h

local instance : WBT (prod W A) where
  dist_sq_shift x y t := by
    rw [dist_sq, dist_sq, len_formula, len_formula,
      ← expect_const (univ_nonempty (α := J)) (rate (prod W A) * t^2),
      ← expect_sub_distrib, mul_expect, ← expect_add_distrib, ← expect_add_distrib]
    exact expect_congr rfl fun i _ => (dist_sq_shift (pr i x) (pr i y) t).trans
      (by rw [Lat.rate_one]; rfl)
  dist_sq_sort x y z w := by
    simp only [dist_sq, ← expect_add_distrib]
    exact expect_le_expect fun i _ => dist_sq_sort (pr i x) (pr i y) (pr i z) (pr i w)

def kit : LatKit (prod W A) inferInstance := LatKit.of _

end Lat

variable [Nonempty J]

instance : Lat (prod W) where
  kit _ := kit
  rate_one _ := rfl
  act_inf g x y := ext fun i => Lat.act_inf g (pr i x) (pr i y)
  act_shift g x t := ext fun i => Lat.act_shift g (pr i x) t
  inf_ten x y z := ext fun i => Lat.inf_ten (pr i x) (pr i y) (pr i z)
  sup_ten x y z := ext fun i => Lat.sup_ten (pr i x) (pr i y) (pr i z)
  shift_ten x t y := ext fun i => Lat.shift_ten (pr i x) t (pr i y)

@[simp] lemma pr_inf (i : J) (x y : prod W A) : pr i (x ⊓ y) = pr i x ⊓ pr i y := rfl
@[simp] lemma pr_sup (i : J) (x y : prod W A) : pr i (x ⊔ y) = pr i x ⊔ pr i y := rfl
@[simp] lemma pr_shift (i : J) (x : prod W A) (t) : pr i (shift x t) = shift (pr i x) t := rfl
@[simp] lemma pr_anchor (i : J) (t) : pr i (anchor t : prod W A) = anchor t := rfl

lemma le_iff {x y : prod W A} : x ≤ y ↔ ∀ i, pr i x ≤ pr i y := .rfl

lemma len_eq (x : prod W A) : len x = 𝔼 i, len (pr i x) := rfl

@[simp] lemma pr_clip (i : J) (x : prod W A) (a b) :
    pr i (clip x a b) = clip (pr i x) a b := rfl

lemma tight_iff (x : prod W A) : Tight x ↔ ∀ i, Tight (pr i x) := by
  constructor
  · intro h i
    apply isClosed_tight.mem_of_tendsto (((continuous_pr i).tendsto x).comp h.tendsto_clip)
    exact .of_forall fun t => (capped_clip (pr i x) (-t) t).tight
  · intro h
    have ht : Tendsto (fun t => clip x (-t) t) atTop (𝓝 x) :=
      tendsto_of_pr (fun i => (h i).tendsto_clip)
    exact isClosed_tight.mem_of_tendsto ht (.of_forall fun _ => (capped_clip ..).tight)

section

variable [∀ i, Conic (W i)]

def pointDil (t : ℝ) (x : prod W A) : prod W A :=
  put (fun i => dil t (pr i x))

instance : Conic (prod W) where
  cone A :=
    { data :=
        { dil := pointDil
          dil_nonpos := fun h x => ext fun i => dil_nonpos h (pr i x)
          dil_one := fun x => ext fun i => dil_one (pr i x)
          dil_mul := fun ht hs x => ext fun i => dil_mul ht hs (pr i x)
          dist_dil := fun ht x y => by
            apply (sq_eq_sq₀ dist_nonneg (mul_nonneg ht dist_nonneg)).mp
            rw [mul_pow, dist_sq, dist_sq, mul_expect]
            exact expect_congr rfl fun i _ =>
              (congrArg (·^2) (dist_dil ht (pr i x) (pr i y))).trans (mul_pow ..)
          dist_dil_self := fun ht hs x => by
            apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) (size_nonneg _))).mp
            rw [mul_pow, dist_sq, size_sq, mul_expect]
            exact expect_congr rfl fun i _ =>
              (congrArg (·^2) (dist_dil_self ht hs (pr i x))).trans (mul_pow ..)
          dil_mono := fun t _ _ h i => dil_mono t (le_iff.mp h i) }
      eq := rfl }

@[simp] lemma pr_dil (i : J) (t) (x : prod W A) :
    pr i (dil t x) = dil t (pr i x) := rfl

end

lemma len_eq_of_all (x : prod W A) {c : ℝ} (h : ∀ i, len (pr i x) = c) : len x = c := by
  simp [len_eq, h]

omit [Nonempty J] [∀ i, Lat (W i)] in
lemma center_of_all (x : prod W A) (h : ∀ i, Center (pr i x)) : Center x := by
  rw [Center, size_sq, size_sq x, mul_expect]
  exact expect_congr rfl fun i _ => h i

instance [Subsingleton J] [∀ i, TrivialCenter (W i)] : TrivialCenter (prod W) where
  center x hx := center_of_all x fun i => TrivialCenter.center (pr i x)
    ((len_eq_of_all x (fun j => congrArg (fun k => len (pr k x))
      (Subsingleton.elim j i))).symm.trans hx)

variable [Copies F] [∀ i, Blocks (W i)]

instance : BlockData (prod W) where
  stack I _ x := put (fun i => stack I (fun k => pr i (x k)))
  mix I _ g x := put (fun i => mix I g (pr i x))

section
omit [Nonempty J]

@[simp] lemma pr_stack (i : J) (I : Slots) (x : I → prod W A) :
    pr i (stack I x) = stack I (fun k => pr i (x k)) := rfl

@[simp] lemma pr_mix (i : J) (I : Slots) (g : I.GLQ) (x : prod W (F.copy I ▣ A)) :
    pr i (mix I g x) = mix I g (pr i x) := rfl

lemma pr_pairStack (i : J) (x y : prod W A) :
    pr i (x ⊕ᵍ y) = pr i x ⊕ᵍ pr i y := by
  rw [pairStack, pr_stack]
  apply stack_congr
  rintro (_|_) <;> rfl

lemma pr_shear (i : J) (x y : prod W A) :
    pr i (shear x y) = shear (pr i x) (pr i y) := by
  rw [shear, pr_mix, pr_pairStack]

lemma pr_only (i : J) (I : Slots) (k : I) (x y : prod W A) :
    pr i (stack I (I.only k x y)) = stack I (I.only k (pr i x) (pr i y)) := by
  rw [pr_stack]
  apply stack_congr
  intro j
  by_cases h : j = k <;> simp [Slots.only, h]

end

instance : Blocks (prod W) where
  stack_inf I _ x y := ext fun i =>
    Blocks.stack_inf I (fun k => pr i (x k)) (fun k => pr i (y k))
  stack_sup I _ x y := ext fun i =>
    Blocks.stack_sup I (fun k => pr i (x k)) (fun k => pr i (y k))
  stack_shift I _ x t := ext fun i => Blocks.stack_shift I (fun k => pr i (x k)) t
  dist_stack I _ x y := by
    rw [← Fintype.expect_eq_sum_div_card]
    simp only [dist_sq, pr_stack, dist_sq_stack]
    exact expect_comm ..
  stack_const I _ x := ext fun i => Blocks.stack_const I (pr i x)
  stack_ten I _ _ x y := ext fun i => Blocks.stack_ten I (fun k => pr i (x k)) (pr i y)
  ctrl_stack I _ _ g x := ext fun i => Blocks.ctrl_stack I g (fun k => pr i (x k))
  perm_stack I L _ g x := ext fun i => Blocks.perm_stack I L g (fun k => pr i (x k))
  fuse_stack I L _ x := ext fun i => Blocks.fuse_stack I L (fun k l => pr i (x k l))
  mix_id I _ x := ext fun i => Blocks.mix_id I (pr i x)
  mix_trans I _ g h x := ext fun i => Blocks.mix_trans I g h (pr i x)
  mix_inf I _ g x y := ext fun i => Blocks.mix_inf I g (pr i x) (pr i y)
  mix_shift I _ g x t := ext fun i => Blocks.mix_shift I g (pr i x) t
  dist_mix I _ g x y := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp only [dist_sq, pr_mix, Blocks.dist_mix]
  mix_act I _ _ g e x := ext fun i => Blocks.mix_act I g e (pr i x)
  mix_ten I _ _ g x y := ext fun i => Blocks.mix_ten I g (pr i x) (pr i y)
  mix_const I _ g x := ext fun i => Blocks.mix_const I g (pr i x)
  mix_only I _ g k l hg x u h := ext fun i => by
    rw [pr_mix, pr_only, pr_only]
    exact Blocks.mix_only I g k l hg _ _ (le_iff.mp h i)
  shear_elim x y u v a b c d := by
    have h (i : J) := Blocks.shear_elim (pr i x) (pr i y) (pr i u) (pr i v)
      (le_iff.mp a i) (le_iff.mp b i) (le_iff.mp c i) (le_iff.mp d i)
    constructor
    · exact ext fun i => by simp only [pr_inf, pr_shear, pr_pairStack]; exact (h i).1
    · exact ext fun i => by simp only [pr_sup, pr_shear, pr_pairStack]; exact (h i).2

end OAI.NumberTheory.BSD.C02.Sync.Emp
