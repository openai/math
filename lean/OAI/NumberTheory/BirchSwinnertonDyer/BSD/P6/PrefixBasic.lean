module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic

/-!
# Elementary propagation and matrix lemmas
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

variable {I : Type*} {x y z : I → RList}

namespace PMatrix

section Algebra

variable {R : Type*} [Ring R] [TopologicalSpace R]

@[simp] theorem zero_mul (F : PMatrix R y x) : (0 : PMatrix R z y) * F = 0 := by
  ext; simp [mul_apply]

@[simp] theorem mul_zero (G : PMatrix R z y) : G * (0 : PMatrix R y x) = 0 := by
  ext; simp [mul_apply]

variable {G G' : PMatrix R z y} {F F' : PMatrix R y x}
variable [T2Space R] [IsTopologicalAddGroup R]

@[simp] theorem neg_mul (G : PMatrix R z y) (F : PMatrix R y x) : -G * F = -(G * F) := by
  ext; simp [mul_apply, tsum_neg]

@[simp] theorem mul_neg (G : PMatrix R z y) (F : PMatrix R y x) : G * -F = -(G * F) := by
  ext; simp [mul_apply, tsum_neg]

theorem CanMul.add_mul (h : G.CanMul F) (h' : G'.CanMul F) :
    (G + G') * F = G * F + G' * F := by
  ext i a b
  simp [mul_apply, _root_.add_mul, (h i a b).tsum_add (h' i a b)]

theorem CanMul.mul_add (h : G.CanMul F) (h' : G.CanMul F') :
    G * (F + F') = G * F + G * F' := by
  ext i a b
  simp [mul_apply, _root_.mul_add, (h i a b).tsum_add (h' i a b)]

omit [IsTopologicalAddGroup R]
variable [Algebra ℝ R] [ContinuousSMul ℝ R]

theorem CanMul.smul_mul (h : G.CanMul F) (r : ℝ) :
    (r • G) * F = r • (G * F) := by
  ext i a b
  simp only [mul_apply, smul_apply, Matrix.smul_apply, smul_mul_assoc]
  exact ((h i a b).hasSum.const_smul r).tsum_eq

theorem CanMul.mul_smul (h : G.CanMul F) (r : ℝ) :
    G * (r • F) = r • (G * F) := by
  ext i a b
  simp only [mul_apply, smul_apply, Matrix.smul_apply, mul_smul_comm]
  exact ((h i a b).hasSum.const_smul r).tsum_eq

end Algebra

end PMatrix

variable {C : Type*} [Category* C] [Preadditive C] {W : C}

namespace PMatrix

@[simp] theorem const_zero : (0 : PMatrix (End W) y x).const = 0 :=
  ext fun _ _ _ => map_zero _

@[simp] theorem const_add (F G : PMatrix (End W) y x) :
    (F + G).const = F.const + G.const :=
  ext fun _ _ _ => map_add _ _ _

variable [CostCat C]

theorem const_tsum (f : I → End W) :
    Formal.constRingHom W (∑' i, f i) = ∑' i, Formal.constRingHom W (f i) := by
  by_cases h : Summable f
  · symm; apply HasSum.tsum_eq
    rw [Formal.end_hasSum_iff]
    rintro (_ | n)
    · exact h.hasSum
    · exact hasSum_zero
  rw [tsum_eq_zero_of_not_summable h, map_zero]
  exact (tsum_eq_zero_of_not_summable fun hs =>
    h (Formal.end_summable_iff.mp hs 0)).symm

@[simp] theorem const_mul (G : PMatrix (End W) z y) (F : PMatrix (End W) y x) :
    (G * F).const = G.const * F.const := by
  apply ext; intro i r c; simp only [const_apply, mul_apply, const_tsum, map_mul]

end PMatrix

namespace PMatrix

theorem drop_nonneg (a : ℝ) (e : PCoord y x) : 0 ≤ drop a e := le_max_right _ _

theorem dropF_nonneg (e : PCoord y x) : 0 ≤ dropF e := by
  unfold dropF; split <;> positivity

theorem drop_mono {a a' : ℝ} (h : a ≤ a') (e : PCoord y x) :
    drop a e ≤ drop a' e := by
  unfold drop; gcongr

theorem drop_le_dx (a : ℝ) (e : PCoord y x) : drop a e ≤ e.dx :=
  max_le (sub_le_self _ (by positivity)) (by positivity)

theorem drop_zero_le_dropF (e : PCoord y x) : drop 0 e ≤ dropF e := by
  unfold dropF
  split
  · exact drop_le_dx _ _
  · simpa [drop] using le_of_not_gt (by assumption : ¬ e.dx > e.dy)

variable [CostCat C] [Linear ℝ C] {b : PBase W I}
variable {F G : PMatrix (End (Formal.of W)) y x} {K L a s : ℝ}
  {d d' : PCoord y x → ℝ}

theorem Bound.pm (h : F.Bound b a d K) :
    PMWeight (PCoord.param b.u) (fun _ => a) (fun e => K * b.roof e.i)
      (fun e => -(d e) / (K * b.rate e.i)) F.entry :=
  h

@[simp] theorem Bound.zero : (0 : PMatrix (End (Formal.of W)) y x).Bound b a d K :=
  PMWeight.zero

@[simp] theorem Decay.zero : (0 : PMatrix (End (Formal.of W)) y x).Decay b a d :=
  ⟨_, le_max_left _ _, le_max_right _ _, .zero⟩

@[simp] theorem Delay.zero : (0 : PMatrix (End (Formal.of W)) y x).Delay b a :=
  Decay.zero

theorem Bound.weaken (h : F.Bound b a d K) (hK : 0 ≤ K)
    (hs : s ≤ a) (hd : ∀ e, d' e ≤ d e) :
    F.Bound b s d' K :=
  (h.pm.relax (fun _ => hs) (fun _ => le_rfl)).of_le fun e =>
    div_le_div_of_nonneg_right (neg_le_neg (hd e)) (mul_nonneg hK (b.rate_pos _).le)

theorem Decay.weaken (h : F.Decay b a d) (hs : s ≤ a) (hd : ∀ e, d' e ≤ d e) :
    F.Decay b s d' := by
  obtain ⟨K, hK, ha, h⟩ := h
  exact ⟨K, hK, hs.trans ha, h.weaken (by positivity) hs hd⟩

theorem Delay.decay (h : F.Delay b a) : F.Decay b a (drop a) := h

theorem Delay.mono (h : F.Delay b a) (hs : s ≤ a) : F.Delay b s :=
  h.decay.weaken hs (drop_mono hs)

theorem Decay.delay_of_dropF (h : F.Decay b 0 dropF) : F.Delay b 0 :=
  h.weaken le_rfl drop_zero_le_dropF

theorem Bound.mono (h : F.Bound b a d K) (hd : ∀ e, 0 ≤ d e)
    (hK : 0 < K) (hL : K ≤ L) :
    F.Bound b a d L := by
  refine (h.pm.relax (fun _ => le_rfl)
    (fun e => mul_le_mul_of_nonneg_right hL (b.roof_pos e.i).le)).of_le fun e => ?_
  have hd' := hd e
  have := b.rate_pos e.i
  rw [neg_div, neg_div, neg_le_neg_iff]
  gcongr

theorem Bound.decay (h : F.Bound b a d K) (hd : ∀ e, 0 ≤ d e)
    (hK : 0 < K) :
    F.Decay b a d :=
  ⟨_, (le_max_left ..).trans (le_max_left ..), le_max_right ..,
    h.mono hd hK ((le_max_right ..).trans (le_max_left ..))⟩

theorem Bound.delay (h : F.Bound b a (drop a) K) (hK : 0 < K) :
    F.Delay b a :=
  h.decay (drop_nonneg _) hK

theorem Bound.add (h : F.Bound b a d K) (h' : G.Bound b a d K) : (F + G).Bound b a d K :=
  h.pm.add h'.pm

theorem Bound.neg (h : F.Bound b a d K) : (-F).Bound b a d K := h.pm.neg

theorem Decay.add (h : F.Decay b a d) (h' : G.Decay b a d)
    (hd : ∀ e, 0 ≤ d e) : (F + G).Decay b a d := by
  obtain ⟨K,hK,_,h⟩ := h
  obtain ⟨L,hL,_,h'⟩ := h'
  exact ((h.mono hd (by positivity) (le_max_left ..)).add
    (h'.mono hd (by positivity) (le_max_right ..))).decay hd (by positivity)

theorem Delay.add (h : F.Delay b a) (h' : G.Delay b a) : (F + G).Delay b a :=
  h.decay.add h' (drop_nonneg _)

theorem Decay.neg (h : F.Decay b a d) : (-F).Decay b a d := by
  obtain ⟨K,hK,ha,h⟩ := h; exact ⟨K,hK,ha,h.neg⟩

theorem Delay.neg (h : F.Delay b a) : (-F).Delay b a := h.decay.neg

@[simp] theorem Supported.zero : (0 : PMatrix (End (Formal.of W)) y x).Supported b :=
  fun _ _ _ => Subalgebra.zero_mem _

theorem Supported.add (h : F.Supported b) (h' : G.Supported b) : (F + G).Supported b :=
  fun _ _ _ => Subalgebra.add_mem _ (h _ _ _) (h' _ _ _)

theorem Supported.neg (h : F.Supported b) : (-F).Supported b :=
  fun _ _ _ => neg_mem (h _ _ _)

theorem Supported.smul (h : F.Supported b) (r : ℝ) : (r • F).Supported b :=
  fun _ _ _ => Subalgebra.smul_mem _ (h _ _ _) _

theorem Good.zero (hx : PFormat b.u x) (hy : PFormat b.u y) :
    (0 : PMatrix (End (Formal.of W)) y x).Good b :=
  ⟨hx, hy, .zero, 0, .zero⟩

theorem Good.add (h : F.Good b) (h' : G.Good b) : (F + G).Good b := by
  obtain ⟨a,ha⟩ := h.bounded
  obtain ⟨s,hs⟩ := h'.bounded
  exact ⟨h.source, h.target, h.supported.add h'.supported,
    min a s, (ha.mono (min_le_left ..)).add (hs.mono (min_le_right ..))⟩

theorem Good.neg (h : F.Good b) : (-F).Good b := by
  obtain ⟨a,ha⟩ := h.bounded
  exact ⟨h.source, h.target, h.supported.neg, a, ha.neg⟩

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PBase.closed_support (b : PBase W I) (i : I) :
    IsClosed (Formal.support (b.S i) : Set (End (Formal.of W))) := by
  change IsClosed {f | ∀ n, Formal.coeff f n ∈ b.S i}
  rw [_root_.Set.ofPred_forall]
  exact isClosed_iInter fun n => (b.closed i).preimage (Formal.continuous_coeff n)

theorem Supported.mul {G : PMatrix (End (Formal.of W)) z y}
    (h : G.Supported b) (h' : F.Supported b) : (G * F).Supported b := by
  intro i a c
  rw [mul_apply]
  let A := Formal.support (b.S i)
  by_cases hs : Summable (fun k => G i a k * F i k c)
  · exact (b.closed_support i).mem_of_tendsto hs.hasSum
      (Filter.Eventually.of_forall fun _ => A.sum_mem fun _ _ => A.mul_mem (h _ _ _) (h' _ _ _))
  rw [tsum_eq_zero_of_not_summable hs]
  exact A.zero_mem

variable [CostLinear ℝ C]

theorem Bound.smul (h : F.Bound b a d K) (r : ℝ) : (r • F).Bound b a d K :=
  h.pm.smul_moderate (c := fun _ => r) (Moderate.const ..)

theorem Decay.smul (h : F.Decay b a d) (r : ℝ) : (r • F).Decay b a d := by
  obtain ⟨K,hK,ha,h⟩ := h; exact ⟨K,hK,ha,h.smul r⟩

theorem Delay.smul (h : F.Delay b a) (r : ℝ) : (r • F).Delay b a := h.decay.smul r

theorem Good.smul (h : F.Good b) (r : ℝ) : (r • F).Good b := by
  obtain ⟨a,ha⟩ := h.bounded
  exact ⟨h.source, h.target, h.supported.smul r, a, ha.smul r⟩

/-- Tame triangular static matrices are forward. -/
theorem decay_const_triangular {E : PMatrix (End W) y x}
    (hw : Weight (PCoord.param b.u) (fun _ => 0) E.entry)
    (ht : ∀ i r c, (y i).d r < (x i).d c → E i r c = 0) :
    E.const.Decay b 0 dropF := by
  have h := (PMWeight.const hw).relax (fun _ => le_rfl)
    (fun e => mul_nonneg (zero_le_one' ℝ) (b.roof_pos e.i).le)
  refine ⟨1, le_rfl, zero_le_one, PMWeight.cases (fun e => e.dy < e.dx) ?_ ?_⟩
  · refine PMWeight.zero.congr fun e => ?_
    rw [entry, const_apply, ht _ _ _ e.property, map_zero]
  · exact (h.reindex Subtype.val).of_le fun e => by
      simp [dropF, e.property]

end PMatrix

namespace PCat

variable [CostCat C] [Linear ℝ C] {b : PBase W I} (X : PCat b)

theorem supported_const : X.e.const.Supported b :=
  fun _ _ _ => (Formal.const_mem_support _).2 (X.supported ..)

theorem idem_const : X.e.const * X.e.const = X.e.const := by
  rw [← PMatrix.const_mul, X.idem]

variable [CostLinear ℝ C]

theorem decay_const : X.e.const.Decay b 0 PMatrix.dropF :=
  PMatrix.decay_const_triangular X.weight (fun _ _ _ h => X.depth _ _ _ h.ne)

theorem delay_const : X.e.const.Delay b 0 := X.decay_const.delay_of_dropF

theorem good_const : X.e.const.Good b :=
  ⟨X.format, X.format, X.supported_const, 0, X.delay_const⟩

end PCat

end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
