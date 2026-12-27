module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Actions
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.ProductImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C] {W : C}

namespace RM

variable {X Y Z U V : RList} [CostLinear ℝ C]

attribute [-simp] End.mul_def End.one_def

/-- Matrix multiplication with the entries in the opposite order.
This is used for one of the two directions of contraction. -/
def rev (f : RM W Y Z) (g : RM W X Y) : RM W X Z :=
  (g.t * f.t).t

lemma rev_apply (f : RM W Y Z) (g : RM W X Y) (i : Z) (k : X) :
    f.rev g i k = ∑' j, g j k * f i j :=
  rfl

lemma rev_summable (f : RM W Y Z) (g : RM W X Y) (i : Z) (k : X) :
    Summable (fun j => g j k * f i j) :=
  g.t.summable f.t k i

lemma rev_assoc (f : RM W Z U) (g : RM W Y Z) (h : RM W X Y) :
    (f.rev g).rev h = f.rev (g.rev h) := by
  simp [rev, RM.mul_assoc]

lemma mul_t (f : RM W Y Z) (g : RM W X Y) : (f * g).t = g.t.rev f.t := rfl
lemma rev_t (f : RM W Y Z) (g : RM W X Y) : (f.rev g).t = g.t * f.t := rfl

lemma Comm.rev_eq_mul {f : RM W Y Z} {g : RM W X Y} (h : f.Comm g) :
    f.rev g = f * g :=
  t_injective (h.mul_t.symm)

/-- Interchange outer factors. -/
lemma Comm.mul_rev {f : RM W Z U} {h : RM W X Y} (hc : f.Comm h) (g : RM W Y Z) :
    f * (g.rev h) = (f * g).rev h := by
  ext i l
  simp_rw [mul_apply, rev_apply, mul_apply,
    ← (g.rev_summable h ..).tsum_mul_left, ← (f.summable g ..).tsum_mul_left]
  refine (Summable.tsum_comm (f := fun j k => f i j * (h k l * g j k))
    (f.regular.summable3_cross g.regular h.regular i l)).symm.trans ?_
  exact tsum_congr fun _ => tsum_congr fun _ => (hc ..).left_comm ..

lemma Comm.rev_mul {f : RM W Z U} {h : RM W X Y} (hc : f.Comm h) (g : RM W Y Z) :
    f.rev (g * h) = f.rev g * h := by
  ext i l
  simp_rw [rev_apply, mul_apply, rev_apply,
    ← (g.summable h ..).tsum_mul_right, ← (f.rev_summable g ..).tsum_mul_right]
  refine Eq.trans ?_ (Summable.tsum_comm (f := fun j k => g j k * f i j * h k l)
    (f.regular.summable3_cross' g.regular h.regular i l)).symm
  exact tsum_congr fun _ => tsum_congr fun _ => (hc ..).symm.right_comm ..

lemma Rapid.rev_left {g : RM W X Y} (hg : Rapid g) (f : RM W Y Z) :
    Rapid (f.rev g) :=
  (hg.t.mul_right _).t

lemma Rapid.rev_right {f : RM W Y Z} (hf : Rapid f) (g : RM W X Y) :
    Rapid (f.rev g) :=
  (hf.t.mul_left _).t

lemma Supported.rev {S : Subalgebra ℝ (End W)} {f : RM W Y Z} {g : RM W X Y}
    (hf : f.Supported S) (hg : g.Supported S) (h : IsClosed (S : Set (End W))) :
    (f.rev g).Supported S :=
  (hg.t.mul hf.t h).t

lemma Comm.mul_right {f : RM W X Y} {g : RM W U V} {h : RM W Z U}
    (hg : f.Comm g) (hh : f.Comm h) : f.Comm (g * h) := by
  intro i j k l
  rw [mul_apply]
  exact Commute.tsum_right _ fun _ => (hg ..).mul_right (hh ..)

lemma Comm.mul_left {f : RM W Y Z} {g : RM W X Y} {h : RM W U V}
    (hf : f.Comm h) (hg : g.Comm h) : (f * g).Comm h :=
  (hf.symm.mul_right hg.symm).symm

/-- Ordered product on both factors. -/
def pair (f : RM W X Y) (g : RM W Z U) : RM W (X * Z) (Y * U) :=
  f.L U * g.R X

lemma pair_apply (f : RM W X Y) (g : RM W Z U)
    (i : (Y * U : RList)) (j : (X * Z : RList)) :
    f.pair g i j = f i.1 j.1 * g i.2 j.2 :=
  L_mul_R_apply ..

lemma L_mul_pair (f : RM W Y Z) (g : RM W X Y) (h : RM W U V) :
    f.L V * g.pair h = (f * g).pair h := by
  simp [pair, mul_L, RM.mul_assoc]

lemma pair_mul_R (f : RM W X Y) (g : RM W U V) (h : RM W Z U) :
    f.pair g * h.R X = f.pair (g * h) := by
  simp [pair, mul_R, RM.mul_assoc]

lemma Comm.pair_mul_L {g : RM W U V} {h : RM W X Y}
    (hc : g.Comm h) (f : RM W Y Z) :
    f.pair g * h.L U = (f * h).pair g := by
  simp only [pair, mul_L, RM.mul_assoc]
  rw [hc.symm.exchange]

lemma Comm.R_mul_pair {f : RM W U V} {g : RM W X Y}
    (hc : f.Comm g) (h : RM W Z U) :
    f.R Y * g.pair h = g.pair (f * h) := by
  simp only [pair, mul_R, ← RM.mul_assoc]
  rw [hc.symm.exchange]

lemma Comm.pair_mul_pair {T : RList} {g : RM W U V} {h : RM W X Y}
    (hc : g.Comm h) (f : RM W Y Z) (k : RM W T U) :
    f.pair g * h.pair k = (f * h).pair (g * k) := by
  rw [← pair_mul_R, ← hc.pair_mul_L, RM.mul_assoc]; rfl

lemma Supported.pair {S : Subalgebra ℝ (End W)} {f : RM W X Y} {g : RM W Z U}
    (hf : f.Supported S) (hg : g.Supported S) :
    (f.pair g).Supported S := by
  apply of_mem
  intro i j
  rw [pair_apply]
  exact (Formal.support S).mul_mem (hf.mem _ _) (hg.mem _ _)

end RM

namespace RMat

variable {X Y Z U : RList}

lemma gain_pair (i : (Y * U : RList)) (j : (X * Z : RList)) :
    gain (X * Z) (Y * U) i j ≤ gain X Y i.1 j.1 + gain Z U i.2 j.2 := by
  simp only [gain, RList.r_mul, Nat.cast_max]
  rw [add_add_add_comm (Y.r i.1 : ℝ)]
  apply add_le_add <;> apply max_le <;> simp

variable [CostLinear ℝ C]

lemma Decay.pair {f : RM W X Y} {g : RM W Z U}
    {p : Y → X → ℝ} {q : U → Z → ℝ} {a b : ℝ}
    (hf : Decay a p f.mat) (hg : Decay b q g.mat) :
    Decay (X := X * Z) (Y := Y * U) (a + b) (fun i j => p i.1 j.1 + q i.2 j.2)
      (f.pair g).mat := by
  let I := (Y * U : RList) × (X * Z : RList)
  have hf' := hf.atIndex (fun i : I => i.1.1) (fun i => i.2.1)
  have hg' := hg.atIndex (fun i : I => i.1.2) (fun i => i.2.2)
  refine ((hf'.mono (v := size (X * Z) (Y * U)) ?_).mul (hg'.mono ?_)).congr (fun i => (RM.pair_apply f g i.1 i.2).symm)
  all_goals
    refine (Poly.refl _).of_le' fun i => ?_
    rw [abs_of_nonneg (size_nonneg _)]
    simp only [size, RList.r_mul]
    apply add_le_add <;> simp [-Nat.cast_max]

end RMat

namespace RM

variable {X Y Z U V : RList} [CostLinear ℝ C]

lemma Rapid.pair {f : RM W X Y} {g : RM W Z U}
    (hf : Rapid f) (hg : Rapid g) : Rapid (f.pair g) :=
  ((hf.decay.pair hg.decay).relax (zero_add _).ge).of_le RMat.gain_pair

lemma Flat.pair_left {f : RM W X Y} {g : RM W Z U}
    (hg : Flat g) (hf : Rapid f) : Flat (f.pair g) := by
  obtain ⟨a, h, k⟩ := hg
  exact ⟨0 + a, by simpa, (hf.decay.pair k).of_le RMat.gain_pair⟩

lemma Flat.pair_right {f : RM W X Y} {g : RM W Z U}
    (hf : Flat f) (hg : Rapid g) : Flat (f.pair g) := by
  obtain ⟨a, h, k⟩ := hf
  exact ⟨a + 0, by simpa, (k.pair hg.decay).of_le RMat.gain_pair⟩

end RM

namespace RMat

variable {X Y : RList}

def cup (f : RMat W X Y) : RMat W 1 (Y * X) :=
  fun i _ => f i.1 i.2

lemma Decay.cup {f : RMat W X Y} {a : ℝ} {p : Y → X → ℝ} (hf : Decay a p f) :
    Decay (X := 1) (Y := Y * X) a (fun i _ => p i.1 i.2) f.cup := by
  let I := (Y * X : RList) × (1 : RList)
  refine (hf.atIndex (fun i : I => i.1.1) (fun i => i.1.2)).mono ?_
  apply Poly.add
  all_goals
    refine (Poly.refl _).of_le' (fun _ => ?_)
    simp [size, abs_of_nonneg (ell_nonneg _), -Nat.cast_max]

end RMat

namespace RM

attribute [-simp] End.mul_def End.one_def

variable {X Y Z U V : RList}

/-- Regard a rapid matrix as a column on the product. -/
def cup (f : RM W X Y) (hf : f.Rapid) : RM W 1 (Y * X) where
  mat := f.mat.cup
  regular := hf.decay.cup.of_le fun _ _ => by
    simp [RMat.band, RMat.gain]
    rw [abs_of_nonneg (by positivity)]
    exact max_le (by simp) (by simp)

lemma cup_apply (f : RM W X Y) (hf : f.Rapid)
    (i : (Y * X : RList)) (j : (1 : RList)) :
    f.cup hf i j = f i.1 i.2 := rfl

lemma Supported.cup {S : Set (End W)} {f : RM W X Y}
    (h : f.Supported S) (hf : f.Rapid) : (f.cup hf).Supported S :=
  fun _ _ => h _ _

variable [CostLinear ℝ C]

lemma L_mul_cup (f : RM W Y Z) (g : RM W X Y) (hg : g.Rapid) :
    f.L X * g.cup hg = (f * g).cup (hg.mul_left f) := by
  ext; rw [L_mul_apply, cup_apply]; rfl

lemma R_mul_cup (f : RM W X Z) (g : RM W X Y) (hg : g.Rapid) :
    f.R Y * g.cup hg = (g.rev f.t).cup (hg.rev_right f.t) := by
  ext; rw [R_mul_apply, cup_apply]; rfl

open RMat in
/-- A row for a box. -/
def row (f : RM W X Y) (g : RM W Z U) (hg : g.Rapid) :
    RM W ((X * U) * Z) Y where
  mat i p := f i p.1.1 * g p.1.2 p.2
  regular := by
    let I := Y × ((X * U) * Z : RList)
    have a := f.regular.decay.atIndex (fun p : I => p.1) (fun p => p.2.1.1)
    have b := hg.decay.atIndex (fun p : I => p.2.1.2) (fun p => p.2.2)
    let v := size ((X * U) * Z) Y
    refine Decays.relax (((a.mono (v := v) ?_).mul (b.mono ?_)).of_le ?_) (add_zero _).ge
    · refine (Poly.refl _).of_le' fun _ => ?_
      rw [abs_of_nonneg (size_nonneg _)]
      simp [v, size, -Nat.cast_max]
    · apply Poly.add
      all_goals
        refine (Poly.refl _).of_le' fun _ => ?_
        rw [abs_of_nonneg (ell_nonneg _)]
        unfold v size
        apply le_add_of_nonneg_of_le (ell_nonneg _)
        simp [-Nat.cast_max]
    · intro i
      refine (band_triangle _ i.2.1.1 _).trans (add_le_add le_rfl ?_)
      simp only [band, RList.r_mul, Nat.cast_max, gain]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by simp)), sub_le_iff_le_add]
      exact max_le (max_le (by simp; positivity) (by linarith)) (by linarith)

variable (f : RM W X Y) (g : RM W Z U) (hg : g.Rapid)

lemma row_apply (i : Y) (p : (X * U * Z : RList)) :
    f.row g hg i p = f i p.1.1 * g p.1.2 p.2 := rfl

lemma Supported.row {S : Subalgebra ℝ (End W)}
    {f : RM W X Y} {g : RM W Z U}
    (hf : f.Supported S) (hg : g.Supported S) (hr : g.Rapid) :
    (f.row g hr).Supported S := by
  apply of_mem
  intro i p
  rw [row_apply]
  exact (Formal.support S).mul_mem (hf.mem _ _) (hg.mem _ _)

lemma mul_row (h : RM W Y V) :
    h * f.row g hg = (h * f).row g hg := by
  ext
  simp_rw [mul_apply, row_apply, mul_apply, ← mul_assoc]
  exact (h.summable f ..).tsum_mul_right _

lemma row_mul_R (h : RM W V Z) :
    f.row g hg * h.R (X * U) = f.row (g * h) (hg.mul_right h) := by
  ext
  rw [mul_R_apply]
  simp_rw [row_apply, mul_apply, mul_assoc]
  exact (g.summable h ..).tsum_mul_left _

lemma row_mul_cup (h : RM W U X) (hh : h.Rapid) :
    f.row g hg * (h.cup hh).LUnit Z = f * h.rev g := by
  ext i l
  rw [mul_LUnit_apply]
  simp_rw [row_apply, cup_apply, mul_assoc, mul_apply, rev_apply]
  refine (Summable.tsum_prod (f.regular.summable3_cross h.regular g.regular i l)).trans ?_
  exact tsum_congr fun j => (h.rev_summable g j l).tsum_mul_left (f i j)

lemma mul_LL_apply (a : RM W (X * U * Z) Y) (h : RM W V X)
    (i : Y) (p : (V * U * Z : RList)) :
    (a * (h.L U).L Z) i p = ∑' j, a i ((j, p.1.2), p.2) * h j p.1.1 := by
  classical
  rw [mul_L_apply]
  have hj : Function.Injective (β := (X * U : RList)) (fun j : X => ((j, p.1.2) : (X * U : RList))) :=
    fun _ _ e => (Prod.mk.inj e).1
  rw [← hj.tsum_eq]
  · simp [L_apply]
  · rintro ⟨j, k⟩ he
    by_cases hk : k = p.1.2
    · subst k; exact ⟨j, rfl⟩
    · simp [Function.mem_support, L_apply, hk] at he

lemma mul_RL_apply (a : RM W (X * U * Z) Y) (h : RM W V U)
    (i : Y) (p : (X * V * Z : RList)) :
    (a * (h.R X).L Z) i p = ∑' j, a i ((p.1.1, j), p.2) * h j p.1.2 := by
  classical
  rw [mul_L_apply]
  have hj : Function.Injective (β := (X * U : RList)) (fun j : U => ((p.1.1, j) : (X * U : RList))) :=
    fun _ _ e => (Prod.mk.inj e).2
  rw [← hj.tsum_eq]
  · simp [R_apply]
  · rintro ⟨k, j⟩ he
    by_cases hk : k = p.1.1
    · subst k; exact ⟨j, rfl⟩
    · simp [Function.mem_support, R_apply, hk] at he

lemma row_mul_LL (h : RM W V X) (hc : g.Comm h) :
    f.row g hg * (h.L U).L Z = (f * h).row g hg := by
  ext
  rw [mul_LL_apply, row_apply, mul_apply, ← (f.summable h ..).tsum_mul_right]
  exact tsum_congr fun _ => (hc ..).right_comm _

lemma row_mul_RL (h : RM W V U) :
    f.row g hg * (h.R X).L Z = f.row (h.t.rev g) (hg.rev_left h.t) := by
  ext i p
  rw [mul_RL_apply, row_apply, rev_apply, ← (h.t.rev_summable g ..).tsum_mul_left]
  exact tsum_congr fun _ => mul_assoc ..

lemma row_mul_pair {T : RList} (h : RM W V X) (k : RM W T U) (hc : g.Comm h) :
    f.row g hg * (h.pair k).L Z = (f * h).row (k.t.rev g) (hg.rev_left k.t) := by
  rw [pair, mul_L, ← RM.mul_assoc, row_mul_LL _ _ _ _ hc, row_mul_RL]

end RM
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
