module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Coordinate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Uplift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic

/-!
# Rapid masks and tails

A flat operator with its input truncated to a tail has extra decay.
A vanishing-rank quotient of a fixed flat operator has extra decay as well.
These two facts let us apply the compact-disk mass vanishing criterion to
the truncation tails and to high stages of a space exhaustion, respectively.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RM
open _root_.CategoryTheory CategoryTheory BSD.P3.Vol BSD.Bound
open scoped ENNReal

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
  (W : C) (X : RList) {Y Z : RList}

open Classical in
/-- Coordinate mask. -/
def mask (p : X → Prop) : RM W X X where
  mat i j := if p i then (1 : RM W X X) i j else 0
  regular := Decays.ite (fun e : X × X => p e.1) (1 : RM W X X).regular .zero

variable {W X}
attribute [-simp] End.mul_def End.one_def

theorem mask_apply (p : X → Prop) (i j : X) [Decidable (p i ∧ i = j)] :
    mask W X p i j = if p i ∧ i = j then 1 else 0 := by
  classical
  by_cases h : p i <;> simp [h, mask, one_apply]

theorem mul_mask_apply (f : RM W X Y) (p : X → Prop)
    (i : Y) (j : X) [Decidable (p j)] :
    (f * mask W X p) i j = if p j then f i j else 0 := by
  classical
  rw [mul_apply, tsum_eq_single j]
  · simp [mask_apply]
  · intro k h; simp [mask_apply, h]

theorem mask_mul_apply (f : RM W X Y) (p : Y → Prop)
    (i : Y) (j : X) [Decidable (p i)] :
    (mask W Y p * f) i j = if p i then f i j else 0 := by
  classical
  rw [mul_apply, tsum_eq_single i]
  · simp [mask_apply]
  · intro k h; simp [mask_apply, Ne.symm h]

theorem mask_bits (p : X → Prop) : (mask W X p).Bits := by
  classical
  intro i j; rw [mask_apply]; split <;> simp

theorem one_sub_mask (p : X → Prop) :
    1 - mask W X p = mask W X fun i => ¬ p i := by
  classical
  ext i j; by_cases hp : p i <;> simp [mask_apply, hp, one_apply]

theorem mask_R (p : X → Prop) :
    (mask W X p).R Z = mask W (Z*X) fun i => p i.2 := by
  classical
  ext ⟨i,j⟩ ⟨i',j'⟩
  rw [R_apply, mask_apply, mask_apply]
  by_cases h : i = i' <;> simp [h]

theorem Inter.mask {V : C} (f : W ⟶ V) (p : X → Prop) :
    Inter f (RM.mask W X p) (RM.mask V X p) := by
  classical
  refine iff.mpr (fun i j => ?_)
  rw [mask_apply, mask_apply]
  split
  · change 𝟙 _ ≫ _ = _ ≫ 𝟙 _; simp
  · erw [Limits.zero_comp, Limits.comp_zero]

/-- The finite mask used in detection. -/
@[expose] def trim (W : C) (X : RList) (n : ℕ) : RM W X X :=
  mask W X fun i => X.r i ≤ n

theorem trim_eq_sum (n : ℕ) :
    trim W X n = ∑ i ∈ (X.count_r.fin n).toFinset, fill W i * pick W i := by
  classical
  ext i j
  rw [trim, mask_apply, sum_apply]
  let : Unique (1 : RList) := inferInstanceAs (Unique Unit)
  simp_rw [mul_apply, tsum_fintype, Fintype.sum_unique, fill_apply, pick_apply]
  simp
  by_cases e : i = j <;> simp [e]

theorem Inter.pick {V : C} (f : W ⟶ V) (k : X) :
    Inter f (RM.pick W k) (RM.pick V k) := by
  classical
  refine iff.mpr (fun i j => ?_)
  rw [pick_apply, pick_apply]
  split
  · change 𝟙 _ ≫ _ = _ ≫ 𝟙 _; simp
  · erw [Limits.zero_comp, Limits.comp_zero]

/-- Flatness in both coordinates. -/
theorem Flat.both {f : RM W X X} {g : RM W Y Y} (hf : f.Flat) (hg : g.Flat) :
    (f.L Y * g.R X).Flat := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  have l : Poly (RMat.size (X*Y) (X*Y)) (fun i => RMat.size X X (i.1.1,i.2.1)) := by
    refine (Poly.refl _).of_le fun i => ?_
    simp [RMat.size, RList.r_mul, abs_of_nonneg (add_nonneg (ell_nonneg _) (ell_nonneg _))]
    gcongr <;> simp [ell_le_iff] <;> apply le_trans _ (le_abs_self _) <;> simp
  have r : Poly (RMat.size (X*Y) (X*Y)) (fun i => RMat.size Y Y (i.1.2,i.2.2)) := by
    refine (Poly.refl _).of_le fun i => ?_
    simp [RMat.size, RList.r_mul, abs_of_nonneg (add_nonneg (ell_nonneg _) (ell_nonneg _))]
    gcongr <;> simp [ell_le_iff] <;> apply le_trans _ (le_abs_self _) <;> simp
  have h := ((Decays.reindex hf (fun i : (X*Y).ι × (X*Y).ι => (i.1.1,i.2.1))).mono l).mul
    ((Decays.reindex hg (fun i : (X*Y).ι × (X*Y).ι => (i.1.2,i.2.2))).mono r)
  refine ⟨a+b, add_pos ha hb, ?_⟩
  unfold RMat.Decay
  simp_rw [L_mul_R_apply]
  refine h.of_le ?_
  intro i
  simp [RMat.gain, RList.r_mul]; norm_cast; omega

/-- A tail profile, as used for compact-disk mass vanishing. -/
@[expose] def Fades {V : ℕ → C} (f : ∀ n, RM (V n) X X) : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < c ∧
    PMWeight (fun e : ℕ × X × X => ell e.1 + RMat.size X X e.2)
      (fun _ => a) (fun _ => b)
      (fun e => -c * (|(e.1 : ℝ)| + RMat.gain X X e.2.1 e.2.2))
      (fun e => f e.1 e.2.1 e.2.2)

private theorem param (X : RList) :
    Poly (fun e : ℕ × X × X => ell e.1 + RMat.size X X e.2) (fun e => RMat.size X X e.2) := by
  refine (Poly.refl _).of_le fun e => ?_
  unfold RMat.size
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact le_add_of_nonneg_left (ell_nonneg _)

/-- Removing at least the low inputs gives tail decay. -/
theorem Flat.fades_mask {f : RM W X X} (hf : f.Flat) (p : ℕ → X → Prop)
    (hp : ∀ n j, ¬ p n j → n ≤ X.r j) :
    Fades (fun n => f * (1 - mask W X (p n))) := by
  classical
  obtain ⟨a, ha, h⟩ := hf
  unfold RMat.Decay at h
  have h₁ := (h.reindex (fun e : ℕ × X × X => e.2)).mono (param X)
  have h₂ := (Decays.ite (fun e : ℕ × X × X => ¬ p e.1 e.2.2) h₁ .zero).gain_mul zero_lt_two
  have h₃ := h₂.of_le_nz (g' := fun e => |(e.1 : ℝ)| + RMat.gain X X e.2.1 e.2.2) (by
    rintro ⟨n,i,j⟩ he
    by_cases hx : p n j
    · simp [hx] at he
    simp [RMat.gain]
    norm_cast
    have := hp n j hx
    omega)
  obtain ⟨b, c, _, hc, hpm⟩ := h₃.pm
  refine ⟨a, b, c, ha, hc, ?_⟩
  simp_rw [one_sub_mask, mul_mask_apply]
  exact hpm

theorem Flat.fades_trim {f : RM W X X} (hf : f.Flat) :
    Fades (fun n => f * (1 - trim W X n)) :=
  hf.fades_mask _ (fun _ _ => le_of_not_ge)

theorem Flat.fades_trim_R {f : RM W (X*Y) (X*Y)} (hf : f.Flat) :
    Fades (fun n => f * (1 - (trim W Y n).R X)) := by
  simp_rw [trim, mask_R]
  apply hf.fades_mask
  intro n j h
  rw [RList.r_mul]
  exact (le_of_not_ge h).trans (le_max_right ..)

/-! ### Vanishing-rank quotients -/

variable {P : Probe} [P.Saturated]

private theorem gain {I : Type*} {u w v : I → ℝ} {V : I → Ban ℝ P}
    {f : ∀ i, V i ⟶ V i} (h : Weight u w f)
    (hr : ∀ i, (V i).rank ≤ ENNReal.ofReal (Real.exp (-|v i|))) :
    Weight u (fun i => w i - |v i|) f := by
  refine Weight.rank_gain (h.mono ((Poly.refl _).of_le ?_))
    (fun i t s _ => Ban.ocost_shrink (f i) t s) Growth.id ?_
  · intro i
    rw [abs_of_nonneg (show 0 ≤ |u i| + |v i| by positivity)]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · intro i k hk hi
    refine (Ban.rk_le _).trans ((hr i).trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr ?_)))
    rw [Growth.id_apply] at hi
    linarith [abs_nonneg (u i), le_max_right (0:ℝ) (|u i| + k)]

private theorem pm_gain {I : Type*} {u a b v g : I → ℝ} {c : ℝ} {V : I → Ban ℝ P}
    {f : ∀ i, Series (V i) (V i)} (h : PMWeight u a b (fun i => -c * g i) f) (hc : c ≤ 1)
    (hr : ∀ i, (V i).rank ≤ ENNReal.ofReal (Real.exp (-|v i|))) :
    PMWeight u a b (fun i => -c * (|v i| + g i)) f := by
  unfold PMWeight at h ⊢
  refine (gain (V := fun t : PMTest a b => V t.i) h (v := fun t => v t.i)
    (fun t => hr t.i)).of_le (fun t => ?_)
  linarith [mul_le_mul_of_nonneg_right hc (abs_nonneg (v t.i))]

private theorem fadeQ {U : Ban ℝ P} {f : RM U X X} (hf : f.Flat)
    (V : ℕ → U.Space) (f' : ∀ n, RM (V n).quot X X) (hv : ∀ n, Inter (V n).π f (f' n))
    (hr : ∀ n, (V n).quot.rank ≤ ENNReal.ofReal (Real.exp (-n))) :
    Fades f' := by
  obtain ⟨a, ha, h⟩ := hf
  unfold RMat.Decay at h
  obtain ⟨b, c, _, hc, h⟩ := (h.reindex (fun e : ℕ × X × X => e.2)).mono (param X)
  specialize h (min c 1) (by positivity) (min_le_left _ _)
  refine ⟨a,b,min c 1,ha,by positivity, ?_⟩
  refine pm_gain (V := fun e : ℕ × X × X => (V e.1).quot)
    (f := fun e => f' e.1 e.2.1 e.2.2)
    (g := fun e => RMat.gain X X e.2.1 e.2.2) (v := fun e => e.1)
    ?_ (min_le_right ..) (fun e => by simpa using hr e.1)
  exact pmWeight_quotient (fun e : ℕ × X × X => V e.1) (g := fun e => f' e.1 e.2.1 e.2.2) h
    (fun e n => hv e.1 e.2.1 e.2.2 n)

theorem Flat.fades_quotient {U : Ban ℝ P} {f : RM U X X} (hf : f.Flat)
    (V : ℕ → U.Space) (hv : ∀ n, f.Supported (preserves (V n)))
    (hr : ∀ n, (V n).quot.rank ≤ ENNReal.ofReal (Real.exp (-n))) :
    Fades (fun n => f.quotient (hv n)) :=
  fadeQ hf V _ (fun n => inter_quotient (hv n)) hr

/-! ### Transport along functors preserving weights -/

section
open BSD.Depth
variable {D : Type*} [Category D] [Preadditive D] [CostCat D] [Linear ℝ D]
  {F : C ⥤ D} [F.Additive] [F.Linear ℝ]
  (hp : (weightSys.{0} C).Preserves (weightSys D) F id)

omit [CostLinear ℝ C]
include hp

theorem map_decay {f : RMat W X Y} {a g} (h : f.Decay a g) :
    RMat.Decay a g (fun i j => (Formal.map F).map (f i j)) := by
  obtain ⟨b,c,hab,hc,h⟩ := h
  exact ⟨b,c,hab,hc,fun z hz hz' => hp.map_pmweight (h z hz hz')⟩

/-- Map coefficientwise along a functor preserving weights. -/
@[expose] def map (f : RM W X Y) : RM (F.obj W) X Y where
  mat i j := (Formal.map F).map (f i j)
  regular := map_decay hp f.regular


theorem Rapid.map {f : RM W X Y} (h : f.Rapid) : (f.map hp).Rapid :=
  map_decay hp h

theorem Flat.map {f : RM W X Y} (h : f.Flat) : (f.map hp).Flat :=
  let ⟨a,ha,h⟩ := h
  ⟨a,ha,map_decay hp h⟩

theorem Fades.map {V : ℕ → C} {f : ∀ n, RM (V n) X X} (h : Fades f) :
    Fades (fun n => (f n).map hp) :=
  let ⟨a,b,c,ha,hc,h⟩ := h
  ⟨a,b,c,ha,hc,hp.map_pmweight h⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RM
