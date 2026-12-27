module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Aim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Coordinate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Delay and mask bookkeeping for the probe
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C}

variable {X Y Z : RList} {f f' : RM W X Y} {g : RM W Y Z}

namespace RMat.Decay

variable {h : RMat W X Y} {a : ℝ}
-- With delay, as in [Raw](RMat/Raw.lean).
lemma L (hf : Decay a (band X Y) h) (Z : RList) : Decay a (band _ _) (h.L Z) := by
  classical
  refine hf.pull Prod.fst Prod.fst ?_ ?_
  · apply (Poly.refl _).of_le'
    intro p
    rw [abs_of_nonneg (size_nonneg _)]
    simp only [size, RList.r_mul]
    apply add_le_add <;> simp [-Nat.cast_max]
  · intro i j
    rw [L_apply]
    split
    · rename_i h
      intro _
      refine ⟨rfl, ?_⟩
      simp only [band, RList.r_mul, h, Nat.cast_max]
      exact abs_max_sub_max_le_abs ..
    · simp

lemma R (hf : Decay a (band X Y) h) (Z : RList) : Decay a (band _ _) (h.R Z) := by
  classical
  refine hf.pull Prod.snd Prod.snd ?_ ?_
  · apply (Poly.refl _).of_le'
    intro p
    rw [abs_of_nonneg (size_nonneg _)]
    simp only [size, RList.r_mul]
    apply add_le_add <;> simp [-Nat.cast_max]
  · intro i j
    rw [R_apply]
    split
    · rename_i h
      intro _
      refine ⟨rfl, ?_⟩
      simp only [band, RList.r_mul, h, Nat.cast_max]
      rw [max_comm, max_comm (Z.r j.1 : ℝ)]
      exact abs_max_sub_max_le_abs ..
    · simp

end RMat.Decay

namespace RM

lemma Static.zero : (0 : RM W X Y).Static := fun _ _ _ => rfl

lemma Static.add (hf : f.Static) (hf' : f'.Static) : (f+f').Static :=
  fun i j n => (congrArg₂ (· + ·) (hf i j n) (hf' i j n)).trans (zero_add _)

lemma Static.neg (hf : f.Static) : (-f).Static :=
  fun i j n => (congrArg Neg.neg (hf i j n)).trans (neg_zero)

lemma Static.eq (hf : f.Static) (i j) : f i j = sconst (Formal.coeff (f i j) 0) := by
  apply Formal.ext
  rintro (_|n)
  · rfl
  · exact hf i j n

lemma Static.mul [CostLinear ℝ C] (hg : g.Static) (hf : f.Static) :
    (g*f).Static := by
  intro i j n
  rw [mul_apply]
  refine (Formal.tsum_apply (g.summable f i j) _).trans ?_
  refine (tsum_congr (g := fun _ => 0) ?_).trans tsum_zero
  intro z
  rw [hg.eq, hf.eq, ← sconst_mul]
  rfl

lemma Static.hued (hf : f.Static) : f.Hued :=
  ⟨f, 0, hf, ⟨1, zero_lt_one, .zero⟩, add_zero _⟩

lemma Bits.hued (hf : f.Bits) : f.Hued := by
  apply Static.hued
  intro i j n
  rcases hf i j with h|h <;> rw [h] <;> rfl

lemma Shining.hued (hf : f.Shining) : f.Hued := by
  obtain ⟨_, _, ha, _, ⟨t, h, hb⟩, e⟩ := hf
  exact ⟨_, _, ha, ⟨t, h, hb.band_of_gain⟩, e⟩

lemma Flat.hued (hf : f.Flat) : f.Hued :=
  Shining.hued ⟨0, f, .zero, .zero, hf, zero_add _⟩

namespace Hued

lemma zero : (0 : RM W X Y).Hued := Static.zero.hued

lemma add (hf : f.Hued) (hf' : f'.Hued) : (f+f').Hued := by
  obtain ⟨a,b,ha,⟨t,h,hb⟩,rfl⟩ := hf
  obtain ⟨c,d,hc,⟨u,h',hd⟩,rfl⟩ := hf'
  exact ⟨_, b+d, ha.add hc, ⟨_, lt_min h h',
    (hb.relax (min_le_left ..)).add (hd.relax (min_le_right ..))⟩, add_add_add_comm ..⟩

lemma sub (hf : f.Hued) (hf' : f'.Hued) : (f-f').Hued := by
  obtain ⟨_, b, ha, ⟨t,h,hb⟩,rfl⟩ := hf'
  rw [sub_eq_add_neg]
  exact hf.add ⟨_, -b, ha.neg, ⟨t, h, hb.neg⟩, by abel⟩

lemma sum {I : Type*} [Fintype I] {g : I → RM W X Y} (h : ∀ i, (g i).Hued) :
    (∑ i, g i).Hued :=
  Finset.sum_induction _ Hued (fun _ _ => add) zero (fun i _ => h i)

lemma t (hf : f.Hued) : f.t.Hued := by
  obtain ⟨a,b,ha,⟨t,h,hb⟩,rfl⟩ := hf
  exact ⟨a.t, b.t, fun _ _ _ => ha ..,
    ⟨t, h, hb.t.of_le fun _ _ => (RMat.band_symm ..).le⟩, rfl⟩

lemma L (hf : f.Hued) (Z : RList) : (f.L Z).Hued := by
  obtain ⟨a,b,ha,⟨t,h,hb⟩,rfl⟩ := hf
  refine ⟨a.L Z, b.L Z, ?_, ⟨t, h, hb.L Z⟩, (add_L ..).symm⟩
  classical
  intro i j n
  rw [L_apply]
  split
  · exact ha ..
  · rfl

lemma R (hf : f.Hued) (Z : RList) : (f.R Z).Hued := by
  obtain ⟨a,b,ha,⟨t,h,hb⟩,rfl⟩ := hf
  refine ⟨a.R Z, b.R Z, ?_, ⟨t, h, hb.R Z⟩, (add_R ..).symm⟩
  classical
  intro i j n
  rw [R_apply]
  split
  · exact ha ..
  · rfl

variable [CostLinear ℝ C]

lemma diag (p : End W) (hp : Tame p) : (diag X p hp).Hued := by
  classical
  apply Static.hued
  intro i j n
  rw [diag_apply]
  split <;> rfl

lemma one : (1 : RM W X X).Hued :=
  diag 1 Tame.one

lemma mul (hg : g.Hued) (hf : f.Hued) : (g*f).Hued := by
  obtain ⟨a,b,ha,⟨t,h,hb⟩,rfl⟩ := hg
  obtain ⟨c,d,hc,⟨u,h',hd⟩,rfl⟩ := hf
  refine ⟨_, b*c + (a+b)*d, ha.mul hc, ⟨_, lt_min h h', ?_⟩, ?_⟩
  · have h₁ := hb.mul c.regular (fun _ _ => le_rfl) RMat.band_triangle
    have h₂ := (a+b).regular.decay.mul hd (fun _ _ => le_rfl) RMat.band_triangle
    rw [add_zero] at h₁
    rw [zero_add] at h₂
    exact (h₁.relax (min_le_left ..)).add (h₂.relax (min_le_right ..))
  · rw [← add_assoc, ← RM.add_mul, ← RM.mul_add]

end Hued

/-- Flat with support. -/
structure Faint (f : RM W X Y) (A : Subalgebra ℝ (End W)) : Prop where
  flat : f.Flat
  supp : f.Supported A

namespace Faint

variable {A : Subalgebra ℝ (End W)}

lemma zero : (0 : RM W X Y).Faint A := ⟨.zero,.zero⟩

lemma add (hf : f.Faint A) (hf' : f'.Faint A) : (f+f').Faint A :=
  ⟨hf.flat.add hf'.flat, hf.supp.add hf'.supp⟩

lemma sub (hf : f.Faint A) (hf' : f'.Faint A) : (f-f').Faint A :=
  ⟨hf.flat.sub hf'.flat, hf.supp.sub hf'.supp⟩

lemma sum {I : Type*} [Fintype I] {g : I → RM W X Y} (h : ∀ i, (g i).Faint A) :
    (∑ i, g i).Faint A :=
  Finset.sum_induction _ (Faint · A) (fun _ _ => add) zero (fun i _ => h i)

variable [CostLinear ℝ C]

lemma post (hf : f.Faint A) (hg : g.Supported A)
    (hc : IsClosed (A : Set (End W))) : (g*f).Faint A :=
  ⟨hf.flat.mul_left _, hg.mul hf.supp hc⟩

lemma pre (hg : g.Faint A) (hf : f.Supported A)
    (hc : IsClosed (A : Set (End W))) : (g*f).Faint A :=
  ⟨hg.flat.mul_right _, hg.supp.mul hf hc⟩

end Faint
end RM

namespace Route

structure Veil (W : C) where
  p : End W
  tame : Tame p
  idem : p * p = p

namespace Veil

variable (v : Veil W)

structure Ready (A : Subalgebra ℝ (End W)) : Prop where
  mem : v.p ∈ A
  central {x} : x ∈ A → Commute v.p x
  closed : IsClosed (A : Set (End W))

variable [CostLinear ℝ C]

def hide (f : RM W X Y) : RM W X Y :=
  RM.diag _ _ v.tame * f

lemma hide_hued (hf : f.Hued) : (v.hide f).Hued := (RM.Hued.diag _ _).mul hf

lemma hide_flat (hf : f.Flat) : (v.hide f).Flat := hf.mul_left _

lemma hide_sub (f f' : RM W X Y) : v.hide (f - f') = v.hide f - v.hide f' :=
  RM.mul_sub ..

lemma hide_add (f f' : RM W X Y) : v.hide (f + f') = v.hide f + v.hide f' :=
  RM.mul_add ..

lemma hide_hide (f : RM W X Y) : v.hide (v.hide f) = v.hide f := by
  unfold hide
  simp only [← RM.mul_assoc, RM.diag_mul_diag, v.idem]

lemma hide_mul (g : RM W Y Z) (f : RM W X Y) :
    v.hide g * f = v.hide (g * f) :=
  RM.mul_assoc ..

lemma hide_L (f : RM W X Y) (Z : RList) :
    (v.hide f).L Z = v.hide (f.L Z) := by
  rw [hide, RM.mul_L, RM.diag_L, hide]

lemma hide_LUnit (f : RM W 1 Y) (Z : RList) :
    (v.hide f).LUnit Z = v.hide (f.LUnit Z) := by
  rw [hide, RM.mul_LUnit, RM.diag_L, hide]

namespace Ready

variable {v} {A : Subalgebra ℝ (End W)}

lemma support (h : v.Ready A) (hf : f.Supported A) :
    (v.hide f).Supported A :=
  (RM.Supported.diag _ h.mem).mul hf h.closed

lemma flip (h : v.Ready A) (hf : f.Supported A) :
    f * RM.diag _ _ v.tame = v.hide f :=
  (RM.diag_comm _ _ _ (fun i j n => h.central (hf.coeff_mem i j n))).symm

lemma mul_hide (h : v.Ready A) (hg : g.Supported A) (f : RM W X Y) :
    g * v.hide f = v.hide (g * f) := by
  rw [hide, ← RM.mul_assoc, h.flip hg, hide_mul]

lemma mul (h : v.Ready A) (hg : g.Supported A) (f : RM W X Y) :
    v.hide g * v.hide f = v.hide (g * f) := by
  rw [hide_mul, h.mul_hide hg, hide_hide]

lemma corner (h : v.Ready A) (hf : f.Supported A) :
    (v.hide f).InCorner v.p := by
  intro i j n
  rw [hide, RM.diag_mul_apply, sconst_mul_apply]
  let x : End W := Formal.coeff (f i j) n
  change v.p * x * v.p = _ ∧ v.p * (v.p * x) = _
  have e : x * v.p = v.p * x := (h.central (hf.coeff_mem i j n)).symm
  rw [mul_assoc, e, ← mul_assoc, v.idem]
  exact ⟨rfl, rfl⟩

end Ready
end Veil
end Route
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
