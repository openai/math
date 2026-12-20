module

public import OAI.NumberTheory.EllipticRank.HX.Advance
public import OAI.NumberTheory.EllipticRank.HX.Tel
public import OAI.NumberTheory.RankCircuits.HX.Leak
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits

namespace NSA
theorem Legal.pay_steps {G : Scale} {n : ℕˢ} {f : ℕˢ → G.R} (hf : Legal f)
    (hn : G.Mod n) (p : G.R) (h : ∀ i < n, f (i+1) ≤ f i + p) :
    f n ≤ f 0 + G.res n * p := by
  have := Scale.small_hFin hn
  rw [← sub_le_iff_le_add', ← hf.sum_step,
    show G.res n * p = Scale.sum (fun _ : HFin n => p) by
      rw [Scale.sum_const, show hcard (HFin n) = n by standardize; simp]]
  exact Scale.sum_mono (by legal) (by legal)
    (fun i => sub_le_iff_le_add'.mpr (h _ (by standardize; exact i.isLt)))

end NSA
namespace HX.Hom
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {X Y Z : C.Obj}

theorem self_image (U : X.Sub) : (id X).image U = U := by ext; simp [hx_mem]

variable (n : ℕˢ) (hn : G.Mod n)

theorem rank_after_le (f : X ⟶ₕ Y) (g : Y ⟶ₕ Z) :
    (g.comp f).rank ≤ f.rank := by
  unfold rank range; rw [image_comp]
  exact dim_image_le ..

variable (f : ℕˢ → (X ⟶ₕ X)) (hf : Legal f)

/-- Naturality. -/
theorem advance_square (g : ℕˢ → (Y ⟶ₕ Y)) (hg : Legal g)
    (a : ℕˢ → (X ⟶ₕ Y))
    (h : ∀ i < n, (a (i+1)).comp (f i) = (g i).comp (a i))
    (ha : Legal a := by legal) :
    (a n).comp (advance n hn f hf n) = (advance n hn g hg n).comp (a 0) := by
  let E i := (a i).comp (advance n hn f hf i) - (advance n hn g hg i).comp (a 0)
  have z : E 0 = 0 := by simp [E]
  have hz : (E n).rank ≤ (E 0).rank := by
    apply Legal.descend (f := fun i => (E i).rank) (by unfold E; legal) hn
    intro i hi
    have e : E (i+1) = (g i).comp (E i) := by
      unfold E
      rw [advance_succ _ _ _ _ i hi,advance_succ _ _ _ _ i hi,
        ← comp_assoc,h i hi]
      ext; simp
    rw [e]
    exact rank_after_le ..
  rw [z, rank_zero] at hz
  exact sub_eq_zero.mp (rank_eq_zero.mp (le_antisymm hz (rank_nonneg _)))

variable (U : ℕˢ → X.Sub)
    (h : ∀ i < n, (f i).image (U i) ≤ U (i+1))
include h

theorem advance_in {k : ℕˢ} (hk : k ≤ n)
    (hU : Legal U := by legal) :
    (advance n hn f hf k).image (U 0) ≤ U k := by
  let A i := (advance n hn f hf i).image (U 0)
  have z : A 0 = U 0 := by simp [A,self_image]
  have m : G.Mod k := by
    have e : 0 ≤ (k:ℝˢ) ∧ (k:ℝˢ) ≤ n := by standardize with hk; norm_cast; omega
    trop only [e,hn]
  have hz : (A k).leak (U k) ≤ (A 0).leak (U 0) := by
    apply Legal.descend (f := fun i => (A i).leak (U i)) (by unfold A; legal) m
    intro i hi
    have lt : i < n := hi.trans_le hk
    unfold A
    rw [advance_succ _ _ _ _ i lt,image_comp]
    exact (Sub.leak_anti_right _ (h i lt)).trans (leak_image_le ..)
  rw [z, Sub.leak_eq_zero.mpr le_rfl] at hz
  exact Sub.leak_eq_zero.mp (le_antisymm hz (Sub.leak_nonneg ..))

/-- Cokernel cost. -/
theorem advance_short (p : G.R)
    (step : ∀ i < n, (U (i+1)).dim - ((f i).image (U i)).dim ≤ p)
    (hU : Legal U := by legal) :
    (U n).dim - ((advance n hn f hf n).image (U 0)).dim ≤ G.res n * p := by
  let A i := (advance n hn f hf i).image (U 0)
  have z : A 0 = U 0 := by simp [A,self_image]
  calc
    _ ≤ (U n).leak (A n) :=
      sub_le_iff_le_add'.mpr (Sub.dim_le_add_leak _ _)
    _ ≤ (U 0).leak (A 0) + G.res n * p := by
      apply Legal.pay_steps (f := fun i => (U i).leak (A i)) (by unfold A; legal) hn
      intro i hi
      refine (Sub.leak_triangle _ ((f i).image (U i)) _).trans ?_
      rw [add_comm]
      apply add_le_add
      · unfold A; rw [advance_succ _ _ _ _ i hi,image_comp]
        exact leak_image_le ..
      · rw [Sub.leak,inf_eq_right.mpr (h i hi)]
        exact step i hi
    _ = _ := by rw [z,Sub.leak_eq_zero.mpr le_rfl,zero_add]

/-- Kernel cost. -/
theorem advance_null (p : G.R)
    (step : ∀ i < n, (U i ⊓ (f i).ker).dim ≤ p)
    (hU : Legal U := by legal) :
    (U 0 ⊓ (advance n hn f hf n).ker).dim ≤ G.res n * p := by
  let A i := (advance n hn f hf i).image (U 0)
  have z : A 0 = U 0 := by simp [A,self_image]
  have cost : -(A n).dim ≤ -(A 0).dim + G.res n * p := by
    apply Legal.pay_steps (f := fun i => -(A i).dim) (by unfold A; legal) hn
    intro i hi
    have le : A i ≤ U i := advance_in n hn f hf U h hi.le
    have e : A (i+1) = (f i).image (A i) := by
      unfold A; rw [advance_succ _ _ _ _ i hi,image_comp]
    rw [e]
    have k : (A i ⊓ (f i).ker).dim ≤ p :=
      (Sub.dim_mono (inf_le_inf_right _ le)).trans (step i hi)
    linarith only [k,(f i).dim_inf_ker_add_image (A i)]
  rw [z] at cost
  unfold A at cost
  linarith only [cost,(advance n hn f hf n).dim_inf_ker_add_image (U 0)]

end HX.Hom
end OAI.NumberTheory.RankCircuits
