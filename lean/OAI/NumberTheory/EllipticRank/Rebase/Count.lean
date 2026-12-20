module
public import OAI.NumberTheory.EllipticRank.Rebase.Global

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Plates
variable (z : Plates true) [Rooted z]

-- Proof adapted from OAI.NumberTheory.RankCircuits Collision/Dye/Shade
theorem flies_mask (s p m) (f : IPred (z.k.fin p)) : z.Flies s p m m (z.mask f) := by
  apply z.flies_coherent _ _ le_rfl le_rfl s
  · standardize
    intro v σ i j
    by_cases h : f v <;> simp [h,Matrix.one_apply]
    split <;> simp
  · standardize
    intro v g σ _
    by_cases h : f v <;> simp [h]

def count₂ (s p) (i : ℕˢ) := z.air.fly₂ s p (z.vertical p (z.natMat i))

@[legal] theorem legal_count₂ : Legal z.count₂ := by unfold count₂; legal

theorem flies_nat (s p) (i : ℕˢ) :
    z.Flies s p .canon .canon (z.vertical p (z.natMat i)) :=
  z.fliesV ((z.ok_natMat i).integralAt p) ..

variable {s p} (hs : z.Live s) (hp : z.Has p)
include hs hp

theorem count₂_one : z.count₂ s p 1 = Hom.id _ := by
  rw [count₂, show z.natMat 1 = 1 by standardize; simp,
    z.vertical_one,z.breeze.fly₂_one hs hp]

theorem count₂_add (i j) :
    z.count₂ s p (i+j) = z.count₂ s p i + z.count₂ s p j := by
  unfold count₂
  rw [show z.natMat (i+j) = z.natMat i + z.natMat j by standardize; rw [Nat.cast_add,add_smul],
    z.vertical_add,z.breeze.fly₂_add hs hp (z.flies_nat ..) (z.flies_nat ..)]

open OAI.NumberTheory.RankCircuits.HX.Obj

theorem count₂_stable {i : ℕˢ} (mi : z.G.Mod i) (U) :
    (z.count₂ s p i).image U ≤ U := by
  have zero : z.count₂ s p 0 = 0 :=
    add_left_cancel (show z.count₂ s p 1 + z.count₂ s p 0 = z.count₂ s p 1 + 0 by
      rw [← z.count₂_add hs hp,show (1:ℕˢ)+0=1 by standardize; simp,add_zero])
  have j := Legal.descend (f := fun k => ((z.count₂ s p k).image U).leak U)
    (by legal) mi (fun k _ => by
      rw [z.count₂_add hs hp,z.count₂_one hs hp]
      apply leak_pad
      rw [Hom.image_le]
      intro _ x hx
      rw [Hom.mem_preimage, Hom.add_apply, Hom.id_apply]
      exact Sub.mem_sup.mpr ⟨_, Hom.mem_image_of_mem _ hx, _, hx, rfl⟩)
  rw [Sub.leak_eq_zero.mpr (show (z.count₂ s p 0).image U ≤ U by
    rw [zero,Hom.image_le]; intro _ x hx; simp)] at j
  exact Sub.leak_eq_zero.mp (le_antisymm j (Sub.leak_nonneg _ _))

theorem count₂_inj {i : ℕˢ} (pos : 0 < i) (mi : z.G.Mod i) :
    (z.count₂ s p i).Injective := by
  have le : hlog i ≤ i := by
    standardize with pos
    exact Real.log_le_self (by positivity)
  have small : z.floorWide + z.logSize i ≤ₐ[z.sharp.v] z.floorWide := by trop
  have a : z.Pass z.floorWide z.floorWide (z.natMat i) :=
    ⟨z.wide_floor.width,z.wide_floor.width,z.ok_natMat i,by trop⟩
  have onto := (z.ey₂_wide hs hp z.wide_floor).1.comp
    ((z.vy₂_inj hp a (z.vx_nat_inj a.left a.right pos small)).bijective le_rfl).2
  rw [z.ey₂_vy₂ hs hp a, ← z.air_vertical hs hp (z.ok_natMat i)] at onto
  have h : (z.count₂ s p i).Surjective := by
    intro _ y; obtain ⟨x,rfl⟩ := onto y; exact ⟨_,Hom.comp_apply .. |>.symm⟩
  exact (h.bijective le_rfl).1

theorem count₂_sub_inj {i j : ℕˢ} (mi : z.G.Mod i) (mj : z.G.Mod j) (ne : i ≠ j) :
    (z.count₂ s p i - z.count₂ s p j).Injective := by
  obtain ⟨k,pos,e,h⟩ : ∃ k : ℕˢ, 0 < k ∧ 0 ≤ (k : ℝˢ) ∧
      (k : ℝˢ) ≤ i+j ∧ (i = k+j ∨ j = k+i) := by
    standardize with ne
    rcases lt_or_gt_of_ne ne with w|w
    · exact ⟨j-i, by norm_cast; omega⟩
    · exact ⟨i-j, by norm_cast; omega⟩
  have r := z.count₂_inj hs hp pos (by trop)
  rcases h.2 with h|h <;> rw [h,z.count₂_add hs hp]
  · rwa [add_sub_cancel_right]
  rw [← neg_sub,add_sub_cancel_right]
  intro _ x y eq
  apply r
  simpa using eq

end Plates

end OAI.NumberTheory.RankCircuits.Square
