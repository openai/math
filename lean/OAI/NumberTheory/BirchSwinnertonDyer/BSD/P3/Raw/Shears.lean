module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Surface
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Shine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Beacon.Actual
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Proof.OmitProof

/-!
# Depth reflection

A single plump insertion is monic on each band (1-cube test).
Consequently on **actual** Laurent it reflects depth.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw
open SharedCat Stars P4 Wide Beacon

variable {C : Context}

namespace Planted
section
open Band Subobject
variable {X Y : Band (Curr C)} (f : X ⟶ Y)

lemma reflects (p : f.Fits 1)
    (m : ∀ k l, Mono (f.app (p.refl k) (p.refl l))) (d : ℝ) :
    (Y.depth d).pull f.mapL = X.depth d := by
  have ex (U : Subobject X.L) :
      U = ⨆ k : ℝᵒᵈ, U ⊓ X.depth k := by
    rw [← inf_iSup_of_monotone (show Monotone (fun k : ℝᵒᵈ => X.depth k) from fun _ _ e => X.depth_anti e) U]
    change U = U ⊓ ⨆ k : ℝ, X.depth k
    rw [X.iSup_depth, inf_top_eq]
  refine (ex _).trans ((iSup_congr (fun k => ?_)).trans (ex _).symm)
  rw [inf_comm,inf_comm (X.depth d),depth_eq_image, ← push_pull, ← push_pull]
  congr 1
  rw [← pull_comp, f.jetι_mapL (p.refl k), pull_comp, X.pull_depth, Y.pull_depth,
    ← kernel_comp, f.mapJ_π (p.refl k) (p.refl d), kernel_comp, kernel_eq_bot_iff.mpr (m k d),
    pull_bot]

end
variable {D : Sheet C} {a b : Spokes} {i : ℝ}

def single (h : Planted D.width i a b) (ha : Valid C a) (hb : Valid C b) :
    Insertion (Valid C) {i} where
  base := a
  w := b.wind
  disjoint := Finset.disjoint_singleton_right.mpr h.new
  good _ l := {
    live := by
      intro j hj
      rw [Finset.mem_coe, Aster.mem_put] at hj
      rcases hj with m|m
      · exact ha.live m
      · apply hb.live
        rw [Finset.mem_coe, h.face, Finset.mem_insert]
        exact Or.inl (Finset.mem_singleton.mp (l m))
    lc := fun j => by
      rw [Aster.put_wind]
      split
      · exact hb.lc j
      · exact ha.lc j }

lemma below (h : Planted D.width i a b) :
    b ≤ a.put b.wind {i} :=
  Aster.le_root (by rw [Aster.put_face, h.face]; simp)
    h.root.symm (fun j hj => by
      rw [Aster.put_wind]
      split
      · rfl
      · apply le_of_eq; apply h.old
        constructor
        · have w := hj.1
          rw [h.face, Finset.mem_insert] at w
          exact w.resolve_left (mt Finset.mem_singleton.mpr (by assumption))
        · exact h.root.symm ▸ hj.2)

open Subobject

public lemma depth_cut (h : Planted D.width i a b) (ha : Valid C a) (hb : Valid C b)
    (M : FAb) (v : Place ℚ) (d : ℝ) :
    (((D.wide b M).band v).depth d).pull ((D.shift D a b M).localMap v).mapL =
    ((D.wide a M).band v).depth d := by
  let e := h.single ha hb
  let l := D.sconce e M
  let b' := a.put b.wind {i}
  have p : Pass D D a b := ⟨le_rfl,h.le,ha,hb⟩
  have q : Pass D D b b' := ⟨le_rfl,h.below,hb,e.good _ le_rfl⟩
  have r : Pass D D a b' := ⟨le_rfl,h.le.trans h.below,ha,e.good _ le_rfl⟩
  have w : Plump D.width e := fun j hj => by
    obtain rfl := Finset.mem_singleton.mp hj; exact h.lt
  have g := reflects ((D.shift D a b' M).localMap v) (r.strict rfl M v)
    (fun k m => Proof.vertex_mono i (l.B v k m)
      (((D.shines e w M).band v k m).exact 0 (by simp))) d
  refine le_antisymm ?_ (Band.Hom.mapL_depth _ ((p.strict h.root M v).refl d))
  rw [← g, ← p.shift_shift q M, Hom.localMap_comp, Band.Hom.mapL_comp, pull_comp]
  exact pull_mono _ (Band.Hom.mapL_depth _ ((q.strict h.root.symm M v).refl d))

end Planted

public lemma Paths.plump_cut {t p} {D : Sheet C} (h : Paths D p t) (M) :
    PlumpTest (h.system M) D.width :=
  fun _ e k n hn => ((D.shines (e.relax h.valid) k M).actual p).exact n hn

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
