module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Fog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Desk.Exhibit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mesh.Index

/-!
# What the very deep box tails become in series space

Working on a fixed tile palette. Insert the row in the common
series object. After variant pole placements are compared:

* b becomes the union of scenes;
* k becomes that same union made with the intersections of
  total-height tails on scenes.

Everything on the RHS refers just to the geometric mesh, with no
remaining reference to cursors for box completion (nor shifts by
the tide as opposed to shifts by tile units).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute

open P2 SharedCat Formal
open Raw (Curr Book)
open Mobile
open scoped Cut Classical FastTower FastRoll

variable {C : P4.Context} {J : Finset ℝ} {p : Nat.Primes} {I : Type}
variable {W : Coloring}

variable {P Q : Runs I p} {D E : T I p} {τ : Prop}
open Subobject

variable [Fintype I]

lemma Join.change {A : Type*} [Category* A] {X : A} {U : Subobject X}
    {ι κ : Type*} {F : ι → Subobject X} {G : κ → Subobject X}
    (h : Join U F)
    (s : ∀ T, (∀ i, F i ≤ T) ↔ (∀ j, G j ≤ T)) :
    Join U G :=
  ⟨(s U).mp h.le,fun t => h.out ((s _).mpr t)⟩

namespace Desk
variable (G : Desk I p W (Curr C))
variable {S : Set I} {q : Shape I} {x y : Offset I p}

/-- Inserted k candidate at a particular offset. -/
def steam (S x) :=
  (G.B.mist _ _).push ((incl C).map (G.emb S x))

def cloud (S x n) :=
  (G.B.fog _ _ n).push (G.emb S x)

lemma steam_meet :
    Meet (G.steam S x) (fun n => (G.cloud S x n).fmap (incl C)) :=
  G.B.mist_cast _

lemma cloud_mono (h : Below (G.row S) x y) (k : Good S (G.pay y)) (n) :
    G.cloud S x n ≤ G.cloud S y n := by
  unfold cloud
  let dx := G.pay_le (le_sup_left (a := x) (b := y))
  let dy := G.pay_le (le_sup_right (a := x) (b := y))
  rw [← G.tr_emb Subset.rfl dx,← G.tr_emb Subset.rfl dy,push_comp,push_comp]
  refine push_mono _ ?_
  simp only [Ledger.fog,push_iSup]
  refine iSup₂_mono fun i hi => ?_
  rw [G.B.finish.onto _ dy _ ?_]
  · exact G.B.finish.forward ..
  · have s := (G.sound.solid h.plus (sub_le_sub_right dy _)
      (k.lower (.pin (a := tide p n) hi)) (by
        rw [sub_add_eq_add_sub,pay,pay,map_sub,add_assoc,add_sub_cancel])).iso h.free
    exact (show Epi (G.B.finish.up _ _) from inferInstance)

lemma steam_mono (h : Below (G.row S) x y) (k : Good S (G.pay y)) :
    G.steam S x ≤ G.steam S y :=
  G.steam_meet.rel G.steam_meet fun n => ⟨n,fmap_mono _ (G.cloud_mono h k _)⟩

lemma fries_cloud (h : G.Fits q x) (n : ℕ) :
    ∃ m, G.mesh.fries q m ≤ G.cloud q.active x n := by
  choose k hk using fun i => Tile.exists_stop
    (portion_on (f := tide p n) (K := (G.tile i).sector))
  refine ⟨Finset.univ.sup k,?_⟩
  simp only [Mesh.fries,cloud,Ledger.fog,push_iSup]
  refine iSup₂_mono fun i hi => ?_
  change G.box _ ≤ _
  rw [h.box_back hi (by positivity),G.sound.finish_portion h.good hi (tide p n)]
  refine push_mono _ (G.B.finish.anti (pin_mono ?_))
  change portion _ (G.plate i).1 ≤ _
  rw [G.event]
  exact (hk i).trans ((G.tile i).stop_mono
    ((Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ i))).trans (le_add_of_nonneg_right zero_le_one)))

lemma cloud_fries (h : G.Fits q x) (n : ℕ) :
    ∃ m, G.cloud q.active x m ≤ G.mesh.fries q n := by
  have e : 0 ≤ (n : ℝ)+1 := by positivity
  choose k hk using fun i => exists_tide ((G.tile i).stop e)
  refine ⟨Finset.univ.sup k,?_⟩
  simp only [Mesh.fries,cloud,Ledger.fog,push_iSup]
  refine iSup₂_mono fun i hi => ?_
  change _ ≤ G.box _
  rw [h.box_back hi e]
  exact push_mono _ (G.B.finish.anti (pin_mono
    ((hk i).trans (tide_mono (Finset.le_sup (Finset.mem_univ i))))))

lemma steam_high (h : G.Fits q x) :
    Meet (G.steam q.active x)
      (fun a => (G.mesh.box q ⊓ G.mesh.highPart a).fmap (incl C)) where
  le a := by
    obtain ⟨n,l⟩ := G.mesh.fries_high q a
    obtain ⟨m,k⟩ := G.cloud_fries h n
    exact (G.steam_meet.le m).trans (fmap_mono _ (k.trans l))
  into d := G.steam_meet.into fun n => by
    obtain ⟨m,k⟩ := G.fries_cloud h n
    obtain ⟨a,l⟩ := G.mesh.high_fries q m
    exact (d a).trans (fmap_mono _ (l.trans k))

lemma swap_join {A : Type*} [Category* A] {X : A} {V : Subobject X}
    (T : Offset I p → Subobject X)
    (h : ∀ {x y}, Below (G.row S) x y → Good S (G.pay y) → T x ≤ T y)
    (l : Join V (fun n => T (delay p τ S n))) :
    Join V (fun n => T (G.jump τ S n)) := by
  refine l.change (fun U => ?_)
  have e := G.scene_swap (α := OrderDual Prop) (S := S) (t := τ)
    (fun x => T x ≤ U) (fun k m w => (h k m).trans w)
  change (⨅ n, (_ : Prop)) = (⨅ n, (_ : Prop)) at e
  simpa only [iInf_Prop_eq,eq_iff_iff] using e

lemma insert_ks (τ S) :
    Join ((G.B.flag τ (G.row S) G.N.D).ks.push ((incl C).map (G.insertFace τ S)))
      (fun n => G.steam S (G.jump τ S n)) := by
  refine G.swap_join _ G.steam_mono ?_
  have h := G.B.ks_cast (G.insertFace τ S)
  simp only [G.ι_insert] at h
  exact h

lemma jump_high (τ S n) :
    Meet (G.steam S (G.jump τ S n))
      (fun a => (G.mesh.box (G.scene τ S n) ⊓ G.mesh.highPart a).fmap (incl C)) := by
  have h := G.steam_high (G.fits_jump τ S n)
  rwa [Shape.active_scene] at h

lemma insert_bs (τ S) :
    Join ((G.B.flag τ (G.row S) G.N.D).bs.push ((incl C).map (G.insertFace τ S)))
      (fun n => (G.mesh.box (G.scene τ S n)).fmap (incl C)) := by
  refine (G.B.bs_cast (G.insertFace τ S)).change (fun U => ?_)
  simp only [G.ι_insert, ← fmap_image]
  exact G.dom_upper τ S (fun V => V.fmap (incl C) ≤ U)
    (fun _ _ h => le_trans (fmap_mono _ h))

end Desk
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
