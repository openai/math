module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks.Arith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Carries
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shift

/-!
# A blockwise shifted lattice

Shift each block down by a depth. The resulting bundle has slope score the
corresponding offset, if the original was neutral. For generic maps there is
a componentwise criterion for integrality with respect to the new lattices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits P2 H SharedCat

attribute [-simp] End.one_def End.mul_def

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Arith} {X Y : A.C}
variable (b : Blocks ι (End X))

def stair (d : ι → Depth A) : Subobject X :=
  Finset.univ.sup (fun i ↦ ((d i).down X).push (b.p i).coeHom)


theorem maps_down (d : Depth A) (f : X ⟶ Y) :
    Subobject.MapsTo f (d.down X) (d.down Y) := by
  rw [Subobject.MapsTo,← Depth.onSub_top, ← Depth.onSub_push]
  exact d.onSub_le_down _

theorem split_down (d) : b.Split (Depth.down d X) := fun _ ↦ maps_down ..

variable (d : ι → Depth A)

theorem split_stair : b.Split (b.stair d) :=
  b.split_finset_sup (fun _ _ ↦ b.split_push_p _)

theorem push_p_stair (i) :
    (b.stair d).push (b.p i).coeHom = ((d i).down X).push (b.p i).coeHom :=
  b.push_p_sup (fun _ ↦ b.push_p_le_sub _) _

theorem enter (i) :
    Subobject.MapsTo (b.p i).coeHom ((d i).down X) (b.stair d) := by
  rw [Subobject.MapsTo, ← push_p_stair]
  exact b.split_stair d i

theorem leave (i) :
    Subobject.MapsTo (b.p i).coeHom (b.stair d) ((d i).down X) := by
  rw [Subobject.MapsTo, push_p_stair]
  exact maps_down ..

theorem liftCut_stair : liftCut (b.stair d) = ⊤ := by
  apply top_unique
  apply b.gen.le_of_push_p
  intro i
  have h := liftCut_mono (b.enter d i).push_le
  rw [liftCut_push,Depth.liftCut_down] at h
  exact h

theorem iso_stair : IsIso (A.η.map (b.stair d).arrow) := by
  have : Epi (A.η.map (b.stair d).arrow) :=
    Subobject.image_eq_top_iff.mp (b.liftCut_stair d)
  exact isIso_of_mono_of_epi _

def stairIso : A.η.obj (b.stair d) ≅ A.η.obj X :=
  letI := b.iso_stair d
  asIso (A.η.map (b.stair d).arrow)

theorem stairIso_hom : (b.stairIso d).hom = A.η.map (b.stair d).arrow := rfl

theorem map_stair (c : Blocks ι (End Y)) {f : X ⟶ Y}
    (sq : ∀ i, (b.p i).coeHom ≫ f = f ≫ (c.p i).coeHom) :
    Subobject.MapsTo f (b.stair d) (c.stair d) := by
  rw [Subobject.MapsTo,stair,Subobject.push_finset_sup,Finset.sup_le_iff]
  intro i _
  rw [← Subobject.push_comp,sq]
  exact ((maps_down (d i) f).comp (c.enter d i)).push_le

theorem split_stair_of_commute (c : Blocks κ (End X))
    (h : ∀ i j, Commute (b.p i) (c.p j)) : c.Split (b.stair d) :=
  fun _ ↦ b.map_stair d b (fun i ↦ congrArg End.coeHom (h i _).eq.symm)

theorem carries_leave [Bundle X] (i) :
    Carries 0 (d i) ((b.stairIso d).hom ≫ (b.gen.p i).coeHom) := by
  rw [Carries.from_zero_iff]
  refine ⟨(b.leave d i).restrict ≫ inv ((d i).lift X), ?_⟩
  rw [Category.assoc, ← Depth.lift_arrow, IsIso.inv_hom_id_assoc,
    Subobject.MapsTo.restrict_arrow, Functor.map_comp]
  rfl

theorem carries_enter (i) :
    Carries (d i) 0 ((b.gen.p i).coeHom ≫ (b.stairIso d).inv) := by
  rw [Carries.to_zero_iff]
  refine ⟨(d i).lift X ≫ (b.enter d i).restrict, ?_⟩
  rw [← cancel_mono (b.stairIso d).hom, Category.assoc,Category.assoc,
    Iso.inv_hom_id,Category.comp_id,stairIso_hom,← Functor.map_comp,
    Category.assoc,Subobject.MapsTo.restrict_arrow,← Category.assoc,
    Depth.lift_arrow,Functor.map_comp]
  rfl

private theorem carries_sum {δ ε} {f : ι → GenHom X Y}
    (h : ∀ i, Carries δ ε (f i)) : Carries δ ε (∑ i, f i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Carries.zero
  | insert _ _ hi ih => rw [Finset.sum_insert hi]; exact (h _).add ih

variable (c : Blocks κ (End Y)) (e : κ → Depth A)

theorem carries_stair [Bundle X] {δ ε : Depth A} {f : GenHom X Y}
    (h : ∀ i j, Carries (d i + δ) (e j + ε)
      ((b.gen.p i).coeHom ≫ f ≫ (c.gen.p j).coeHom)) :
    Carries δ ε ((b.stairIso d).hom ≫ f ≫ (c.stairIso e).inv) := by
  have eq : f = ∑ i, ∑ j, (b.gen.p i).coeHom ≫ f ≫ (c.gen.p j).coeHom := by
    simp only [← Preadditive.comp_sum,sum_id,Category.comp_id,
      ← Preadditive.sum_comp,Category.id_comp]
  rw [eq]
  simp_rw [Preadditive.sum_comp,Preadditive.comp_sum]
  refine carries_sum fun i ↦ carries_sum fun j ↦ ?_
  have k := ((Carries.shift_iff δ).mpr (b.carries_leave d i)).comp
    ((h i j).comp ((Carries.shift_iff ε).mpr (c.carries_enter e j)))
  simpa only [zero_add,Category.assoc,p_comp_assoc] using k

theorem ge_down [Neutral X] (δ : Depth A) (t) :
    pushCut (δ.down X).arrow (geCut _ t) =
      if t ≤ -δ.cost then ⊤ else ⊥ := by
  rw [← liftCut_geSub]
  split
  · rename_i h
    have k : SlopesGE (δ.down X : A.C) t := by
      rw [SlopesGE,Depth.H1_down]
      exact H1_neutral _ (by linarith)
    rw [slopesGE_iff.mp k, liftCut_top,pushCut_top,Subobject.image_arrow,
      Depth.liftCut_down]
  · rename_i h
    have k : SlopesLE (δ.down X : A.C) (-δ.cost) := by
      rw [SlopesLE,Depth.H0_down,H0_neutral]
      simp
    rw [show geSub (δ.down X : A.C) t = ⊥ from k.lt_of_lt (not_le.mp h),
      liftCut_bot,pushCut_bot]

private theorem ge_maps {U : Subobject X} {V : Subobject Y} {f : X ⟶ Y}
    (h : Subobject.MapsTo f U V) (t) :
    pushCut f (pushCut U.arrow (geCut _ t)) ≤ pushCut V.arrow (geCut _ t) := by
  rw [← pushCut_comp, ← h.restrict_arrow,pushCut_comp]
  exact pushCut_mono _ (push_geCut_le ..)

/-- HN filtration, transported back to the ambient generic object. -/
theorem ge_stair [Neutral X] (t) :
    pushCut (b.stair d).arrow (geCut _ t) =
      (b.off (fun i ↦ -(d i).cost)).level t := by
  rw [off,level_score]
  apply le_antisymm
  · apply b.gen.le_of_push_p
    intro i
    by_cases hi : t ≤ -(d i).cost
    · exact (b.gen.push_p_le_sub i).trans (b.gen.sub_mono
        (Set.singleton_subset_iff.mpr (by simpa)))
    · have h := ge_maps (b.leave d i) t
      rw [ge_down, _root_.ite_eq_right hi] at h
      exact h.trans bot_le
  · rw [sub_le_iff]
    intro i hi
    rw [sub_eq_push,sel_singleton]
    have h := ge_maps (b.enter d i) t
    rw [ge_down, _root_.ite_eq_left (show t ≤ -(d i).cost from hi)] at h
    exact h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks
