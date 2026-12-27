module
public import OAI.NumberTheory.BirchSwinnertonDyer.TollHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.House.House
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Rel

/-!
# Shrinking support for scaled inverses

If we can invert up to toll on each of two expansions,
we can do so already at their intersection. Uses that the
toll-regularity makes scaled inverses unique.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P4 Log

variable {R : Realization} [R.World] {I J K α : Type} {b : Budget α}
variable {B : α → AxBlock ℝ I} {C : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}

abbrev P4.House.larger (h : ∀ i, (B i).s ⊆ (C i).s) :
    House R b B ⥤ House R b C :=
  grow id .rfl h

namespace Log.Toll

variable (z : Toll b) (nz : ∀ i, z.val i ≠ 0)

lemma larger_pairs (h : ∀ i, (B i).s ⊆ (C i).s) :
    z.center.Pairs z.center (House.larger (R := R) h) :=
  fun _ => rfl



include nz in
lemma inverse_unique {X Y : House R b B} (f : X ⟶ Y) (g k : Y ⟶ X)
    (hg : g ≫ f = z.center.app Y) (hk : f ≫ k = z.center.app X) :
    g = k := by
  apply z.regular_center nz
  dsimp
  rw [← hk, ← Category.assoc, hg, hk, z.center.naturality]

variable (bc : ∀ i, (B i).s ⊆ (C i).s) (bd : ∀ i, (B i).s ⊆ (D i).s)
variable (sep : ∀ i, (C i).s ∩ (D i).s ⊆ (B i).s)
include nz sep

lemma shrink_support {X Y : House R b B} (f : X ⟶ Y)
    (gc : z.center.Invertible ((House.larger bc).map f))
    (gd : z.center.Invertible ((House.larger bd).map f)) :
    z.center.Invertible f := by
  obtain ⟨g,gm,mg⟩ := gc
  obtain ⟨h,hm,mh⟩ := gd
  let A : α → AxBlock ℝ I := fun i => ⟨(B i).k,Set.univ,fun _ => trivial⟩
  have ba : ∀ i, (B i).s ⊆ (A i).s := fun _ => Set.subset_univ _
  have ca : ∀ i, (C i).s ⊆ (A i).s := fun _ => Set.subset_univ _
  have da : ∀ i, (D i).s ⊆ (A i).s := fun _ => Set.subset_univ _

  have agree := z.inverse_unique nz ((House.larger ba).map f)
    ((House.larger ca).map g) ((House.larger da).map h)
    (((House.larger ca).map_comp g _).symm.trans
      ((congrArg (House.larger ca).map mg).trans (z.larger_pairs ca _)))
    (((House.larger da).map_comp _ h).symm.trans
      ((congrArg (House.larger da).map hm).trans (z.larger_pairs da _)))
  have small (i) : (g.raw i).over (R.live (B i).s) := by
    apply Proj.Hom.overMono (R.live.mono (sep i))
    rw [R.live_inter]
    have e : g.raw i = h.raw i := congrArg (fun u => u.raw i) agree
    exact fun _ _ => ⟨g.over .., by rw [e]; exact h.over ..⟩
  exact ⟨⟨_,small,g.good⟩,
    VP.Hom.ext (fun i => congrArg (fun u => u.raw i) gm),
    VP.Hom.ext (fun i => congrArg (fun u => u.raw i) mg)⟩


lemma shrink_obj {X Y : Obj (House R b B)}
    (hx : (reps _).essImage X) (hy : (reps _).essImage Y)
    (f : X ⟶ Y)
    (gc : z.center.onObj.Invertible ((Obj.change (House.larger bc)).map f))
    (gd : z.center.onObj.Invertible ((Obj.change (House.larger bd)).map f)) :
    z.center.onObj.Invertible f := by
  obtain ⟨_,⟨r⟩⟩ := RepBy.exists_repBy hx
  obtain ⟨_,⟨s⟩⟩ := RepBy.exists_repBy hy
  rw [← r.invertible_iff s]
  apply z.shrink_support nz bc bd sep
  · rwa [← r.change_send s, RepBy.invertible_iff]
  · rwa [← r.change_send s, RepBy.invertible_iff]

variable [Finite I] [LinearOrder I]
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {d : Dial b I T}
variable {X Y : Room R B d}

def AfterGrowth (f : X ⟶ Y) : Prop :=
  ∀ t, z.center.onObj.Invertible ((Obj.change (House.larger bc)).map ((Γmap f).app t))

lemma shrink (hx : IsPMat d.rays X) (hy : IsPMat d.rays Y)
    (f : X ⟶ Y)
    (gc : z.AfterGrowth bc f)
    (gd : z.AfterGrowth bd f) :
    z.sh.Invertible f := by
  apply z.invertible_high nz hx hy
  filter_upwards [hx.repr_high,hy.repr_high] with t h k
  exact z.shrink_obj nz bc bd sep h k _ (gc t) (gd t)

omit nz sep

omit [LinearOrder I] [IsOrderedAddMonoid T] in
lemma on_sections {f : X ⟶ Y} (h : z.sh.Invertible f) (t) :
    z.center.onObj.Invertible ((Γmap f).app t) := by

  let H := h.map z.center.onObj.onSh_pairs
  exact H.map (F := (evaluation _ _).obj t) (fun _ => rfl)

variable [Finite J] [LinearOrder J]
variable {U : Type} [AddCommGroup U] [PartialOrder U] [IsOrderedAddMonoid U]
variable {e : Dial b J U} {X' Y' : Room R C e} {τ : TMap T U}

lemma afterGrowth {f : X ⟶ Y} {g : X' ⟶ Y'}
    {F : Txn (Obj.change (House.larger (R := R) (b := b) bc)) τ X X'}
    {G : Txn (Obj.change (House.larger (R := R) (b := b) bc)) τ Y Y'}
    (h : F.NatRel G f g) (k : z.sh.Invertible g) :
    z.AfterGrowth bc f := by
  intro t
  have a := ((z.on_sections k (τ t)).iso_comp (F.app t).hom).comp_iso (G.app t).inv
  rwa [← h, Category.assoc, (G.app t).hom_inv_id, Category.comp_id] at a

end Log.Toll
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
