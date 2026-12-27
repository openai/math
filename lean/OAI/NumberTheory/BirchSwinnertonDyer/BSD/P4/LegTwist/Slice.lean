module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist

open P2 SharedCat CategoryTheory Limits

variable {I P S L : Type*} {W : Type}
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid S]
  [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]
  [AddCommGroup W] [PartialOrder W]
  (r : RayData I W (Twist I P S))

section
variable {C : Type*} [Category* C] (X : Sh I (LegTwist I P S L) C)

/-- Ordinary diagram through a leg vector. -/
abbrev onLeg (l : I → L) : Sh I (Twist I P S) C := (slice l).functor ⋙ X

private theorem invert_iff (d : Twist I P S) (l : I → L) (c : Chart I)
    (i : I) (b : Bool) (w : Cut W) :
    IsIso ((X.map (homOfLE (show slice l d ≤ _ from
      le_add_of_nonneg_right ((rays r L).rayCut i b w).2))).app c) ↔
    IsIso (((onLeg X l).map (homOfLE (show d ≤ _ from
      le_add_of_nonneg_right (r.rayCut i b w).2))).app c) := by
  have key {a b : LegTwist I P S L} (ha : slice l d ≤ a) (hb : slice l d ≤ b) (e : b = a) :
      IsIso ((X.map (homOfLE ha)).app c) ↔ IsIso ((X.map (homOfLE hb)).app c) := by
    subst a; rfl
  exact key _ ((slice l).monotone (le_add_of_nonneg_right (r.rayCut i b w).2)) ((slice l).add ..)

theorem isWeak_iff : (rays r L).IsWeak X ↔ ∀ l, r.IsWeak (onLeg X l) := by
  constructor
  · intro h l
    exact ⟨fun d c i b hb w => (invert_iff r X d l c i b w).mp (h.invert _ c i b hb w)⟩
  · intro h
    constructor
    rintro ⟨d,l⟩ c i b hb w
    exact (invert_iff r X d l c i b w).mpr ((h l).invert d c i b hb w)

variable [Finite I]

theorem path_slice (d : Twist I P S) (l : I → L) (c : Chart I) :
    (rays r L).path (slice l d) c = r.path d c ⋙ (slice l).functor := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro w
    change slice l d + (rays r L).bump c w = slice l (d + r.bump c w)
    rw [bump_rays,TMap.add,slice_lin]
  intros; exact Subsingleton.elim _ _

section
variable [HasColimitsOfShape (Cut W) C]

theorem locChart_slice (d : Twist I P S) (l : I → L) (c : Chart I) :
    (rays r L).locChart (slice l d) c X = r.locChart d c (onLeg X l) := by
  unfold RayData.locChart; rw [path_slice]; rfl

theorem isSheaf_iff : (rays r L).IsSheaf X ↔ ∀ l, r.IsSheaf (onLeg X l) := by
  constructor
  · intro h l
    refine ⟨(isWeak_iff r X).mp h.toIsWeak l, fun d c => ?_⟩
    rw [← locChart_slice]; exact h.localizes _ c
  · intro h
    refine ⟨(isWeak_iff r X).mpr (fun l => (h l).toIsWeak), ?_⟩
    rintro ⟨d,l⟩ c
    change c.Inverts ((rays r L).locChart (slice l d) c X)
    rw [locChart_slice]; exact (h l).localizes d c
end

variable [LinearOrder I] [Abelian C]

theorem concentrated_slice (d : Twist I P S) (l : I → L) :
    Concentrated X (slice l d) ↔ Concentrated (onLeg X l) d := Iff.rfl

end

theorem isPMat_iff {V : Type*} [Category* V] [Preadditive V] [Finite I] [LinearOrder I]
    (X : Sh I (LegTwist I P S L) (Obj V)) :
    IsPMat (rays r L) X ↔ ∀ l, IsPMat r (onLeg X l) := by
  constructor
  · intro h l
    exact ⟨(isSheaf_iff r X).mp h.toIsSheaf l, (high_iff r).mp h.conc_high l,
      (high_iff r).mp h.repr_high l⟩
  · intro h
    exact ⟨(isSheaf_iff r X).mpr (fun l => (h l).toIsSheaf),
      (high_iff r).mpr (fun l => (h l).conc_high),
      (high_iff r).mpr (fun l => (h l).repr_high)⟩

section
/-- Poset-indexed diagram. Used instead of the functor shorthand for a function-space
index to avoid `Category` diamonds with the pi-category. -/
structure PDiagram (J : Type*) [Preorder J] (C : Type*) [Category* C] where
  obj : J → C
  map : ∀ {j k}, j ≤ k → (obj j ⟶ obj k)
  map_id : ∀ j, map (le_refl j) = 𝟙 _
  map_comp : ∀ {j k l} (h : j ≤ k) (h' : k ≤ l), map (h.trans h') = map h ≫ map h'

variable {C : Type*} [Category* C] (F : PDiagram (I → L) (Twist I P S ⥤ C))

/-- Assemble a diagram from ordinary slices and promotion arrows. -/
def assemble : LegTwist I P S L ⥤ C where
  obj d := (F.obj d.leg).obj d.twist
  map {d e} f := (F.map f.le.2).app d.twist ≫ (F.obj e.leg).map (homOfLE f.le.1)
  map_id d := by
    change (F.map (le_refl d.leg)).app d.twist ≫ (F.obj d.leg).map (𝟙 d.twist) = _
    simp [F.map_id]
  map_comp {d e k} f g := by
    change (F.map (f.le.2.trans g.le.2)).app d.twist ≫
      (F.obj k.leg).map (homOfLE f.le.1 ≫ homOfLE g.le.1) = _
    rw [F.map_comp f.le.2 g.le.2, (F.obj _).map_comp, NatTrans.comp_app, Category.assoc, Category.assoc,
      NatTrans.naturality_assoc]

theorem assemble_slice (l : I → L) :
    (slice l).functor ⋙ assemble F = F.obj l := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun d e f => ?_)
  change (F.map (le_refl l)).app d ≫ (F.obj l).map f = 𝟙 _ ≫ (F.obj l).map f ≫ 𝟙 _
  simp [F.map_id]
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist
