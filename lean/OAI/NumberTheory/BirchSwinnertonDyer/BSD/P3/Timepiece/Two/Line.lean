module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Across.DensePath
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndDefs

/-!
# Testing sandwich equations

Given operators across matched pairs on chart diagrams as in
`Across`, we test sandwich equations on matched slots ("line"
equations). We use
* passage to quotient slots;
* ascent given slot detection on sections, via high twists;
* passage through exact change of category.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two

open CategoryTheory Limits SharedCat P2
open Filter

open P4 Across QSlot

variable {I T C D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] [Category* D] [Abelian D]
  {C' : Type*} [Category* C'] [Abelian C']
  {F' : C' ⥤ D} [F'.Additive] {Y : Sh I T C'}
  {F : C ⥤ D} [F.Additive] [PreservesFiniteColimits F]
  {X : Sh I T C} {r} (f : Across (charts I F) (charts I F') X Y r)
  {pins ps qs ps' qs' : List (Cut T)}
  (l : Live X pins ps) (k : Live Y pins qs)
  {a b} (h : Corners r ps qs a b)

abbrev edge (l : Live X pins ps) (k : Live Y pins qs)
    (h : Corners r ps qs a b) (L : TowerEnd X pins) (R : TowerEnd Y pins) :
    Arrow F F' (QSlot X ps) a (QSlot Y qs) b :=
  (charts I F).map ((TowerEnd.slot _ l L).app a) ≫
    (f.qslot ps qs).app a b h ≫
      (charts I F').map ((TowerEnd.slot _ k R).app b)

def Line (l : Live X pins ps) (k : Live Y pins qs) (h : Corners r ps qs a b)
    (L : TowerEnd X pins) (R : TowerEnd Y pins)
    (L' : TowerEnd X pins) (R' : TowerEnd Y pins) : Prop :=
  edge f l k h L R = edge f l k h L' R'

variable (p : Restr X ps ps') (q : Restr Y qs qs') (h' : Corners r ps' qs' a b)

omit [Abelian D] in
private lemma res_square (F : C ⥤ D) {ps ps'} (u : Live X pins ps) (L : TowerEnd X pins)
    (p : Restr X ps ps') (a) :
    (charts I F).map ((TowerEnd.slot _ u L).app a) ≫
      (charts I F).map ((res _ _ _ p).app a) =
    (charts I F).map ((res _ _ _ p).app a) ≫
      (charts I F).map ((TowerEnd.slot _ (u.res p) L).app a) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (NatTrans.congr_app (L.res_slot _ _ u p).symm a)

private lemma edge_square (L R) :
    edge f l k h L R ≫ (charts I F').map ((res _ _ _ q).app b) =
      (charts I F).map ((res _ _ _ p).app a) ≫ edge f (l.res p) (k.res q) h' L R := by
  simp only [edge, Category.assoc]
  rw [res_square, f.qslot_res_assoc _ _ _ _ p q a b h h',
    ← Category.assoc, res_square, Category.assoc]

namespace Line

variable {L L' : TowerEnd X pins} {R R' : TowerEnd Y pins}

lemma down (e : Line f l k h L R L' R') :
    Line f (l.res p) (k.res q) h' L R L' R' := by
  unfold Line at *
  rw [← cancel_epi ((charts I F).map ((res _ _ _ p).app a)),
    ← edge_square f l k h p q, ← edge_square f l k h p q, e]

section Ascent
variable [Finite I] [PreservesFiniteLimits F']

lemma sec_eq (m : Mono ((Γmap (res _ _ _ q)).app b))
    (e : Line f (l.res p) (k.res q) h' L R L' R') :
    sec (edge f l k h L R) = sec (edge f l k h L' R') := by
  have t : edge f l k h L R ≫ (charts I F').map ((res _ _ _ q).app b) =
      edge f l k h L' R' ≫ (charts I F').map ((res _ _ _ q).app b) := by
    unfold Line at e
    rw [edge_square f l k h p q h', edge_square f l k h p q h', e]
  have := congrArg (onSections F F') t
  rw [onSections_comp, onSections_comp F F' F' (edge f l k h L' R'), onSections_map] at this
  exact (cancel_mono (F'.map ((Γmap (res _ _ _ q)).app b))).mp this

variable {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
   {A : RayData I W T} [PreservesColimitsOfShape (Cut W) F]

lemma high (hx : DensePath A (QSlot X ps)) (hy : OpenPath A (QSlot Y qs))
    (e : ∀ c (w : Cut W), ∃ t : Corners r ps qs (a + A.bump c w) (b + A.bump c w),
      sec (edge f l k t L R) = sec (edge f l k t L' R')) :
    Line f l k h L R L' R' := by
  apply arrow_ext_high hx hy
  refine fun c => .of_forall fun w => ?_
  obtain ⟨t,eq⟩ := e c w
  have bump (L R) : Bumped A c w (edge f l k h L R) (edge f l k t L R) :=
    (Bumped.map F ((TowerEnd.slot _ l L).naturality _)).comp
      (((f.qslot ps qs).bumped h c w t).comp
        (Bumped.map F' ((TowerEnd.slot _ k R).naturality _)))
  exact ⟨_,_,bump L R,bump L' R',eq⟩

end Ascent
end Line

variable {E : Type*} [Category* E] [Abelian E] (G : D ⥤ E)

abbrev stretch : Across (charts I (F ⋙ G)) (charts I (F' ⋙ G)) X Y r :=
  f.map (charts I G)

variable [G.Additive] [PreservesFiniteColimits (F ⋙ G)]

lemma stretch_slot :
    ((stretch f G).qslot ps qs).app a b h =
      (charts I G).map ((f.qslot ps qs).app a b h) := by
  rw [← cancel_epi ((charts I (F ⋙ G)).map ((π X ps).app a)), Across.π_qslot]
  simpa only [Functor.map_comp] using! congrArg (charts I G).map (f.π_qslot ps qs a b h).symm

lemma stretch_edge (L R) :
    edge (stretch f G) l k h L R = (charts I G).map (edge f l k h L R) := by
  simp only [edge, stretch_slot, Functor.map_comp]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two
