module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Sample
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.Change

/-!
# Padding by spectator units

Compatibility of the raw unitors, sensor Day products, and eye.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Log

namespace Padding
open RawOver

section
variable {R R' : Type*} [Ring R] [Ring R'] (φ : R →+* R')
    {X Y Z : Subring R} {X' Y' Z' : Subring R'}
    (K : Cross X Y Z) (L : Cross X' Y' Z')
    (h : ∀ x ∈ X, φ x ∈ X') (k : ∀ x ∈ Y, φ x ∈ Y') (l : ∀ x ∈ Z, φ x ∈ Z')

def withX :
    enlarge L.left ≅ L.kron.biAdd.right ((baseChange φ k).obj (Proj.one _)) :=
  (L.kron.biRUnit (enlargeReindex L.left)).symm ≪≫
    L.kron.biAdd.flip.toFunctor.mapIso ((Sent.one φ Y Y').comparison k)

lemma withX_spec (x : RawOver X) :
    (withX φ L k).hom.app ((baseChange φ h).obj x) ≫
      ((compareKron φ K.kron L.kron h k l).app x _).hom =
    (baseChange φ l).map (K.kron.runit (enlargeReindex K.left) x).symm.hom := by
  have hx := Sent.obj φ h x
  have hy := Sent.one φ Y Y'
  have s := (Sent.obj φ l ((enlarge K.left).obj x)).relabel
    (hx.kron_obj K.kron L.kron hy)
    (K.kron.runit (enlargeReindex K.left) x).symm
    (L.kron.runit (enlargeReindex L.left) ((baseChange φ h).obj x)).symm (by rfl)
  have d := hx.kron K.kron L.kron (hy.comparison_sent k)
  have c := compareKron_sent φ K.kron L.kron h k l x (Proj.one _)
  exact ((s.comp d).comp c).unique (Sent.graph φ l _) (by rw [Category.comp_id, Kronecker.map_id,
    Category.comp_id])

def withY :
    enlarge L.right ≅ L.kron.biAdd.left ((baseChange φ h).obj (Proj.one _)) :=
  (L.kron.biLUnit (enlargeReindex L.right)).symm ≪≫
    L.kron.biAdd.toFunctor.mapIso ((Sent.one φ X X').comparison h)

lemma withY_spec (y : RawOver Y) :
    (withY φ L h).hom.app ((baseChange φ k).obj y) ≫
      ((compareKron φ K.kron L.kron h k l).app _ y).hom =
    (baseChange φ l).map (K.kron.lunit (enlargeReindex K.right) y).symm.hom := by
  have hx := Sent.one φ X X'
  have hy := Sent.obj φ k y
  have s := (Sent.obj φ l ((enlarge K.right).obj y)).relabel
    (hx.kron_obj K.kron L.kron hy)
    (K.kron.lunit (enlargeReindex K.right) y).symm
    (L.kron.lunit (enlargeReindex L.right) ((baseChange φ k).obj y)).symm (by rfl)
  have d := (hx.comparison_sent h).kron K.kron L.kron hy
  have c := compareKron_sent φ K.kron L.kron h k l (Proj.one _) y
  exact ((s.comp d).comp c).unique (Sent.graph φ l _) (by rw [Category.comp_id, Kronecker.map_id,
    Category.comp_id])
end

section

variable {R : Realization} {m : ℕ}
    {A B : Subring (End (R.Wmod m))} (h : A ≤ B)
    {F : RawOver A ⥤ RawOver B} [F.Additive]
    {G : Obj (RawOver A) ⥤ Obj (RawOver B)}
    (e : enlarge h ≅ F) (a : G ≅ Obj.change F)

def bare : R.read m A ≅ F ⋙ R.read m B :=
  Functor.isoWhiskerRight e (R.read m B)

def widen : R.apply m A ≅ Obj.change F ⋙ R.apply m B :=
  (R.sat.applyIso (bare h e)) ≪≫ (R.sat.applyChange F _).symm

def pad : R.apply m A ≅ G ⋙ R.apply m B :=
  widen h e ≪≫ Functor.isoWhiskerRight a.symm _

variable {h} (X : RawOver A)

@[reassoc]
lemma widen_spec :
    (R.applyReps m A).inv.app X ≫ (widen h e).hom.app ((reps _).obj X) =
    (R.read m B).map (e.hom.app X) ≫ (R.applyReps m B).inv.app (F.obj X) := by
  rw [widen,Iso.trans_hom,R.sat.applyIso_hom,NatTrans.comp_app]
  erw [Category.comp_id]
  let U := (R.applyReps m A).app X
  let V := (R.applyReps m B).app (F.obj X)
  exact U.inv_comp_eq.mpr ((V.eq_comp_inv.mpr (R.sat.applyMap_reps (bare h e).hom X)).trans
    (Category.assoc _ _ _))

lemma pad_spec {Y : RawOver B} (f : F.obj X ⟶ Y) (g : (enlarge h).obj X ⟶ Y)
    (hg : e.hom.app X ≫ f = g)
    (r : G.obj ((reps _).obj X) ⟶ (reps _).obj Y)
    (hr : r = a.hom.app ((reps _).obj X) ≫ (reps _).map f) :
    (R.applyReps m A).inv.app X ≫ (pad h e a).hom.app ((reps _).obj X) ≫
      (R.apply m B).map r =
    (R.read m B).map g ≫ (R.applyReps m B).inv.app Y := by
  erw [pad,Iso.trans_hom,NatTrans.comp_app,Category.assoc, widen_spec_assoc,hr]
  dsimp only [Functor.isoWhiskerRight_hom,Functor.whiskerRight_app,Iso.symm_hom]
  erw [← (R.apply m B).map_comp, Iso.inv_hom_id_app_assoc,
    ← (R.applyReps m B).inv.naturality f,
    ← Category.assoc, ← (R.read m B).map_comp, hg]

end
end Padding

namespace Couple.Sight

variable {q : Couple} {R : Realization} [R.World] {p : Nat.Primes} (t : q.Sight R p)

lemma spread : Cross t.SX.support t.SY.support t.S.support where
  left := ((R.refine p).palettePlus t.n).mono t.xSub.subset
  right := ((R.refine p).palettePlus t.n).mono t.ySub.subset
  commute := ((R.refine p).palettePlus t.n).commute t.sep

abbrev rim := R.reduce (p.val ^ t.n)

lemma rimX : ∀ x ∈ q.left R, t.rim x ∈ t.SX.support :=
  fun _ h => (R.refine p).reduce_mem t.SX.B t.n _
    (R.palette.mono (Set.singleton_subset_iff.mpr (t.SX.B.ord.mem ())) h)

lemma rimY : ∀ x ∈ q.right R, t.rim x ∈ t.SY.support :=
  fun _ h => (R.refine p).reduce_mem t.SY.B t.n _
    (R.palette.mono (Set.singleton_subset_iff.mpr (t.SY.B.ord.mem ())) h)

lemma rimZ : ∀ x ∈ q.pair R, t.rim x ∈ t.S.support :=
  (R.refine p).reduce_mem t.S.B t.n

/-- Insert a right unit. -/
def strapX :
    t.SX.apply ≅ t.tensor.day.right (t.δy.obj (q.R₁ R)) ⋙ t.S.apply :=
  Padding.pad t.spread.left
    (Padding.withX t.rim t.spread t.rimY)
    (t.tensor.dayRightReps (t.SY.breezeOver.obj (q.R₁ R)))

@[reassoc]
lemma strapX_spec (X : RawOver (q.left R)) :
    (t.SX.watchIso X).hom ≫ t.strapX.hom.app (t.δx.obj X) ≫
      t.S.apply.map (t.cleave X (q.R₁ R)).inv =
    (R.eye p t.n).map (q.rx R X).inv.raw ≫ (t.glass _).hom :=
  Padding.pad_spec
    (Padding.withX t.rim t.spread t.rimY)
    (t.tensor.dayRightReps (t.SY.breezeOver.obj (q.R₁ R)))
    (t.SX.breezeOver.obj X)
    (t.compare.app X (q.R₁ R)).hom
    (t.test.map (q.rx R X).inv)
    (Padding.withX_spec t.rim (q.cross R) t.spread t.rimX t.rimY t.rimZ X)
    (t.cleave X (q.R₁ R)).inv
    rfl

/-- Insert a left unit. -/
def strapY :
    t.SY.apply ≅ t.tensor.day.left (t.δx.obj (q.L₁ R)) ⋙ t.S.apply :=
  Padding.pad t.spread.right
    (Padding.withY t.rim t.spread t.rimX)
    (t.tensor.dayLeftReps (t.SX.breezeOver.obj (q.L₁ R)))

@[reassoc]
lemma strapY_spec (Y : RawOver (q.right R)) :
    (t.SY.watchIso Y).hom ≫ t.strapY.hom.app (t.δy.obj Y) ≫
      t.S.apply.map (t.cleave (q.L₁ R) Y).inv =
    (R.eye p t.n).map (q.lx R Y).inv.raw ≫ (t.glass _).hom :=
  Padding.pad_spec
    (Padding.withY t.rim t.spread t.rimX)
    (t.tensor.dayLeftReps (t.SX.breezeOver.obj (q.L₁ R)))
    (t.SY.breezeOver.obj Y)
    (t.compare.app (q.L₁ R) Y).hom
    (t.test.map (q.lx R Y).inv)
    (Padding.withY_spec t.rim (q.cross R) t.spread t.rimX t.rimY t.rimZ Y)
    (t.cleave (q.L₁ R) Y).inv
    rfl

/-! ## Eye on tensor brackets -/

variable (X : RawOver (q.left R)) (Y : RawOver (q.right R))

/-- Combined glass and cleave. -/
def lens : (R.eye p t.n).obj ((q.K R).obj X Y).raw ≅
    t.S.apply.obj (t.tensor.day.obj (t.δx.obj X) (t.δy.obj Y)) :=
  t.glass _ ≪≫ t.S.apply.mapIso (t.cleave X Y)

variable {X Y} in
@[reassoc] lemma lens_map {X' Y'} (f : X ⟶ X') (g : Y ⟶ Y') :
    (R.eye p t.n).map ((q.K R).map f g).raw ≫ (t.lens X' Y').hom =
    (t.lens X Y).hom ≫ t.S.apply.map (t.tensor.day.map (t.δx.map f) (t.δy.map g)) := by
  simp only [lens,Iso.trans_hom,Functor.mapIso_hom]
  erw [t.glass_map_assoc,Category.assoc, ← t.S.apply.map_comp, t.cleave_hom,t.S.apply.map_comp]

@[reassoc]
lemma lensX :
    (R.eye p t.n).map (q.rx R X).inv.raw ≫ (t.lens X (q.R₁ R)).hom =
      (t.SX.watchIso X).hom ≫ t.strapX.hom.app (t.δx.obj X) := by
  erw [lens,Iso.trans_hom,Functor.mapIso_hom, ← Category.assoc, ← t.strapX_spec,
    Category.assoc,Category.assoc, ← t.S.apply.map_comp,Iso.inv_hom_id,
    t.S.apply.map_id,Category.comp_id]

@[reassoc]
lemma fromX_lens (l : q.R₁ R ⟶ Y) :
    (R.eye p t.n).map (q.fromX R X l).raw ≫ (t.lens X Y).hom =
      (t.SX.watchIso X).hom ≫ t.strapX.hom.app (t.δx.obj X) ≫
        t.S.apply.map (t.tensor.day.map (𝟙 _) (t.δy.map l)) := by
  rw [fromX,Proj.Hom.raw_comp, (R.eye p t.n).map_comp,Category.assoc,t.lens_map,
    t.δx.map_id,t.lensX_assoc]

@[reassoc]
lemma toX_lens (r : Y ⟶ q.R₁ R) :
    (R.eye p t.n).map (q.toX R X r).raw ≫ (t.SX.watchIso X).hom =
      (t.lens X Y).hom ≫ t.S.apply.map (t.tensor.day.map (𝟙 _) (t.δy.map r)) ≫
        t.strapX.inv.app (t.δx.obj X) := by
  have a := t.lens_map_assoc (𝟙 X) r (t.strapX.inv.app _)
  rw [t.δx.map_id] at a
  rw [← a]
  rw [toX,Proj.Hom.raw_comp,(R.eye p t.n).map_comp, Category.assoc]
  congr 1
  apply (t.strapX.app (t.δx.obj X)).eq_comp_inv.mpr
  erw [Category.assoc, ← t.lensX X]
  exact ((RawOver.forget _ ⋙ R.eye p t.n).mapIso (q.rx R X)).hom_inv_id_assoc _

@[reassoc]
lemma lensY :
    (R.eye p t.n).map (q.lx R Y).inv.raw ≫ (t.lens (q.L₁ R) Y).hom =
      (t.SY.watchIso Y).hom ≫ t.strapY.hom.app (t.δy.obj Y) := by
  erw [lens,Iso.trans_hom,Functor.mapIso_hom, ← Category.assoc, ← t.strapY_spec,
    Category.assoc,Category.assoc, ← t.S.apply.map_comp,Iso.inv_hom_id,
    t.S.apply.map_id,Category.comp_id]

@[reassoc]
lemma fromY_lens (l : q.L₁ R ⟶ X) :
    (R.eye p t.n).map (q.fromY R Y l).raw ≫ (t.lens X Y).hom =
      (t.SY.watchIso Y).hom ≫ t.strapY.hom.app (t.δy.obj Y) ≫
        t.S.apply.map (t.tensor.day.map (t.δx.map l) (𝟙 _)) := by
  rw [fromY,Proj.Hom.raw_comp, (R.eye p t.n).map_comp,Category.assoc,t.lens_map,
    t.δy.map_id,t.lensY_assoc]

@[reassoc]
lemma toY_lens (r : X ⟶ q.L₁ R) :
    (R.eye p t.n).map (q.toY R Y r).raw ≫ (t.SY.watchIso Y).hom =
      (t.lens X Y).hom ≫ t.S.apply.map (t.tensor.day.map (t.δx.map r) (𝟙 _)) ≫
        t.strapY.inv.app (t.δy.obj Y) := by
  have a := t.lens_map_assoc r (𝟙 Y) (t.strapY.inv.app _)
  rw [t.δy.map_id] at a
  rw [← a]
  rw [toY,Proj.Hom.raw_comp,(R.eye p t.n).map_comp, Category.assoc]
  congr 1
  apply (t.strapY.app (t.δy.obj Y)).eq_comp_inv.mpr
  erw [Category.assoc, ← t.lensY Y]
  exact ((RawOver.forget _ ⋙ R.eye p t.n).mapIso (q.lx R Y)).hom_inv_id_assoc _

end Couple.Sight
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
