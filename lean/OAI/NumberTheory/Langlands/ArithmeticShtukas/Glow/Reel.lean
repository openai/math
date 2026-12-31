module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Loft
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Offer
public import OAI.NumberTheory.Langlands.LatticeModifications.Correct

/-!
# Reeling in

After making the jump over the testers, transpose to obtain
an enhanced diagram acting on representations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG LatticeModifications Cube Collapse

variable {V U : DGCat.{0}} (E : DGCat.{0})

set_option backward.isDefEq.lazyProjDelta false

@[instance_reducible]
def wind : Enh V U ⥤ Enh (U ⇉ E) (V ⇉ E) where
  obj F := (F.pre E).enh
  map := pre2 E
  map_id _ := pre2_id ..
  map_comp := pre2_comp _

private lemma heq {C : Type} [SmallCategory C] {x y z w : C}
    {f : x ⟶ y} {g : z ⟶ w} (h : Aligned f g) : f ≍ g := by cases h; rfl

private lemma full {C D : Type} [SmallCategory C] [SmallCategory D]
    {F G : C ⥤ D} (h : ∀ x, F.obj x = G.obj x)
    (k : ∀ x y (f : x ⟶ y), Aligned (F.map f) (G.map f)) : F = G :=
  Functor.hext h (fun _ _ f => heq (k _ _ f))

theorem wind_h : (preFunctor V.bar U E).h = wind E :=
  full (preFunctor_ob _ _ _) (fun _ _ f => (pre2_aligned E f).symm)

variable {G : Gradient V} {d : ℚ} {n : ℕ}

namespace Jump

variable (j : Jump U G d n)

def reel : Footage (Vtx n) (U ⇉ E) (V ⇉ E) :=
  (preFunctor V.bar U E).comp j.flat

lemma reel_frames : frames (j.reel E) = frames j.flat ⋙ wind E := by
  unfold reel frames
  rw [DGCat.Obj.comp_h,wind_h,Functor.assoc]

lemma reel_ob (x) : (j.reel E).ob x = ((j.flat.ob x).pre E).enh :=
  preFunctor_ob ..

end Jump
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG LatticeModifications Cube Collapse

variable {ι κ γ : Type} {V : Test ι} {U : Test κ} {T : Test γ}

variable (E : DGCat.{0})

set_option backward.isDefEq.lazyProjDelta false

namespace Clew

variable {F G : Enh V.T U.T} {f g : V.Packet ⥤ U.Packet}
    (a : Clew F f) (b : Clew G g)

private lemma inverse_sq {C D : Type} [SmallCategory C] [SmallCategory D]
    {x y z w : C} {u : x ⟶ y} {v : z ⟶ w} {i : x ≅ z} {j : y ≅ w}
    (H : C ⥤ D) (h : u ≫ j.hom = i.hom ≫ v) :
    H.map v ≫ H.map j.inv = H.map i.inv ≫ H.map u := by
  rw [← H.map_comp, ← H.map_comp]
  congr 1
  refine (Iso.eq_inv_comp _).mpr ?_
  rw [← Category.assoc,← h,Category.assoc,j.hom_inv_id,Category.comp_id]

def image (X : Enh U.T E) :
    f ⋙ (U.observe E).obj X ≅ (V.observe E).obj (X.comp F) :=
  NatIso.ofComponents (fun x => X.h.mapIso (a.app x).symm) (by
    intro x y u
    change X.h.map (U.gen.map _) ≫ X.h.map (a.app y).inv =
      X.h.map (a.app x).inv ≫ (X.comp F).h.map (V.gen.map u)
    rw [DGCat.Obj.comp_h_map]
    exact inverse_sq X.h (a.naturality u))

lemma image_natural {X Y : Enh U.T E} (u : X ⟶ Y) (x) :
    atV u _ ≫ (a.image E Y).hom.app x =
    (a.image E X).hom.app x ≫ atV (((F.pre E).enh).h.map u) (V.gen.obj x) := by
  rw [Strict.enh_h_map,atV_pre]
  exact ((natH u).naturality (a.app x).inv).symm

variable {a b}

lemma Sew.image {α u} (s : a.Sew b α u) (X : Enh U.T E) (x) :
    X.h.map (U.gen.map (u.app x)) ≫ (b.image E X).hom.app x =
    (a.image E X).hom.app x ≫ atV (atV (pre2 E α) X) (V.gen.obj x) := by
  rw [atV_pre2,atV_postMap]
  exact inverse_sq X.h (s x)

variable (a)

def plate (X : Enh U.T E) :
    f ⋙ (U.observe E).obj X ≅ (V.observe E).obj (((wind E).obj F).h.obj X) :=
  a.image E X

lemma plate_natural {X Y : Enh U.T E} (u : X ⟶ Y) (x) :
    ((U.observe E).map u).app (f.obj x) ≫ (a.plate E Y).hom.app x =
    (a.plate E X).hom.app x ≫ ((V.observe E).map (((wind E).obj F).h.map u)).app x :=
  a.image_natural E u x

variable {a}

private lemma read {C : DGCat.{0}} {F G : Enh C (V.Rep E)} (α : F ⟶ G) (X) (x) :
    ((V.observe E).map (((underlying _ _).map α).app X)).app x =
      atV (atV α X) (V.gen.obj x) := rfl

private lemma formula {C D : Type} [SmallCategory C] [SmallCategory D]
    (o : C → D) (m : ∀ {x y}, (x ⟶ y) → (o x ⟶ o y))
    (i c) {x y} (f : x ⟶ y) :
    (⟨o,m,i,c⟩ : C ⥤ D).map f = m f := rfl

private lemma spell (α : F ⟶ G) :
    (wind E).map α = pre2 E α :=
  formula (fun x : Enh V.T U.T => (x.pre E).enh) (pre2 E) (pre2_id E) (pre2_comp E) α

lemma Sew.run {α u} (s : a.Sew b α u) (X : Enh U.T E) (x) :
    ((U.observe E).obj X).map (u.app x) ≫ (b.plate E X).hom.app x =
    (a.plate E X).hom.app x ≫
      ((V.observe E).map (((underlying _ _).map ((wind E).map α)).app X)).app x := by
  rw [read,spell]
  exact s.image E X x

end Clew

variable {G : Gradient V.T} {d : ℚ} {n : ℕ}

open Day

def Mast.pan (m : Mast n V U) (w : Warp V) (h : 0 ≤ d) :
    Pan n V.Packet U.Packet where
  view := m.heel w d
  run := m.bend w h

private lemma film (r : Vtx n ⥤ Enh V.T U.T) (p : Pan n V.Packet U.Packet)
    (a : ∀ s, Clew (r.obj s) (p.view s))
    (k : ∀ {s t} (f : s ⟶ t), (a s).Sew (a t) (r.map f) (p.run f)) :
    Nonempty (Project (stills (r ⋙ wind E)) p (U.observe E) (V.observe E)) :=
  ⟨⟨fun s X => (a s).plate E X,
    fun s _ _ u x => (a s).plate_natural E u x,
    fun f X x => (k f).run E X x⟩⟩

lemma Mast.Sea.project {j : Jump U.T G d n} {m : Mast n V U} {w : Warp V}
    (t : m.Sea w j) :
    Nonempty (Project (stills (frames (j.reel E))) (m.pan w j.h)
      (U.observe E) (V.observe E)) := by
  rw [j.reel_frames]
  exact film E _ _ t.eye t.sew

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end
