module

public import OAI.NumberTheory.Langlands.BUP.Moor
public import OAI.NumberTheory.Langlands.BUP.SendD
public import OAI.NumberTheory.Langlands.DG.PostH

/-! Diagram-valued assembly with arrows. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BUP
set_option backward.isDefEq.lazyProjDelta false

open DG CategoryTheory

variable {S : Shape}

namespace Fleet

abbrev Ship (S : Shape) (A B : DGCat.{0}) := Enh A (S ⤇ B)

variable {A B A' B' : DGCat.{0}} {x y : Ship S A B} {x' y' : Ship S A' B'}
  (f : Enh A A') (g : Enh B B')

abbrev Face (x : Ship S A B) (x' : Ship S A' B') :=
  (g.post S).comp x ≅ x'.comp f

variable {f g}

/-- Arrow compatibility through a face. -/
def Comm (i : Face f g x x') (j : Face f g y y')
    (u : x ⟶ y) (v : x' ⟶ y') : Prop :=
  ((g.post S).post A.bar).h.map u ≫ j.hom =
    i.hom ≫ (f.pre _).h.map v

abbrev tick (x : Ship S A B) (s : S.Obj) := x.h ⋙ (vert B s).h

def arm (x : Ship S A B) {s t} {a : S.edge s t} (h : S.Arrow a) :
    tick x s ⟶ tick x t where
  app X := (x.ob X).arm h
  naturality _ _ k := (atV_naturality (x.h.map k) h).symm

def pass (u : x ⟶ y) (s : S.Obj) : tick x s ⟶ tick y s :=
  Functor.whiskerRight ((underlying _ _).map u) _

def atFace (i : Face f g x x') (X : A.Obj) (s) := isoV (isoV i X) s

theorem tick_nat (i : Face f g x x') {X Y} (k : X ⟶ Y) (s) :
    g.h.map ((tick x s).map k) ≫ (atFace i Y s).hom =
      (atFace i X s).hom ≫ (tick x' s).map (f.h.map k) := by
  have t := atV_nat i.hom k
  rw [DGCat.Obj.comp_h_map, DGCat.Obj.comp_h_map] at t
  have h := congrArg (fun r => atV r s) t
  simp only [atV_comp, atV_post_enh] at h
  exact h

theorem arm_nat (i : Face f g x x') (X : A.Obj) {s t} {a : S.edge s t} (h : S.Arrow a) :
    g.h.map ((arm x h).app X) ≫ (atFace i X t).hom =
      (atFace i X s).hom ≫ (arm x' h).app (f.ob X) := by
  change g.h.map ((x.ob X).arm h) ≫ _ = _
  rw [← g.comp_arm]
  exact atV_naturality (atV i.hom X) h

theorem Comm.nat₁ {i : Face f g x x'} {j : Face f g y y'}
    {u : x ⟶ y} {v : x' ⟶ y'} (h : Comm i j u v) (X : A.Obj) :
    (g.post S).h.map (atV u X) ≫ atV j.hom X = atV i.hom X ≫ atV v (f.ob X) := by
  have t := congrArg (fun r => atV r X) h
  simp only [atV_comp] at t
  rw [← atV_post_enh, ← atV_pre f v X]
  exact t

theorem Comm.nat {i : Face f g x x'} {j : Face f g y y'}
    {u : x ⟶ y} {v : x' ⟶ y'} (h : Comm i j u v) (X : A.Obj) (s) :
    g.h.map ((pass u s).app X) ≫ (atFace j X s).hom =
      (atFace i X s).hom ≫ (pass v s).app (f.ob X) := by
  rw [show (pass u s).app X = atV (atV u X) s from rfl,
    show (pass v s).app (f.ob X) = atV (atV v (f.ob X)) s from rfl]
  erw [← atV_post_enh]
  have w := congrArg (fun r => atV r s) (Comm.nat₁ h X)
  simp only [atV_comp] at w
  exact w


end Fleet

open Fleet

variable {I : Type} {U : UFrame I} {C D : I → DGCat.{0}}
  [∀ i, Stable (C i)] [∀ i, Stable (D i)]
  (K : BUP U C) (L : BUP U D)

/-- A synchronized diagram-valued functor. -/
structure Fleet (x : ∀ i, Ship S (C i) (D i)) (X : Ship S K.cat L.cat) where
  path : Ship S K.pre L.pre
  wet (i) : Face (K.eval i).enh (L.eval i).enh path (x i)
  dry : Face K.q L.q path X

namespace Fleet

variable {K L} {x y : ∀ i, Ship S (C i) (D i)} {X Y : Ship S K.cat L.cat}
  (a : K.Fleet L x X) (b : K.Fleet L y Y)

/-- Arrow synchronized. -/
structure Shift (u : ∀ i, x i ⟶ y i) (v : X ⟶ Y) where
  path : a.path ⟶ b.path
  wet (i) : Comm (a.wet i) (b.wet i) path (u i)
  dry : Comm a.dry b.dry path v

def ferry (s) : K.Ferry L (fun i => tick (x i) s) (tick X s) where
  path := tick a.path s
  wet i := NatIso.ofComponents (fun X => atFace (a.wet i) X s) fun k => by
    have h := tick_nat (a.wet i) k s
    rw [Strict.enh_h_map,Strict.enh_h_map] at h
    exact h
  dry := NatIso.ofComponents (fun X => atFace a.dry X s) fun k => tick_nat a.dry k s

def steer {s t} {k : S.edge s t} (h : S.Arrow k) :
    (a.ferry s).Move (a.ferry t) (fun i => arm (x i) h) (arm X h) where
  path := arm a.path h
  wet i z := by
    rw [← Strict.enh_h_map]
    exact arm_nat (a.wet i) z h
  dry z := arm_nat a.dry z h

variable {a b}

def Shift.move {u : ∀ i, x i ⟶ y i} {v : X ⟶ Y}
    (h : a.Shift b u v) (s) :
    (a.ferry s).Move (b.ferry s) (fun i => pass (u i) s) (pass v s) where
  path := pass h.path s
  wet i z := by
    rw [← Strict.enh_h_map]
    exact (h.wet i).nat z s
  dry z := h.dry.nat z s

/-- Compatibility with map-level synchronization. -/
theorem fleet_iff :
    Nonempty (K.Fleet L x X) ↔ K.ViaD L S id (fun i => DMap.mk (x i)) (DMap.mk X) := by
  simp only [ViaD, ExecD, small, Strict.arr, promote, DMap.diag_mk, id_eq]
  constructor
  · rintro ⟨a⟩
    refine ⟨DMap.mk a.path, fun i => ?_, ?_⟩
    · exact DMap.mk_eq.mpr ⟨a.wet i⟩
    · exact DMap.mk_eq.mpr ⟨a.dry⟩
  · rintro ⟨p,w,d⟩
    induction p using DMap.ind with | _ p =>
    simp only [← DMap.mk_comp, DMap.mk_eq] at w d
    exact ⟨⟨p,fun i => (w i).some, d.some⟩⟩

private theorem full_pull
    {A A' : Type} [SmallCategory A] [SmallCategory A']
    {B B' : I → Type} [∀ i, SmallCategory (B i)] [∀ i, SmallCategory (B' i)]
    (p : ∀ i, A ⥤ B i) (q : ∀ i, A' ⥤ B' i)
    (u : A ⥤ A') [u.Full] (v : ∀ i, B i ⥤ B' i) [∀ i, (v i).Faithful]
    (s : ∀ i, p i ⋙ v i ≅ u ⋙ q i)
    (h : ∀ {x y} (f : ∀ i, (q i).obj x ⟶ (q i).obj y), ∃ a, ∀ i, (q i).map a = f i)
    {x y} (f : ∀ i, (p i).obj x ⟶ (p i).obj y) :
    ∃ a, ∀ i, (p i).map a = f i := by
  obtain ⟨k,hk⟩ := h (x := u.obj x) (y := u.obj y)
    (fun i => (s i).inv.app x ≫ (v i).map (f i) ≫ (s i).hom.app y)
  obtain ⟨a,rfl⟩ := u.map_surjective k
  refine ⟨a, fun i => (v i).map_injective ?_⟩
  erw [← Functor.comp_map, ← cancel_mono ((s i).hom.app y), (s i).hom.naturality,
    Functor.comp_map, hk, Iso.hom_inv_id_app_assoc]

omit [∀ i, Stable (D i)] in
private theorem full_look (L : BUP U D) {R : Shape}
    {x y : Diag R (S ⤇ L.pre)}
    (f : ∀ i, (((L.eval i).enh.post S).post R).h.obj x ⟶
      (((L.eval i).enh.post S).post R).h.obj y) :
    ∃ k, ∀ i, (((L.eval i).enh.post S).post R).h.map k = f i := by
  have uc (T : DGCat.{0}) : (uncurry R S T).h.IsEquivalence :=
    let g := (curry R S T).h
    let h₁ : (uncurry R S T).h ⋙ g = 𝟭 _ := by
      unfold g
      rw [← Strict.comp_h,curry_uncurry, Strict.id_h]
    let h₂ : g ⋙ (uncurry R S T).h = 𝟭 _ := by
      unfold g
      rw [← Strict.comp_h,uncurry_curry, Strict.id_h]
    inferInstanceAs ((CategoryTheory.Equivalence.mk _ _ (eqToIso h₁.symm)
      (eqToIso h₂)).functor.IsEquivalence)
  refine full_pull _ (fun i => (L.look i).h) (uncurry R S _).h
    (fun i => (uncurry R S _).h) ?_ L.hom_exists f
  intro i
  unfold look
  rw [Strict.enh_post,Strict.enh_post,Strict.enh_h, ← Strict.comp_h,
    ← Strict.comp_h, uncurry_post]

theorem transmits (a : K.Fleet L x X) (b : K.Fleet L y Y) (k : K.Valid)
    (u : ∀ i, x i ⟶ y i) :
    ∃ v, Nonempty (a.Shift b u v) := by
  obtain ⟨r,hr⟩ := full_look L (x := a.path) (y := b.path)
    (fun i => (a.wet i).hom ≫ ((K.eval i).enh.pre _).h.map (u i) ≫ (b.wet i).inv)
  have := k.verdier.full (S ⤇ L.cat)
  obtain ⟨v,hv⟩ := (K.q.pre (S ⤇ L.cat)).h.map_surjective
    (X := X) (Y := Y)
    (a.dry.inv ≫ ((L.q.post S).post _).h.map r ≫ b.dry.hom)
  refine ⟨v,⟨⟨r,fun i => ?_, ?_⟩⟩⟩
  · unfold Comm
    rw [hr, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · unfold Comm
    rw [hv, Iso.hom_inv_id_assoc]

end Fleet
end OAI.NumberTheory.Langlands.BUP
