module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat

/-- A finite zigzag. -/
structure Rail (n : ℕ) (C : Type*) [Category* C] where
  piece : Fin (n+1) → C
  overlap : Fin n → C
  left (i : Fin n) : piece i.castSucc ⟶ overlap i
  right (i : Fin n) : piece i.succ ⟶ overlap i

namespace Rail

variable {C D : Type*} [Category* C] [Category* D]
variable {n : ℕ} {r s : Rail n C} {T K : C}

def const (n : ℕ) (T : C) : Rail n C where
  piece _ := T
  overlap _ := T
  left _ := 𝟙 _
  right _ := 𝟙 _

@[ext]
structure Hom (r s : Rail n C) where
  piece i : r.piece i ⟶ s.piece i
  overlap i : r.overlap i ⟶ s.overlap i
  left i : r.left i ≫ overlap i = piece i.castSucc ≫ s.left i
  right i : r.right i ≫ overlap i = piece i.succ ≫ s.right i

attribute [reassoc] Hom.left Hom.right

instance : Category (Rail n C) where
  Hom := Hom
  id _ :=
    { piece := fun _ => 𝟙 _
      overlap := fun _ => 𝟙 _
      left := by simp
      right := by simp }
  comp f g :=
    { piece := fun i => f.piece i ≫ g.piece i
      overlap := fun i => f.overlap i ≫ g.overlap i
      left := fun i => by rw [f.left_assoc, g.left, Category.assoc]
      right := fun i => by rw [f.right_assoc, g.right, Category.assoc] }
  id_comp _ := Hom.ext (by simp) (by simp)
  comp_id _ := Hom.ext (by simp) (by simp)
  assoc _ _ _ := Hom.ext (by simp) (by simp)


def post (r : Rail n C) (F : C ⥤ D) : Rail n D where
  piece i := F.obj (r.piece i)
  overlap i := F.obj (r.overlap i)
  left i := F.map (r.left i)
  right i := F.map (r.right i)

def Hom.post (f : r ⟶ s) (F : C ⥤ D) : r.post F ⟶ s.post F where
  piece i := F.map (f.piece i)
  overlap i := F.map (f.overlap i)
  left i := (F.map_comp ..).symm.trans ((congrArg F.map (f.left i)).trans (F.map_comp ..))
  right i := (F.map_comp ..).symm.trans ((congrArg F.map (f.right i)).trans (F.map_comp ..))

def change (r : Rail n C) {F G : C ⥤ D} (η : F ⟶ G) : r.post F ⟶ r.post G where
  piece _ := η.app _
  overlap _ := η.app _
  left _ := η.naturality _
  right _ := η.naturality _

@[ext]
structure Legs (r : Rail n C) (K : C) where
  π (i : Fin (n+1)) : K ⟶ r.piece i
  eq (i : Fin n) : π i.castSucc ≫ r.left i = π i.succ ≫ r.right i

attribute [reassoc] Legs.eq

def Legs.pre (d : r.Legs K) (f : T ⟶ K) : r.Legs T where
  π i := f ≫ d.π i
  eq i := by rw [Category.assoc, d.eq, Category.assoc]

def Legs.map (d : r.Legs K) (f : r ⟶ s) : s.Legs K where
  π i := d.π i ≫ f.piece i
  eq i := by rw [Category.assoc, ← f.left, d.eq_assoc, f.right, Category.assoc]

def Legs.post (d : r.Legs K) (F : C ⥤ D) : (r.post F).Legs (F.obj K) where
  π i := F.map (d.π i)
  eq i := (F.map_comp ..).symm.trans ((congrArg F.map (d.eq i)).trans (F.map_comp ..))

def Legs.const (n : ℕ) (T : C) : (Rail.const n T).Legs T where
  π _ := 𝟙 _
  eq _ := rfl

/-- The equalizer property (limiting legs). -/
structure Core (d : r.Legs K) : Prop where
  hom_ext {T : C} {f g : T ⟶ K} (e : ∀ i, f ≫ d.π i = g ≫ d.π i) : f = g
  lift_exists {T : C} (c : r.Legs T) : ∃ f : T ⟶ K, ∀ i, f ≫ d.π i = c.π i

namespace Core

variable {d : r.Legs K}

def lift (h : Core d) (c : r.Legs T) : T ⟶ K :=
  (h.lift_exists c).choose

@[reassoc]
lemma lift_π (h : Core d) (c : r.Legs T) (i) :
    h.lift c ≫ d.π i = c.π i :=
  (h.lift_exists c).choose_spec i

lemma const (n : ℕ) (T : C) : Core (Legs.const n T) where
  hom_ext e := (cancel_mono (𝟙 T)).mp (e 0)
  lift_exists c := ⟨c.π 0, fun i => by
    induction i using Fin.induction with
    | zero => exact Category.comp_id _
    | succ i ih =>
      have e := c.eq i
      change _ ≫ 𝟙 _ = _ ≫ 𝟙 _ at e
      rw [Category.comp_id, Category.comp_id] at e
      exact ih.trans e⟩

end Core

section diagram

variable {I : Type*} [Category* I]

def app (r : Rail n (I ⥤ C)) (i : I) : Rail n C := r.post ((evaluation ..).obj i)

def appMap (r : Rail n (I ⥤ C)) {i j : I} (f : i ⟶ j) :
    r.app i ⟶ r.app j :=
  r.change ((evaluation ..).map f)

variable {r : Rail n (I ⥤ C)} {K : I ⥤ C}

def Legs.app (d : r.Legs K) (i) : (r.app i).Legs (K.obj i) := d.post ((evaluation ..).obj i)

lemma Core.of_app {d : r.Legs K} (h : ∀ i, Core (d.app i)) : Core d where
  hom_ext e := NatTrans.ext (funext fun i =>
    (h i).hom_ext (fun k => congrArg (fun z => z.app i) (e k)))
  lift_exists {T} c := by
    choose g hg using fun i => (h i).lift_exists (c.app i)
    change ∀ i k, g i ≫ (d.π k).app i = (c.π k).app i at hg
    refine ⟨⟨g,fun {i j} f => ?_⟩,fun k => NatTrans.ext (funext fun i => hg i k)⟩
    refine (h j).hom_ext (fun k => ?_)
    change _ ≫ (d.π k).app j = _ ≫ (d.π k).app j
    rw [Category.assoc,hg,Category.assoc,NatTrans.naturality]
    rw [(d.π k).naturality, ← Category.assoc, hg]

end diagram

end Rail
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
