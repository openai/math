module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Collapse
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TintPeel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Functor


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Telescope

open SharedCat

variable {C : Type*} [Category* C] [Preadditive C]

def flat (Z : C) : ℕ → C := fun _ => Z

def batch (X : ℕ → CochainComplex C ℤ) : CochainComplex (ℕ → C) ℤ where
  X n j := (X j).X n
  d n m j := (X j).d n m
  shape n m h := funext fun j => (X j).shape n m h
  d_comp_d' _ _ _ _ _ := funext fun j => (X j).d_comp_d ..

def batchMap {X Y : ℕ → CochainComplex C ℤ} (f : ∀ j, X j ⟶ Y j) :
    batch X ⟶ batch Y where
  f n j := (f j).f n
  comm' n m _ := funext fun j => (f j).comm n m

def steady (X : CochainComplex C ℤ) : CochainComplex (ℕ → C) ℤ :=
  batch fun _ => X

def start (z : ℤ) (S : CochainComplex C ℤ) : Palette flat (steady S) where
  app n Z := {
    carrier := {f | (∀ j, f j = f 0) ∧ (¬ z ≤ n → f = 0)}
    zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
    neg_mem' := fun hf =>
      ⟨fun j => congrArg Neg.neg (hf.1 j),fun h => by simp [hf.2 h]⟩
    add_mem' := fun hf hg =>
      ⟨fun j => congrArg₂ (· + ·) (hf.1 j) (hg.1 j), fun h => by simp [hf.2 h,hg.2 h]⟩
  }

def finish (m : Meter C) [m.Lawful] (D : ℕ → ℝ) (S : CochainComplex C ℤ) :
    Palette flat (steady S) where
  app n Z := {
    carrier := {f | m.Sparse D id (X := fun _ => S.X n) (S := Z) f}
    zero_mem' := Meter.Sparse.zero
    neg_mem' := fun hf => Meter.Sparse.neg hf
    add_mem' := fun hf hg => Meter.Sparse.add hf hg
  }

variable {S T : CochainComplex C ℤ} {z k n : ℤ}

lemma good_start {Y : ℕ → C} {y : Color flat Y}
    {f : (steady S).X n ⟶ Y}
    (h : z ≤ n → ∀ (Z : C) (g : Z ⟶ S.X n), (fun j => g ≫ f j) ∈ y Z) :
    Color.Good ((start z S).app n) y f := by
  intro Z g hg
  by_cases hn : z ≤ n
  · convert! h hn Z (g 0) using 1
    exact funext fun j => congrArg (· ≫ f j) (hg.1 j)
  · rw [hg.2 hn, zero_comp]
    exact AddSubgroup.zero_mem _

lemma sparse_finish {m : Meter C} [m.Lawful] {D : ℕ → ℝ} {l : ℤ}
    {f : (steady S).X n ⟶ (steady T).X l}
    (h : Color.Good ((start z S).app n) ((finish m D T).app l) f)
    (hn : z ≤ n) :
    m.Sparse D id (X := fun _ => T.X l) (S := S.X n) f := by
  have hp : 𝟙 (flat (S.X n)) ∈ (start z S).app n (S.X n) :=
    ⟨fun _ => rfl,fun h => (h hn).elim⟩
  have q := h hp
  erw [Category.id_comp] at q
  exact q

/-- Batch of joins. -/
structure Hub (S T : CochainComplex C ℤ) where
  X : ℕ → CochainComplex C ℤ
  src : ∀ j, X j ⟶ S
  tgt : ∀ j, X j ⟶ T
  pal : Palette flat (batch X)

namespace Hub

variable {m : Meter C} [m.Lawful] {D : ℕ → ℝ}
variable (A B : Hub S T)

def p : batch A.X ⟶ steady S := batchMap A.src

def q : batch A.X ⟶ steady T := batchMap A.tgt

structure Solved (m : Meter C) [m.Lawful] (D : ℕ → ℝ) (z k : ℤ) : Prop where
  source : Peels k A.pal (start z S) A.pal A.p A.p (𝟙 _) (𝟙 _)
  target : (PMor.ofHom k A.q).Good A.pal (finish m D T)

structure Slide (σ : ℕ → ℕ) where
  g : ∀ j, A.X (σ j) ⟶ B.X j
  src (j) : g j ≫ B.src j = A.src (σ j)
  tgt (j) : g j ≫ B.tgt j = A.tgt (σ j)
  carry {Z : C} {i} (f : flat Z ⟶ (batch A.X).X i) : f ∈ A.pal.app i Z →
    (fun j => f (σ j) ≫ (g j).f i) ∈ B.pal.app i Z

section peeling

variable {X Y : CochainComplex (ℕ → C) ℤ}
variable {x : Palette flat X} {y : Palette flat Y}

lemma source_move {p : X ⟶ Y} (h : Peels k x y x p p (𝟙 _) (𝟙 _))
    (a : X ≅ batch A.X) (b : Y ≅ steady S)
    (e : a.hom ≫ A.p = p ≫ b.hom)
    (ha : ∀ n, Color.Strict (x.app n) (A.pal.app n) (a.hom.f n))
    (hb : (PMor.ofHom k b.inv).Good (start z S) y) :
    Peels k A.pal (start z S) A.pal A.p A.p (𝟙 _) (𝟙 _) := by
  obtain ⟨l,g,t,d⟩ := h
  have ah : (PMor.ofHom k a.hom).Good x A.pal := .ofHom fun _ => (ha _).good
  have ai : (PMor.ofHom k a.inv).Good A.pal x := by
    refine .ofHom fun n => (ha n).cancel ?_
    rw [← HomologicalComplex.comp_f, a.inv_hom_id, HomologicalComplex.id_f]
    exact Color.Good.id
  refine ⟨_,hb.comp (g.comp ah),?_,?_⟩
  · have e' : A.p ≫ b.inv = a.inv ≫ p := by
      rw [← cancel_epi a.hom, ← Category.assoc, e]
      simp
    rw [← PMor.comp_assoc,← PMor.ofHom_comp,e', ← a.inv_hom_id]
    simpa only [PMor.ofHom_comp,PMor.comp_assoc,PMor.id_comp] using (t.post ah).pre ai
  · simp only [PMor.comp_assoc]
    rw [← PMor.ofHom_comp,e,PMor.ofHom_comp, ← PMor.comp_assoc l,d,PMor.id_comp,
      ← PMor.ofHom_comp,b.inv_hom_id]

end peeling

variable {A B}

/-- Sliding the lifted transfers to the same apex. -/
private lemma slide_compare {σ : ℕ → ℕ}
    (s : Slide A B σ)
    (l : PMor k (steady S) (batch A.X)) (t : PMor k (steady S) (batch B.X))
    (hl : l.Good (start z S) A.pal)
    (hp : l.comp (PMor.ofHom k A.p) = PMor.ofHom k (𝟙 _))
    (ht : PMor.Same B.pal B.pal ((PMor.ofHom k B.p).comp t) (PMor.ofHom k (𝟙 _)))
    (hq : (PMor.ofHom k B.q).Good B.pal (finish m D T)) :
    PMor.Same (start z S) (finish m D T) (t.comp (PMor.ofHom k B.q))
      ((l.comp (PMor.ofHom k A.q)).map (Pi.comap _ σ)) := by
  let u : PMor k (steady S) (batch B.X) :=
    (l.map (Pi.comap _ σ)).comp (PMor.ofHom k (batchMap s.g))
  have uf (n j) : u.f n j = l.f n (σ j) ≫ (s.g j).f n := by
    unfold u
    erw [PMor.comp_f, PMor.ofHom_f]
    rfl
  have gu : u.Good (start z S) B.pal := by
    refine fun n => good_start fun hn Z f => ?_
    have a : (fun _ => f) ∈ (start z S).app n Z :=
      ⟨fun _ => rfl,fun h => (h hn).elim⟩
    convert! s.carry _ (hl n a) using 1
    funext j
    erw [uf, ← Category.assoc]; rfl
  have p : u.comp (PMor.ofHom k B.p) = PMor.ofHom k (𝟙 _) := by
    refine PMor.f_ext fun n => ?_
    rw [PMor.comp_f, PMor.ofHom_f]
    have h := congrArg (·.f n) hp
    rw [PMor.comp_f, PMor.ofHom_f] at h
    funext j
    rw [Pi.comp_apply, uf]
    change (_ ≫ _) ≫ (B.src j).f n = _
    erw [Category.assoc,← HomologicalComplex.comp_f,s.src]
    exact congrFun h (σ j)
  have q : u.comp (PMor.ofHom k B.q) =
      (l.comp (PMor.ofHom k A.q)).map (Pi.comap _ σ) := by
    refine PMor.f_ext fun n => ?_
    erw [PMor.comp_f, PMor.ofHom_f, PMor.map_f, PMor.comp_f l, PMor.ofHom_f]
    funext j
    rw [Pi.comp_apply, uf]
    change (_ ≫ _) ≫ (B.tgt j).f n = _
    erw [Category.assoc,← HomologicalComplex.comp_f,s.tgt]
    rfl
  erw [← q]
  have h := ht.pre gu
  rw [← PMor.comp_assoc,p,PMor.id_comp,PMor.comp_id] at h
  exact h.post hq

lemma series
    (rate : ∃ d Δ : ℝ, 0 ≤ d ∧ 0 < Δ ∧ D = fun j : ℕ => d + Δ * j)
    (hA : A.Solved m D z k) (hB : B.Solved m D z k)
    (s : A.Slide B id) (s' : A.Slide B Nat.succ) :
    ∃ G : Series m z k S T,
      (HPartial.of k).map (A.src 0) ≫ (G.f 0).classOf = (HPartial.of k).map (A.tgt 0) := by
  obtain ⟨l,hl,H,hp⟩ := hA.source
  obtain ⟨t,-,ht,-⟩ := hB.source
  let f := l.comp (PMor.ofHom k A.q)
  have gf : f.Good (start z S) (finish m D T) := hl.comp hA.target
  obtain ⟨u,gu⟩ : PMor.Same (start z S) (finish m D T) f (f.map (Pi.comap _ Nat.succ)) :=
    (slide_compare s _ _ hl hp ht hB.target).symm.trans
      (slide_compare s' _ _ hl hp ht hB.target)
  refine ⟨{
    D := D
    rate := rate
    f := fun j => f.map (Pi.eval _ j)
    g := fun _ _ p => u.h.v _ _ p
    eqn := fun _ _ _ p q ha j => congrFun (u.comm _ _ _ p q ha) j
    high := fun a ha => sparse_finish (gf a) ha
    high_g := fun _ _ p ha => sparse_finish (gu _ _ p) ha }, ?_⟩
  have e : ((PMor.ofHom k A.p).comp f).classOf = (PMor.ofHom k A.q).classOf := by
    simpa only [f,PMor.comp_assoc,PMor.id_comp] using (H.post hA.target).class_eq
  have w := PMor.class_map_eq (Pi.eval _ 0) e
  rw [PMor.map_comp,PMor.map_ofHom,PMor.map_ofHom] at w
  exact w

end Hub


-- Localized helper (avoid ambient instance changes).
theorem piBip [HasFiniteBiproducts C] : HasFiniteBiproducts (ℕ → C) := by
  let : HasFiniteProducts (ℕ → C) := ⟨fun _ => by infer_instance⟩
  exact HasFiniteBiproducts.of_hasFiniteProducts

def batchIso {X Y : ℕ → CochainComplex C ℤ} (f : ∀ j, X j ≅ Y j) :
    batch X ≅ batch Y where
  hom := batchMap fun j => (f j).hom
  inv := batchMap fun j => (f j).inv
  hom_inv_id := HomologicalComplex.hom_ext _ _ fun n =>
    funext fun j => congrArg (·.f n) (f j).hom_inv_id
  inv_hom_id := HomologicalComplex.hom_ext _ _ fun n =>
    funext fun j => congrArg (·.f n) (f j).inv_hom_id

def bus {I : Type} [Category* I] (X : ℕ → (I ⥤ C)) : I ⥤ (ℕ → C) :=
  Functor.pi' X

namespace Batch

open HomologicalComplex

variable {I J : Type} [Preorder I] [Preorder J]
  (c : Cell I) [c.HasCochain C] {d : Cell J} [d.HasCochain C]
  (X : ℕ → (I ⥤ C))

def total : CochainComplex (ℕ → C) ℤ :=
  batch (fun j => c.cochain (X j))

def π (n i) : (total c X).X n ⟶ (bus X).obj i :=
  fun j => c.π (X j) n i

def accord : c.cochain (bus X) ≅ total c X :=
  batchIso fun j => c.cochainIso (Pi.eval _ j) (bus X)

lemma accord_π (n i) : (accord c X).hom.f n ≫ π c X n i = c.π (bus X) n i :=
  funext fun j => c.cochainIso_hom_π (Pi.eval _ j) (bus X) n i

variable {X}

def palette (x : Tint flat (bus X)) : Palette flat (total c X) where
  app n := Color.induced (π c X n) x.app

lemma strict (x : Tint flat (bus X)) (n) :
    Color.Strict ((c.palette x).app n) ((palette c x).app n) ((accord c X).hom.f n) := by
  intro Z f
  change (∀ i, (_ ≫ _) ≫ π c X n i ∈ _) ↔ _
  simp only [Category.assoc,accord_π]
  rfl

variable {Y : I ⥤ C}

/-- Align an essentially constant batch with a steady complex. -/
def fix (e : ∀ j, X j ≅ Y) : c.cochain (bus X) ≅ steady (c.cochain Y) :=
  accord c X ≪≫ batchIso (fun j => c.cochainFunctor.mapIso (e j))

private lemma fix_π (e : ∀ j, X j ≅ Y) (n j i) :
    (fix c e).hom.f n j ≫ c.π Y n i =
      c.π (bus X) n i j ≫ (e j).hom.app i := by
  change ((accord c X).hom.f n j ≫ (c.cochainMap (e j).hom).f n) ≫ _ = _
  erw [Category.assoc, c.cochainMap_π, ← Category.assoc]
  exact congrArg (· ≫ (e j).hom.app i) (congrFun (accord_π c X n i) j)

private lemma fix_inv_π (e : ∀ j, X j ≅ Y) (n j i) :
    (fix c e).inv.f n j ≫ c.π (bus X) n i j =
      c.π Y n i ≫ (e j).inv.app i := by
  erw [← cancel_mono ((e j).hom.app i),Category.assoc, ← fix_π,
    ← Category.assoc,Category.assoc (c.π ..)]
  have a := congrFun (congrArg (·.f n) (fix c e).inv_hom_id) j
  simp only [comp_f,id_f,Pi.comp_apply,Pi.id_apply] at a
  erw [a,Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]

lemma start_fix (x : Tint flat (bus X)) (e : ∀ j, X j ≅ Y)
    (h : ∀ i, z ≤ c.deg i → ∀ (Z : C) (f : Z ⟶ Y.obj i),
      (fun j => f ≫ (e j).inv.app i) ∈ x.app i Z) :
    (PMor.ofHom k (fix c e).inv).Good (start z _) (c.palette x) := by
  refine PMor.Good.ofHom fun n => good_start fun hn Z g i => ?_
  by_cases hi : c.deg i = n
  · convert! h i (hi.symm ▸ hn) Z (g ≫ c.π Y n i) using 1
    funext j
    erw [Pi.comp_apply,Category.assoc,fix_inv_π,Category.assoc]
  · rw [c.π_zero _ hi,comp_zero]
    exact AddSubgroup.zero_mem _

variable {c} {W : ℕ → J ⥤ C}

lemma commute (p : Cell.FaceMap c d) (e : ∀ j, p.functor ⋙ W j ≅ Y) :
    (accord d W).hom ≫ batchMap (Y := fun _ => c.cochain Y)
      (fun j => p.resWith (X := W j) (e j).hom) =
    p.res (bus W) ≫ (fix c e).hom := by
  refine hom_ext _ _ fun n => funext fun j => ?_
  apply c.π_ext
  intro i _
  simp only [comp_f,Pi.comp_apply]
  change (_ ≫ (p.resWith (X := W j) (e j).hom).f n) ≫ _ = _
  erw [Category.assoc, p.resWith_π,Category.assoc ((p.res (bus W)).f n j),fix_π,
    ← Category.assoc,← Category.assoc ((p.res (bus W)).f n j)]
  exact congrArg (· ≫ (e j).hom.app i) ((congrFun (accord_π d W n (p i)) j).trans
    (congrFun (p.res_π (bus W) n i) j).symm)

variable {m : Meter C} [m.Lawful] {D : ℕ → ℝ}

private lemma sparse_project [Finite I] {Z : C} (f : ℕ → (Z ⟶ (c.cochain Y).X n))
    (h : ∀ i, m.Sparse D id (fun j => f j ≫ c.π Y n i)) :
    m.Sparse D id f := by
  let := Fintype.ofFinite I
  let g i j := f j ≫ c.π Y n i ≫ c.ι Y n i
  have hg : m.Sparse D id (∑ i, g i) :=
    Finset.sum_induction _ _ (fun _ _ => Meter.Sparse.add) Meter.Sparse.zero
      (fun i _ => ((h i).post (.const _ (c.ι Y n i))).congr fun j => Category.assoc ..)
  refine hg.congr fun j => ?_
  simp only [g, Finset.sum_apply,← Preadditive.comp_sum,c.sum_π_ι,Category.comp_id]

lemma exit [Finite I] (p : Cell.FaceMap c d) (w : Tint flat (bus W))
    (e : ∀ j, p.functor ⋙ W j ⟶ Y)
    (h : ∀ i Z (f : flat Z ⟶ (bus W).obj (p i)), f ∈ w.app (p i) Z →
      m.Sparse D id (S := Z) (fun j => f j ≫ (e j).app i)) :
    (PMor.ofHom k (batchMap (Y := fun _ => c.cochain Y)
      (fun j => p.resWith (X := W j) (e j)))).Good (palette d w) (finish m D _) := by
  refine PMor.Good.ofHom fun n Z f hf => sparse_project _ fun i =>
    (h i Z _ (hf (p i))).congr fun j => ?_
  erw [Pi.comp_apply,Pi.comp_apply,Category.assoc,Category.assoc]
  exact congrArg (f j ≫ ·) (p.resWith_π ..).symm

end Batch
end BSD.P3.Telescope

end OAI.NumberTheory.BirchSwinnertonDyer
