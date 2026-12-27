module

public import Mathlib.Algebra.Exact.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Inlet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.PlotShows

/-!
# Kernel in split form
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log

open CategoryTheory Limits

variable {C E : Type*} [Category* C] [Preadditive C] [Category* E] [Preadditive E]
  {A A' B B' : C}

/-- A split kernel for a map `d`; also split onto the image. -/
structure SplitK (d : A ⟶ B) where
  X : C
  i : X ⟶ A
  p : A ⟶ X
  s : B ⟶ A
  ip : i ≫ p = 𝟙 X
  zero : i ≫ d = 0
  proj : p ≫ i = 𝟙 A - d ≫ s

namespace SplitK

attribute [reassoc] ip zero

variable {d : A ⟶ B} {d' : A' ⟶ B'} (k : SplitK d) (k' : SplitK d')

@[reassoc]
lemma factor {Y : C} {f : Y ⟶ A} (h : f ≫ d = 0) :
    f ≫ k.p ≫ k.i = f := by
  rw [proj,Preadditive.comp_sub,Category.comp_id,← Category.assoc,h,zero_comp,sub_zero]

instance : Mono k.i := ⟨fun _ _ e => by simpa [Category.assoc,ip] using e =≫ k.p⟩

def map (F : C ⥤ E) [F.Additive] : SplitK (F.map d) where
  X := F.obj k.X
  i := F.map k.i
  p := F.map k.p
  s := F.map k.s
  ip := by rw [← F.map_comp,ip,F.map_id]
  zero := by rw [← F.map_comp,zero,F.map_zero]
  proj := by rw [← F.map_comp, proj,F.map_sub,F.map_id,F.map_comp]


/-- Restrict an arrow on ambient spaces. -/
def restrict (f : A ⟶ A') : k.X ⟶ k'.X := k.i ≫ f ≫ k'.p

/-- Compatibility on both inclusion and projection when arrow commutes
both with outgoing maps and splittings. -/
lemma respects {f : A ⟶ A'} {g : B ⟶ B'} (hd : f ≫ d' = d ≫ g)
    (hs : g ≫ k'.s = k.s ≫ f) :
    k.restrict k' f ≫ k'.i = k.i ≫ f ∧
    k.p ≫ k.restrict k' f = f ≫ k'.p := by
  have e : k.restrict k' f ≫ k'.i = k.i ≫ f := by
    simpa only [restrict,Category.assoc] using k'.factor (f := k.i ≫ f)
      (by rw [Category.assoc,hd,k.zero_assoc,zero_comp])
  refine ⟨e, ?_⟩
  rw [← cancel_mono k'.i, Category.assoc, e, Category.assoc,
      ← Category.assoc k.p, proj, proj, Preadditive.sub_comp,Preadditive.comp_sub,
      Category.id_comp, Category.comp_id, Category.assoc, ← hs, ← Category.assoc f, hd,
      Category.assoc]

lemma restrict_sec {f : A ⟶ A'} (h : k.p ≫ k.restrict k' f = f ≫ k'.p)
    {s : A' ⟶ A} (hs : s ≫ f = 𝟙 A') :
    k'.restrict k s ≫ k.restrict k' f = 𝟙 _ := by
  rw [restrict,Category.assoc,Category.assoc,h,← Category.assoc s,hs,Category.id_comp,ip]


/-! ## Coordinates on kernels -/

section

variable {K : Type*} [Field K] {S : C} {t : Timbre K S}
  {V Y Z : Type*} [AddCommGroup V] [AddCommGroup Y] [AddCommGroup Z]
  [Module K V] [Module K Y] [Module K Z]

def inlet (G : Inlet t Y A) (u : V →ₗ[K] Y) : Inlet t V k.X :=
  (G.pre u).comp k.p

@[reassoc]
lemma inlet_i {G : Inlet t Y A} {H : Inlet t Z B}
    {w : Y →ₗ[K] Z} (hw : ∀ y, G.col y ≫ d = H.col (w y))
    {u : V →ₗ[K] Y} (hz : ∀ x, w (u x) = 0)
    (x) : (k.inlet G u).col x ≫ k.i = G.col (u x) := by
  change (G.col (u x) ≫ k.p) ≫ _ = _
  rw [Category.assoc]
  exact k.factor (by rw [hw,hz,map_zero])

end

theorem coordinates {K : Type*} [Field K] {S : C}
    {I : Type*} {t : I → Timbre K S}
    {V Y Z : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
    [∀ i, Module K (V i)] [∀ i, Module K (Y i)] [∀ i, Module K (Z i)]
    {F : ∀ i, Inlet (t i) (V i) k.X}
    {G : ∀ i, Inlet (t i) (Y i) A}
    {H : ∀ i, Inlet (t i) (Z i) B}

    (g : Inlet.Free G) (s : Inlet.Spans G) (h : Inlet.Free H)
    (u : ∀ i, V i →ₗ[K] Y i) (w : ∀ i, Y i →ₗ[K] Z i)
    (hu : ∀ i x, (F i).col x ≫ k.i = (G i).col (u i x))
    (hw : ∀ i y, (G i).col y ≫ d = (H i).col (w i y))
    (inj : ∀ i, Function.Injective (u i))
    (ex : ∀ i, Function.Exact (u i) (w i)) :
    Inlet.Free F ∧ Inlet.Spans F :=
  ⟨g.restrict _ _ hu inj,
   s.restrict _ _ hu h k.p k.ip d k.zero _ hw (fun i x => (ex i x).mp)⟩

/-! ## Raw construction -/

variable {R : Type*} [Ring R]

def raw {Y Z : Raw R} (d : Y ⟶ Z) (s : Z ⟶ Y) (h : d ≫ s ≫ d = d) : SplitK d := by
  let e : Y ⟶ Y := 𝟙 Y - d ≫ s
  have z : e ≫ d = 0 := by
    rw [show e = _ - _ from rfl,Preadditive.sub_comp, Category.id_comp,
      Category.assoc,h,sub_self]
  have m : e ≫ e = e := by
    change e ≫ (_ - _) = e
    rw [Preadditive.comp_sub, ← Category.assoc,z,zero_comp, sub_zero,Category.comp_id]
  have mm : e.matrix * e.matrix = e.matrix := congrArg Proj.Hom.matrix m
  have mz := congrArg Proj.Hom.matrix z
  exact ⟨Raw.mk _ _ mm, Raw.hom _ mm e.left_matrix, Raw.hom _ e.right_matrix mm,
    s, Proj.Hom.ext_matrix mm, Proj.Hom.ext_matrix mz, Proj.Hom.ext_matrix mm⟩



variable {I : Type} (L : Plot R) (b : Budget I) (S : I → Subring R)
    {Y Z : I → Raw R} {f : ∀ j, Y j ⟶ Z j}

structure Shown (K : ∀ j, SplitK (f j)) : Prop where
  obj : L.ShowsObj b S (fun j => (K j).X)
  i : L.Shows b S (fun j => (K j).i)
  p : L.Shows b S (fun j => (K j).p)
  s : L.Shows b S (fun j => (K j).s)

variable {L b S}

theorem shown_raw {s : ∀ j, Z j ⟶ Y j}
    (y : L.ShowsObj b S Y) (hf : L.Shows b S f) (hs : L.Shows b S s)
    (h : ∀ j, f j ≫ s j ≫ f j = f j) :
    Shown L b S (fun j => raw _ _ (h j)) := by
  have a := y.id.sub (hf.comp hs)
  exact ⟨⟨a.over,a.good⟩,⟨a.over,a.good⟩,⟨a.over,a.good⟩,hs⟩

end SplitK
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
