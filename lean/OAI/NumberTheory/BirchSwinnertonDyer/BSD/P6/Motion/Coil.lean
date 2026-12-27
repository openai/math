module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.EdgeKit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bimod.Subquotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.FMat.FMatAdditive

/-! Generators for mask bimodules. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion

open CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol FMat

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C} {I D : Type} {A : Base W I} {X Y Z : A.FCat D}

/-- A formal representative B (mask) C. -/
structure Rod (X Y : A.FCat D) where
  s : I → Log.Shape
  hs : A.Static s
  f : X ⟶ A.staticObj D hs
  g : A.staticObj D hs ⟶ Y

namespace Rod

def pre (f : X ⟶ Y) (a : Rod Y Z) : Rod X Z := ⟨_,a.hs,f ≫ a.f,a.g⟩
def post (a : Rod X Y) (g : Y ⟶ Z) : Rod X Z := ⟨_,a.hs,a.f,a.g ≫ g⟩

def mask {s} (hs : A.Static s) : Rod (A.staticObj D hs) (A.staticObj D hs) :=
  ⟨_,hs,𝟙 _,𝟙 _⟩

def add (a b : Rod X Y) : Rod X Y :=
  ⟨_,a.hs.add b.hs,lift a.f b.f,desc a.g b.g⟩

end Rod

variable {s z : I → Log.Shape}

def IsShaft {hs : A.Static s} {hz : A.Static z}
    (f : A.staticObj D hs ⟶ A.staticObj D hz) : Prop :=
  ∀ i (x : z i) (y : s i), ∃ c : ℝ, ∀ d, f.mat (i,d) x y = algebraMap ℝ (End W) c

lemma isShaft_insert (hs : A.Static s) (hz : A.Static z) (f : ∀ i, s i → z i) :
    IsShaft (insert (A.staticObj D hs) (A.staticObj D hz) (fun p => f p.1)) := by
  intro i x y
  refine ⟨if f i y = x then 1 else 0, fun d => ?_⟩
  simp [FMat.insert]

/-- A mask on a bimodule. -/
structure Coil (D : Type) (A : Base W I) where
  bm : Bimod.{v} (A.FCat D)
  gen {s : I → Log.Shape} (hs : A.Static s) :
    bm.Hom (A.staticObj D hs) (A.staticObj D hs)
  shaft {s z : I → Log.Shape} (hs : A.Static s) (hz : A.Static z)
    (f : A.staticObj D hs ⟶ A.staticObj D hz) :
    IsShaft f → bm.Equivar f (gen hs) (gen hz)

namespace Coil

variable (c : Coil D A)

def run (a : Rod X Y) : c.bm.Hom X Y :=
  c.bm.post (c.bm.pre a.f (c.gen a.hs)) a.g

@[simp] lemma run_mask (hs : A.Static s) : c.run (.mask hs) = c.gen hs := by
  simp [run,Rod.mask]

@[simp] lemma run_pre (f : X ⟶ Y) (a : Rod Y Z) :
    c.run (.pre f a) = c.bm.pre f (c.run a) := by simp [run,Rod.pre]

@[simp] lemma run_post (a : Rod X Y) (g : Y ⟶ Z) :
    c.run (.post a g) = c.bm.post (c.run a) g := by simp [run,Rod.post]

lemma inl_gen (hs : A.Static s) (hz : A.Static z) :
    c.bm.pre (inl (A.staticObj D hs) (A.staticObj D hz)) (c.gen (hs.add hz)) =
      c.bm.post (c.gen hs) (inl (A.staticObj D hs) (A.staticObj D hz)) :=
  (c.shaft _ _ _ (isShaft_insert hs (hs.add hz) (fun _ => Sum.inl))).symm

lemma inr_gen (hs : A.Static s) (hz : A.Static z) :
    c.bm.pre (inr (A.staticObj D hs) (A.staticObj D hz)) (c.gen (hs.add hz)) =
      c.bm.post (c.gen hz) (inr (A.staticObj D hs) (A.staticObj D hz)) :=
  (c.shaft _ _ _ (isShaft_insert hz (hs.add hz) (fun _ => Sum.inr))).symm

lemma run_add (a b : Rod X Y) : c.run (.add a b) = c.run a + c.run b := by
  unfold run
  dsimp only [Rod.add, lift]
  rw [Bimod.add_pre, Bimod.comp_pre, Bimod.comp_pre, c.inl_gen, c.inr_gen]
  simp

def Generates : Prop :=
  ∀ ⦃X Y : A.FCat D⦄, Function.Surjective (c.run (X := X) (Y := Y))

@[instance_reducible]
def image : c.bm.Sub where
  group X Y := {
    carrier := Set.range c.run
    zero_mem' := ⟨⟨_,ScaledMSize.const 1,0,0⟩, by simp [run]⟩
    add_mem' := by
      rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨_,c.run_add a b⟩
    neg_mem' := by
      rintro _ ⟨a,rfl⟩
      exact ⟨.pre (-𝟙 _) a, by simp⟩
  }
  pre := by rintro _ _ _ _ ⟨a,rfl⟩ f; exact ⟨_,c.run_pre f a⟩
  post := by rintro _ _ _ _ ⟨a,rfl⟩ g; exact ⟨_,c.run_post a g⟩

/-- Restrict to the span of mask operations. -/
@[instance_reducible]
def span : Coil D A where
  bm := c.image.bimod
  gen hs := ⟨_,_,c.run_mask hs⟩
  shaft _ _ f h := Subtype.ext (c.shaft _ _ f h)

@[simp] lemma span_run (a : Rod X Y) : (c.span.run a).val = c.run a := rfl

lemma generates : c.span.Generates := by
  rintro X Y ⟨_,a,rfl⟩
  exact ⟨a,rfl⟩

end Coil

/-- Edge maps preserving precomposition also preserve addition (combine
the maps to be added side by side, then precompose by the diagonal). -/
lemma add_of_pre {L : Type*} [Category L] [Preadditive L]
    {M : Bimod (A.FCat D)} {N : Bimod L} (F : A.FCat D ⥤ L) [F.Additive]
    {Q : L} (e : ∀ {X}, M.Hom X Y → N.Hom (F.obj X) Q)
    (h : ∀ {X Z} (f : X ⟶ Z) (a : M.Hom Z Y), e (M.pre f a) = N.pre (F.map f) (e a))
    (a b : M.Hom X Y) : e (a+b) = e a + e b := by
  have hh (f g : X ⟶ plus X X) (a : M.Hom (plus X X) Y) :
      e (M.pre f a + M.pre g a) = e (M.pre f a) + e (M.pre g a) := by
    rw [← M.add_pre,h,h,h, F.map_add, N.add_pre]
  simpa [inl_descEdge, inr_descEdge] using hh (inl X X) (inr X X) (descEdge M a b)

variable {J : Type} {B : Base W J} {r : J → I}

abbrev Base.Change.F (h : A.Change r B) (D : Type) := (h.reindex D).fmat

def Rod.pull (h : A.Change r B) (a : Rod X Y) :
    Rod ((h.F D).obj X) ((h.F D).obj Y) :=
  ⟨_,h.static a.hs,(h.F D).map a.f,(h.F D).map a.g⟩

namespace Coil

lemma pull_exists (c : Coil D A) (d : Coil D B) (h : A.Change r B) (g : c.Generates)
    (ok : ∀ {X Y} (a b : Rod X Y), c.run a = c.run b → d.run (a.pull h) = d.run (b.pull h)) :
    ∃ m : Bimod.Map c.bm d.bm (h.F D), ∀ {X Y} (a : Rod X Y),
      m.edge (c.run a) = d.run (a.pull h) := by
  let e {X Y} (a : c.bm.Hom X Y) := d.run ((g a).choose.pull h)
  have he {X Y} (a : Rod X Y) : e (c.run a) = d.run (a.pull h) :=
    ok _ _ (g _).choose_spec
  have pre {X Y Z} (f : X ⟶ Y) (a : c.bm.Hom Y Z) :
      e (c.bm.pre f a) = d.bm.pre ((h.F D).map f) (e a) := by
    obtain ⟨a,rfl⟩ := g a
    rw [←run_pre,he,he,←run_pre]
    rfl
  refine ⟨⟨e,fun {_ _} => add_of_pre _ _ pre,pre,?_⟩,he⟩
  intro X Y Z a f
  obtain ⟨a,rfl⟩ := g a
  rw [←run_post,he,he,←run_post]
  rfl

end Coil
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
