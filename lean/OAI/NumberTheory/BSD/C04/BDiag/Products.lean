module
public import OAI.NumberTheory.BSD.C04.BDiag
public import OAI.NumberTheory.BSD.C03.Ops

/-!
# Products of bundle diagrams
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open AC

variable {A : AC} {I : Type} {E : I → I → Type}

@[implicit_reducible]
def BDiag.prod (X Y : BDiag A E) : BDiag A E where
  obj i := X.obj i ×ᵦ Y.obj i
  map a := (X.map a).prodMap (Y.map a)

scoped infixr:35 " ×ᴰ " => BDiag.prod

namespace BDiag

section prod

variable (X Y : BDiag A E) {S T : BDiag A E}

@[acproj] theorem prod_obj (i) : (X ×ᴰ Y).obj i = (X.obj i ×ᵦ Y.obj i) := rfl

@[simp] theorem prod_map {i j} (e : E i j) :
    (X ×ᴰ Y).map e = (X.map e).prodMap (Y.map e) := rfl

def fst : X ×ᴰ Y ⟶ᴰ X where
  app i := (X.obj i).fst (Y.obj i)
  natural _ := rfl

def snd : X ×ᴰ Y ⟶ᴰ Y where
  app i := (X.obj i).snd (Y.obj i)
  natural _ := rfl

@[simp] theorem fst_app (i) : (X.fst Y).app i = (X.obj i).fst (Y.obj i) := rfl

@[simp] theorem snd_app (i) : (X.snd Y).app i = (X.obj i).snd (Y.obj i) := rfl

variable {X Y}

def Hom.prod (f : S ⟶ᴰ X) (g : S ⟶ᴰ Y) : S ⟶ᴰ X ×ᴰ Y where
  app i := (f.app i).prod (g.app i)
  natural e := Bundle.prod_ext (f.natural e) (g.natural e)

@[simp] theorem Hom.prod_app (f : S ⟶ᴰ X) (g : S ⟶ᴰ Y) (i) :
    (f.prod g).app i = (f.app i).prod (g.app i) := rfl

@[simp] theorem fst_prod (f : S ⟶ᴰ X) (g : S ⟶ᴰ Y) : X.fst Y ∘ᴰ f.prod g = f := rfl

@[simp] theorem snd_prod (f : S ⟶ᴰ X) (g : S ⟶ᴰ Y) : X.snd Y ∘ᴰ f.prod g = g := rfl

@[simp] theorem prod_fst_snd (f : S ⟶ᴰ X ×ᴰ Y) :
    (X.fst Y ∘ᴰ f).prod (X.snd Y ∘ᴰ f) = f := rfl

theorem prod_ext {f g : S ⟶ᴰ X ×ᴰ Y}
    (h : X.fst Y ∘ᴰ f = X.fst Y ∘ᴰ g) (h' : X.snd Y ∘ᴰ f = X.snd Y ∘ᴰ g) : f = g := by
  rw [← prod_fst_snd f, h, h', prod_fst_snd]

def Hom.prodMap (f : X ⟶ᴰ S) (g : Y ⟶ᴰ T) : X ×ᴰ Y ⟶ᴰ S ×ᴰ T :=
  (f ∘ᴰ X.fst Y).prod (g ∘ᴰ X.snd Y)

@[simp] theorem Hom.prodMap_app (f : X ⟶ᴰ S) (g : Y ⟶ᴰ T) (i) :
    (f.prodMap g).app i = (f.app i).prodMap (g.app i) := rfl

def Iso.prod (e : X ≅ᴰ S) (e' : Y ≅ᴰ T) : X ×ᴰ Y ≅ᴰ S ×ᴰ T where
  app i := (e.app i).prod (e'.app i)
  natural := (e.hom.prodMap e'.hom).natural

@[simp] theorem Iso.prod_app (e : X ≅ᴰ S) (e' : Y ≅ᴰ T) (i) :
    (e.prod e').app i = (e.app i).prod (e'.app i) := rfl

@[simp] theorem Iso.prod_hom (e : X ≅ᴰ S) (e' : Y ≅ᴰ T) :
    (e.prod e').hom = e.hom.prodMap e'.hom := rfl

variable (X Y)

def inl : X ⟶ᴰ X ×ᴰ Y := X.id.prod 0
def inr : Y ⟶ᴰ X ×ᴰ Y := (0 : Y ⟶ᴰ X).prod Y.id

@[simp] theorem inl_app (i) : (X.inl Y).app i = (X.obj i).inl (Y.obj i) := rfl
@[simp] theorem inr_app (i) : (X.inr Y).app i = (X.obj i).inr (Y.obj i) := rfl

@[simp] theorem fst_inl : X.fst Y ∘ᴰ X.inl Y = X.id := rfl
@[simp] theorem snd_inr : X.snd Y ∘ᴰ X.inr Y = Y.id := rfl
@[simp] theorem fst_inr : X.fst Y ∘ᴰ X.inr Y = 0 := rfl
@[simp] theorem snd_inl : X.snd Y ∘ᴰ X.inl Y = 0 := rfl

theorem biprod_eq : X.inl Y ∘ᴰ X.fst Y + X.inr Y ∘ᴰ X.snd Y = (X ×ᴰ Y).id := by
  apply prod_ext <;> simp [← Hom.comp_assoc]

variable {X Y}

theorem from_prod_ext {f g : X ×ᴰ Y ⟶ᴰ S}
    (h : f ∘ᴰ X.inl Y = g ∘ᴰ X.inl Y) (h' : f ∘ᴰ X.inr Y = g ∘ᴰ X.inr Y) : f = g := by
  rw [← Hom.comp_id f, ← Hom.comp_id g, ← biprod_eq]
  simp only [Hom.comp_add, ← Hom.comp_assoc, h, h']

end prod

section pi
variable {ι : Type} [Finite ι] (X : ι → BDiag A E)

@[implicit_reducible]
def pi : BDiag A E where
  obj i := Bundle.pi (fun k => (X k).obj i)
  map e := Bundle.Hom.piMap (fun k => (X k).map e)

@[acproj] theorem pi_obj (i) : (pi X).obj i = Bundle.pi (fun k => (X k).obj i) := rfl

@[simp] theorem pi_map {i j} (e : E i j) :
    (pi X).map e = Bundle.Hom.piMap (fun k => (X k).map e) := rfl

def piEval (k) : pi X ⟶ᴰ X k where
  app i := Bundle.eval (fun j => (X j).obj i) k
  natural _ := rfl

@[simp] theorem piEval_app (k) (i) :
    (piEval X k).app i = Bundle.eval (fun j => (X j).obj i) k := rfl

variable {X} {Y : ι → BDiag A E} {S : BDiag A E}

def Hom.pi (f : ∀ k, S ⟶ᴰ X k) : S ⟶ᴰ BDiag.pi X where
  app i := Bundle.Hom.pi (fun k => (f k).app i)
  natural e := Bundle.pi_ext fun k => (f k).natural e

@[simp] theorem Hom.pi_app (f : ∀ k, S ⟶ᴰ X k) (i) :
    (Hom.pi f).app i = Bundle.Hom.pi (fun k => (f k).app i) := rfl

@[simp] theorem piEval_pi (f : ∀ k, S ⟶ᴰ X k) (k) :
    piEval X k ∘ᴰ Hom.pi f = f k := rfl

@[simp] theorem pi_piEval (f : S ⟶ᴰ pi X) :
    Hom.pi (fun k => piEval X k ∘ᴰ f) = f := rfl

theorem pi_ext {f g : S ⟶ᴰ pi X} (h : ∀ k, piEval X k ∘ᴰ f = piEval X k ∘ᴰ g) : f = g := by
  rw [← pi_piEval f, funext h, pi_piEval]

def Hom.piMap (f : ∀ k, X k ⟶ᴰ Y k) : BDiag.pi X ⟶ᴰ BDiag.pi Y :=
  Hom.pi (fun k => f k ∘ᴰ piEval X k)

@[simp] theorem Hom.piMap_app (f : ∀ k, X k ⟶ᴰ Y k) (i) :
    (Hom.piMap f).app i = Bundle.Hom.piMap (fun k => (f k).app i) := rfl

def Iso.pi (e : ∀ k, X k ≅ᴰ Y k) : BDiag.pi X ≅ᴰ BDiag.pi Y where
  app i := Bundle.Iso.pi (fun k => (e k).app i)
  natural := (Hom.piMap (fun k => (e k).hom)).natural

@[simp] theorem Iso.pi_app (e : ∀ k, X k ≅ᴰ Y k) (i) :
    (Iso.pi e).app i = Bundle.Iso.pi (fun k => (e k).app i) := rfl

@[simp] theorem Iso.pi_hom (e : ∀ k, X k ≅ᴰ Y k) :
    (Iso.pi e).hom = Hom.piMap (fun k => (e k).hom) := rfl

variable [DecidableEq ι] (X)

def single (k) : X k ⟶ᴰ pi X where
  app i := Bundle.single (fun j => (X j).obj i) k
  natural {i j} e := by
    apply Bundle.pi_ext
    intro l
    rw [← Bundle.Hom.comp_assoc, ← Bundle.Hom.comp_assoc _ ((pi X).map e),
      show Bundle.eval _ l ∘ᵦ (pi X).map e =
        (X l).map e ∘ᵦ Bundle.eval _ l from rfl,
      Bundle.Hom.comp_assoc ((X l).map e)]
    rcases eq_or_ne l k with rfl|h
    · simp
    · simp [h]

@[simp] theorem single_app (k) (i) :
    (single X k).app i = Bundle.single (fun j => (X j).obj i) k := rfl

@[simp] theorem piEval_single (k) : piEval X k ∘ᴰ single X k = (X k).id := by ext1 i; simp

@[simp] theorem piEval_single_of_ne {k l} (h : l ≠ k) :
    piEval X l ∘ᴰ single X k = 0 := by ext1 i; simp [h]

end pi

theorem sum_single {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → BDiag A E) :
    ∑ k, single X k ∘ᴰ piEval X k = (pi X).id := by
  ext1 i
  rw [Hom.sum_app]
  exact Bundle.sum_single (fun j => (X j).obj i)

theorem from_pi_ext {ι : Type} [Finite ι] [DecidableEq ι]
    {X : ι → BDiag A E} {S : BDiag A E} {f g : pi X ⟶ᴰ S}
    (h : ∀ k, f ∘ᴰ single X k = g ∘ᴰ single X k) : f = g := by
  let := Fintype.ofFinite ι
  rw [← Hom.comp_id f, ← Hom.comp_id g, ← sum_single]
  simp only [Hom.comp_sum, ← Hom.comp_assoc, h]

end BDiag
end OAI.NumberTheory.BSD
