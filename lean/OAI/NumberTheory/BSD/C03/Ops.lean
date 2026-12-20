module

public import OAI.NumberTheory.BSD.C03.Faithful
public import OAI.NumberTheory.BSD.C03.MapsMore
public import OAI.NumberTheory.BSD.Cat.Exact
public import OAI.NumberTheory.BSD.C03.ProjAttr

/-!
# Additive operations on bundles
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

namespace Bundle

variable {A : AC}

section transport
variable (B : A.Bundle) {Z : A.G.Obj} (e : B.fiber ≅ₒ Z)
@[acproj] theorem transport_obj :
    (B.transport e).obj = B.obj := rfl
@[acproj] theorem transport_fiber :
    (B.transport e).fiber = Z := rfl
@[acproj] theorem transport_link :
    (B.transport e).link = B.link.relink e := rfl
end transport

section mkObj
variable (A : AC) (X : A.C.Obj) (h : TF X)
@[acproj] theorem mkObj_obj :
    (mkObj A X h).obj = X := rfl
@[acproj] theorem mkObj_fiber :
    (mkObj A X h).fiber = A.η.obj X := rfl
@[acproj] theorem mkObj_link :
    (mkObj A X h).link = A.η.root X := rfl
end mkObj

section sub

variable (B : A.Bundle) (U : B.obj.Cut) (X : B.Cut)
  (hUX : B.generic U = X) (hX : B.Good X)

/-- Bundle on any (not necessarily saturated) subobject. -/
@[implicit_reducible] def rawSub (hUX : B.generic U = X) : A.Bundle where
  obj := U.sub
  fiber := X.sub
  link := B.link.sub hUX
  free := B.free.sub U

def rawIncl : B.rawSub U X hUX ⟶ᵦ B where
  obj := U.incl
  fiber := X.incl
  comm := B.link.rel_incl hUX

@[implicit_reducible] def sub (hX : B.Good X) : A.Bundle :=
  B.rawSub (B.sat X) X (B.generic_sat hX)

def incl : B.sub X hX ⟶ᵦ B :=
  B.rawIncl _ _ _

@[implicit_reducible] def quot (hX : B.Good X) : A.Bundle where
  obj := (B.sat X).quot
  fiber := X.quot
  link := B.link.quot (B.generic_sat hX)
  free := B.free_sat_quot hX

def proj : B ⟶ᵦ B.quot X hX where
  obj := (B.sat X).proj
  fiber := X.proj
  comm := B.link.rel_proj (B.generic_sat hX)

@[simp] theorem rawIncl_obj : (B.rawIncl U X hUX).obj = U.incl := rfl
@[simp] theorem rawIncl_fiber : (B.rawIncl U X hUX).fiber = X.incl := rfl

@[simp] theorem incl_obj : (B.incl X hX).obj = (B.sat X).incl := rfl
@[simp] theorem incl_fiber : (B.incl X hX).fiber = X.incl := rfl
@[simp] theorem proj_obj : (B.proj X hX).obj = (B.sat X).proj := rfl
@[simp] theorem proj_fiber : (B.proj X hX).fiber = X.proj := rfl

@[simp] theorem rank_rawSub : (B.rawSub U X hUX).rank = len X := X.vol_sub
@[simp] theorem rank_sub : (B.sub X hX).rank = len X := X.vol_sub
@[simp] theorem rank_quot : (B.quot X hX).rank = B.rank - len X := X.vol_quot

@[simp] theorem mass_rawSub : (B.rawSub U X hUX).mass = A.dlen U := rfl
@[simp] theorem mass_sub : (B.sub X hX).mass = B.price X := rfl
@[simp] theorem mass_quot : (B.quot X hX).mass = B.mass - B.price X := A.degree_quot _

@[simp] theorem proj_incl : B.proj X hX ∘ᵦ B.incl X hX = 0 :=
  Hom.ext (B.sat X).short.exact.comp_zero

theorem short : (B.incl X hX).obj.Short (B.proj X hX).obj :=
  (B.sat X).short

@[acproj] theorem rawSub_obj :
    (B.rawSub U X hUX).obj = U.sub := rfl
@[acproj] theorem rawSub_fiber :
    (B.rawSub U X hUX).fiber = X.sub := rfl
@[acproj] theorem rawSub_link :
    (B.rawSub U X hUX).link = B.link.sub hUX := rfl

@[acproj] theorem sub_obj :
    (B.sub X hX).obj = (B.sat X).sub := rfl
@[acproj] theorem sub_fiber :
    (B.sub X hX).fiber = X.sub := rfl
@[acproj] theorem sub_link :
    (B.sub X hX).link = B.link.sub (B.generic_sat hX) := rfl

@[acproj] theorem quot_obj :
    (B.quot X hX).obj = (B.sat X).quot := rfl
@[acproj] theorem quot_fiber :
    (B.quot X hX).fiber = X.quot := rfl
@[acproj] theorem quot_link :
    (B.quot X hX).link = B.link.quot (B.generic_sat hX) := rfl

end sub

section prod

variable (B D : A.Bundle)

@[implicit_reducible] def prod : A.Bundle where
  obj := B.obj ×ₒ D.obj
  fiber := B.fiber ×ₒ D.fiber
  link := B.link.prod D.link
  free := B.free.prod D.free

infixr:35 " ×ᵦ " => BSD.AC.Bundle.prod

@[simp] theorem rank_prod : (B ×ᵦ D).rank = B.rank + D.rank := vol_prod _ _
@[simp] theorem mass_prod : (B ×ᵦ D).mass = B.mass + D.mass := A.degree_prod _ _

@[acproj] theorem prod_obj :
    (B ×ᵦ D).obj = (B.obj ×ₒ D.obj) := rfl
@[acproj] theorem prod_fiber :
    (B ×ᵦ D).fiber = (B.fiber ×ₒ D.fiber) := rfl
@[acproj] theorem prod_link :
    (B ×ᵦ D).link = B.link.prod D.link := rfl

def fst : B ×ᵦ D ⟶ᵦ B where
  obj := B.obj.fst D.obj
  fiber := B.fiber.fst D.fiber
  comm := B.link.rel_fst D.link

def snd : B ×ᵦ D ⟶ᵦ D where
  obj := B.obj.snd D.obj
  fiber := B.fiber.snd D.fiber
  comm := B.link.rel_snd D.link

@[simp] theorem fst_obj : (B.fst D).obj = B.obj.fst D.obj := rfl
@[simp] theorem fst_fiber : (B.fst D).fiber = B.fiber.fst D.fiber := rfl
@[simp] theorem snd_obj : (B.snd D).obj = B.obj.snd D.obj := rfl
@[simp] theorem snd_fiber : (B.snd D).fiber = B.fiber.snd D.fiber := rfl

variable {B D} {E K : A.Bundle}

def Hom.prod (f : E ⟶ᵦ B) (g : E ⟶ᵦ D) : E ⟶ᵦ B ×ᵦ D where
  obj := f.obj.prod g.obj
  fiber := f.fiber.prod g.fiber
  comm := by
    let F := E.ofObj (B ×ᵦ D) (f.obj.prod g.obj)
    have hl : B.fst D ∘ᵦ F = f := Hom.ext rfl
    have hr : B.snd D ∘ᵦ F = g := Hom.ext rfl
    change F.fiber = f.fiber.prod g.fiber
    exact Obj.Hom.ext fun x => Prod.ext
      (congrArg (fun u => u.fiber x) hl) (congrArg (fun u => u.fiber x) hr)

def Hom.prodMap (f : B ⟶ᵦ E) (g : D ⟶ᵦ K) : B ×ᵦ D ⟶ᵦ E ×ᵦ K :=
  (f ∘ᵦ B.fst D).prod (g ∘ᵦ B.snd D)

@[simp] theorem Hom.prod_obj (f : E ⟶ᵦ B) (g : E ⟶ᵦ D) :
    (f.prod g).obj = f.obj.prod g.obj := rfl
@[simp] theorem Hom.prod_fiber (f : E ⟶ᵦ B) (g : E ⟶ᵦ D) :
    (f.prod g).fiber = f.fiber.prod g.fiber := rfl

@[simp] theorem Hom.prodMap_obj (f : B ⟶ᵦ E) (g : D ⟶ᵦ K) :
    (f.prodMap g).obj = f.obj.prodMap g.obj := rfl
@[simp] theorem Hom.prodMap_fiber (f : B ⟶ᵦ E) (g : D ⟶ᵦ K) :
    (f.prodMap g).fiber = f.fiber.prodMap g.fiber := rfl

@[simp] theorem fst_prod (f : E ⟶ᵦ B) (g : E ⟶ᵦ D) :
    B.fst D ∘ᵦ f.prod g = f := Hom.ext rfl
@[simp] theorem snd_prod (f : E ⟶ᵦ B) (g : E ⟶ᵦ D) :
    B.snd D ∘ᵦ f.prod g = g := Hom.ext rfl

@[simp] theorem prod_fst_snd (f : E ⟶ᵦ B ×ᵦ D) :
    (B.fst D ∘ᵦ f).prod (B.snd D ∘ᵦ f) = f := Hom.ext rfl

theorem prod_ext {f g : E ⟶ᵦ B ×ᵦ D}
    (hl : B.fst D ∘ᵦ f = B.fst D ∘ᵦ g)
    (hr : B.snd D ∘ᵦ f = B.snd D ∘ᵦ g) : f = g := by
  rw [← prod_fst_snd f, hl, hr, prod_fst_snd]

variable (B D)

def inl : B ⟶ᵦ B ×ᵦ D := B.id.prod 0
def inr : D ⟶ᵦ B ×ᵦ D := (0 : D ⟶ᵦ B).prod D.id

@[simp] theorem inl_obj : (B.inl D).obj = B.obj.inl D.obj := rfl
@[simp] theorem inl_fiber : (B.inl D).fiber = B.fiber.inl D.fiber := rfl
@[simp] theorem inr_obj : (B.inr D).obj = B.obj.inr D.obj := rfl
@[simp] theorem inr_fiber : (B.inr D).fiber = B.fiber.inr D.fiber := rfl

@[simp] theorem fst_inl : B.fst D ∘ᵦ B.inl D = B.id := Hom.ext rfl
@[simp] theorem snd_inr : B.snd D ∘ᵦ B.inr D = D.id := Hom.ext rfl
@[simp] theorem fst_inr : B.fst D ∘ᵦ B.inr D = 0 := Hom.ext rfl
@[simp] theorem snd_inl : B.snd D ∘ᵦ B.inl D = 0 := Hom.ext rfl

theorem biprod_eq :
    B.inl D ∘ᵦ B.fst D + B.inr D ∘ᵦ B.snd D = (B ×ᵦ D).id := by
  apply prod_ext <;> simp [← Hom.comp_assoc]

variable {B D}

theorem from_prod_ext {f g : B ×ᵦ D ⟶ᵦ E}
    (hl : f ∘ᵦ B.inl D = g ∘ᵦ B.inl D)
    (hr : f ∘ᵦ B.inr D = g ∘ᵦ B.inr D) : f = g := by
  rw [← Hom.comp_id f, ← Hom.comp_id g, ← biprod_eq]
  simp only [Hom.comp_add, ← Hom.comp_assoc, hl, hr]

def Iso.prod (e : B ≅ᵦ E) (f : D ≅ᵦ K) : B ×ᵦ D ≅ᵦ E ×ᵦ K :=
  (e.hom.prodMap f.hom).toIso
    (e.obj.bijective.prodMap f.obj.bijective)

@[simp] theorem Iso.prod_hom (e : B ≅ᵦ E) (f : D ≅ᵦ K) :
    (e.prod f).hom = e.hom.prodMap f.hom := rfl

@[simp] theorem Iso.prod_obj_hom (e : B ≅ᵦ E) (f : D ≅ᵦ K) :
    (e.prod f).obj.hom = e.obj.hom.prodMap f.obj.hom := rfl

@[simp] theorem Iso.prod_fiber_hom (e : B ≅ᵦ E) (f : D ≅ᵦ K) :
    (e.prod f).fiber.hom = e.fiber.hom.prodMap f.fiber.hom := rfl

end prod

section pi

variable {ι : Type}

@[implicit_reducible] def pi [Finite ι] (B : ι → A.Bundle) : A.Bundle where
  obj := A.C.pi (fun i => (B i).obj)
  fiber := A.G.pi (fun i => (B i).fiber)
  link := AddFun.Link.pi (fun i => (B i).link)
  free := TF.pi (fun i => (B i).free)

theorem rank_pi [Fintype ι] (B : ι → A.Bundle) : (pi B).rank = ∑ i, (B i).rank :=
  vol_pi _

theorem mass_pi [Fintype ι] (B : ι → A.Bundle) : (pi B).mass = ∑ i, (B i).mass :=
  A.degree_pi _

variable [Finite ι] (B : ι → A.Bundle)

@[acproj] theorem pi_obj :
    (pi B).obj = A.C.pi (fun i => (B i).obj) := rfl
@[acproj] theorem pi_fiber :
    (pi B).fiber = A.G.pi (fun i => (B i).fiber) := rfl
@[acproj] theorem pi_link :
    (pi B).link = AddFun.Link.pi (fun i => (B i).link) := rfl

def eval (i : ι) : pi B ⟶ᵦ B i where
  obj := Obj.eval (fun i => (B i).obj) i
  fiber := Obj.eval (fun i => (B i).fiber) i
  comm := AddFun.Link.rel_eval (fun i => (B i).link) i

@[simp] theorem eval_obj (i : ι) : (eval B i).obj = Obj.eval (fun j => (B j).obj) i := rfl
@[simp] theorem eval_fiber (i : ι) :
    (eval B i).fiber = Obj.eval (fun j => (B j).fiber) i := rfl

variable {B} {D : A.Bundle}

theorem pi_ext {f g : D ⟶ᵦ pi B} (h : ∀ i, eval B i ∘ᵦ f = eval B i ∘ᵦ g) :
    f = g :=
  Hom.ext <| Obj.Hom.ext fun x => funext fun i =>
    congrArg (fun u => u.obj x) (h i)

def Hom.pi (f : ∀ i, D ⟶ᵦ B i) : D ⟶ᵦ pi B where
  obj := Obj.Hom.pi (fun i => (f i).obj)
  fiber := Obj.Hom.pi (fun i => (f i).fiber)
  comm := by
    let F := D.ofObj (Bundle.pi B) <| Obj.Hom.pi (fun i => (f i).obj)
    have he (i : ι) : eval B i ∘ᵦ F = f i := Hom.ext rfl
    exact Obj.Hom.ext fun x => funext fun i =>
      congrArg (fun u => u.fiber x) (he i)

@[simp] theorem Hom.pi_obj (f : ∀ i, D ⟶ᵦ B i) :
    (Hom.pi f).obj = Obj.Hom.pi (fun i => (f i).obj) := rfl

@[simp] theorem Hom.pi_fiber (f : ∀ i, D ⟶ᵦ B i) :
    (Hom.pi f).fiber = Obj.Hom.pi (fun i => (f i).fiber) := rfl

@[simp] theorem eval_pi (f : ∀ i, D ⟶ᵦ B i) (i : ι) :
    eval B i ∘ᵦ Hom.pi f = f i :=
  Hom.ext rfl

@[simp] theorem pi_eval (f : D ⟶ᵦ pi B) :
    (Hom.pi fun i => eval B i ∘ᵦ f) = f :=
  Hom.ext rfl

variable {E : ι → A.Bundle}

def Hom.piMap (f : ∀ i, B i ⟶ᵦ E i) : Bundle.pi B ⟶ᵦ Bundle.pi E :=
  Hom.pi (fun i => f i ∘ᵦ eval B i)

@[simp] theorem Hom.piMap_obj (f : ∀ i, B i ⟶ᵦ E i) :
    (Hom.piMap f).obj = Obj.Hom.piMap (fun i => (f i).obj) := rfl

@[simp] theorem Hom.piMap_fiber (f : ∀ i, B i ⟶ᵦ E i) :
    (Hom.piMap f).fiber = Obj.Hom.piMap (fun i => (f i).fiber) := rfl

def Iso.pi (e : ∀ i, B i ≅ᵦ E i) : pi B ≅ᵦ pi E :=
  (Hom.piMap fun i => (e i).hom).toIso <| by
    constructor
    · exact fun _ _ h => funext fun i => (e i).obj.injective (congrFun h i)
    · exact fun x => ⟨fun i => (e i).obj.symm (x i), funext fun i =>
        (e i).obj.apply_symm_apply _⟩

@[simp] theorem Iso.pi_hom (e : ∀ i, B i ≅ᵦ E i) :
    (Iso.pi e).hom = Hom.piMap (fun i => (e i).hom) := rfl

@[simp] theorem Iso.pi_obj_hom (e : ∀ i, B i ≅ᵦ E i) :
    (Iso.pi e).obj.hom = Obj.Hom.piMap (fun i => (e i).obj.hom) := rfl

@[simp] theorem Iso.pi_fiber_hom (e : ∀ i, B i ≅ᵦ E i) :
    (Iso.pi e).fiber.hom = Obj.Hom.piMap (fun i => (e i).fiber.hom) := rfl

variable [DecidableEq ι] (B)

def single (i : ι) : B i ⟶ᵦ pi B where
  obj := Obj.single (fun j => (B j).obj) i
  fiber := Obj.single (fun j => (B j).fiber) i
  comm := by
    let F := (B i).ofObj (pi B) (Obj.single (fun j => (B j).obj) i)
    change F.fiber = _
    refine Obj.Hom.ext fun x => funext fun j => ?_
    rcases eq_or_ne j i with e|ne
    · subst j
      have he : eval B i ∘ᵦ F = (B i).id :=
        Hom.ext (Obj.Hom.ext fun y => Obj.single_apply_same (A := fun j => (B j).obj) i y)
      rw [Obj.single_apply_same]
      exact congrArg (fun f => f.fiber x) he
    · have he : eval B j ∘ᵦ F = 0 :=
        Hom.ext (Obj.Hom.ext fun y => Obj.single_apply_of_ne (A := fun j => (B j).obj) ne y)
      rw [Obj.single_apply_of_ne ne]
      exact congrArg (fun f => f.fiber x) he

@[simp] theorem single_obj (i : ι) :
    (single B i).obj = Obj.single (fun j => (B j).obj) i := rfl

@[simp] theorem single_fiber (i : ι) :
    (single B i).fiber = Obj.single (fun j => (B j).fiber) i := rfl

@[simp] theorem eval_single (i : ι) : eval B i ∘ᵦ single B i = (B i).id :=
  Hom.ext (Obj.Hom.ext fun y => Obj.single_apply_same (A := fun j => (B j).obj) i y)

@[simp] theorem eval_single_of_ne {i j : ι} (ne : j ≠ i) :
    eval B j ∘ᵦ single B i = 0 :=
  Hom.ext (Obj.Hom.ext fun y => Obj.single_apply_of_ne (A := fun j => (B j).obj) ne y)

end pi

theorem sum_single {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → A.Bundle) :
    ∑ i, single B i ∘ᵦ eval B i = (pi B).id := by
  apply pi_ext
  intro i
  rw [Hom.comp_sum, Hom.comp_id, Finset.sum_eq_single i]
  · rw [← Hom.comp_assoc, eval_single, Hom.id_comp]
  · intro j _ h
    rw [← Hom.comp_assoc, eval_single_of_ne B (Ne.symm h), Hom.zero_comp]
  · simp

theorem from_pi_ext {ι : Type} [Finite ι] [DecidableEq ι]
    {B : ι → A.Bundle} {D : A.Bundle} {f g : pi B ⟶ᵦ D}
    (h : ∀ i, f ∘ᵦ single B i = g ∘ᵦ single B i) : f = g := by
  let := Fintype.ofFinite ι
  rw [← Hom.comp_id f, ← Hom.comp_id g, ← sum_single]
  simp only [Hom.comp_sum, ← Hom.comp_assoc, h]

end Bundle
end OAI.NumberTheory.BSD.AC
