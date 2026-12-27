module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Sea
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Glimmer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LitWidth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Glow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Opens
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Port.Haven

/-!
# The arithmetic sea

The sea from a choice of long window port. Ocean arrows
and Tick estimates. Giant spot clips.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open P4 OpenPort _root_.CategoryTheory CategoryTheory BSD.Bound Depth P3.Vol Log Wide

variable {I J : Type} {P : Probe} [P.Saturated] {W : Lat P}

abbrev arch : Place ℚ := .infinite ()

abbrev places (d : Port) := opens d.S
abbrev huge (d : Port) : Place ℚ := .finite d.giant
abbrev apex (d : Port) : places d := ⟨arch,infinite_mem_opens ..⟩
abbrev base (d : Port) : places d := ⟨huge d, (finite_mem_opens _).mpr d.giant_mem⟩
abbrev reach (d : I → Port) (i : I) : ℝ := (d i).T

lemma place_bound (d : I → Port) :
    ExpLin (reach d) (fun i => placeHeight Place.sizeR (places (d i))) :=
  Port.places (Lin.refl (reach d))

abbrev tide (d : I → Port) {u : I → ℝ} (r : Lin u (reach d)) : Profile I :=
  ⟨reach d,fun i => zero_le_one.trans (d i).one_le, u, r⟩

abbrev sea (d : I → Port) {u : I → ℝ} (r : Lin u (reach d)) : Sea (tide d r) Place.sizeR where
  s i := places (d i)
  arch i := apex (d i)
  giant i := base (d i)
  apart _ h := by cases h
  bound := (place_bound d).mono r

abbrev Clear (d : I → Port) (A : I → Ocean W) :=
  Glow (reach d) (reach d) A

abbrev Agile (d : I → Port) (A : I → Ocean W) :=
  Lithe (reach d) 0 (fun i => (A i).wide)

/-! ## Realized as fixed cutoff lit objects -/

section
variable (d : Port) (A : Ocean W)

@[reducible] def wetL (A : Ocean W) (v : Place ℚ) : PMCat (Ban ℝ P) :=
  (PMCat.static _).obj (litL A v)

@[reducible] def wetY : PMCat (Ban ℝ P) :=
  (PMCat.static _).obj (litY A (places d) 0 (apex d).property)

@[reducible] def wetProj (v : places d) : wetL A v ⟶ wetY d A :=
  (PMCat.static _).map (litProj A _ _ _ v)

@[reducible] def grotto (A : Ocean W) (v : Place ℚ) : Gallery (wetL A v) :=
  (litGallery A v).map (PMCat.static _)

end

lemma Clear.pull {d : I → Port} {A : I → Ocean W} (h : Clear d A)
    (e : J → I) : Clear (d ∘ e) (A ∘ e) := h.reindex e

structure Linker (d : Port) (A B : Ocean W) where
  port : wetY d A ⟶ wetY d B
  spot (v : places d) : wetL A v ⟶ wetL B v
  nat (v : places d) : spot v ≫ wetProj d B v = wetProj d A v ≫ port

namespace Linker
variable {d : Port} {A B C : Ocean W}

attribute [reassoc] nat

@[reducible] def comp (f : Linker d A B) (g : Linker d B C) : Linker d A C where
  port := f.port ≫ g.port
  spot v := f.spot v ≫ g.spot v
  nat v := by rw [Category.assoc,g.nat,f.nat_assoc]

@[reducible] def light (f : A ⟶ B) (hf : f.AllowsOff (places d) 0 0) : Linker d A B where
  port := (PMCat.static _).map (litYMap _ _ _ _ f)
  spot v := (PMCat.static _).map (litLMap v f)
  nat v := by
    rw [wetProj,wetProj,← Functor.map_comp, ← Functor.map_comp, litProj_map _ hf]

end Linker

variable {d : I → Port} {A B C : I → Ocean W}

abbrev stations (d : I → Port) := Σ i, ↥(places (d i))
abbrev scopes (d : I → Port) : stations d → ℝ := fun x => (d x.1).T

structure Throb (a b : I → ℝ) (f : ∀ i, Linker (d i) (A i) (B i)) : Prop where
  port : Ticks (reach d) (reach d) a b (fun i => (f i).port.mat)
  spot : Ticks (scopes d) (scopes d) (a ∘ Sigma.fst) (b ∘ Sigma.fst)
    (fun x => ((f x.1).spot x.2).mat)

namespace Throb
variable {a b : I → ℝ} {f : ∀ i, Linker (d i) (A i) (B i)}
variable {g : ∀ i, Linker (d i) (B i) (C i)}

lemma reindex (h : Throb a b f) (e : J → I) :
    Throb (a ∘ e) (b ∘ e) (fun j => f (e j)) :=
  ⟨h.port.reindex e, h.spot.reindex (fun x : stations (d ∘ e) => (⟨e x.1,x.2⟩ : stations d))⟩

lemma pre (h : Throb 0 0 f) (k : Throb a b g) : Throb a b (fun i => (f i).comp (g i)) :=
  ⟨h.port.pre k.port, h.spot.pre k.spot⟩

lemma post (h : Throb a b f) (k : Throb 0 0 g) (ha : Lin (reach d) a) :
    Throb a b (fun i => (f i).comp (g i)) :=
  ⟨h.port.post k.port ha.neg.exp, h.spot.post k.spot (ha.neg.exp.comp _)⟩

lemma light (a : Clear d A) (b : Clear d B)
    {f : ∀ i, A i ⟶ B i} (hf : ∀ i, (f i).AllowsOff (places (d i)) 0 0)
    (h : Runs (scopes d) (scopes d) 0 0 (fun x => (litLMap x.2 (f x.1)).mat)) :
    Throb 0 0 (fun i => .light (f i) (hf i)) :=
  ⟨(a.liftLit b (sea d (.refl _)).small (.zero _) (.zero _) (fun i => (apex (d i)).property)
    (.const ..) h).pmformal, h.pmformal⟩

end Throb

/-! ## Band price calculation -/

section
variable (d : Port) {A B : Ocean W}

@[reducible] def slab (A : Ocean W) (k l : ℤ) : Raw W.A :=
  (A.band (huge d)).B k l

def clip (k l k' l') (f : wetL A (huge d) ⟶ wetL B (huge d)) :
    Ice (slab d A k l) (slab d B k' l') :=
  (grotto A (huge d)).write k l ≫ f ≫ (grotto B (huge d)).read k' l'

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
