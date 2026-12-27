module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Paint.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Sketch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBigLimit
import OAI.NumberTheory.BirchSwinnertonDyer.FullyFaithful

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TunnelUnit

/-!
# The marked complex

* `X.chain` for a Paint.
* `X.over Y F f h` for a morphism f over tunnel F, with shrinking axes.
* `X.map Y f h` over identity tunnel.
* `quasi_over`, `quasi_map`, `constant` in stable range.

Uses unmarked ports V and mark columns; flattens infinite positive
simplexes into the same outer pro-category. We use a conservative
degree range throughout.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Canvas.Paint

open SharedCat Rect

universe v
variable {p : Cfg} [fl : Flooring p] {M : Type} {s t u : Set ℝ}
  {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Abelian C] [Abelian D] [Abelian E]
  (X : Paint p M s C) (Y : Paint p M t D) (Z : Paint p M u E)

abbrev starve := X.restrict (Set.empty_subset s)

@[instance_reducible]
def sketch : Sketch ℝ M (PIP C) where
  V := X.V
  base := PIP.const.obj X.ink.paper
  mark := X.starve.mark
  level := X.starve.mark_level

variable (F : Tunnel C D) (G : Tunnel D E)

def traceOver (f : X.ink.post F.base ⟶ Y.ink) :
    X.sketch.Over Y.sketch F.pip where
  v := (X.valid .main).vmap (Y.valid .main) F (f.pigment .main)
  b := (F.basePIP.app X.ink.paper).hom ≫ PIP.const.map (f.app .base)
  square := X.starve.mark_nat Y.starve F f

lemma trace_id :
    X.traceOver X (Tunnel.id C) (𝟙 X.ink) = X.sketch.identity := by
  apply Sketch.Over.ext
  · exact NatTrans.ext (funext fun i => (X.valid .main).vmap_id i)
  · dsimp only [traceOver]
    erw [Tunnel.id_basePIP, SqIso.id_app, Iso.refl_hom, View.id_app,
      PIP.const.map_id, Category.id_comp]
    rfl

variable [Finite M]

def chain : CochainComplex (PIP C) ℤ :=
  X.sketch.chain s

def over (f : X.ink.post F.base ⟶ Y.ink) (h : t ⊆ s) :
    (F.pip.mapHomologicalComplex _).obj X.chain ⟶ Y.chain :=
  (X.traceOver Y F f).chain h

lemma over_comp (f : X.ink.post F.base ⟶ Y.ink) (g : Y.ink.post G.base ⟶ Z.ink)
    (a : X.ink.post (F.base ⋙ G.base) ⟶ Z.ink)
    (h : t ⊆ s) (k : u ⊆ t)
    (e : ∀ i, G.base.map (f.app i) ≫ g.app i = a.app i) :
    (G.pip.mapHomologicalComplex _).map (X.over Y F f h) ≫ Y.over Z G g k =
      X.over Z (F.comp G) a (k.trans h) := by
  refine (X.traceOver Y F f).chain_comp (Y.traceOver Z G g) (X.traceOver Z (F.comp G) a) h k ?_ ?_
  · refine (F.put_comp G (X := X.ink.paper) (Y := Y.ink.paper) (Z := Z.ink.paper)
      (f.app .base) (g.app .base)).trans ?_
    exact congrArg ((F.comp G).put (X := X.ink.paper)) (e .base)
  · exact (X.valid .main).vmap_comp (Y.valid .main) (Z.valid .main) F G
      (f.pigment .main) (g.pigment .main) (a.pigment .main) (fun _ => e _)

lemma over_nat {F F' : Tunnel C D} (α : F ⟶ F')
    (f : X.ink.post F.base ⟶ Y.ink) (g : X.ink.post F'.base ⟶ Y.ink)
    (h : t ⊆ s)
    (e : ∀ i, α.base.app (X.ink.obj i) ≫ g.app i = f.app i) :
    (α.pip.mapHomologicalComplex _).app X.chain ≫ X.over Y F' g h =
      X.over Y F f h :=
  (X.traceOver Y F f).chain_nat α.pip (X.traceOver Y F' g) h
    ((Tunnel.put_nat α (X := X.ink.paper) (g.app .base)).trans
      (congrArg (F.put (X := X.ink.paper)) (e .base)))
    ((X.valid .main).vmap_nat (Y.valid .main) α
      (f.pigment .main) (g.pigment .main) (fun _ => e _))

lemma over_paste {H : Tunnel C E} (α : F.comp G ⟶ H)
    (f : X.ink.post F.base ⟶ Y.ink) (g : Y.ink.post G.base ⟶ Z.ink)
    (a : X.ink.post H.base ⟶ Z.ink)
    (h : t ⊆ s) (k : u ⊆ t)
    (e : ∀ i, G.base.map (f.app i) ≫ g.app i =
      α.base.app (X.ink.obj i) ≫ a.app i) :
    (G.pip.mapHomologicalComplex _).map (X.over Y F f h) ≫ Y.over Z G g k =
      (α.pip.mapHomologicalComplex _).app X.chain ≫ X.over Z H a (k.trans h) :=
  (X.over_comp Y Z F G f g (f.post G.base ≫ g) h k (fun _ => rfl)).trans
    (X.over_nat Z α _ a _ (fun i => (e i).symm)).symm

def map (Y : Paint p M t C) (f : X.ink ⟶ Y.ink)
    (h : t ⊆ s) : X.chain ⟶ Y.chain :=
  X.over Y (Tunnel.id C) f h

lemma map_over (Y : Paint p M t C) (Z : Paint p M u D) (F : Tunnel C D)
    (f : X.ink ⟶ Y.ink) (g : Y.ink.post F.base ⟶ Z.ink)
    (a : X.ink.post F.base ⟶ Z.ink)
    (h : t ⊆ s) (k : u ⊆ t)
    (e : ∀ i, F.base.map (f.app i) ≫ g.app i = a.app i) :
    (F.pip.mapHomologicalComplex _).map (X.map Y f h) ≫ Y.over Z F g k =
      X.over Z F a (k.trans h) :=
  (X.over_paste Y Z (Tunnel.id C) F F.leftUnitorHom f g a h k
    (fun i => (e i).trans (Category.id_comp _).symm)).trans (Category.id_comp _)

lemma over_map (Z : Paint p M u D) (F : Tunnel C D)
    (f : X.ink.post F.base ⟶ Y.ink) (g : Y.ink ⟶ Z.ink)
    (a : X.ink.post F.base ⟶ Z.ink)
    (h : t ⊆ s) (k : u ⊆ t)
    (e : ∀ i, f.app i ≫ g.app i = a.app i) :
    X.over Y F f h ≫ Y.map Z g k = X.over Z F a (k.trans h) :=
  (X.over_paste Y Z F (Tunnel.id D) F.rightUnitorHom f g a h k
    (fun i => (e i).trans (Category.id_comp _).symm)).trans (Category.id_comp _)

lemma map_comp (Y : Paint p M t C) (Z : Paint p M u C)
    (f : X.ink ⟶ Y.ink) (g : Y.ink ⟶ Z.ink)
    (a : X.ink ⟶ Z.ink)
    (h : t ⊆ s) (k : u ⊆ t)
    (e : ∀ i, f.app i ≫ g.app i = a.app i) :
    X.map Y f h ≫ Y.map Z g k = X.map Z a (k.trans h) :=
  X.over_map Y Z (Tunnel.id C) f g a h k e

lemma map_restrict (e : t ⊆ s) :
    X.map (X.restrict e) (𝟙 X.ink) e = X.sketch.shrink e :=
  congrArg (fun w : X.sketch.Over _ _ => w.chain e) X.trace_id

lemma map_id :
    X.map X (𝟙 X.ink) (Set.Subset.refl s) = 𝟙 X.chain :=
  (X.map_restrict _).trans (X.sketch.shrink_id s)

lemma iso_over (Y : Paint p M s D) (F : Tunnel C D)
    (f : X.ink.post F.base ⟶ Y.ink) (hf : Clear s f) :
    IsIso (X.over Y F f (Set.Subset.refl s)) := by
  apply Sketch.Over.chain_iso
  · have := hf.paper
    exact inferInstanceAs (IsIso (F.put (X := X.ink.paper) (f.app .base)))
  · intro i
    refine (X.valid .main).vmap_iso (Y.valid .main) F (f.pigment .main) i.val ?_
    intro j hj
    exact hf (.hue .main j) ((Finset.coe_subset.mpr hj).trans i.property.1)

lemma iso_map (Y : Paint p M s C)
    (f : X.ink ⟶ Y.ink) (hf : Clear s f) :
    IsIso (X.map Y f (Set.Subset.refl s)) :=
  X.iso_over Y (Tunnel.id C) f hf

omit [Finite M] in
lemma res_quasi (e : t ⊆ s) (n : ℤ) (hn : Large t n) :
    QuasiIsoAt (FaceBig.res X.V e) n := by
  obtain ⟨r, hr⟩ := X.sound
  obtain ⟨i, hi, lo⟩ := hn
  exact FaceBig.stabilize X.V n e i hi (fun k hk g =>
    (X.valid .main).V_quasi k i ((hr.stable .main).mono hk) (Finset.coe_subset.mpr g) n lo)

lemma quasi_restrict (e : t ⊆ s) (n : ℤ) (hn : Large t n) :
    QuasiIsoAt (X.map (X.restrict e) (𝟙 X.ink) e) n := by
  erw [map_restrict]
  exact X.sketch.shrink_quasi _ _ (X.res_quasi _ _ hn.first)

lemma quasi_over (f : X.ink.post F.base ⟶ Y.ink) (hf : Clear t f)
    (e : t ⊆ s) (n : ℤ) (hn : Large t n) :
    QuasiIsoAt (X.over Y F f e) n := by
  rw [← X.map_over (X.restrict e) Y F (𝟙 X.ink) f f e (Set.Subset.refl t)]
  · have := X.quasi_restrict e n hn
    have := (X.restrict e).iso_over Y F f hf
    infer_instance
  · intro i
    erw [View.id_app, F.base.map_id, Category.id_comp]

lemma quasi_map (Y : Paint p M t C) (f : X.ink ⟶ Y.ink) (hf : Clear t f)
    (e : t ⊆ s) (n : ℤ) (hn : Large t n) :
    QuasiIsoAt (X.map Y f e) n :=
  X.quasi_over Y (Tunnel.id C) f hf e n hn

omit [Finite M] in
lemma constant_V (n : ℤ) (hn : Large s n) :
    PIP.const.essImage ((FaceBig.co s X.V).homology n) := by
  obtain ⟨r, hr⟩ := X.sound
  obtain ⟨i, hi, lo⟩ := hn
  have := X.res_quasi hi n (large_finset i lo)
  exact Functor.essImage.ofIso
    (asIso (HomologicalComplex.homologyMap (FaceBig.res X.V hi) n)).symm
    ((X.valid .main).V_const i ((hr.stable .main).mono hi) n lo)

attribute [local instance] Abelian.hasFiniteBiproducts

open scoped ZeroObject in
lemma constant (n : ℤ) (hn : Large s n) :
    PIP.const.essImage (X.chain.homology n) := by
  refine (X.sketch.marked s).retain PIP.const.essImage ?_ ?_ n (X.constant_V _ hn.first)
  · exact ⟨0, ⟨(PIP.const.map_isZero (isZero_zero _)).iso (isZero_zero _)⟩⟩
  · exact ⟨_, ⟨PIP.const.mapBiproduct (fun _ : M => X.ink.paper)⟩⟩

lemma chain_terms (P : PIP C → Prop)
    (iso : ∀ {A B}, (A ≅ B) → P A → P B)
    (pi : ∀ {I : Type} (A : I → PIP C), (∀ i, P (A i)) → P (∏ᶜ A))
    (paper : P (PIP.const.obj X.ink.paper))
    (v : ∀ i, P (X.V.obj i))
    (n : ℤ) : P (X.chain.X n) := by
  change P ((X.sketch.marked s).term n)
  unfold Marked.term
  split
  · exact iso (biproduct.isoProduct (fun _ : M => _)).symm (pi _ fun _ => paper)
  · apply pi
    intro
    apply v

lemma pp (n : ℤ) : (Pro.map Ind.yoneda).essImage (X.chain.X n) :=
  X.chain_terms (Pro.map Ind.yoneda).essImage Functor.essImage.ofIso
    (fun _ h => ObjectProperty.prop_of_isLimit _ (limit.isLimit _) fun i => h i.as)
    ⟨_, ⟨(Pro.constCompMapIso Ind.yoneda).app _⟩⟩ ((X.valid .main).V_pp) n

end BSD.P4.Canvas.Paint

end OAI.NumberTheory.BirchSwinnertonDyer
