module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TideBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom.BandStrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Coeff

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.FlatTower
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# Invariance across cutoffs

At finite precision an anchored Tide has cutoff-independent
local Laurent spaces. Even the levels are cutoff-independent except
at a single place. Thus meromorphic spaces are cutoff-independent
when that place is open. This property passes to controlled retracts.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section
namespace BSD.P4
open _root_.CategoryTheory CategoryTheory SharedCat Wide

variable {V : Type} {C : Type*} [Category* C] {p : V}

section
variable [Preadditive C]

namespace Wide.Hom

variable {X Y Z : Wide V C} {m : X ⟶ Y} {n : Y ⟶ Z}

lemma local_map_iso (m : X ⟶ Y) [IsIso m] (v : V) : IsIso (m.localMap v) :=
  inferInstanceAs (IsIso ((takeBand C v).map m))

lemma inv_loc (m : X ⟶ Y) [IsIso m] (v : V) :
    letI := local_map_iso m v
    (inv m).localMap v = inv (m.localMap v) :=
  (takeBand C v).map_inv m

/-- An iso that may shift depth only at p. -/
structure Clear (m : X ⟶ Y) (p : V) : Prop where
  iso : IsIso m
  away {v} : v ≠ p → (m.localMap v).StrictIso

namespace Clear

lemma id (X : Wide V C) (p : V) : Clear (𝟙 X) p :=
  ⟨inferInstance, fun _ => .id _⟩

lemma comp (h : m.Clear p) (g : n.Clear p) : Clear (m ≫ n) p :=
  letI := h.iso
  letI := g.iso
  ⟨inferInstance, fun e => (h.away e).comp (g.away e)⟩

lemma inv (h : m.Clear p) [IsIso m] : Clear (inv m) p := by
  refine ⟨inferInstance, fun {v} e => ?_⟩
  have := local_map_iso m v
  rw [inv_loc]
  exact (h.away e).inv_strict

lemma cancel_left (h : m.Clear p) (g : Clear (m ≫ n) p) : n.Clear p := by
  have := h.iso
  simpa using h.inv.comp g

lemma cancel_right (h : n.Clear p) (g : Clear (m ≫ n) p) : m.Clear p := by
  have := h.iso
  simpa using g.comp h.inv

lemma of_inverse (r : Y ⟶ X) (e : m ≫ r = 𝟙 _) (e' : r ≫ m = 𝟙 _)
    (h : ∀ v, v ≠ p → (m.localMap v).Fits 1)
    (h' : ∀ v, v ≠ p → (r.localMap v).Fits 1) : m.Clear p :=
  ⟨⟨r,e,e'⟩,fun {v} a => .of_inv (h v a) (h' v a)
    (congrArg (localMap · v) e) (congrArg (localMap · v) e')⟩

end Clear
end Wide.Hom

namespace Tide

variable [Nontrivial V] {T : Tide V C} {q r : ℝ}

def Anchored (T : Tide V C) (p : V) : Prop :=
  ∀ {q r} (h : q ≤ r), (T.inc h).Clear p

lemma Anchored.of_clear {X : Wide V C} (f : ∀ q, X ⟶ T.X q) (g : ∀ q, (f q).Clear p)
    (u : ∀ {q r} (h : q ≤ r), f q ≫ T.inc h = f r) : T.Anchored p := by
  intro q _ h
  apply (g q).cancel_left
  rw [u]
  apply g

lemma port_beta_strict {v : V} (P : T.Port v) (q : ℝ) :
    (P.beta q).StrictIso :=
  ⟨P.fits _, P.regular q⟩

lemma port_inc_strict {v : V} (P : T.Port v) (h : q ≤ r) :
    ((T.inc h).localMap v).StrictIso :=
  ⟨T.fits h v, P.iso h⟩

variable {ι : Type*} [Fintype ι] {S : ι → Tide V C}

/-- Anchoring descends along a collective retraction strict off p
(or where strict transitions are not otherwise known, as from a port). -/
lemma Anchored.retract (g : ∀ i, (S i).Anchored p)
    (s : ∀ i, T ⟶ S i) (t : ∀ i, S i ⟶ T)
    (e : ∀ q, ∑ i, (s i).app q ≫ (t i).app q = 𝟙 _)
    (hv : ∀ v, v ≠ p →
      (∀ i q, (((s i).app q).localMap v).Fits 1 ∧ (((t i).app q).localMap v).Fits 1) ∨
      (∀ {q r} (h : q ≤ r), ((T.inc h).localMap v).StrictIso)) :
    T.Anchored p := by
  intro q r h
  have hi (i : ι) : IsIso ((S i).inc h) := (g i h).iso
  let f := ∑ i, (s i).app r ≫ inv ((S i).inc h) ≫ (t i).app q
  have left : T.inc h ≫ f = 𝟙 _ := by
    simp [f, Preadditive.comp_sum, Hom.comm_assoc, e]
  have right : f ≫ T.inc h = 𝟙 _ := by
    simp [f, Preadditive.sum_comp, ← Hom.comm, e]
  refine ⟨⟨f,left,right⟩, fun {v} ne => ?_⟩
  rcases hv v ne with b|b
  · apply Band.Hom.StrictIso.of_inv (T.fits h v) _
      (congrArg (Wide.Hom.localMap · v) left) (congrArg (Wide.Hom.localMap · v) right)
    unfold f
    rw [Wide.Hom.localMap_sum]
    exact Band.Hom.Fits.sum _ _ (fun i => (b i r).1.trans
      (((g i h).inv.away ne).fits.trans (b i q).2))
  · exact b h

end Tide
end

open Limits
variable [Abelian C]

lemma Wide.Band.Hom.StrictIso.jet_iso [HasLimitsOfSize.{0,0} C]
    {X Y : Band C} {m : X ⟶ Y} (h : m.StrictIso) (k : ℝ) :
    IsIso (m.mapJ (h.fits.refl k)) := by
  have := h.isIso
  exact ⟨Band.Hom.mapJ (inv m) (h.inv_fits.refl k),
    by rw [mapJ_mapJ, congr_mapJ (IsIso.hom_inv_id _), mapJ_id_self],
    by rw [mapJ_mapJ, congr_mapJ (IsIso.inv_hom_id _), mapJ_id_self]⟩

namespace Wide.Hom.Clear

variable {X Y : Wide V C} {m : X ⟶ Y}

lemma integral (h : m.Clear p) {S : Set V} (hp : p ∈ S) : m.Integral S :=
  fun v hv => (h.away (fun e : v = p => hv (e.symm ▸ hp))).fits.refl _

variable [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]

lemma laur_iso (h : m.Clear p) (v : V) : IsIso (m.localMap v).mapL :=
  letI := h.iso
  inferInstanceAs (IsIso ((takeBand C v ⋙ Band.laurent C).map m))

variable [Nonempty V] [AB5OfSize.{0,0} C] [SubobjectComplete C]

lemma mero_iso (h : m.Clear p) {S : Set V} (hp : p ∈ S) : IsIso (m.mapM (h.integral hp)) := by
  have := h.iso
  exact ⟨mapM _ (h.inv.integral hp),
    by rw [mapM_mapM, congr_mapM (IsIso.hom_inv_id _), mapM_id],
    by rw [mapM_mapM, congr_mapM (IsIso.inv_hom_id _), mapM_id]⟩

end Wide.Hom.Clear
end BSD.P4

end
end

/-!
# Cutoff-colimit helper for towers

Universal property with both tower-level and level-wise arrow data.
In particular if a map is defined on the colimit at every level
and a formula from any stage holds uniformly across the levels,
then we get a tower arrow.
-/

public section
noncomputable section
namespace BSD.P4.Sound
open _root_.CategoryTheory CategoryTheory Limits SharedCat

abbrev Net (C : Type*) [Category* C] := ℝ ⥤ ℕᵒᵖ ⥤ C

variable {C : Type*} [Category* C]
  [HasColimitsOfSize.{0,0} C]
variable (X : Net C)

def pool : ℕᵒᵖ ⥤ C := X.flip ⋙ colim

def poolι (r : ℝ) : X.obj r ⟶ pool X where
  app n := colimit.ι (X.flip.obj n) r
  naturality _ _ f := (colimit.ι_map (X.flip.map f) r).symm

@[reassoc] lemma pool_compat {r s : ℝ} (h : r ≤ s) (n) :
    (X.map (homOfLE h)).app n ≫ (poolι X s).app n = (poolι X r).app n :=
  colimit.w (X.flip.obj n) (homOfLE h)

lemma flat_pool [Abelian C] [AB5OfSize.{0,0} C] (p : ℕ) (h : ∀ r, Adic.FlatTower p (X.obj r)) :
    Adic.FlatTower p (pool X) :=
  (Adic.FlatTower.flip h).map colim

variable {n : ℕᵒᵖ} {U : C}

lemma pool_ext {f g : (pool X).obj n ⟶ U}
    (h : ∀ r, (poolι X r).app n ≫ f = (poolι X r).app n ≫ g) : f = g :=
  colimit.hom_ext (F := X.flip.obj n) h

lemma pool_iso (h : ∀ {r s : ℝ} (e : r ≤ s) n, IsIso ((X.map (homOfLE e)).app n))
    (r : ℝ) : IsIso (poolι X r) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro i
  have w : (X.flip.obj i).IsEventuallyConstantFrom r := fun _ f => h (leOfHom f) i
  exact w.isIso_ι_of_isColimit (colimit.isColimit _)

lemma pool_desc (f : ∀ r, (X.obj r).obj n ⟶ U)
    (h : ∀ {r s : ℝ} (e : r ≤ s), (X.map (homOfLE e)).app n ≫ f s = f r) :
    ∃ g : (pool X).obj n ⟶ U, ∀ r, (poolι X r).app n ≫ g = f r :=
  let c : Cocone (X.flip.obj n) :=
    ⟨U,⟨f, fun _ _ a => (h (leOfHom a)).trans (Category.comp_id _).symm⟩⟩
  ⟨colimit.desc _ c, fun _ => colimit.ι_desc c _⟩

lemma pool_lift {Z : ℕᵒᵖ ⥤ C} (f : ∀ r, X.obj r ⟶ Z)
    (h : ∀ {r s : ℝ} (e : r ≤ s) i,
      (X.map (homOfLE e)).app i ≫ (f s).app i = (f r).app i) :
    ∃ g : pool X ⟶ Z, ∀ r i, (poolι X r).app i ≫ g.app i = (f r).app i := by
  choose g hg using fun i => pool_desc X (fun r => (f r).app i) (fun e => h e i)
  refine ⟨⟨g,?_⟩,fun r i => hg i r⟩
  intro i j a
  refine pool_ext X (fun r => ?_)
  rw [← NatTrans.naturality_assoc, hg, ← Category.assoc _ (g i), hg, NatTrans.naturality]

variable {X Y : Net C}

def poolMap (f : X ⟶ Y) : pool X ⟶ pool Y :=
  Functor.whiskerRight (flipFunctor _ _ _ |>.map f) colim

@[reassoc] lemma pool_map (f : X ⟶ Y) (r : ℝ) (i) :
    (poolι X r).app i ≫ (poolMap f).app i =
      (f.app r).app i ≫ (poolι Y r).app i :=
  colimit.ι_map (((flipFunctor _ _ _).map f).app i) r

lemma pool_map_mono [Abelian C] [AB5OfSize.{0,0} C] (f : X ⟶ Y) (i)
    (h : ∀ r, Mono ((f.app r).app i)) :
    Mono ((poolMap f).app i) := by
  let g := ((flipFunctor _ _ _).map f).app i
  have : Mono g := @NatTrans.mono_of_mono_app _ _ _ _ _ _ g h
  exact inferInstanceAs (Mono (colim.map g))

end BSD.P4.Sound

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
