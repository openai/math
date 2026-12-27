module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Realization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MaxDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Warm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.Desk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Compat

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Scheme.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Ready.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Assemble
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Assembly.Gaussian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.Polarity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.View
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ModelLift
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Binary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorOpposite.Opposite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Grade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.Indicators
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Functor.LenPres
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Obtaining arithmetic realizations

This file assembles the results to prove `exists_realization`.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal Functor.Monoidal
open SharedCat CAT H2 P2.H

section
variable {P : Places} {R : Rig} (S : HSystem P R)

/-! ## Restricting to subsystems -/

namespace Realization

variable {S} {R' : Rig} {S' : HSystem P R'} (i : S.Embedding S' 1)
  {A : Arith.{0}} (r : Realization S'.toSystem S'.h A)

lemma wt_i (X : R) : wt (i.F.obj X) = wt X := by simp [wt]

lemma ind_i {X : R} (x : S.gen.pt X) : IsInd (i.gen.map x) ↔ IsInd x := by
  have h₀ := i.gen.map_le 0 x
  have h₁ := i.gen.map_le x (shift 1 0)
  simp only [Raw.Embedding.map_zero, Raw.Embedding.map_shift, one_mul] at h₀ h₁
  exact ⟨fun h => ⟨h₀.mp h.nonneg, h₁.mp h.le, by simpa using h.dist_sq⟩,
    fun h => ⟨h₀.mpr h.nonneg, h₁.mpr h.le, by simpa using h.dist_sq⟩⟩

def restrict : Realization S.toSystem S.h A where
  F := i.F.op ⋙ r.F
  neutral' _ := r.neutral' _
  mass_obj X := (r.mass_obj _).trans (wt_i i X)
  Matches x U := r.Matches (i.gen.map x) U
  exists_matches hx hh := r.exists_matches ((ind_i i _).mpr hx)
    ((i.h_map_finite _).mpr hh)
  ind' hx := (ind_i i _).mp hx.ind
  rational' hx := hx.rational
  size_cut' hx := hx.size_cut.trans (by rw [wt_i, i.gen.vol_map, one_mul])
  price' hx _ hh := by rw [← wt_i i]; exact hx.price (by simpa using hh)
  carry_iff' hx _ _ hy f := ((Raw.carry_map_iff i.F i.gen.map i.gen.map_act i.gen.map_blk
    (fun _ _ _ => (i.gen.map_inj ..).mp)).symm).trans (hx.carry_iff hy (i.F.map f))
  inf' hx hy := by rw [i.gen.map_inf]; exact hx.inf hy
  sup' hx hy := by rw [i.gen.map_sup]; exact hx.sup hy
  act' hx e := by rw [i.gen.map_act]; exact hx.act _
  blk' hx hy d := by rw [i.gen.map_blk]; exact hx.blk hy _
  left' hx Y := by
    rw [i.gen.map_ten, i.gen.map_zero, comp_μ, pushCut_comp]
    exact (hx.left _).act _
  right' hy X := by
    rw [i.gen.map_ten, i.gen.map_zero, comp_μ, pushCut_comp]
    exact (hy.right _).act _
  matches_zero X := by rw [i.gen.map_zero]; exact r.matches_zero _
  matches_one X := by rw [i.gen.map_shift, one_mul, i.gen.map_zero]; exact r.matches_one _
  place := r.place
  weight := r.weight
  coprm := r.coprm
  dirDist_spec_sup hx hy hk v _ ht := by
    refine (r.dirDist_spec_sup hx hy hk v ht).trans ?_
    simp only [wt_i, ← i.gen.map_scale, ← i.map_R, ← (i.loc v).map_inf,
      gap, ← (i.loc v).map_sup, (i.loc v).vol_map, one_mul]

end Realization
end

open Subobject

/-!
## Linking cuts

After extension the homogeneous metric geometry need no longer know
all generic cuts. The common-ambient span still links the finite-height
indicators to generic cuts.
-/
/-! ## Matching in the ambient span -/

namespace Span.Match

variable {R G : Type}
    [SmallCategory R] [Preadditive R]
    [MonoidalCategory R] [SymmetricCategory R]
    [SmallCategory G] [Abelian G] [Length G]
    {F : R ⥤ G}
    {e : Span F} {X Y : R}
    {a b : Subobject (F.obj X)} {u v : Subobject (e.P.obj X)}

def ic (e : Span F) (X : R) : e.old.obj (F.obj X) ≅ e.fresh.obj (e.P.obj X) := e.iso.app X

lemma aligned : e.Match a u ↔ (a.fmap e.old).push (ic e X).hom = u.fmap e.fresh := Iff.rfl

lemma size_eq (ha : e.Match a u) : size a = size u := by
  simp only [aligned] at ha
  rw [← Functor.LenPres.size_fmap e.len_old a,
    ← Functor.LenPres.size_fmap e.len_fresh u, ← ha, size_push_of_mono]

lemma top (e : Span F) (X : R) : e.Match (⊤ : Subobject (F.obj X)) ⊤ := by
  simp only [aligned]
  rw [fmap_top, fmap_top, push_top, image_eq_top_iff]
  infer_instance

lemma bot (e : Span F) (X : R) : e.Match (⊥ : Subobject (F.obj X)) ⊥ := by
  simp only [aligned]
  rw [fmap_bot, fmap_bot, push_bot]

lemma inf (ha : e.Match a u) (hb : e.Match b v) : e.Match (a ⊓ b) (u ⊓ v) := by
  simp only [aligned] at *
  rw [fmap_inf, fmap_inf, push_inf, ha, hb]

lemma sup (ha : e.Match a u) (hb : e.Match b v) : e.Match (a ⊔ b) (u ⊔ v) := by
  simp only [aligned] at *
  rw [fmap_sup, fmap_sup, push_sup, ha, hb]

lemma le_iff (ha : e.Match a u) (hb : e.Match b v) : a ≤ b ↔ u ≤ v := by
  rw [← dirDist_eq_zero, ← dirDist_eq_zero, dirDist, dirDist, ha.size_eq, (ha.inf hb).size_eq]

lemma push (ha : e.Match a u) (f : X ⟶ Y) :
    e.Match (a.push (F.map f)) (u.push (e.P.map f)) := by
  have h : e.old.map (F.map f) ≫ (ic e Y).hom =
      (ic e X).hom ≫ e.fresh.map (e.P.map f) := e.iso.hom.naturality f
  simp only [aligned] at *
  rw [fmap_push, fmap_push, ← push_comp, h, push_comp, ha]

lemma mapsTo_iff (ha : e.Match a u) {b' v'} (hb : e.Match b' v') (f : X ⟶ Y) :
    a.MapsTo (F.map f) b' ↔ u.MapsTo (e.P.map f) v' :=
  (ha.push f).le_iff hb

end Span.Match

/-! ## Applying to an assembly -/

namespace Extension

variable {P : Places} {R : Rig} {S : HSystem P R} {a : Assembly S}
  (e : Extension a.ready) {X Y : R}

structure Link (x : S.gen.pt X) (u : Subobject (e.P.obj (a.ι.obj (op X)))) : Prop where
  ind : IsInd x
  finite : S.h x ≠ ⊤
  common : e.Match (a.cut ⟨x,ind⟩) u

namespace Link

theorem exists_link {x : S.gen.pt X} (hx : IsInd x) (h : S.h x ≠ ⊤) :
    ∃ u, e.Link x u := by
  have hr := (a.rat_cut 0 ⟨x,hx⟩).mpr h
  obtain ⟨u,hu⟩ := e.exists_match _ _ hr
  exact ⟨u,hx,h,hu⟩

theorem zero (X : R) : e.Link (0 : S.gen.pt X) ⊤ := by
  refine ⟨isInd_zero, by simp, ?_⟩
  rw [a.cut_zero _ rfl]
  exact Span.Match.top ..

theorem one (X : R) : e.Link (shift 1 (0 : S.gen.pt X)) ⊥ := by
  refine ⟨isInd_top, by simp, ?_⟩
  rw [a.cut_one _ rfl]
  exact Span.Match.bot ..

variable {e} {x : S.gen.pt X} {u : Subobject (e.P.obj (a.ι.obj (op X)))}

theorem size_eq (hx : e.Link x u) : size u = wt X * (1 - vol x) :=
  hx.common.size_eq.symm.trans (a.size_cut _)

theorem carry_iff {y : S.gen.pt Y} {v}
    (hx : e.Link x u) (hy : e.Link y v) (f : X ⟶ Y) :
    Raw.Carry x f y ↔ v.MapsTo (e.P.map (a.ι.map f.op)) u :=
  (a.carry_iff ⟨x,hx.ind⟩ f ⟨y,hy.ind⟩).trans (hy.common.mapsTo_iff hx.common _)

theorem act (hx : e.Link x u) (i : X ≅ Y) :
    e.Link (i ◃ x) (u.push (e.P.map (a.ι.map i.inv.op))) := by
  refine ⟨(Raw.isInd_act ..).mpr hx.ind, by simpa using hx.finite, ?_⟩
  rw [a.cut_act i ⟨x,hx.ind⟩ _ rfl]
  exact hx.common.push _

theorem blk {Z : R} {y : S.gen.pt Y} {v}
    (hx : e.Link x u) (hy : e.Link y v) (d : SumFrame X Y Z) :
    e.Link d⟬x,y⟭
      (u.push (e.P.map (a.ι.map d.fst.op)) ⊔ v.push (e.P.map (a.ι.map d.snd.op))) := by
  refine ⟨(Raw.isInd_blk ..).mpr ⟨hx.ind,hy.ind⟩, ?_, ?_⟩
  · simp only [S.h_blk, ne_eq, Cost.shareN_top, not_or]
    exact ⟨hx.finite, hy.finite⟩
  · rw [a.cut_blk d ⟨x,hx.ind⟩ ⟨y,hy.ind⟩ _ rfl]
    exact (hx.common.push _).sup (hy.common.push _)

theorem left (hx : e.Link x u) (Y : R) :
    e.Link (x ⊗ₛ (0 : S.gen.pt Y))
      ((leftCut e.P (a.ι.obj (op Y)) u).push (e.P.map (μ a.ι (op X) (op Y)))) := by
  refine ⟨(Raw.isInd_ten_zero ..).mpr hx.ind, by simpa using hx.finite, ?_⟩
  rw [a.cut_left ⟨x,hx.ind⟩ Y _ rfl]
  exact (e.match_left hx.common _).push _

theorem right (hx : e.Link x u) (Y : R) :
    e.Link ((0 : S.gen.pt Y) ⊗ₛ x)
      ((rightCut e.P (a.ι.obj (op Y)) u).push (e.P.map (μ a.ι (op Y) (op X)))) := by
  refine ⟨(Raw.isInd_zero_ten ..).mpr hx.ind, by simpa using hx.finite, ?_⟩
  rw [a.cut_right Y ⟨x,hx.ind⟩ _ rfl]
  exact (e.match_right hx.common _).push _

theorem inf_sup {y : S.gen.pt X} {v} (hx : e.Link x u) (hy : e.Link y v) :
    e.Link (x ⊓ y) (u ⊔ v) ∧ e.Link (x ⊔ y) (u ⊓ v) := by
  have h := WithTop.add_ne_top.mp (ne_top_of_le_ne_top
    (WithTop.add_ne_top.mpr ⟨hx.finite,hy.finite⟩) (S.h_submod x y))
  refine ⟨⟨hx.ind.inf hy.ind, h.1, ?_⟩, ⟨hx.ind.sup hy.ind, h.2, ?_⟩⟩
  · rw [a.cut_inf ⟨x,hx.ind⟩ ⟨y,hy.ind⟩ _ rfl]
    exact hx.common.sup hy.common
  · rw [a.cut_sup ⟨x,hx.ind⟩ ⟨y,hy.ind⟩ _ rfl]
    exact hx.common.inf hy.common

theorem rat (hx : e.Link x u) (z : Refs S X) : (e.scheme.degree (a.mark z)).Rat u :=
  ne_bot_of_le_ne_bot ((a.rat_cut z _).mpr hx.finite) (e.lower _ hx.common)

theorem price (hx : e.Link x u) {r : ℝ} (h : S.h x ≤ ↑r) :
    -(e.scheme.degree (a.mark 0)).val u ≤ wt X * r := by
  obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hx.finite
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (WithTop.coe_le_coe.mp (hs.le.trans h)) (wt_pos X).le)
  rw [neg_le, ← (hx.rat 0).le_iff, ← mul_neg, ← a.degree_zero ⟨x,hx.ind⟩ hs.symm]
  exact e.lower _ hx.common

theorem variation (hx : e.Link x u) (z : Refs S X) :
    (e.scheme.degree (a.mark z)).val u =
    (e.scheme.degree (a.mark 0)).val u + wt X * (z.charge x - z.volume) := by
  have ho (w : Refs S X) := (a.rat_cut w ⟨x,hx.ind⟩).mpr hx.finite
  rw [add_comm, ← sub_eq_iff_eq_add, e.difference _ _ hx.common (ho z),
      sub_eq_iff_eq_add, add_comm, ← WithBot.coe_eq_coe, WithBot.coe_add, (ho 0).coe, (ho z).coe]
  exact a.degree_vs_zero z _

end Link

theorem len_obj (X : R) : len (e.P.obj (a.ι.obj (op X))) = wt X := by
  simpa using (Link.zero e X).size_eq

theorem zero_nonpos (u : Subobject (e.P.obj (a.ι.obj (op X)))) :
    e.scheme.degree (a.mark 0) u ≤ 0 := by
  rw [a.mark_zero]
  exact e.base_nonpos _ _

theorem zero_total (X : R) :
    (e.scheme.degree (a.mark (0 : Refs S X))).val ⊤ = 0 := by
  rw [← WithBot.coe_eq_coe, (Degree.rat_top _).coe, e.top, a.degree_top]
  simp

end Extension

/-! ## Full sublattices -/

namespace Scheme.Model

variable {R G : Type}
    [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory G] [Abelian G] [Length G]
    [MonoidalCategory G] [SymmetricCategory G] [Linear ℚ G]
    [TensorExact G] [Length.Complete G] [Length.Multiplicative G]
    {D : Decoration R} {F : R ⥤ G} [F.Additive] [F.Braided]
    {s : Scheme D F} (m : s.Model) {X Y Z : R}

/-- An inclusion of symbol bundles over the generic identity. -/
structure Inc (x₁ x₀ : D.Mark X) where
  f : m.obj x₁ ⟶ m.obj x₀
  generic : m.arith.η.map f = 𝟙 (F.obj X)

namespace Inc

variable {m}
  {x₁ x₀ : D.Mark X} {y₁ y₀ : D.Mark Y}
  (i : m.Inc x₁ x₀) (j : m.Inc y₁ y₀)

def sub : Subobject (m.obj x₀) := imageSubobject i.f

lemma mono : Mono i.f :=
  (mono_generic_iff _).mp (by rw [i.generic]; infer_instance)

lemma full : liftCut i.sub = ⊤ := by
  rw [sub, liftCut_image, i.generic, image_eq_top_iff]
  infer_instance

lemma self (i : m.Inc x₀ x₀) : i.sub = ⊤ := by
  have h : i.f = 𝟙 _ := generic_map_injective (by rw [i.generic, m.arith.η.map_id]; rfl)
  rw [sub, image_eq_top_iff, h]
  infer_instance

lemma degree {u : Cut (m.obj x₀)} (hu : Rational u) :
    subdeg (sat u ⊓ i.sub) = (s.degree x₁).val u := by
  have := i.mono
  erw [inf_comm, sub, ← push_pull, subdeg_push_mono, ← hu.sat_pull, subdeg_sat,
      m.cutDeg_obj _ _ (hu.pull _), pullCut, i.generic, pull_id]

lemma maps (g : m.obj x₀ ⟶ m.obj y₀) (h : m.obj x₁ ⟶ m.obj y₁)
    (e : m.arith.η.map g = m.arith.η.map h) :
    i.sub.MapsTo g j.sub := by
  have k : i.f ≫ g = h ≫ j.f := generic_map_injective (by
    erw [m.arith.η.map_comp, m.arith.η.map_comp, i.generic, j.generic,
        Category.id_comp, Category.comp_id, e])
  rw [MapsTo, sub, sub, ← image_comp, k]
  exact imageSubobject_comp_le _ _

lemma tensor {z₁ z₀ : D.Mark Z} (k : m.Inc z₁ z₀)
    (g : m.obj x₀ ⊗ m.obj y₀ ⟶ m.obj z₀)
    (h : m.obj x₁ ⊗ m.obj y₁ ≅ m.obj z₁)
    (e : μ m.arith.η (m.obj x₀) (m.obj y₀) ≫ m.arith.η.map g =
         μ m.arith.η (m.obj x₁) (m.obj y₁) ≫ m.arith.η.map h.hom) :
    k.sub = (i.sub.tensor j.sub).push g := by
  have p : (i.f ⊗ₘ j.f) ≫ g = h.hom ≫ k.f := generic_map_injective (by
    erw [m.arith.η.map_comp, m.arith.η.map_comp, ← cancel_epi (μ _ _ _),
        ← μ_natural_assoc, i.generic, j.generic, id_tensorHom_id, Category.id_comp, e,
        k.generic, Category.comp_id])
  rw [sub, sub, sub, tensor_image, ← image_comp, p, image_comp_epi]

lemma right_equiv {A : Arith} {X Y : A.C} (e : X ⊗ Y ≅ 𝟙_ A.C) :
    (tensorRight X).IsEquivalence := by
  let mk {B C : A.C} (g : B ⊗ C ≅ 𝟙_ A.C) :=
    (tensorRightTensor B C).symm ≪≫ (tensoringRight A.C).mapIso g ≪≫ rightUnitorNatIso A.C
  exact Functor.IsEquivalence.mk' (tensorRight Y) (mk e).symm (mk ((β_ Y X) ≪≫ e))

lemma invertible {Y : m.arith.C} (g : m.obj x₁ ⊗ Y ≅ 𝟙_ m.arith.C) :
    (tensorRight (i.sub : m.arith.C)).IsEquivalence := by
  have := i.mono
  rw [sub, imageSubobject_mono]
  exact right_equiv (whiskerRightIso (underlyingIso i.f) Y ≪≫ g)

end Inc

/-! ## Lifted cylinders -/

variable {x : D.Mark X} {y : D.Mark Y} {z : D.Mark Z}

lemma left_lift (g : m.obj x ⊗ m.obj y ⟶ m.obj z) (f : X ⊗ Y ⟶ Z)
    (h : μ m.arith.η (m.obj x) (m.obj y) ≫ m.arith.η.map g = μ F X Y ≫ F.map f)
    (u : Cut (m.obj x)) :
    pushCut g (u ⊗ₖ ⊤) = (leftCut F Y u).push (F.map f) := by
  erw [pushCut, tensorCut, leftCut, ← image_comp, ← image_comp]
  simp only [tensorHom_def', Category.assoc, μIso_hom]
  rw [image_comp_epi, h]
  rfl

lemma right_lift (g : m.obj x ⊗ m.obj y ⟶ m.obj z) (f : X ⊗ Y ⟶ Z)
    (h : μ m.arith.η (m.obj x) (m.obj y) ≫ m.arith.η.map g = μ F X Y ≫ F.map f)
    (u : Cut (m.obj y)) :
    pushCut g (⊤ ⊗ₖ u) = (rightCut F X u).push (F.map f) := by
  erw [pushCut, tensorCut, rightCut, ← image_comp, ← image_comp]
  simp only [tensorHom_def, Category.assoc, μIso_hom]
  rw [image_comp_epi, h]
  rfl

lemma neutral (x : D.Mark X) (ht : (s.degree x).val ⊤ = 0)
    (h : ∀ u, s.degree x u ≤ 0) :
    Neutral (m.obj x) := by
  refine ⟨?_,?_⟩
  · rw [m.deg_obj,ht]
  · intro t
    refine (subdeg_le_cutDeg t).trans ?_
    have hr : Rational (liftCut t) := ⟨t,rfl⟩
    have hh := (m.rational_obj x _).mp hr
    rw [m.cutDeg_obj _ _ hr]
    exact hh.ge_iff.mp (h _)

end Scheme.Model

/-! ## The extension model as a view -/

variable {P : Places} {R : Rig}

namespace Extension

variable {S : HSystem P R} {a : Assembly S}
    (e : Extension a.ready) (m : e.scheme.Model)

def pattern (a : Assembly S) : a.D.Pattern a.ι where
  mark X := a.mark (0 : Refs S X.unop)
  shear f := a.shear _ _ f.unop (Refs.carry_zero _)
  tensor X Y := by
    have h := a.tensor (0 : Refs S X.unop) (0 : Refs S Y.unop)
    simpa using h
  unit := a.unit

variable {X Y : R}

lemma rational {x : S.gen.pt X} {u : Cut (m.obj (a.mark (0 : Refs S X)))}
    (hx : e.Link x u) : Rational u :=
  (m.rational_obj ..).mpr (hx.rat 0)

def hor : Horizontal S.toSystem S.h m.arith where
  F := m.functor (pattern a)
  neutral' X := m.neutral _ (e.zero_total X.unop) (fun u => e.zero_nonpos u)
  mass_obj X := e.len_obj X
  Matches := e.Link
  exists_matches := Link.exists_link e
  ind' hx := hx.ind
  rational' hx := e.rational m hx
  size_cut' hx := hx.size_eq
  price' hx _ hh := by
    erw [m.cutDeg_obj _ _ (e.rational m hx)]
    exact hx.price hh
  carry_iff' hx _ _ hy f := by rw [m.generic_map]; exact hx.carry_iff hy f
  inf' hx hy := (hx.inf_sup hy).1
  sup' hx hy := (hx.inf_sup hy).2
  act' hx i := by rw [pushCut, m.generic_map]; exact hx.act i
  blk' hx hy d := by rw [pushCut, pushCut, m.generic_map, m.generic_map]; exact hx.blk hy d
  left' hx Y := by
    erw [m.left_lift _ _ (m.generic_μ ..)]
    exact hx.left Y
  right' hy X := by
    erw [m.right_lift _ _ (m.generic_μ ..)]
    exact hy.right X
  matches_zero := Link.zero e
  matches_one := Link.one e

lemma inhabited_inc {z : Refs S X} (hz : 0 ≤ z) :
    Nonempty (m.Inc (a.mark z) (a.mark 0)) := by
  obtain ⟨g,hg⟩ := m.lift_of_shear _ _ _
    (a.shear _ _ _ ((Refs.pred S).carry_id.mpr hz))
  exact ⟨⟨g,by simpa using hg⟩⟩

def inc {z : Refs S X} (hz : 0 ≤ z) : m.Inc (a.mark z) (a.mark 0) :=
  (e.inhabited_inc m hz).some

open scoped Classical in
def lattice (z : Refs S X) : Subobject ((e.hor m).F.obj (op X)) :=
  if hz : 0 ≤ z then (e.inc m hz).sub else ⊤

lemma lattice_eq {z : Refs S X} (hz : 0 ≤ z) :
    e.lattice m z = (e.inc m hz).sub := _root_.dite_eq_left hz

lemma const_cancel (v : P) (t : ℝ) :
    (Refs.const S v t X).ten (Refs.const S v (-t) (𝟙_ R)) = 0 := by
  ext u
  rcases eq_or_ne u v with rfl | h
  · simp [Refs.const, Raw.shift_ten, Raw.ten_shift]
  · simp [Refs.const,h]

def view : View S m.arith where
  toHorizontal := e.hor m
  L := e.lattice m
  L_zero X := by rw [e.lattice_eq m le_rfl]; exact (e.inc m le_rfl).self
  full hz := by rw [e.lattice_eq m hz]; exact (e.inc m hz).full
  L_carry hz hw hf := by
    rw [e.lattice_eq m hz, e.lattice_eq m hw]
    obtain ⟨g,hg⟩ := m.lift_of_shear _ _ _ (a.shear _ _ _ hf)
    exact (e.inc m hw).maps (e.inc m hz) _ g ((m.generic_map (pattern a) _).trans hg.symm)
  L_ten {X Y z w} hz hw := by
    have h := Refs.ten_nonneg hz hw
    rw [e.lattice_eq m h, e.lattice_eq m hz, e.lattice_eq m hw]
    obtain ⟨g,hg⟩ := m.lift_of_tensor _ _ _ (a.tensor z w)
    exact (e.inc m hz).tensor (e.inc m hw) (e.inc m h) _ g
      ((m.generic_μ (pattern a) _ _).trans hg.symm)
  invertible v t ht := by
    rw [e.lattice_eq m (Refs.const_nonneg _ ht)]
    have h := a.tensor (Refs.const S v t (𝟙_ R)) (Refs.const S v (-t) (𝟙_ R))
    rw [const_cancel] at h
    obtain ⟨g,_⟩ := m.lift_of_tensor _ _ _ h
    exact (e.inc m _).invertible (g ≪≫ (e.hor m).F.mapIso (ρ_ (𝟙_ _))
      ≪≫ (εIso (e.hor m).F).symm)
  degree hz _ _ hx := by
    have hr := e.rational m hx
    erw [e.lattice_eq m hz,(e.inc m hz).degree hr,m.cutDeg_obj _ _ hr]
    exact Link.variation hx _

end Extension

/-! ## Putting it together -/

open P2.Gauss P2.Clone

namespace Extension

variable {S : HSystem P R} {a : Assembly S} [Linear ℚ a.G] (e : Extension a.ready)

abbrev card (X : a.C) : Card (TensorCat.of e.B) (TensorCat.of a.G) :=
  ⟨e.P.obj X, a.F.obj X, fun U V => e.Match V U⟩

lemma valid : Valid (fun z => ∃ X, z = e.card X) where
  reads := by
    rintro _ ⟨X,rfl⟩
    exact ⟨fun U V => e.Match V U,
      ⟨Span.Match.bot .., fun h k => h.inf k, fun h k => h.sup k, fun h => h.size_eq.symm⟩,
      Span.Match.top .., fun _ _ h => h⟩
  tensor := by
    rintro _ _ ⟨X,rfl⟩ ⟨Y,rfl⟩
    refine ⟨_, ⟨X ⊗ Y,rfl⟩, μIso e.P X Y, μIso a.F X Y, ?_⟩
    rintro _ _ (⟨U,V,h,rfl,rfl⟩|⟨U,V,h,rfl,rfl⟩)
    · erw [tensor_top,tensor_top,fmap_def,fmap_def,← image_comp,← image_comp]
      exact e.match_left h Y
    · erw [top_tensor,top_tensor,fmap_def,fmap_def,← image_comp,← image_comp]
      exact e.match_right h X

end Extension

public theorem Impl.exists_realization (S : HSystem P R)
    {l : Set Law} (h : Approx.Warm l)
    (g : ∀ L ∈ l, S.gen.Obeys L) :
    ∃ (A : Arith.{0}) (r : Realization S.toSystem S.h A),
      FrameCompat A ∧ ∃ d : Desk (TensorCat.of A.G),
      ∀ X : R, d.Covers (A.η.obj (r.F.obj (op X))) (fun U => ∃ x, r.Matches x U) := by
  obtain ⟨R',T,hT,laws,⟨i⟩⟩ := stabilize S
  have ob L hl := laws L (g L hl)
  obtain ⟨a⟩ := assemble T hT
  let := a.linear h ob
  obtain ⟨e⟩ := a.ready.exists_extension
  obtain ⟨m⟩ := e.scheme.exists_model e.framed
  refine ⟨m.arith, (e.view m).realize.restrict i, m.frameCompat,
    ⟨TensorCat.of a.G,a.gaussian h ob,e.valid.world⟩, fun X => ?_⟩
  change Desk.Covers (C := TensorCat.of m.arith.G) _
    (m.arith.η.obj ((e.view m).realize.F.obj (op (i.F.obj X))))
    (fun U => ∃ x : S.gen.pt X, (e.view m).realize.Matches (i.gen.map x) U)
  rw [View.realize_horizontal]
  refine ⟨_,_, e.valid.keeps ⟨a.ι.obj (op (i.F.obj X)),rfl⟩, ?_⟩
  rintro U ⟨x,hx⟩
  exact ⟨_, (show e.Link (i.gen.map x) U from hx).common⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
