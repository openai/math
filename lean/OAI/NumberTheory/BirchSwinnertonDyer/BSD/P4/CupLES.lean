module

public import OAI.NumberTheory.BirchSwinnertonDyer.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TreeWireSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Segment.Exact

/-!
# Čech boundary at the first cup

We often want to identify sections of the quotient with sections of a band
(by restriction to a common pole and a fixed marker). The same applies for
a sum of bands. We prove the Čech facts once, allowing any such identification.
Then we use them for a single marker in an integral wire window.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.SlotLES

open P2 SharedCat Limits

attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type*} [Finite I] [LinearOrder I]
variable {C : Type*} [Category* C] [Abelian C]

/-- Čech cohomology in degree i. -/
abbrev H (I : Type*) [Finite I] [LinearOrder I] (C : Type*) [Category* C] [Abelian C]
    (i : ℤ) : (Chart I ⥤ C) ⥤ C :=
  (cech I).cochainFunctor ⋙ HomologicalComplex.homologyFunctor _ _ i

variable {X Y Z : Chart I ⥤ C} {M : C} {f : X ⟶ Y} {g : Y ⟶ Z}

abbrev zeroIso (X : Chart I ⥤ C) :
    ((cech I).cochainFunctor.obj X).homology 0 ≅ (sections I C).obj X :=
  Cech.zeroIso X

/-- Identify sections of the quotient by an iso ξ. -/
def boundary (h : IsSES f g) (ξ : (sections I C).obj Z ≅ M) : M ⟶ (H I C 1).obj X :=
  ((zeroIso Z) ≪≫ ξ).inv ≫ (h.map (cech I).cochainFunctor).δ' 0 1 (by decide)

variable (h : IsSES f g) (ξ : (sections I C).obj Z ≅ M)
open _root_.HomologicalComplex HomologicalComplex

@[reassoc]
lemma zero_nat (a : X ⟶ Y) :
    (zeroIso X).hom ≫ (sections I C).map a =
      homologyMap ((cech I).cochainFunctor.map a) 0 ≫ (zeroIso Y).hom :=
  (Cech.zeroIso_naturality a).symm

@[reassoc]
lemma boundary_hom :
    (zeroIso Z ≪≫ ξ).hom ≫ boundary h ξ = (h.map (cech I).cochainFunctor).δ' 0 1 (by decide) :=
  Iso.hom_inv_id_assoc ..

lemma upper (hX : IsZero ((sections I C).obj X)) (hY : IsZero ((H I C 1).obj Y)) :
    IsSES ((sections I C).map g ≫ ξ.hom) (boundary h ξ) := by
  have s := h.map (cech I).cochainFunctor
  refine IsSES.of_iso ⟨s.exact₃' 0 1 (by decide),
    (s.exact₂ _).mono_iff.mpr ((zeroIso X).isZero_iff.mpr hX |>.eq_of_src ..),
    (s.exact₁' ..).epi_iff.mpr (hY.eq_of_tgt ..)⟩
    (zeroIso Y) (zeroIso Z ≪≫ ξ) (Iso.refl _) ?_ ?_
  · exact zero_nat_assoc g ξ.hom
  · exact (boundary_hom h ξ).trans (Category.comp_id _).symm

lemma lower (hY : IsZero ((sections I C).obj Y)) (hZ : IsZero ((H I C 1).obj Z)) :
    IsSES (boundary h ξ) ((H I C 1).map f) := by
  have s := h.map (cech I).cochainFunctor
  refine IsSES.of_iso ⟨s.exact₁' 0 1 (by decide),
    (s.exact₃' ..).mono_iff.mpr ((zeroIso Y).isZero_iff.mpr hY |>.eq_of_src ..),
    (s.exact₂ _).epi_iff.mpr (hZ.eq_of_tgt ..)⟩
    (zeroIso Z ≪≫ ξ) (Iso.refl _) (Iso.refl _) ?_ ?_
  · exact (boundary_hom h ξ).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

include h in
lemma vanishing
    (hX : IsZero ((sections I C).obj X))
    (hY : ∀ i, i ≠ 0 → IsZero ((H I C i).obj Y))
    (hZ : ∀ i, i ≠ 0 → IsZero ((H I C i).obj Z))
    (i : ℤ) (ne : i ≠ 1) :
    IsZero ((H I C i).obj X) := by
  by_cases e : i = 0
  · subst i; exact (zeroIso X).isZero_iff.mpr hX
  · exact (((h.map (cech I).cochainFunctor).exact₁' (i-1) i (by omega)).isZero
      (hZ (i-1) (by omega)) (hY i e))

/-- Boundary naturality. -/
lemma naturality
    {X' Y' Z' : Chart I ⥤ C} {M' : C} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (h' : IsSES f' g') (ξ' : (sections I C).obj Z' ≅ M')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c)
    (u : M ⟶ M') (hu : ξ.hom ≫ u = (sections I C).map c ≫ ξ'.hom) :
    u ≫ boundary h' ξ' = boundary h ξ ≫ (H I C 1).map a := by
  have e : (zeroIso Z ≪≫ ξ).hom ≫ u =
      homologyMap ((cech I).cochainFunctor.map c) 0 ≫ (zeroIso Z' ≪≫ ξ').hom := by
    rw [Iso.trans_hom, Category.assoc, hu, zero_nat_assoc, Iso.trans_hom]
  rw [← cancel_epi (zeroIso Z ≪≫ ξ).hom, boundary_hom_assoc,
    ← Category.assoc, e, Category.assoc, boundary_hom]
  apply IsSES.δ'_natural (b := (cech I).cochainFunctor.map b)
  · rw [← Functor.map_comp, hf, Functor.map_comp]
  · rw [← Functor.map_comp, hg, Functor.map_comp]

end BSD.P4.SlotLES

namespace BSD.P4

open P2 SharedCat Limits

namespace Places

variable {I : Type} {u : I → ℝ}

/-- A bump and the corresponding depth endpoints. -/
structure Shot (v : Places u) (a b : Caps u) (k l : Ctrl u ℝ) : Prop where
  bump : v.Bump a b
  start : v.get b = -k
  stop : v.get a = -l

namespace Shot

variable {v : Places u} {a b : Caps u} {k l : Ctrl u ℝ} (s : v.Shot a b k l)

lemma of_bump (h : v.Bump a b) : v.Shot a b (-v.get b) (-v.get a) :=
  ⟨h,(neg_neg _).symm,(neg_neg _).symm⟩

lemma put (hl : v.get a = -l) (le : k ≤ l) : v.Shot a (v.set a (-k)) k l := by
  refine ⟨?_, v.get_set .., hl⟩
  simpa only [← hl,set_get] using Bump.sets v a (neg_le_neg le)

include s

lemma le : a ≤ b := s.bump.le

lemma start' : k = -v.get b := by rw [s.start, neg_neg]
lemma stop' : l = -v.get a := by rw [s.stop, neg_neg]
lemma valid : k ≤ l := by
  rw [s.start',s.stop']
  exact neg_le_neg s.bump.get

lemma set_eq : v.set a (-k) = b := by
  calc
    _ = v.set (v.set b (v.get a)) (-k) := by rw [s.bump.back]
    _ = b := by rw [set_set, ← s.start, set_get]

lemma mono {a' b' k' l'} (s' : v.Shot a' b' k' l') (aa : a ≤ a') (hk : k' ≤ k) :
    b ≤ b' := by
  simpa only [s.set_eq,s'.set_eq] using v.set_mono aa (neg_le_neg hk)

end Shot

lemma shotBump (v : Places u) (a : Caps u) (t) :
    v.Shot a (v.bump a t) (-v.get (v.bump a t)) (-v.get a) :=
  Shot.of_bump fun i => ⟨v.le_bump a t i, fun {w} ne => by simp [bump,ne]⟩

end Places

namespace WX

variable {C : Context} (W : WX C)

abbrev slotH1 := SlotLES.H W.I (Obj W.vp) 1

abbrev slotΓ := sections W.I (Obj W.vp)

variable {W}

namespace Box

abbrev leafChart (z : W.Box) : Chart W.I ⥤ Obj W.vp := z.slot.obj z.d

namespace Refines

variable {x y z : W.Box}

abbrev leafChart (h : x.Refines y) : x.leafChart ⟶ y.leafChart := h.sends.chart

lemma leaf_id (h : x.Refines x) : h.leafChart = 𝟙 _ := h.sends.chart_id

@[reassoc]
lemma leaf_comp (h : x.Refines y) (k : y.Refines z) :
    h.leafChart ≫ k.leafChart = (h.trans k).leafChart :=
  h.sends.chart_comp k.sends

lemma leaf_iso {t : W.Tray} {a b : W.T}
    (h : (t.box a).Refines (t.box b)) (m : IsIso (t.slot.map (homOfLE h.d))) :
    IsIso h.leafChart := by
  change IsIso h.sends.chart
  rw [SendsG.chart_eq_map]
  exact m

lemma leaf_iso_tray (h : x.Refines y) (e : x.toTray = y.toTray)
    (m : IsIso (x.slot.map (homOfLE h.d))) :
    IsIso h.leafChart := by
  obtain ⟨t,a⟩ := x
  obtain ⟨u,b⟩ := y
  change t = u at e; subst u
  exact leaf_iso (t := t) (a := a) (b := b) h m

end Refines

lemma Sound.cup_vanish {z : W.Box} (h : z.Sound) {n : ℤ} (ne : n ≠ 0) :
    IsZero ((SlotLES.H _ _ n).obj z.leafChart) :=
  h.conc.isZero n ne

end Box

namespace WireBox

variable (x : W.WireBox) {v : W.Plc} {a b : W.Cap} {k l : W.Depth}

/-- Slot Čech cohomology in degree one. -/
abbrev hOne (a) := W.slotH1.obj (x.boxE a).leafChart

/-- Increase on degree one. -/
abbrev hRise (ab : a ≤ b) : x.hOne a ⟶ x.hOne b :=
  W.slotH1.map (x.refinesE ab).leafChart

lemma hRise_refl (a : W.Cap) : x.hRise (le_refl a) = 𝟙 _ := by
  rw [hRise,Box.Refines.leaf_id,CategoryTheory.Functor.map_id]

namespace Valid

variable {x} (hx : x.Valid)

include hx in
lemma cup_away (v : W.Plc) (t) (ab : a ≤ b) (e : v.get a = v.get b) :
    IsIso (x.refinesR v t ab).leafChart :=
  (x.refinesR v t ab).leaf_iso_tray (by rw [boxR_tray,boxR_tray]) (hx.isoR_map v t ab e)

include hx in
lemma shot_ses (s : v.Shot a b k l) :
    IsSES (x.refinesE s.le).leafChart
      (x.refinesER v (l-k) (le_refl b)).leafChart := by
  have ek := s.start'
  have el := s.stop'
  subst k l
  exact (x.segment_bump s.bump).chart (hx.blankR ..)

/-- The single marker boundary in band coordinates. -/
def delta (s : v.Shot a b k l) : x.secB v k l ⟶ x.hOne a :=
  SlotLES.boundary (hx.shot_ses s) (hx.toBand v b k l s.start)

lemma delta_upper (s : v.Shot a b k l) (ha : x.Low a) (hb : x.High b) :
    IsSES (hx.read v l s.start'.le) (hx.delta s) := by
  rw [hx.read_eq v l _ le_rfl s.start]
  exact SlotLES.upper (hx.shot_ses s) (hx.toBand v b k l s.start)
    (hx.low _ ha) ((hx.soundE hb).cup_vanish one_ne_zero)

lemma delta_lower (s : v.Shot a b k l) (hb : x.Low b) :
    IsSES (hx.delta s) (x.hRise s.le) :=
  SlotLES.lower (hx.shot_ses s) (hx.toBand v b k l s.start)
    (hx.low _ hb) ((hx.soundR ..).cup_vanish one_ne_zero)

include hx in
lemma low_concentrated (ha : x.Low a) (n : ℤ) (ne : n ≠ 1) :
    IsZero ((SlotLES.H _ _ n).obj (x.boxE a).leafChart) := by
  let v : W.Plc := Places.const _ .two
  have hb : x.High (v.bump a x.ceil) := v.high_bump _ _
  exact SlotLES.vanishing (hx.shot_ses (v.shotBump a x.ceil)) (hx.low _ ha)
    (fun _ => (hx.soundE hb).cup_vanish) (fun _ => (hx.soundR ..).cup_vanish) n ne

variable {a' b' : W.Cap} {k' l' : W.Depth}

/-- Single marker boundary square for compatible chart arrows. -/
lemma delta_natural {y : W.WireBox} (hy : y.Valid)
    (s : v.Shot a b k l) (s' : v.Shot a' b' k' l')
    (f : (x.boxE a).leafChart ⟶ (y.boxE a').leafChart)
    (g : (x.boxE b).leafChart ⟶ (y.boxE b').leafChart)
    (h : (x.boxR v b (l-k)).leafChart ⟶ (y.boxR v b' (l'-k')).leafChart)
    (hf : f ≫ (y.refinesE s'.le).leafChart = (x.refinesE s.le).leafChart ≫ g)
    (hg : g ≫ (y.refinesER v (l'-k') le_rfl).leafChart =
      (x.refinesER v (l-k) le_rfl).leafChart ≫ h)
    (u : x.secB v k l ⟶ y.secB v k' l')
    (hu : (hx.toBand _ _ k l s.start).hom ≫ u =
      W.slotΓ.map h ≫ (hy.toBand _ _ k' l' s'.start).hom) :
    u ≫ hy.delta s' = hx.delta s ≫ W.slotH1.map f :=
  SlotLES.naturality (hx.shot_ses s) _ (hy.shot_ses s') _ f g h hf hg u hu

lemma delta_rise (s : v.Shot a b k l) (s' : v.Shot a' b' k' l')
    (aa : a ≤ a') (hk : k' ≤ k) (hl : l' ≤ l) :
    (x.refinesB v hk hl).hom ≫ hx.delta s' = hx.delta s ≫ x.hRise aa := by
  have bb := s.mono s' aa hk
  refine hx.delta_natural hx s s'
    (x.refinesE aa).leafChart (x.refinesE bb).leafChart
    (x.refines_mark _ bb s.start s'.start hl).leafChart ?_ ?_ _
    (hx.toBand_tr _ s.start s'.start bb hk hl)
  · rw [Box.Refines.leaf_comp, Box.Refines.leaf_comp]
  · rw [Box.Refines.leaf_comp, Box.Refines.leaf_comp]

end Valid
end WireBox
end WX
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
