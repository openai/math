module

public import OAI.NumberTheory.Langlands.BUP.UltraAPI
public import OAI.NumberTheory.Langlands.Price.IntegralSplit
import OAI.NumberTheory.Langlands.BUP.UltraHom
import OAI.NumberTheory.Langlands.Price.IntegralBasic
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic
import OAI.NumberTheory.Langlands.Cuts.Trunc
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Bounded ultraproducts: integer prices

Cuts transfer to ordinary-price ultraproducts in the integer case,
without adjusting levels. Every object of the heart comes from a family
of heart objects, and arrows can be represented as roofs through heart
families. Orthogonal splitting also transfers.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BUP

open DG CategoryTheory Limits Filter Topology

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {P : Prices C}

/-- A match with integral prices. -/
public structure IntegralMatch (K : BUP U C) (P : Prices C) : Prop
    extends K.Matches (series U P) where
  integral : ∀ i, (P i).IsIntegral

namespace IntegralMatch

variable (t : K.IntegralMatch P)

/-- Resulting price. -/
public abbrev price := K.nowPrice P t.priced

variable {X Y : K.pre.Obj} {p : ℝ}

include t

/-- Cut a representative above. -/
def upper (p : ℝ) (X : K.pre.Obj) : K.pre.Obj :=
  have h := t.bulk.mp X.2
  ⟨fun i => (P i).upper p (X.1 i), t.bulk.mpr (by
    obtain ⟨a,b,ab⟩ := h.band
    obtain ⟨r,m⟩ := h.mass
    exact ⟨⟨p,b,ab.mono fun i e => (((P i).cut ..).ioc e).1⟩,
      ⟨r,m.mono fun i e => ((P i).mass_upper_le ..).trans e⟩⟩)⟩

/-- Cut a representative below. -/
def lower (p : ℝ) (X : K.pre.Obj) : K.pre.Obj :=
  have h := t.bulk.mp X.2
  ⟨fun i => (P i).lower p (X.1 i), t.bulk.mpr (by
    obtain ⟨a,b,ab⟩ := h.band
    obtain ⟨r,m⟩ := h.mass
    exact ⟨⟨a,p,ab.mono fun i e => (((P i).cut ..).ioc e).2⟩,
      ⟨r,m.mono fun i e => ((P i).mass_lower_le ..).trans e⟩⟩)⟩

def inc (p) (X : K.pre.Obj) : t.upper p X ⟶ X :=
  K.hom (fun i => (P i).inc p (X.1 i))

def proj (p) (X : K.pre.Obj) : X ⟶ t.lower p X :=
  K.hom (fun i => (P i).proj p (X.1 i))

variable [Law] [U.CI]

lemma tri (p) (X) :
    K.cat.triCat.tri (K.q.h.map (t.inc p X)) (K.q.h.map (t.proj p X)) := by
  let := t.toMatches.valid.pre_stable
  apply K.q.exact
  apply (K.tri_iff ..).mpr
  intro i
  erw [inc,proj,K.eval_hom,K.eval_hom]
  exact (P i).cut_tri p _

lemma vanishes (h : ∀ᶠ i in U.f, (P i).r p (X.1 i) = 0) :
    t.price.r p (K.ob X) = 0 := by
  refine (t.toMatches.r p X).trans ?_
  exact tendsto_nhds_unique ((t.bulk.mp X.2).tendsto_r p)
    (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))

public lemma ge (h : ∀ᶠ i in U.f, (P i).Ge p (X.1 i)) :
    t.price.Ge p (K.ob X) :=
  t.price.ge_iff_r.mpr fun q w => t.vanishes (h.mono fun i e => (P i).ge_iff_r.mp e q w)

public lemma high (h : ∀ᶠ i in U.f, (P i).High p (X.1 i)) :
    t.price.High p (K.ob X) :=
  t.ge (h.mono fun i e => t.integral i _ _ ((t.integral i).high_floor.mp e))
    (Int.lt_floor_add_one p)

public lemma low (h : ∀ᶠ i in U.f, (P i).Low p (X.1 i)) :
    t.price.Low p (K.ob X) :=
  t.price.low_iff_r.mpr fun q w => t.vanishes (h.mono fun i e => (P i).low_iff_r.mp e q w)

lemma cut (p) (X) :
    t.price.IsCut p (K.ob (t.upper p X)) (K.ob X) (K.ob (t.lower p X)) :=
  ⟨t.high (Eventually.of_forall fun i => (P i).upper_high ..),
    t.low (Eventually.of_forall fun i => (P i).lower_low ..), (t.tri ..).ext⟩

lemma inc_iso (h : t.price.High p (K.ob X)) : IsIso (K.q.h.map (t.inc p X)) :=
  (t.tri ..).iso₁ ((t.cut ..).high_iff.mp h)

lemma proj_iso (h : t.price.Low p (K.ob X)) : IsIso (K.q.h.map (t.proj p X)) :=
  (t.tri ..).iso₂ ((t.cut ..).low_iff.mp h)

public lemma raw_high {W : K.cat.Obj} (h : t.price.High p W) :
    ∃ X : K.pre.Obj, (∀ i, (P i).High p (X.1 i)) ∧ Nonempty (K.ob X ≅ W) := by
  obtain ⟨X,⟨e⟩⟩ := t.toMatches.valid.exists_rep W
  have := t.inc_iso (t.price.high_iso h e.symm)
  exact ⟨t.upper p X, fun i => (P i).upper_high .., ⟨asIso (K.q.h.map (t.inc p X)) ≪≫ e⟩⟩

public lemma raw_low {W : K.cat.Obj} (h : t.price.Low p W) :
    ∃ X : K.pre.Obj, (∀ i, (P i).Low p (X.1 i)) ∧ Nonempty (K.ob X ≅ W) := by
  obtain ⟨X,⟨e⟩⟩ := t.toMatches.valid.exists_rep W
  have := t.proj_iso (t.price.low_iso h e.symm)
  exact ⟨t.lower p X, fun i => (P i).lower_low ..,
    ⟨(asIso (K.q.h.map (t.proj p X))).symm ≪≫ e⟩⟩

public lemma raw_band {q} {W : K.cat.Obj} (h : t.price.Ioc p q W) :
    ∃ X : K.pre.Obj, (∀ i, (P i).Ioc p q (X.1 i)) ∧ Nonempty (K.ob X ≅ W) := by
  obtain ⟨X,u,⟨e⟩⟩ := t.raw_high h.1
  have := t.proj_iso (t.price.low_iso h.2 e.symm)
  exact ⟨t.lower q X, fun i => ⟨((P i).cut ..).high_B (u i), (P i).lower_low ..⟩,
    ⟨(asIso (K.q.h.map (t.proj q X))).symm ≪≫ e⟩⟩

public theorem z_price : t.price.IsIntegral := by
  intro k W h p hp
  obtain ⟨X,u,⟨e⟩⟩ := t.raw_high h
  exact t.price.high_iso (t.ge (Eventually.of_forall fun i => t.integral i _ _ (u i)) hp) e

omit [Law] [U.CI] in
lemma raw_tri [Stable K.pre] (p) (X) : K.pre.triCat.tri (t.inc p X) (t.proj p X) := by
  apply (K.tri_iff ..).mpr
  intro i
  erw [inc,proj,K.eval_hom,K.eval_hom]
  exact (P i).cut_tri p _

lemma k_zero (s : ∀ i, (P i).OrthoSplit)
    (x : ∀ i, (P i).Low p (X.1 i)) (y : t.price.High p (K.ob Y)) (g : X ⟶ Y) :
    K.q.h.map g = 0 := by
  let := t.toMatches.valid.pre_stable
  obtain ⟨W,u⟩ := K.pre.triCat.exists_loop (t.lower p Y)
  obtain ⟨k,e⟩ := (t.raw_tri p Y).rot' u
  obtain ⟨r,hr⟩ := e.desc (k := 𝟙 _) (by
    apply K.pre_hom_ext
    intro i
    rw [Functor.map_zero]
    have sw := u.map (K.eval i).exact
    exact s i ((P i).low_shift sw ((P i).lower_low ..) (by linarith))
      ((P i).upper_high ..) _)
  have z : g ≫ r = 0 := by
    apply K.pre_hom_ext
    intro i
    rw [Functor.map_zero]
    exact s i (x i) ((P i).upper_high ..) _
  have := t.inc_iso y
  have st : K.q.h.map r ≫ K.q.h.map (t.inc p Y) = 𝟙 _ := by
    rw [← cancel_epi (K.q.h.map (t.inc p Y)), ← Category.assoc, ← K.q.h.map_comp, hr,
      K.q.h.map_id, Category.id_comp, Category.comp_id]
  rw [← Category.comp_id (K.q.h.map g), ← st, ← Category.assoc,
    ← K.q.h.map_comp, z, Functor.map_zero, zero_comp]

public theorem split (s : ∀ i, (P i).OrthoSplit) : t.price.OrthoSplit := by
  intro p X Y x y f
  obtain ⟨X',a,⟨e⟩⟩ := t.raw_low x
  obtain ⟨Y',⟨j⟩⟩ := t.toMatches.valid.exists_rep Y
  obtain ⟨Z,u,g,w,r⟩ := t.toMatches.valid.verdier.cospan
    (X := X') (Y := Y') (e.hom ≫ f ≫ j.inv)
  have z := t.k_zero s a (t.price.high_iso y (j.symm ≪≫ asIso (K.q.h.map u))) g
  rw [← cancel_mono j.inv, zero_comp, ← cancel_epi e.hom, comp_zero,
      ← cancel_mono (K.q.h.map u), zero_comp]
  exact r.trans z

lemma factor (l : ∀ i, (P i).Low p (X.1 i)) (g : Y ⟶ X) :
    ∃ g', t.proj p Y ≫ g' = g := by
  let := t.toMatches.valid.pre_stable
  apply (t.raw_tri p Y).desc
  apply K.pre_hom_ext
  intro i
  rw [Functor.map_zero]
  exact (P i).orth ((P i).upper_high ..) (l i) _

/-- Roof inside the band. -/
public lemma band_roof {q} (x : ∀ i, (P i).Ioc p q (X.1 i))
    (y : ∀ i, (P i).Low q (Y.1 i)) (f : K.q.h.obj X ⟶ K.q.h.obj Y) :
    ∃ (W : K.pre.Obj) (s : W ⟶ X) (g : W ⟶ Y),
    IsIso (K.q.h.map s) ∧ K.q.h.map s ≫ f = K.q.h.map g ∧
    ∀ i, (P i).Ioc p q (W.1 i) := by
  obtain ⟨Z,s,g,is,e⟩ := t.toMatches.valid.verdier.roof f
  have h : t.price.High p (K.ob Z) :=
    t.price.high_iso (t.high (Eventually.of_forall fun i => (x i).1))
      (asIso (K.q.h.map s)).symm
  have := t.inc_iso h
  have h' : t.price.Low q (K.ob Z) :=
    t.price.low_iso (t.low (Eventually.of_forall fun i => (x i).2))
      (asIso (K.q.h.map s)).symm
  have := t.proj_iso ((t.cut p Z).low_A h')
  obtain ⟨a,ha⟩ := t.factor (fun i => (x i).2) (t.inc p Z ≫ s)
  obtain ⟨b,hb⟩ := t.factor y (t.inc p Z ≫ g)
  refine ⟨_,a,b,?_,?_,fun i => ⟨((P i).cut ..).high_B ((P i).upper_high ..),
    (P i).lower_low ..⟩⟩
  · have : IsIso (K.q.h.map (t.proj q (t.upper p Z)) ≫ K.q.h.map a) := by
      rw [← K.q.h.map_comp,ha, K.q.h.map_comp]
      infer_instance
    apply IsIso.of_isIso_comp_left (K.q.h.map (t.proj q (t.upper p Z)))
  · rw [← cancel_epi (K.q.h.map (t.proj q (t.upper p Z))), ← Category.assoc,
        ← K.q.h.map_comp, ← K.q.h.map_comp,ha,hb,K.q.h.map_comp,K.q.h.map_comp,
        Category.assoc,e]

end IntegralMatch
end OAI.NumberTheory.Langlands.BUP
