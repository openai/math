module

public import OAI.NumberTheory.Langlands.BUP.IntegralMatch.IntegerBUP
public import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart
public import OAI.NumberTheory.Langlands.BUP.UltraHom
public import OAI.NumberTheory.Langlands.EquivDefs
public import OAI.NumberTheory.Langlands.ULPlan.Fun
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Bounded ultraproducts of integer prices: the heart bridge

If measured hearts Aᵢ are realized (exactly and isometrically)
in each component heart, their step category (ranked ul category)
is realized in the heart of the bounded ultraproduct.
For equivalences this identifies that heart.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BUP.IntegralMatch

open DG _root_.CategoryTheory Filter Topology
open scoped Ac

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {P : Prices C} (t : K.IntegralMatch P)
  (A : I → Ac.{0}) [∀ i, Abel (A i)] [∀ i, Measured (A i)]

/-- Componentwise realizations. -/
structure Bend where
  f : ∀ i, AF (A i) ((P i).heart (-1/2))
  scales (i : I) : letI := (t.integral i).iMeasured; (f i).Scales 1

namespace Bend

variable {t A} (b : t.Bend A)

theorem exact (i) : (b.f i).Exact :=
  letI := (t.integral i).iMeasured
  (b.scales i).exact

theorem mass (i) (X : A i) : (P i).mass (b.f i X).1 = len (A i) X :=
  letI := (t.integral i).iMeasured
  ((t.integral i).iMeasured_length _).symm.trans ((b.scales i).len_eq X)

local notation "R" => (U.ranked A)

/-- Componentwise assembly of a representative. -/
@[instance_reducible]
def bundle (X : (R).Seq) : K.pre.Obj :=
  ⟨fun i => (b.f i ((R).eval i X)).1,
    t.bulk.mpr (by
      obtain ⟨r,h⟩ := (R).ok_eval X
      exact ⟨⟨-1/2, -1/2+1, Eventually.of_forall fun i => (b.f i _).2⟩,
        ⟨r,h.mono fun i e => (b.mass i _).le.trans e⟩⟩)⟩

def bundleMap {X Y : (R).Seq} (u : Mor X Y) : b.bundle X ⟶ b.bundle Y :=
  K.hom fun i => ((b.f i).map (((R).eval i).map u)).unheart

lemma eval_bundleMap {X Y : (R).Seq} (u : Mor X Y) (i) :
    (K.eval i).h.map (b.bundleMap u) =
      ((b.f i).map (((R).eval i).map u)).unheart :=
  K.eval_hom ..

lemma bundleMap_aid (X : (R).Seq) : b.bundleMap (aid X) = 𝟙 _ :=
  K.pre_hom_ext fun i => by
    rw [eval_bundleMap, AF.map_aid, AF.map_aid, (K.eval i).h.map_id]
    rfl

lemma bundleMap_seq {X Y Z : (R).Seq} (u : Mor X Y) (v : Mor Y Z) :
    b.bundleMap (u ≫ₐ v) = b.bundleMap u ≫ b.bundleMap v :=
  K.pre_hom_ext fun i => by
    rw [eval_bundleMap, AF.map_seq, AF.map_seq, (K.eval i).h.map_comp,
      eval_bundleMap, eval_bundleMap]
    rfl

lemma bundleMap_add {X Y : (R).Seq} (u v : Mor X Y) :
    b.bundleMap (u + v) = b.bundleMap u + b.bundleMap v :=
  K.pre_hom_ext fun i => by
    rw [eval_bundleMap, AF.map_add, AF.map_add, (K.eval i).h.map_add,
      eval_bundleMap, eval_bundleMap]
    rfl

variable [Law] [U.CI]

/-- Naive realization on sequence category. -/
@[instance_reducible]
def wrap : AF (R).Seq (t.price.heart (-1/2)) where
  obj X := ⟨K.q.h.obj (b.bundle X),
    t.high (Eventually.of_forall fun i => (b.f i _).2.1),
    t.low (Eventually.of_forall fun i => (b.f i _).2.2)⟩
  map u := .heart (K.q.h.map (b.bundleMap u))
  map_aid X := congrArg Mor.heart
    (show K.q.h.map (b.bundleMap (aid X)) = 𝟙 _ by rw [bundleMap_aid, K.q.h.map_id])
  map_seq u v := by rw [bundleMap_seq, K.q.h.map_comp]; rfl
  map_add u v := by rw [bundleMap_add, K.q.h.map_add]; rfl

lemma wrap_exact : b.wrap.Exact := by
  intro X Y Z u v h
  let := t.toMatches.valid.pre_stable
  apply Cuts.shortExact_iff.mpr
  apply K.q.exact
  apply (K.tri_iff (b.bundleMap u) (b.bundleMap v)).mpr
  intro i
  rw [eval_bundleMap,eval_bundleMap]
  exact Cuts.shortExact_iff.mp (b.exact i ((R).eval_exact i h))

variable [Serre.Available.{0}]

lemma wrap_len (X : (R).Seq) :
    letI := t.z_price.iMeasured
    len _ (b.wrap X) = len (R).cat ((R).q X) := by
  let := t.z_price.iMeasured
  rw [t.z_price.iMeasured_length]
  refine (t.toMatches.mass (b.bundle X)).trans ?_
  exact tendsto_nhds_unique ((t.bulk.mp (b.bundle X).2).tendsto_mass)
    ((U.ranked_transfers A ((R).q X)).congr (fun i => (b.mass i _).symm))

lemma wrap_inverts : b.wrap.Inverts (R).negligible.Weak := by
  let := t.z_price.iMeasured
  apply Serre.inverts b.wrap_exact
  intro X h
  apply len_faithful _
  rw [b.wrap_len, (R).len_eq, show elen (R).cat ((R).q X) = 0 from h, ENNReal.toReal_zero]

/-- Realization on step category. -/
@[instance_reducible]
def bridge : AF (R).cat (t.price.heart (-1/2)) :=
  (R).desc b.wrap b.wrap_inverts

lemma bridge_scales :
    letI := t.z_price.iMeasured
    b.bridge.Scales 1 :=
  letI := t.z_price.iMeasured
  AF.scales_one_iff.mpr ⟨(R).desc_exact _ _ b.wrap_exact, fun _ => b.wrap_len _⟩

lemma bridge_faithful : b.bridge.Faithful :=
  letI := t.z_price.iMeasured
  b.bridge_scales.faithful_one

lemma bridge_exact : b.bridge.Exact :=
  letI := t.z_price.iMeasured
  b.bridge_scales.exact

/-- Representative of the realization. -/
@[instance_reducible] def lift (X : (R).cat) : K.pre.Obj :=
  b.bundle ((R).repr X)

lemma bridge_obj (X : (R).cat) : (b.bridge X).1 = K.ob (b.lift X) := rfl

omit [Law] [U.CI] in
lemma lift_i (X : (R).cat) (i) : (b.lift X).1 i = (b.f i (X.rep i)).1 := rfl

lemma bridge_q {X Y : (R).Seq} (u : Mor X Y) :
    (b.bridge.map ((R).q.map u)).unheart = K.q.h.map (b.bundleMap u) :=
  congrArg Mor.unheart ((R).desc_q_map b.wrap b.wrap_inverts u)

/-- Lift componentwise arrows. -/
def liftMap (X Y : (R).cat) (u : ∀ i, Mor (X.rep i) (Y.rep i)) :
    b.lift X ⟶ b.lift Y :=
  b.bundleMap ((R).raw X Y u)

omit [Law] [U.CI] in
lemma eval_liftMap (X Y : (R).cat) (u : ∀ i, Mor (X.rep i) (Y.rep i)) (i) :
    (K.eval i).h.map (b.liftMap X Y u) = ((b.f i).map (u i)).unheart :=
  b.eval_bundleMap _ i

lemma bridge_map (X Y : (R).cat) (u : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (b.bridge.map ((R).map X Y u)).unheart = K.q.h.map (b.liftMap X Y u) :=
  b.bridge_q _

section

variable (w : ∀ i, (b.f i).IsEquiv)
include w

omit [Law] [U.CI] in
lemma lift_ess (Z : K.pre.Obj)
    (h : ∀ i, (P i).Ioc (-1/2) (-1/2+1) (Z.1 i)) :
    ∃ X, Nonempty (b.lift X ≅ Z) := by
  choose x e using fun i => (w i).essSurj ⟨_,h i⟩
  have ok : (R).ok x := by
    obtain ⟨r,m⟩ := (t.bulk.mp Z.2).mass
    refine ⟨r,m.mono fun i z => ?_⟩
    rw [← b.mass, (P i).mass_iso (e i).some.unheart]
    exact z
  refine ⟨(R).obj x ok, ?_⟩
  exact ⟨(K.pre_iso_exists (fun i => (e i).some.unheart)).choose⟩

lemma lift_full {X Y : (R).cat} (u : b.lift X ⟶ b.lift Y) :
    ∃ f, (b.bridge.map (X := X) (Y := Y) f).unheart = K.q.h.map u := by
  choose f e using fun i => (w i).full (X := X.rep i) (Y := Y.rep i)
    (.heart ((K.eval i).h.map u))
  have r : b.liftMap X Y f = u := by
    apply K.pre_hom_ext
    intro i; rw [eval_liftMap,e]; rfl
  rw [← r]
  exact ⟨_,b.bridge_map X Y f⟩

lemma bridge_full : b.bridge.Full := by
  intro X Y f
  have x (i) : (P i).Ioc (-1/2) (-1/2+1) ((b.lift X).1 i) :=
    (b.f i (X.rep i)).2
  have y (i) : (P i).Low (-1/2+1) ((b.lift Y).1 i) :=
    (b.f i (Y.rep i)).2.2
  obtain ⟨W,s,g,is,e,h⟩ := t.band_roof x y f.unheart
  obtain ⟨Z,⟨i⟩⟩ := b.lift_ess w W h
  obtain ⟨u,a⟩ := b.lift_full w (i.hom ≫ s)
  obtain ⟨v,c⟩ := b.lift_full w (i.hom ≫ g)
  rw [K.q.h.map_comp] at a c
  have : IsIso (b.bridge.map u).unheart := by rw [a]; infer_instance
  have j : (b.bridge.map u).IsIso :=
    (IsoA.heart (asIso (b.bridge.map u).unheart)).hom_isIso
  obtain ⟨d, ud, -⟩ := b.bridge_faithful.of_map_isIso j
  refine ⟨d ≫ₐ v, ?_⟩
  apply j.cancel_left.mp
  rw [← b.bridge.map_seq, ← Mor.seq_assoc,ud,Mor.aid_seq]
  apply Mor.unheart_inj
  rw [c, Mor.unheart_seq, a, Category.assoc,e]

theorem bridge_equiv : b.bridge.IsEquiv where
  full := b.bridge_full w
  faithful := b.bridge_faithful
  essSurj X := by
    obtain ⟨W,h,⟨i⟩⟩ := t.raw_band X.2
    obtain ⟨Z,⟨j⟩⟩ := b.lift_ess w W h
    exact ⟨Z,⟨.heart (K.q.h.mapIso j ≪≫ i)⟩⟩

end

end Bend
end OAI.NumberTheory.Langlands.BUP.IntegralMatch
