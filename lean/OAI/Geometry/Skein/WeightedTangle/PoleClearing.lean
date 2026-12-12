import OAI.Geometry.Skein.WeightedTangle.TensorLifting

/-!
Clearing powers of the localization variable in a twist model supplies the lifting conditions for
graded arrows.
-/

/-! ## Localization in the chain model -/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing PhasedTangle FramedFamily Function

variable {A B : OrdinaryTheory} {G : BareTheory}

open OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace PoleClearing

open OAI.CategoryTheory.BigradedDG.Curved OAI.Algebra.LaurentSeriesAtInfinity

variable {C : DGCat} {P : Potential C} {l : Bool}
  {x y : TwistedObject P} {m n : ℤ}

abbrev ChainHom (l : Bool) (x y : TwistedObject P) := (P.dg l).homComplex x y

abbrev inc : Hom (ChainHom false x y) (ChainHom true x y) :=
  (diff x y).localize

abbrev localize : Morita.CohomologyMap (ChainHom false x y) (ChainHom true x y) :=
  Morita.CohomologyMap.ofMap PoleClearing.inc

def multiplyPower (hn : WeightedTangle.AllowedPole l n) : (ChainHom l x y) →ₗ[ℂ] (ChainHom l x y) :=
  ((P.dg l).compPair x x y).e.flip (parameterCycle x hn)

lemma raw_multiplyPower (hn : WeightedTangle.AllowedPole l n) (u : ChainHom l x y) (i : ℤ) :
    toSeries (multiplyPower hn u) i = toSeries u (i - n) := parameterPower_right (toSeries u) n i

lemma d_multiplyPower (hn : WeightedTangle.AllowedPole l n) (u : ChainHom l x y) :
    (ChainHom l x y).d (multiplyPower hn u) = multiplyPower hn ((ChainHom l x y).d u) := by
  have h : (ChainHom l x x).d (parameterCycle x hn) = 0 := parameterCycle_closed x hn
  unfold multiplyPower; rw [LinearMap.flip_apply, LinearMap.flip_apply, Pairing.deriv, h, map_zero, add_zero]

lemma closed_multiplyPower (hn : WeightedTangle.AllowedPole l n) {u : ChainHom l x y}
    (h : (ChainHom l x y).d u = 0) :
    (ChainHom l x y).d (multiplyPower hn u) = 0 := by rw [d_multiplyPower, h, map_zero]

lemma multiplyPower_cancel (n : ℤ) (u : ChainHom true x y) :
    multiplyPower (.free (-n)) (multiplyPower (.free n) u) = u := by
  apply raw_inj
  apply ext
  intro i
  rw [raw_multiplyPower, raw_multiplyPower, sub_neg_eq_add, add_sub_cancel_right]

lemma bound_multiplyPower (hn : WeightedTangle.AllowedPole l n) {u : ChainHom l x y}
    (b : Bound (toSeries u) m) :
    Bound (toSeries (multiplyPower hn u)) (m + n) := by
  intro i hi; rw [raw_multiplyPower]; exact b (by omega)

lemma raw_inc (u : ChainHom false x y) : toSeries (PoleClearing.inc u) = toSeries u := rfl

lemma inc_inj : Injective (PoleClearing.inc (x := x) (y := y)) := fun _ _ e =>
  raw_inj (congrArg (toSeries (l := true)) e)

lemma inc_multiplyPower (hn : WeightedTangle.AllowedPole false n) (u : ChainHom false x y) :
    PoleClearing.inc (multiplyPower hn u) = multiplyPower (.free n) (PoleClearing.inc u) := rfl

lemma inc_d (u : ChainHom false x y) :
    PoleClearing.inc ((ChainHom false x y).d u) = (ChainHom true x y).d (PoleClearing.inc u) := rfl

lemma inc_lift {u : ChainHom true x y} (b : Bound (toSeries u) 0) :
    ∃ v, PoleClearing.inc v = u := by
  suffices h : Valid false (toSeries u) by exact ⟨⟨_, h⟩, rfl⟩
  exact (ChainHom true x y).cx.induction_proj (fun z => Valid false (toSeries z))
    (Valid.homogeneous (r := 0) homogeneous_zero bound_zero.allowedPole)
    (fun _ _ h k => h.add k)
    u (fun r => Valid.homogeneous (homogeneous_proj r (toSeries u)) (b.proj r).allowedPole)

lemma clear (u : ChainHom true x y) :
    ∃ n, WeightedTangle.AllowedPole false n ∧ ∃ v, PoleClearing.inc v =
      multiplyPower (.free n) u := by
  obtain ⟨m, b⟩ := bound (toSeries u)
  refine ⟨min 0 (-m), fun _ => min_le_left .., inc_lift ?_⟩
  exact (bound_multiplyPower _ b).weaken (by omega)

lemma power_comp_class (hn : WeightedTangle.AllowedPole l n) (u : ChainHom l x y)
    (hu : (ChainHom l x y).d u = 0) :
    parameterClass y n hn ⋄ (ChainHom l x y).cl u hu =
      (ChainHom l x y).cl _ (closed_multiplyPower hn hu) := by
  rw [parameterClass_comm]
  exact Pairing.H_cl _ hu _

lemma localize_cl (u : ChainHom false x y) (hu : (ChainHom false x y).d u = 0) :
    localize ((ChainHom false x y).cl u hu) = (ChainHom true x y).cl _
      (map_closed PoleClearing.inc hu) :=
  mapH_cl PoleClearing.inc hu

lemma scaled_closed {u : ChainHom true x y} (hu : (ChainHom true x y).d u = 0)
    {v : ChainHom false x y} (e : PoleClearing.inc v = multiplyPower (.free n) u) :
    (ChainHom false x y).d v = 0 :=
  inc_inj (by rw [inc_d, e, closed_multiplyPower _ hu, CochainMap.map_zero])

lemma pole_clear (f : (P.dg true).cohomHom x y) :
    ∃ n u, f = parameterClass y n (AllowedPole.free n) ⋄ localize u := by
  obtain ⟨f, hf, rfl⟩ := (ChainHom true x y).surj f
  obtain ⟨n, _, v, e⟩ := clear f
  refine ⟨-n, (ChainHom false x y).cl v (scaled_closed hf e), ?_⟩
  rw [localize_cl, power_comp_class]
  exact Cochain.cl_congr _ (by rw [e, multiplyPower_cancel])

lemma pole_kill (u : (P.dg false).cohomHom x y) (h : localize u = 0) :
    ∃ n hn, parameterClass y n hn ⋄ u = 0 := by
  obtain ⟨u, hu, rfl⟩ := (ChainHom false x y).surj u
  rw [localize_cl, Cochain.cl_eq0] at h
  obtain ⟨p, hp⟩ := h
  obtain ⟨n, hn, v, e⟩ := clear p
  refine ⟨n, hn, ?_⟩
  rw [power_comp_class, Cochain.cl_eq0]
  exact ⟨v, inc_inj (by rw [inc_d, e, d_multiplyPower, hp, inc_multiplyPower])⟩

lemma red_onto (z : C.homComplex x.obj y.obj) :
    ∃ u, (diff x y).reduce u = z := by
  refine ⟨⟨_, single_valid 0 (AllowedPole.zero false) z⟩, ?_⟩
  change single 0 z 0 = z
  rw [single_eq, ite_eq_left rfl]

lemma adjust (u : (P.dg false).cohomHom x y) (h : specialize u = 0) :
    ∃ v hv, u = (ChainHom false x y).cl v hv ∧ Bound (toSeries v) (-1) := by
  let X := ChainHom false x y
  let r : Hom X _ := (diff x y).reduce
  obtain ⟨u, hu, rfl⟩ := X.surj u
  change mapH r _ = _ at h
  rw [mapH_cl, Cochain.cl_eq0] at h
  obtain ⟨z, hz⟩ := h
  obtain ⟨p, hp⟩ := red_onto (x := x) (y := y) z
  have hp' : r (X.d p) = r u := (r.comm p).trans
    ((congrArg (C.homComplex _ _).d hp).trans hz)
  refine ⟨u - X.d p, show X.d _ = _ from ?_, ?_, ?_⟩
  · rw [map_sub, hu, X.dd, sub_self]
  · exact (X.cl_eq ..).mpr ⟨p, by rw [sub_sub_cancel]⟩
  · exact (bound_pred_iff (i := 0)).mpr
      ⟨(diff x y).bound_zero _, show r (u-X.d p) = 0 from by rw [CochainMap.map_sub, hp', sub_self]⟩

lemma divides (u : (P.dg false).cohomHom x y) (h : specialize u = 0) :
    ∃ v, u = parameterClass y (-1) AllowedPole.w ⋄ v := by
  obtain ⟨p, hp, rfl, b⟩ := adjust u h
  have b' :=
    bound_multiplyPower (.free 1) (u := PoleClearing.inc p) ((raw_inc p).symm ▸ b : Bound _ (-1))
  obtain ⟨v, e⟩ := inc_lift b'
  refine ⟨(ChainHom false x y).cl v (scaled_closed (map_closed PoleClearing.inc hp) e), ?_⟩
  rw [power_comp_class]
  exact Cochain.cl_congr _ (inc_inj (by rw [inc_multiplyPower, e, multiplyPower_cancel]))

structure SeparatedLocalization (x y : TwistedObject P) : Prop where
  inj : Injective (localize (x := x) (y := y))
  sep (u : (P.dg true).cohomHom x y) :
    (∀ n, ∃ v, u = parameterClass y n (AllowedPole.free n) ⋄ localize v) → u = 0

lemma separated_of_coefficientwise (h : (diff x y).Coefficientwise) : SeparatedLocalization x y where
  inj _ _ e := h.toCoeffClasses_inj
    ((h.toCoeffClasses_localize _).symm.trans ((congrArg h.toCoeffClasses e).trans (h.toCoeffClasses_localize _)))
  sep u hu := by
    apply h.toCoeffClasses_inj
    rw [map_zero]
    apply ext; intro i
    obtain ⟨v, rfl⟩ := hu (i-1)
    obtain ⟨v, hv, rfl⟩ := (ChainHom false x y).surj v
    rw [localize_cl, power_comp_class]
    refine (h.toCoeffClasses_coeff _ _ i).trans ((Cochain.cl_eq0 _ _).mpr ⟨0, ?_⟩)
    rw [map_zero]
    change 0 = toSeries (multiplyPower _ (PoleClearing.inc v)) i
    rw [raw_multiplyPower, raw_inc]
    exact ((diff x y).bound_zero v (by omega)).symm

lemma localize_mul {z} (u : (P.dg false).cohomHom y z) (v : (P.dg false).cohomHom x y) :
    localize (u ⋄ v) = localize u ⋄ localize v := mapOnHomology_mul P.toLaurent u v

lemma separated_of_iso {x' y'} (i : Morita.CohomologyIso (P.dg false) x' x)
    (j : Morita.CohomologyIso (P.dg false) y y') (h : SeparatedLocalization x' y') : SeparatedLocalization x y where
  inj u v e := by
    apply (TensorComparison.pre i y).injective
    apply (TensorComparison.post j x').injective
    apply h.inj
    beta_reduce
    rw [localize_mul, localize_mul, localize_mul, localize_mul, e]
  sep u hu := by
    have k := TensorComparison.post (TensorComparison.mapOnHomologyIso P.toLaurent j) x'
    have l := TensorComparison.pre (TensorComparison.mapOnHomologyIso P.toLaurent i) y
    apply l.injective
    apply k.injective
    change localize j.val ⋄ u ⋄ localize i.val = localize j.val ⋄ 0 ⋄ localize i.val
    rw [map_zero, LinearMap.zero_apply, map_zero]
    apply h.sep
    intro n
    obtain ⟨v, e⟩ := hu n
    refine ⟨j.val ⋄ v ⋄ i.val, ?_⟩
    rw [e, localize_mul, localize_mul, Morita.cohomComp_assoc, ← Morita.cohomComp_assoc
        (_ : (P.dg true).cohomHom y y'), ← parameterClass_comm, Morita.cohomComp_assoc]

open _root_.CategoryTheory in
lemma inv_map {D : DGCat} (f : C ⟶ D) {i j : C.Obj} {u : C.bundled.cohomology i j}
    (h : Morita.IsInvertible u) {v : D.bundled.cohomology (f.obj i) (f.obj j)}
      (e : mapOnHomology f u = v) : Morita.IsInvertible v := by
  subst v
  obtain ⟨w, p, q⟩ := h
  exact ⟨mapOnHomology f
      w, by rw [← mapOnHomology_mul, p, mapOnHomology_one], by rw [← mapOnHomology_mul, q, mapOnHomology_one]⟩

end PoleClearing

open OAI.CategoryTheory.BigradedDG.Curved

namespace TwistModel

variable (L : TwistModel A) {M : Manifold.Collars.CollaredPiece 2}

lemma localizationAtW : LocalizationAtW L.twistSystem where
  clears {_ _ x y} := PoleClearing.pole_clear (x := L.value x) (y := L.value y)
  kernelTorsion {_ _ x y} := PoleClearing.pole_kill (x := L.value x) (y := L.value y)

lemma specialize_eq_zero {s : Site M} {x y : ClosedTerm L.labels True s} (u : L.integral.homology x y)
    (h : L.reduceHom u = 0) :
    specialize u = 0 :=
  (L.enter_reduceHom u).symm.trans ((congrArg (mapOnHomology (L.enter s)) h).trans (map_zero _))

lemma kernelDivisibleByW : KernelDivisibleByW L.twistSystem := by
  intro M s x y u h
  exact PoleClearing.divides u (L.specialize_eq_zero u h)

lemma weightZero_separated (h : L.Monochrome) {s : WeightedTangle.Boundary M}
    (x y : DecoratedTangle s) :
    PoleClearing.SeparatedLocalization (L.value (ClosedTerm.weightZero L.labels x))
      (L.value (ClosedTerm.weightZero L.labels y)) := by
  obtain ⟨a, ⟨i⟩⟩ := h x
  obtain ⟨b, ⟨j⟩⟩ := h y
  exact PoleClearing.separated_of_iso (TensorComparison.symm i) j (PoleClearing.separated_of_coefficientwise
      (Potential.flat _ a b))

lemma separatedAtZero (h : L.Monochrome) : SeparatedAtZero L.twistSystem where
  into x y := (L.weightZero_separated h x y).inj
  vanish {_ _ x y} := (L.weightZero_separated h x y).sep

lemma enter_void (s : Site M) {x y : A.interpretation.category s.forgetWeights} {r : Degree}
    (h : VanishesIn (A.interpretation.category s.forgetWeights).underlying x y r) :
    Algebra.LaurentSeriesAtInfinity.VanishesAt ((L.ambient s).homComplex ((L.enter s).obj x)
        ((L.enter s).obj y)) r := by
  intro f gf
  have bij := L.enter_bij s x y
  obtain ⟨u, rfl⟩ := bij.surjective f
  rw [h u ((mapOnHomology (L.enter s)).reflects_degree bij.injective gf), map_zero]

lemma liftingAxioms : LiftingAxioms L.twistSystem where
  lift {_ s x y _} h f gr := by
    obtain ⟨u, g, e⟩ := (diff (L.value x) (L.value y)).reduce_surj
      ((mapOnHomology (L.enter s)).map_degree gr) (fun n hn => L.enter_void s (h n hn))
    exact ⟨u, g, (L.enter_bij s _ _).injective ((L.enter_reduceHom u).trans e)⟩
  detect {_ s x y _} h u gr e :=
    Algebra.LaurentSeriesAtInfinity.Differential.reduce_ker (D := diff (L.value x) (L.value y))
      gr (L.specialize_eq_zero u e) (fun n hn => L.enter_void s (h n hn))
  reflectsIsos {_ s _ _} u gr i := conservative (a := u) gr (PoleClearing.inv_map (L.enter s) i (L.enter_reduceHom u))

lemma reaches (z : CentralPotential A) (hit : LabelSurjective L.integral)
    (gr : z.Represents L.toPotentialModel) :
    z.LiftCriterion L.twistSystem where
  vanishes s x := (L.enter_bij s _ _).injective
    ((gr s _).trans ((L.value x).potential.trans (map_zero _).symm))
  hit s x g h := by
    have hz : (L.potential s).cls ((L.enter s).obj x) = 0 := by rw [← gr s x, g, map_zero]
    obtain ⟨a, ha⟩ := Potential.harvest hz (fun n hn => L.enter_void s (h _ (by
      change 2*n + 1 + 1 < 0; omega)))
    let u : TwistedObject (L.potential s) := ⟨_, a, ha⟩
    obtain ⟨c, ⟨e⟩⟩ := hit s u
    let y : ClosedTerm L.labels True s := ClosedTerm.atom L.labels c
    obtain ⟨d, _⟩ := TensorComparison.fetch (f := L.enter s) (L.enter_bij s)
      (x := x) (y := A.interpretation.eval (L.forgetfulLabels.closedTerm y)) (TensorComparison.mapOnHomologyIso (L.potential s).specialize e)
    exact ⟨y, ⟨d⟩⟩

end TwistModel

end

end OAI.Geometry.Skein.WeightedTangle
