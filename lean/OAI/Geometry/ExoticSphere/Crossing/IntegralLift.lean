import OAI.CategoryTheory.BigradedDG.CurvedLifting
import OAI.Geometry.ExoticSphere.Crossing.Saddle

/-!
Integral lifts of localized crossing classes are constructed with nonzero product on reduction.
-/

/-! We lift the cycles for both passages. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

namespace Crossing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open OAI.CategoryTheory.DG OAI.Algebra.LaurentSeriesAtInfinity OAI.CategoryTheory.BigradedDG.Curved

variable {C : DGCat} {P : Potential C} {X Y : Cochain} {d : Degree}

abbrev ChainAt (x y : TwistedObject P) := C.homComplex x.obj y.obj

abbrev localize {x y : TwistedObject P} :
    Morita.CohomologyMap ((P.dg false).homComplex x y) ((P.dg true).homComplex x y) :=
  Morita.CohomologyMap.ofMap (diff x y).localize

def CrossingBound (d : Degree) (X : Cochain) : Prop :=
  ∀ ⦃g⦄ ⦃b : Morita.Cohomology X⦄, Morita.Homogeneous g b → b ≠ 0 →
    Morita.BundledCategory.Crossing.DegreeRegion d g

namespace CrossingBound

lemma missing (h : CrossingBound d X) (i : ℤ) (n : i ≠ 0) : VanishesAt X (d + degreeShift i) := by
  intro b g
  by_contra e
  have := h g e
  simp [Morita.BundledCategory.Crossing.DegreeRegion, degreeShift] at this
  omega

lemma ob (h : CrossingBound d X) (i : ℤ) : VanishesAt X (d + step + degreeShift i) := by
  intro b g
  by_contra e
  have := h g e
  simp [Morita.BundledCategory.Crossing.DegreeRegion, degreeShift, step] at this
  omega

lemma ht (h : CrossingBound d X) (i : ℤ) (n : 0 < i) : VanishesAt X (d - step + degreeShift i) := by
  intro b g
  by_contra e
  have := h g e
  simp [Morita.BundledCategory.Crossing.DegreeRegion, degreeShift, step] at this
  omega

variable {x y : TwistedObject P}

lemma localize_up (h : CrossingBound d (ChainAt x y))
    {b : cls true x y} (g : Morita.Homogeneous d b) :
    ∃ a, Morita.Homogeneous d a ∧ localize a = b :=
  Differential.localize_surj (D := diff x y) g fun i n => h.missing i n.ne'

lemma reduction_eq (h : CrossingBound d (ChainAt x y))
    {a b : cls false x y} (ga : Morita.Homogeneous d a) (gb : Morita.Homogeneous d b)
      (e : specialize a = specialize b) :
    a = b :=
  Differential.reduce_inj (D := diff x y) ga gb (fun i n => h.missing i n.ne) e

lemma localize_eq (h : CrossingBound d (ChainAt x y))
    {a b : cls false x y} (ga : Morita.Homogeneous d a) (gb : Morita.Homogeneous d b)
      (e : localize a = localize b) :
    a = b :=
  Differential.localize_inj (D := diff x y) ga gb h.ht e

end CrossingBound

/-- Suppose u, homogeneous, closed in Laurent. -/
lemma residue {D : Differential X}
    {u : D.chain true} {t : Algebra.LaurentSeriesAtInfinity X} {k : ℤ}
    (gu : u ∈ (D.chain true).G (d+step))
    (gt : Homogeneous d t) (low : Bound (D.raw u - D.op t) k)
    (zero : Represents u 0)
    (clr : ∀ j > k, VanishesAt X (d + degreeShift j)) :
    Represents ((D.raw u - D.op t) k) 0 := by
  obtain ⟨c, e⟩ := zero
  obtain ⟨w, gw, rfl⟩ := exists_primitive gu c e
  rw [D.raw_d, ← map_sub] at low ⊢
  obtain ⟨v, _, b⟩ := Differential.lower_bound_mod_boundary ((D.mem.mp gw).sub gt) low clr
  have h := D.symbol.top b
  rw [map_sub, D.square_zero, sub_zero] at h
  rw [h]
  exact ⟨X.cx.d_sq _, (X.cl_eq0 _).mpr ⟨_, rfl⟩⟩

abbrev centralPotential (P : Potential C) : CentralPotential C.bundled where
  val := P.val
  loc := P.deg
  closed := P.closed
  central := P.comm

abbrev potentialPrimitive (x : TwistedObject P) : (centralPotential P).Null x.obj :=
  ⟨x.cochain.val (-1),by exact x.cochain.grd (-1),x.first⟩

local infixr:72 " ⊛ " => compLinear
variable {x y z : TwistedObject P}

lemma product_firstCoeff {i j k : C.Obj} {u : HomSeries C j k} {v : HomSeries C i j}
    (f : Bound u 0) (g : Bound v 0) :
    (u ⊚ₛ v) (-1) = u (-1) ⊛ v 0 + u 0 ⊛ v (-1) := by
  change (convolution _ u v) (-1) = _
  rw [Bound.convolution_eq _ f g (-1),
    show Finset.Icc (-1-(0:ℤ)) 0 = {-1,0} by decide,
    Finset.sum_pair (by decide)]
  rfl

lemma differential_firstCoeff {u : HomSeries C x.obj y.obj} (f : Bound u 0) :
    (diff x y).op u (-1) =
      (ChainAt x y).d (u (-1)) + (potentialPrimitive y).val ⊛ u 0 -
        sgn u 0 ⊛ (potentialPrimitive x).val := by
  change (x.cochain.D y.cochain u) (-1) = _
  rw [TwistingCochain.D_eq, sub_eq, add_eq]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· + ·) rfl (Bound.convolution_add _ y.cochain.ord f))
    (Bound.convolution_add _ f.sgn x.cochain.ord)

/-- Integral cycle with specified strict chain reduction. -/
structure IntegralLift (x y : TwistedObject P) (d : Degree) (b : ChainAt x y) where
  val : twistedComplex false x y
  loc : val ∈ (twistedComplex false x y).G d
  closed : (twistedComplex false x y).d val = 0
  base : toSeries val 0 = b

namespace IntegralLift

variable {b : ChainAt x y} (E : IntegralLift x y d b)

def cl : cls false x y := (twistedComplex false ..).cl _ E.closed

lemma gr : Morita.Homogeneous d E.cl :=
  Cochain.cl_G _ _ E.loc

lemma lift (g : b ∈ (ChainAt x y).G d)
    {v} (h : Represents b v) (s : CrossingBound d (ChainAt x y)) :
    Nonempty (IntegralLift x y d b) := by
  obtain ⟨u, l, c, e⟩ := (diff x y).lift_cycle g h.choose (fun i _ => s.ob i)
  exact ⟨⟨u, l, c, e⟩⟩

lemma reduction_eq {v} (h : Represents b v) : specialize E.cl = v := by
  obtain ⟨_, rfl⟩ := h
  exact (mapH_cl ..).trans (Cochain.cl_congr _ E.base)

/-- Order-one coefficient. -/
def first (even : sign ℂ d = 1) :
    Primitive (d + degreeShift (-1)) (b ⊛ (potentialPrimitive x).val -
        (potentialPrimitive y).val ⊛ b) where
  val := toSeries E.val (-1)
  loc := ((diff x y).mem.mp E.loc) (-1)
  differential := by
    apply eq_sub_of_add_eq
    have h : sgn (toSeries E.val) = toSeries E.val :=
      (((diff x y).mem.mp E.loc).sgn.trans (by rw [even, one_smul]))
    have v := differential_firstCoeff ((diff x y).bound_zero E.val)
    change (diff x y).op (toSeries E.val) (-1) =
      CategoryTheory.TwistedComplex.diff _ + _ - (sgn (toSeries E.val)) 0 ⊛ _ at v
    have c : (diff x y).op (toSeries E.val) = 0 := (diff x y).closed.mp E.closed
    rw [c, h, E.base] at v
    exact sub_eq_zero.mp v.symm

lemma localize_val : Represents ((diff x y).localize E.val) (localize E.cl) :=
  ⟨_, (mapH_cl _ _).symm⟩

lemma product_residue {d e} {b : ChainAt y z} {b' : ChainAt x y}
    (E : IntegralLift y z d b) (E' : IntegralLift x y e b')
    (knot : ChainAt x z)
    (lk : knot ∈ (ChainAt x z).G (d+e-step))
    (dk : (ChainAt x z).d knot = b ⊛ b')
    (zero : localize E.cl ⋄ localize E'.cl = 0)
    (clr : ∀ j > -1, VanishesAt (ChainAt x z) (d+e-step + degreeShift j)) :
    Represents ((toSeries E.val ⊚ₛ toSeries E'.val - (diff x z).op (single 0 knot)) (-1)) 0 := by
  have g := ((P.dg true).compPair x y z).deg ((diff y z).localize.preservesDegree E.loc)
    ((diff x y).localize.preservesDegree E'.loc)
  refine residue (d := d+e-step) (D := diff x z)
    (u := ((P.dg true).compPair _ _ _).e ((diff y z).localize E.val) ((diff x y).localize E'.val))
    (by rwa [sub_add_cancel]) (homogeneous_const lk) ?_ ?_ clr
  · change Bound (toSeries E.val ⊚ₛ toSeries E'.val - _) _
    have f : Bound (toSeries E.val) 0 := (diff y z).bound_zero _
    have v : Bound (toSeries E'.val) 0 := (diff x y).bound_zero _
    refine (bound_pred_iff (i := 0)).mpr ⟨(Bound.convolution _ f v).sub
      ((diff x z).symbol.bound (bound_single ..)), ?_⟩

    rw [sub_eq, (diff x z).symbol.top (bound_single ..), single_eq, ite_eq_left rfl, dk]
    apply sub_eq_zero.mpr
    exact (Bound.convolution_add _ f v).trans
      (congrArg₂ (fun a b => compLinear a b) E.base E'.base)
  · exact zero ▸ (Represents.mul (R := (P.dg true).bundled) E.localize_val E'.localize_val)

end IntegralLift

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Crossing

lemma crossingBound_ray {S : Morita.BundledCategory} {x y : S} {a : S.cohomology x y}
    (r : LeadingClass d a) :
    CrossingBound d (S.homComplex x y) :=
  fun _ _ g n => r.bound g n

lemma crossingBound_pure {S : Morita.BundledCategory} {x : S} (r : SimpleDegreeZeroEnd x) :
    CrossingBound 0 (S.homComplex x x) :=
  fun _ _ g n => Or.inl (r.bound g n)

/-- There are integral lifts of both passages with nonzero Laurent product. -/
lemma exists_lifts_with_nonzero_product {I J : C.Obj}
    (T : C.bundled.Crossing x.obj y.obj I J)
    (hot : P.cls I ≠ 0) :
    ∃ (f : cls false x y) (g : cls false y x),
      Morita.Homogeneous 0 f ∧ Morita.Homogeneous (degreeShift 1) g ∧ specialize f =
        T.negativeToPositive ∧ specialize g = T.positiveToNegative ∧
      localize f ⋄ localize g ≠ 0 := by
  let c := triangleReps T
  obtain ⟨e⟩ := IntegralLift.lift (x := x) (y := y)
    c.loc_forward c.forward_represents (crossingBound_ray T.leadingClassF)
  obtain ⟨b⟩ := IntegralLift.lift (x := y) (y := x) (d := degreeShift 1)
    c.loc_reverse c.reverse_represents (crossingBound_ray T.leadingClassG)
  refine ⟨e.cl, b.cl, e.gr, b.gr, e.reduction_eq c.forward_represents,
      b.reduction_eq c.reverse_represents, fun h => ?_⟩

  have v := e.product_residue b c.nullComposite c.loc_nullComposite c.d_nullComposite h (by
    intro j hj
    rw [show 0+degreeShift 1-step+degreeShift j = 0-step+degreeShift (j+1) by rw [degreeShift_add]; abel]
    exact (crossingBound_pure T.pureB).ht _ (by omega))
  have fs : Bound (toSeries e.val) 0 := (diff x y).bound_zero _
  have bs : Bound (toSeries b.val) 0 := (diff y x).bound_zero _
  have par : sgn (single 0 c.nullComposite) 0 = -c.nullComposite := by
    rw [sgn_single, Cochain.parity_G _ c.loc_nullComposite, single_eq, ite_eq_left rfl]
    norm_num [sign]
  rw [sub_eq, product_firstCoeff fs bs, e.base, b.base,
    differential_firstCoeff (bound_single ..), par] at v

  rw [single_eq, ite_eq_right (by decide), map_zero, zero_add, single_eq, ite_eq_left rfl,
    map_neg, LinearMap.neg_apply, sub_neg_eq_add] at v
  exact c.firstOrderProduct_ne (potentialPrimitive y) (potentialPrimitive x) (e.first (by simp))
    (b.first (by norm_num [sign,degreeShift])) hot v rfl

end Crossing

end

end OAI.Geometry.ExoticSphere
