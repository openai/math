module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLedger
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinDiffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondBeatDual

-- internal

/-!
# Ledger API

* Transfer through links, in particular of inverse data.
* Linearity from homogeneity over differential rings.
* Coefficient changes over dual numbers and squarefree lists.
* On-shell and covariance rules.

The input on packed expressions, their
homogeneities and differential identities is;
we pass from integer to real prices with `Upgrade`.

## Transfer through changes of algebra and scale

The fields of a sheet (including inverses) are related at grade zero
for its metric, d for its auxiliary fields, etc., when differentiation
adds d. Then all the sheet operations of the indicated homogeneities are
related too. This also applies to costs, via `Worth.Slope.link`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Reckon.DualCache
section

open ER DualNumber

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
variable {ι σ : Type} {d : ℝ} {D : Diff (Fin 4) R} {E : Diff (Fin 4) S}
variable {P : RateLink d D E} {W : Worth R} {q : ℝ}
variable {x : Sheet R} {y : Sheet S} {a b : ℝ}

-- begin internal

namespace RateLink

private theorem vec.d4 {x : ι → R} {y : ι → S} (h : P.vec a x y) (i j) :
    P.rel (a+d) (d4 D x i j) (d4 E y i j) :=
  (h j).diff i

private theorem vec.dd4 {x : ι → R} {y : ι → S} (h : P.vec a x y) (i j k) :
    P.rel (a+2*d) (dd4 D x i j k) (dd4 E y i j k) := by
  rw [two_mul, ← add_assoc]
  exact ((h k).diff j).diff i

private theorem Increment.input (h : P.Increment a x y) (i : IdI) :
    P.rel (d * i.weight + a) (x.inp D i) (y.inp E i) := by
  rw [add_comm, mul_comm]
  cases i
  case' data i => cases i
  all_goals
    simp only [IdI.weight, IdD.weight, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul,
      Nat.cast_ofNat]
  case g => exact h.metric _
  case p => exact h.metric.d4 ..
  case q => exact h.metric.dd4 ..
  case a => exact h.aux _
  case da =>
    rw [two_mul, ← add_assoc]
    exact h.aux.d4 ..
  case lam => exact h.lam
  case f => exact h.f _

private theorem Fields.input (h : P.Fields x y) (i : IdI) :
    P.rel (d * i.weight) (x.inp D i) (y.inp E i) := by
  simpa only [add_zero] using h.increment.input i

end RateLink

-- end internal

namespace RateLink.Fields

variable (h : P.Fields x y)
include h

theorem z : P.vec d x.z y.z := /-impl-/
  Raw.z.fee P d h.aux

theorem F : P.vec (2*d) (x.F D) (y.F E) := /-impl-/ by
  simpa only [add_zero] using! Inp.F.fee P d 0 h.input h.u h.r

theorem C : P.vec d (x.C D) (y.C E) := /-impl-/
  Inp.C.fee P d h.input h.u

theorem ein : P.vec (2*d) (x.ein D) (y.ein E) := /-impl-/
  Inp.ein.fee P d h.input h.u

theorem stress : P.vec (2*d) (x.stress D) (y.stress E) := /-impl-/
  Inp.stress.fee P d h.input h.u

theorem linF {v : Sheet R} {w : Sheet S} (hw : P.Increment a v w) :
    P.vec (a+2*d) (x.linF D v) (y.linF E w) := /-impl-/ by
  rw [add_comm]
  exact Inp.linF.fee P d a h.input h.u h.r hw.input

theorem linC {v : Sheet R} {w : Sheet S} (hw : P.Increment a v w) :
    P.vec (a+d) (x.linC D v) (y.linC E w) := /-impl-/ by
  rw [add_comm]
  exact Inp.linC.fee P d a h.input h.u hw.input

theorem linEin {v : Sheet R} {w : Sheet S} (hw : P.Increment a v w) :
    P.vec (a+2*d) (x.linEin D v) (y.linEin E w) := /-impl-/ by
  rw [add_comm]
  exact Inp.linEin.fee P d a h.input h.u hw.input

theorem J {v : Four R} {w : Four S} (hw : P.vec a v w) :
    P.vec (a+d) (x.J D v) (y.J E w) := /-impl-/ by
  simpa only [zero_add] using!
    Raw.J.fee P 0 d a h.metric h.metric.d4 h.z hw hw.d4

theorem B {v : Four R} {w : Four S} (hw : P.vec a v w) :
    P.vec (a+d) (x.B D v) (y.B E w) := /-impl-/
  Raw.B.fee P d a h.metric h.u h.aux hw hw.d4

theorem xAux {v : Four R} {w : Four S} (hw : P.vec a v w) :
    P.vec (a+2*d) (x.xAux D v) (y.xAux E w) := /-impl-/
  Inp.xF.fee P d a h.input h.u h.r hw hw.d4 hw.dd4

theorem cAux {v : Four R} {w : Four S} (hw : P.vec a v w) :
    P.vec (a+2*d) (x.cAux D v) (y.cAux E w) := /-impl-/
  Inp.cF.fee P d a h.input h.u h.r hw hw.d4 hw.dd4

theorem div {v : Ten R} {w : Ten S} (hw : P.vec a v w) :
    P.vec (a+d) (x.div D v) (y.div E w) := /-impl-/ by
  have g (i j) : P.rel d ((x.inp D).Gamma x.u i j) ((y.inp E).Gamma y.u i j) := by
    simpa only [zero_add] using!
      Raw.gamma.fee P 0 (0+d) h.u
        (Raw.physD.fee P 0 d h.metric h.metric.d4 h.z) i j
  simpa only [zero_add] using! Raw.div.fee P 0 a d h.u g hw hw.d4

theorem unacc {v : Ten R} {w : Ten S} (hw : P.vec a v w) :
    P.vec a (x.unacc v) (y.unacc w) := /-impl-/ by
  have U : P.vec (-0) x.u y.u := by rw [neg_zero]; exact h.u
  simpa only [neg_zero, zero_add] using! Raw.FToStress.fee P 0 a h.metric U hw

theorem acc {v : Ten R} {w : Ten S} (hw : P.vec a v w) :
    P.vec a (x.acc v) (y.acc w) := /-impl-/ by
  have U : P.vec (-0) x.u y.u := by rw [neg_zero]; exact h.u
  simpa only [zero_add] using! Raw.stressToF.fee P 0 0 a h.metric U h.r hw

theorem act {v : Four R} {w : Four S} {l : R} {r : S} {t : Ten R} {u : Ten S}
    (hw : P.vec a v w) (hr : P.rel (a+d) l r) (hu : P.vec b t u) :
    P.vec (a+b+d) (x.act D v l t) (y.act E w r u) := /-impl-/ by
  refine vec.add ?_ ?_
  · rw [add_comm a]
    exact Raw.J.fee P b d a hu hu.d4 h.z hw hw.d4
  · rw [add_right_comm]
    exact hu.smul hr

end RateLink.Fields

theorem RateLink.vec.lieTen {v : Four R} {w : Four S} {t : Ten R} {u : Ten S}
    (hw : P.vec a v w) (hu : P.vec b t u) :
    P.vec (a+b+d) (lieTen D v t) (lieTen E w u) := /-impl-/ by
  rw [add_comm a]
  exact Raw.J.fee P b d a hu hu.d4 (vec.zero) hw hw.d4

/-! ## Inverse and determinant units -/

namespace ER.Sheet

-- begin internal

omit [Algebra ℚ R] in
private theorem det_mul_core {g u : Ten R} (h : Raw.IsInv g u) :
    Raw.det g * Raw.det u = 1 := by
  have mat : Raw.matrix g * Raw.matrix u = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; exact h i j
  rw [Raw.det, Raw.det, ← Matrix.det_mul, mat, Matrix.det_one]

-- end internal

/-- The denominator assumptions and canonical inverse choices
jointly amount to equations only. -/
theorem good_iff {u : Ten R} {r : R} :
    Raw.IsInv x.g u ∧ unpack u 0 0 * r = 1 ↔
      x.Good ∧ u = x.u ∧ r = x.r := /-impl-/ by
  have inv (hd : IsUnit (Raw.det x.g)) : Raw.IsInv x.g x.u :=
    Raw.isInv_of_det _ (Ring.mul_inverse_cancel _ hd)
  constructor
  · rintro ⟨hu, hr⟩
    have hd : IsUnit (Raw.det x.g) := .of_mul_eq_one _ (det_mul_core hu)
    obtain rfl := hu.unique (inv hd)
    have unit := isUnit_iff_exists_inv.mpr ⟨r, hr⟩
    exact ⟨⟨hd, unit⟩, rfl, unit.mul_left_cancel
      (hr.trans (Ring.mul_inverse_cancel _ unit).symm)⟩
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨inv h.det, Ring.mul_inverse_cancel _ h.u00⟩

theorem Good.inv (h : x.Good) : Raw.IsInv x.g x.u := (good_iff.mpr ⟨h, rfl, rfl⟩).1
theorem Good.mul (h : x.Good) : unpack x.u 0 0 * x.r = 1 :=
  (good_iff.mpr ⟨h, rfl, rfl⟩).2

theorem Good.det_mul (h : x.Good) : Raw.det x.g * Raw.det x.u = 1 := /-impl-/ det_mul_core h.inv

theorem Good.g_congr {y : Sheet R} (h : x.Good) (e : x.g = y.g) : y.Good := /-impl-/ by
  have := h.inv
  rw [e] at this
  exact (good_iff.mp ⟨this, h.mul⟩).1

end ER.Sheet

namespace RateLink
open Ring (inverse)

/-- It suffices to check inverse transfer on just the two denominators. -/
theorem Increment.fields {x : Sheet R} {y : Sheet S} (h : P.Increment 0 x y)
    (hu : P.rel 0 (Raw.det x.g) (Raw.det y.g) →
      P.rel 0 (inverse (Raw.det x.g)) (inverse (Raw.det y.g)))
    (hr : P.rel 0 (unpack x.u 0 0) (unpack y.u 0 0) → P.rel 0 x.r y.r) :
    P.Fields x y := /-impl-/ by
  have k := hu (Raw.det.fee P h.metric)
  have adj := Raw.adj.fee P h.metric
  have v : P.vec 0 x.u y.u := fun i => zero_add (0:ℝ) ▸ k.mul (adj i)
  exact h.complete v (hr (v _))

namespace Unique

/-- Transfer of goodness: if the fields relate and the inverses belong
to the domain, their images furnish the needed inverses. -/
theorem fill (u : P.Unique) (hx : x.Good) (rel : P.Increment 0 x y)
    (hu : ∀ i, ∃ v, P.rel 0 (x.u i) v) (hr : ∃ v, P.rel 0 x.r v) :
    P.Fields x y ∧ y.Good := /-impl-/ by
  choose t ht using hu
  obtain ⟨r, hr⟩ := hr
  have right : Raw.IsInv y.g t := by
    intro i j
    apply u (a := 0) (x := ∑ k, unpack x.g i k * unpack x.u k j)
    · rw [← add_zero (0:ℝ)]
      exact RateLink.rel.sum _ fun k _ => (rel.metric _).mul (ht _)
    · rw [hx.inv i j]
      split
      · exact .one
      · exact .zero
  have mul : unpack t 0 0 * r = 1 := by
    apply u ((ht _).mul hr)
    change P.rel (0+0) (unpack x.u 0 0 * x.r) 1
    rw [hx.mul, add_zero]
    exact .one
  obtain ⟨good, rfl, rfl⟩ := Sheet.good_iff.mp ⟨right, mul⟩
  exact ⟨rel.complete ht hr, good⟩

theorem good (u : P.Unique) (h : P.Fields x y) (g : x.Good) : y.Good :=
  (u.fill g h.increment (fun i => ⟨_, h.u i⟩) ⟨_, h.r⟩).2

theorem scaled (u : P.Unique) (h : P.Fields x y)
    {m n : R} {p q : S} (hs : x.Scaled D m n)
    (hm : P.rel 0 m p) (hn : P.rel 0 n q) :
    y.Scaled E p q := /-impl-/ by
  refine ⟨u (hm.mul hn) ?_, fun i => u (hm.diff i) ?_⟩
  · rw [hs.mul, add_zero]
    exact .one
  · have two : P.rel 0 2 2 := by simpa only [map_ofNat] using P.rat' 2
    rw [hs.grad, ← add_zero (0+d)]
    exact (two.mul (h.z i)).mul hm

theorem vacuum (u : P.Unique) (h : P.Fields x y)
    (hv : x.Vacuum D) : y.Vacuum E := /-impl-/ by
  refine ⟨u h.lam ?_, u.vec h.f ?_, u.vec h.F ?_, u.vec h.C ?_⟩
  · rw [hv.lam]; exact .zero
  · rw [hv.f]; exact .zero
  · rw [hv.F]; exact .zero
  · rw [hv.C]; exact .zero

end RateLink.Unique

theorem Worth.Cut.fields (c : W.Cut q P) (h : x.Funded W d) :
    ∃ y, P.Fields x y ∧ y.Good := /-impl-/ by
  obtain ⟨g, hg⟩ := c.repr h.metric
  obtain ⟨a, ha⟩ := c.repr h.aux
  obtain ⟨l, hl⟩ := c.domain.mp h.lam
  obtain ⟨f, hf⟩ := c.repr h.f
  refine ⟨Sheet.mk g a l f, RateLink.Unique.fill c.single h.toGood
    ⟨hg, ?_, ?_, ?_⟩ (fun i => c.domain.mp (h.u i)) (c.domain.mp h.r)⟩
  · rw [zero_add]; exact ha
  · rw [zero_add]; exact hl
  · rw [zero_add]; exact hf

/-! ## Maps and products -/

namespace RateLink
variable (D)

/-- Evaluation, for use via `Good.pi_link`. -/
@[expose] def atPi (j : σ) : RateLink 0 (D.pi (σ := σ)) D :=
  graph (Pi.evalRingHom (fun _ => R) j) (fun _ _ => rfl)

/-- First projection, for use via `Good.fst_link`. -/
@[expose] def atFst : RateLink 0 D.onDual D :=
  graph (TrivSqZeroExt.fstHom R R R).toRingHom (fun _ _ => rfl)

@[expose] def atBase : RateLink 0 (D.nil (σ := σ)) D :=
  graph Nil.base (fun _ _ => rfl)

theorem vec_pi (j : σ) (x : ι → σ → R) : (atPi D j).vec 0 x (evalPi x j) :=
  fun _ => rfl

theorem vec_fst (x : ι → R[ε]) : (atFst D).vec 0 x (fstV x) := fun _ => rfl

theorem vec_base (x : ι → Nil σ R) : (atBase D).vec 0 x (coeffV x ∅) :=
  fun _ => rfl

end RateLink

namespace ER.Sheet

-- begin internal

private def denom (x : Sheet R) : R :=
  Raw.det x.g * unpack (Raw.adj x.g) 0 0

private theorem good_denom : x.Good ↔ IsUnit (denom x) := by
  rw [denom, IsUnit.mul_iff]
  constructor
  · rintro ⟨h, u⟩
    change IsUnit (Ring.inverse (Raw.det x.g) * unpack (Raw.adj x.g) 0 0) at u
    exact ⟨h, isUnit_of_mul_isUnit_right u⟩
  · rintro ⟨h, u⟩
    refine ⟨h, IsUnit.mul ?_ u⟩
    exact .of_mul_eq_one _ (Ring.inverse_mul_cancel _ h)

private theorem denom_map (f : R →+* S) (x : Sheet R) :
    f (denom x) = denom (fun i => f (x i)) := by
  let P : RateLink 0 (Diff.silent (Fin 4) R) (Diff.silent (Fin 4) S) :=
    .graph f fun _ _ => RingHom.map_zero f
  have g : P.vec 0 x.g (fun i => f (x.g i)) := fun _ => rfl
  exact (Raw.det.fee P g).mul (Raw.adj.fee P g _)

-- end internal

theorem Good.map (h : x.Good) (f : R →+* S) : Good (fun i => f (x i)) := /-impl-/ by
  rw [good_denom, ← denom_map]
  exact (good_denom.mp h).map f

theorem Good.graph (h : x.Good) (f : R →+* S)
    (hf : ∀ i x, f (D i x) = E i (f x)) :
    (RateLink.graph f hf).Fields x (fun i => f (x i)) := /-impl-/ by
  have un : (RateLink.graph f hf).Unique := fun _ _ _ _ a b => a.symm.trans b
  exact (un.fill h (RateLink.vec.increment (fun _ => rfl)) (fun _ => ⟨_, rfl⟩)
    ⟨_, rfl⟩).1

theorem good_pi {x : Sheet (σ → R)} : x.Good ↔ ∀ j, Good (evalPi x j) := /-impl-/ by
  let ev := Pi.evalRingHom (fun _ : σ => R)
  refine ⟨fun h j => h.map (ev j), fun h => ?_⟩
  rw [good_denom]
  have ht (j) : IsUnit (denom x j) := by
    change IsUnit (ev j (denom x))
    rw [denom_map]
    exact good_denom.mp (h j)
  choose u hu using fun j => isUnit_iff_exists_inv.mp (ht j)
  exact isUnit_iff_exists_inv.mpr ⟨u, funext hu⟩

theorem good_dual {x : Sheet R[ε]} : x.Good ↔ x.fst.Good := /-impl-/ by
  rw [good_denom, TrivSqZeroExt.isUnit_iff_isUnit_fst, good_denom]
  exact iff_of_eq (congrArg IsUnit (denom_map (TrivSqZeroExt.fstHom R R R).toRingHom x))

private theorem Good.pairVar_good (h : x.Good) (v : Sheet R) : Good (pairVar x v) :=
  good_dual.mpr h

theorem good_nil [Finite σ] {x : Sheet (Nil σ R)} :
    x.Good ↔ Good (coeffV x ∅) := /-impl-/ by
  rw [good_denom, Nil.isUnit_iff, denom_map]
  exact good_denom.symm

theorem Good.pi_link {x : Sheet (σ → R)} (h : x.Good)
    (D : Diff (Fin 4) R) (j : σ) :
    (RateLink.atPi D j).Fields x (evalPi x j) :=
  h.graph _ _

theorem Good.fst_link {x : Sheet R[ε]} (h : x.Good)
    (D : Diff (Fin 4) R) :
    (RateLink.atFst D).Fields x x.fst :=
  h.graph _ _

theorem Good.base_link {x : Sheet (Nil σ R)} (h : x.Good)
    (D : Diff (Fin 4) R) :
    (RateLink.atBase D).Fields x (coeffV x ∅) :=
  h.graph _ _

theorem funded_pi {x : Sheet (σ → R)} :
    Funded W.pi d x ↔ ∀ j, Funded W d (evalPi x j) := /-impl-/ by
  have hU (g : x.Good) (j i) : x.u i j = u (evalPi x j) i :=
    (g.pi_link (Diff.silent (Fin 4) R) j).u i
  have hR (g : x.Good) (j) : x.r j = r (evalPi x j) :=
    (g.pi_link (Diff.silent (Fin 4) R) j).r
  constructor
  · intro h j
    exact ⟨good_pi.mp h.toGood j, fun i => h.metric i j, fun i => h.aux i j, h.lam j,
      fun i => h.f i j, fun i => hU h.toGood j i ▸ h.u i j,
      hR h.toGood j ▸ h.r j⟩
  · intro h
    have g := good_pi.mpr fun j => (h j).toGood
    exact ⟨g, fun i j => (h j).metric i, fun i j => (h j).aux i,
      fun j => (h j).lam, fun i j => (h j).f i,
      fun i j => hU g j i ▸ (h j).u i, fun j => hR g j ▸ (h j).r⟩

/-! ### Variation -/

-- begin internal

omit [Algebra ℚ R] in
private theorem inp_dual (s : Sheet R[ε]) (D : Diff (Fin 4) R) :
    s.inp D.onDual = withVar (s.fst.inp D) (s.snd.inp D) := by
  funext i
  cases i with
  | data i => cases i <;> rfl
  | _ => rfl

omit [Algebra ℚ R] [CommRing R] in
private theorem parts {x : ι → R[ε]} {y z : ι → R} (h : ∀ i, (x i).fst = y i)
    (k : getVar x = z) : x = pairVar y z :=
  funext fun i => TrivSqZeroExt.ext (h i) (congrFun k i)

-- end internal

variable {s : Sheet R[ε]}

namespace Good
variable (h : s.Good) (D)
include h

theorem dual_u : s.u = withU s.fst.u s.snd.g := /-impl-/
  h.inv.unique ((good_dual.mp h).inv.withVar _)

theorem dual_r : s.r = withR s.fst.u s.fst.r s.snd.g := /-impl-/ by
  have eq := Raw.mul_withR _ (good_dual.mp h).mul s.snd.g
  rw [← h.dual_u] at eq
  exact h.u00.mul_left_cancel (h.mul.trans eq.symm)

/-- Linearization rule over dual numbers. -/
theorem dual_F :
    s.F D.onDual = pairVar (s.fst.F D) (s.fst.linF D s.snd) := /-impl-/ by
  apply parts ((h.fst_link D).F)
  unfold Sheet.F
  rw [h.dual_u, h.dual_r, inp_dual]
  rfl

theorem dual_C :
    s.C D.onDual = pairVar (s.fst.C D) (s.fst.linC D s.snd) := /-impl-/ by
  apply parts ((h.fst_link D).C)
  unfold Sheet.C
  rw [h.dual_u, inp_dual]
  rfl

theorem dual_ein :
    s.ein D.onDual = pairVar (s.fst.ein D) (s.fst.linEin D s.snd) := /-impl-/ by
  apply parts ((h.fst_link D).ein)
  unfold Sheet.ein
  rw [h.dual_u, inp_dual]
  rfl

end Good

theorem funded_dual {x : Sheet R[ε]} :
    Funded (W.dual a) d x ↔ Funded W d x.fst ∧ Budget W d a x.snd := /-impl-/ by
  constructor
  · intro h
    refine ⟨⟨good_dual.mp h.toGood, fun i => (h.metric i).1, fun i => (h.aux i).1,
      h.lam.1, fun i => (h.f i).1, ?_, ?_⟩, ?_⟩
    · have := h.u; rw [h.toGood.dual_u] at this
      exact fun i => (this i).1
    · have := h.r; rw [h.toGood.dual_r] at this
      exact this.1
    · constructor
      · exact fun i => by simpa only [zero_add] using! (h.metric i).2
      · rw [add_comm]; exact fun i => (h.aux i).2
      · rw [add_comm]; exact h.lam.2
      · rw [add_comm]; exact fun i => (h.f i).2
  · rintro ⟨f, b⟩
    have g := good_dual.mpr f.toGood
    have v : W.vec a (Raw.raiseBoth x.fst.u x.snd.g) := by
      simpa only [mul_zero, zero_add] using!
        Raw.raiseBoth.fee (Worth.Slope.link (W.silent 0)) 0 a
          (Worth.vec.links f.u (W.silent 0)) (b.metric.links (W.silent 0))
    constructor
    · exact g
    · exact fun i => ⟨f.metric i, by rw [zero_add]; exact b.metric i⟩
    · exact fun i => ⟨f.aux i, by rw [add_comm]; exact b.aux i⟩
    · exact ⟨f.lam, by rw [add_comm]; exact b.lam⟩
    · exact fun i => ⟨f.f i, by rw [add_comm]; exact b.f i⟩
    · rw [g.dual_u]
      exact fun i => ⟨f.u i, by rw [zero_add]; exact v.neg i⟩
    · rw [g.dual_r]
      exact ⟨f.r, by rw [← add_zero (0:ℝ)]; exact (f.r.mul f.r).mul (v _)⟩

end ER.Sheet

/-! ## Linear operations -/

/-- Build a grade relation from just grades zero and one. Above grade one
it is permissive, in other grades zero. -/
structure MidGrades (D : Diff (Fin 4) R) (E : Diff (Fin 4) S) where
  p : R → S → Prop
  q : R → S → Prop
  p_zero : p 0 0
  q_zero : q 0 0
  rat (r : ℚ) : p (algebraMap ℚ R r) (algebraMap ℚ S r)
  p_add {x : R} {y : S} {u : R} {v : S} : p x y → p u v → p (x+u) (y+v)
  q_add {x : R} {y : S} {u : R} {v : S} : q x y → q u v → q (x+u) (y+v)
  p_mul {x : R} {y : S} {u : R} {v : S} : p x y → p u v → p (x*u) (y*v)
  q_mul {x : R} {y : S} {u : R} {v : S} : p x y → q u v → q (x*u) (y*v)
  p_diff {x : R} {y : S} (i : Fin 4) : p x y → p (D i x) (E i y)
  q_diff {x : R} {y : S} (i : Fin 4) : q x y → q (D i x) (E i y)

namespace MidGrades
variable (T : MidGrades D E)

-- begin internal

private def rel (a : ℝ) (x : R) (y : S) : Prop :=
  (a = 0 → T.p x y) ∧ (a = 1 → T.q x y) ∧ (a ≠ 0 → a < 1 → x = 0 ∧ y = 0)

private theorem zero : T.rel a 0 0 :=
  ⟨fun _ => T.p_zero, fun _ => T.q_zero, fun _ _ => ⟨rfl, rfl⟩⟩

private theorem mul_scalar {x u : R} {y v : S} (h : T.p x y) (g : T.rel a u v) :
    T.rel a (x*u) (y*v) := by
  refine ⟨fun e => T.p_mul h (g.1 e), fun e => T.q_mul h (g.2.1 e), fun s t => ?_⟩
  obtain ⟨rfl, rfl⟩ := g.2.2 s t
  exact ⟨mul_zero _, mul_zero _⟩

private theorem mul {x u : R} {y v : S} (h : T.rel a x y) (g : T.rel b u v) :
    T.rel (a+b) (x*u) (y*v) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_add]; exact T.mul_scalar (h.1 rfl) g
  rcases eq_or_ne b 0 with rfl | hb
  · rw [add_zero, mul_comm x, mul_comm y]; exact T.mul_scalar (g.1 rfl) h
  rcases lt_or_ge a 1 with h' | h'
  · obtain ⟨rfl, rfl⟩ := h.2.2 ha h'
    rw [zero_mul, zero_mul]; exact T.zero
  rcases lt_or_ge b 1 with g' | g'
  · obtain ⟨rfl, rfl⟩ := g.2.2 hb g'
    rw [mul_zero, mul_zero]; exact T.zero
  have gt : 1 < a+b := lt_add_of_le_of_pos h' (zero_lt_one.trans_le g')
  exact ⟨fun e => ((zero_lt_one.trans gt).ne' e).elim, fun e => (gt.ne' e).elim,
    fun _ e => (not_lt.mpr gt.le e).elim⟩

-- end internal

def link (T : MidGrades D E) : RateLink 0 D E := /-impl-/ {
  rel := T.rel
  zero' := T.zero
  add' h g := by
    refine ⟨fun e => T.p_add (h.1 e) (g.1 e), fun e => T.q_add (h.2.1 e) (g.2.1 e),
      fun s t => ?_⟩
    obtain ⟨rfl, rfl⟩ := h.2.2 s t
    obtain ⟨rfl, rfl⟩ := g.2.2 s t
    exact ⟨zero_add _, zero_add _⟩
  mul' := T.mul
  rat' r := by simpa [rel] using T.rat r
  diff' i h := by
    rw [add_zero]
    refine ⟨fun e => T.p_diff i (h.1 e), fun e => T.q_diff i (h.2.1 e), fun s t => ?_⟩
    obtain ⟨rfl, rfl⟩ := h.2.2 s t
    exact ⟨D.zero i, E.zero i⟩ }

theorem link_zero (x y) : T.link.rel 0 x y ↔ T.p x y := /-impl-/ by simp [link, rel]
theorem link_one (x y) : T.link.rel 1 x y ↔ T.q x y := /-impl-/ by simp [link, rel]
end MidGrades

-- begin internal

private def blend (D : Diff (Fin 4) R) (s t : R)
    (hs : ∀ i, D i s = 0) (ht : ∀ i, D i t = 0) :
    MidGrades (D.pi (σ := Bool)) D where
  p x y := ∀ i, x i = y
  q x y := s*x false + t*x true = y
  p_zero _ := rfl
  q_zero := by rw [Pi.zero_apply, Pi.zero_apply, mul_zero, mul_zero, add_zero]
  rat _ _ := rfl
  p_add h k i := congrArg₂ (·+·) (h i) (k i)
  q_add h k := by
    rw [← h, ← k, Pi.add_apply, Pi.add_apply, mul_add, mul_add, add_add_add_comm]
  p_mul h k i := congrArg₂ (·*·) (h i) (k i)
  q_mul h k := by
    rw [← k, Pi.mul_apply, Pi.mul_apply, h false, h true, mul_add, mul_left_comm s, mul_left_comm t]
  p_diff _ h i := congrArg _ (h i)
  q_diff i h := by
    rw [← h, D.add, D.mul, D.mul, hs, ht, zero_mul, zero_mul, zero_add, zero_add]
    rfl

private abbrev dn (D : Diff (Fin 4) R) := RateLink 0 (D.pi (σ := Bool)) D

private def double {α : Type} (x : α → R) : α → Bool → R := fun i _ => x i

private def diagonal (P : dn D) : Prop := ∀ r : R, P.rel 0 (fun _ => r) r

/-- Homogeneous of degree one in the input, in the strong sense of
graded transfer, implies linear. -/
private theorem lincheck {α β : Type} (D : Diff (Fin 4) R)
    {f : (α → R) → (β → R)} (g : (α → Bool → R) → (β → Bool → R))
    {k : ℝ} (rule : ∀ (P : dn D), diagonal P → ∀ x y, P.vec 1 x y →
      P.vec k (g x) (f y)) (e : k = 1) :
    D.Linear f := by
  subst k
  have mix (s t) (hs : ∀ i, D i s = 0) (ht : ∀ i, D i t = 0)
      (x y) : f (s • x + t • y) = s • f x + t • f y := by
    let T := blend D s t hs ht
    let z : α → Bool → R := fun i b => if b then y i else x i
    have k := rule T.link (fun _ => (T.link_zero _ _).mpr fun _ => rfl) z (s • x + t • y)
      (fun _ => (T.link_one _ _).mpr rfl)
    funext i
    have left : g z i false = f x i :=
      rule (RateLink.atPi D false) (fun _ => rfl) z x (fun _ => rfl) i
    have right : g z i true = f y i :=
      rule (RateLink.atPi D true) (fun _ => rfl) z y (fun _ => rfl) i
    change _ = s * f x i + t * f y i
    rw [← left, ← right]
    exact Eq.symm ((T.link_one _ _).mp (k i))
  constructor
  · intro x y; simpa only [one_smul] using mix 1 1 D.one D.one x y
  · intro s hs x; simpa only [zero_smul, add_zero] using mix s 0 hs D.zero x x

private theorem diagonal.fields {P : dn D} (p : diagonal P) (g : x.Good) :
    P.Fields (double x) x := by
  have f := g.graph (D := D) (E := D.pi) (Pi.constRingHom Bool R) (fun _ _ => rfl)
  have r : P.vec 0 (double x) x := fun _ => p _
  refine r.increment.complete ?_ ?_
  · intro i
    have e : (fun _ => x.u i) = Sheet.u (double x) i := f.u i
    rw [← e]; exact p _
  · have e : (fun _ => x.r) = Sheet.r (double x) := f.r
    rw [← e]; exact p _

-- end internal

namespace ER.Sheet.Good

variable (h : x.Good) (D)
include h

theorem linF_linear : D.Linear (x.linF D) := /-impl-/
  lincheck D (Sheet.linF (double x) D.pi)
    (fun _ p _ _ v => (p.fields h).linF v.increment) (by simp)

theorem linC_linear : D.Linear (x.linC D) := /-impl-/
  lincheck D (Sheet.linC (double x) D.pi)
    (fun _ p _ _ v => (p.fields h).linC v.increment) (by simp)

theorem linEin_linear : D.Linear (x.linEin D) := /-impl-/
  lincheck D (Sheet.linEin (double x) D.pi)
    (fun _ p _ _ v => (p.fields h).linEin v.increment) (by simp)

theorem J_linear : D.Linear (x.J D) := /-impl-/
  lincheck D (Sheet.J (double x) D.pi)
    (fun _ p _ _ v => (p.fields h).J v) (by simp)

theorem B_linear : D.Linear (x.B D) := /-impl-/
  lincheck D (Sheet.B (double x) D.pi)
    (fun _ p _ _ v => (p.fields h).B v) (by simp)

theorem xAux_linear : D.Linear (x.xAux D) := /-impl-/
  lincheck D (Sheet.xAux (double x) D.pi)
    (fun _ p _ _ v => (p.fields h).xAux v) (by simp)

theorem cAux_linear : D.Linear (x.cAux D) := /-impl-/
  lincheck D (Sheet.cAux (double x) D.pi)
    (fun _ p _ _ v => (p.fields h).cAux v) (by simp)

theorem div_linear : D.Linear (x.div D) := /-impl-/
  lincheck D (Sheet.div (double x) D.pi)
    (fun _ p _ _ v => (p.fields h).div v) (by simp)

theorem unacc_linear : D.Linear x.unacc := /-impl-/
  lincheck D (Sheet.unacc (double x))
    (fun _ p _ _ v => (p.fields h).unacc v) rfl

theorem acc_linear : D.Linear x.acc := /-impl-/
  lincheck D (Sheet.acc (double x))
    (fun _ p _ _ v => (p.fields h).acc v) rfl

theorem act_linear (v : Four R) (l : R) : D.Linear (x.act D v l) := /-impl-/ by
  apply lincheck D (Sheet.act D.pi (double x) (double v) (fun _ => l))
    (k := 0+1+0)
  · intro P p _ _ u
    exact (p.fields h).act (fun _ => p _) (by rw [zero_add]; exact p _) u
  · simp

end ER.Sheet.Good

theorem ER.lieTen_linear (D : Diff (Fin 4) R) (v : Four R) :
    D.Linear (lieTen D v) := /-impl-/ by
  apply lincheck D (lieTen D.pi (double v)) (k := 0+1+0)
  · intro P p _ _ u
    exact RateLink.vec.lieTen (fun _ => p _) u
  · simp

-- Keep the common base parameters for the published interface.

set_option linter.unusedSectionVars false in
theorem ER.Sheet.wave_linear (D : Diff (Fin 4) R) :
    D.Linear wave := /-impl-/ by
  constructor
  · intros; funext i; cases i
    · rfl
    all_goals exact (zero_add 0).symm
  · intro c _ _; funext i; cases i
    · rfl
    all_goals exact (mul_zero c).symm

/-! ## Dual numbers -/

-- begin internal

private def shade (D : Diff (Fin 4) R) : MidGrades D.onDual D where
  p x y := x.fst = y
  q x y := x = ⟨0, y⟩
  p_zero := rfl
  q_zero := rfl
  rat _ := rfl
  p_add h g := congrArg₂ (·+·) h g
  p_mul h g := congrArg₂ (·*·) h g
  p_diff _ h := congrArg _ h
  q_add h g := by rw [h, g]; exact TrivSqZeroExt.ext (zero_add _) rfl
  q_mul h g := by
    rw [← h, g]
    refine TrivSqZeroExt.ext (mul_zero _) ?_
    erw [DualNumber.snd_mul, TrivSqZeroExt.fst_mk, mul_zero, add_zero]
    rfl
  q_diff _ h := by rw [h]; exact TrivSqZeroExt.ext (D.zero _) rfl

-- end internal

/-- For extracting terms from dual numbers.
Grade zero relates a dual-number element to its first component.
Grade one relates a pure variation to its coefficient. Thus a sheet
linear operation on a pure variation is a pure variation, coefficient
given by the first-component operation on its coefficient. -/
def RateLink.shadow (D : Diff (Fin 4) R) : RateLink 0 D.onDual D := /-impl-/
  (shade D).link

theorem RateLink.shadow_zero {x : ι → R[ε]} {y : ι → R} :
    (RateLink.shadow D).vec 0 x y ↔ fstV x = y := /-impl-/ by
  rw [funext_iff]
  exact forall_congr' fun i => (shade D).link_zero _ _

theorem RateLink.shadow_one {x : ι → R[ε]} {y : ι → R} :
    (RateLink.shadow D).vec 1 x y ↔ x = pairVar 0 y := /-impl-/ by
  rw [funext_iff]
  exact forall_congr' fun i => (shade D).link_one _ _

namespace ER.Sheet

theorem Good.shadow {x : Sheet R[ε]} (hx : x.Good) (D : Diff (Fin 4) R) :
    (RateLink.shadow D).Fields x x.fst := /-impl-/ by
  have h := hx.fst_link D
  have v : (RateLink.shadow D).vec 0 x x.fst := RateLink.shadow_zero.mpr rfl
  exact v.increment.complete
    (fun i => ((shade D).link_zero _ _).mpr (h.u i))
    (((shade D).link_zero _ _).mpr h.r)

end ER.Sheet
end

/-!
## Faces and square-zero perturbation

A coefficient in a squarefree list with all strictly lower coefficients
zero, and a differential ideal with square zero (modulo projection).
These two technologies together yield top-coefficient change laws.
-/

@[expose] section

open Finset ER DualNumber

variable {R σ ι : Type} [CommRing R]

namespace Nil

variable {s t : Finset σ}

/-- Face coefficient, with zero on all strictly lower degrees. -/
structure Face (s : Finset σ) (x : Nil σ R) (a : R) : Prop where
  coeff : x.coeff s = a
  lower (t : Finset σ) : t ⊂ s → x.coeff t = 0

def FaceV (s : Finset σ) (x : ι → Nil σ R) (a : ι → R) : Prop :=
  ∀ i, Face s (x i) (a i)

namespace Face

variable {x y : Nil σ R} {a b : R}

theorem zero : Face s (0 : Nil σ R) 0 :=
  ⟨rfl, fun _ _ => rfl⟩

theorem base (h : Face s x a) (hs : s.Nonempty) : Nil.base x = 0 :=
  h.lower _ (Finset.empty_ssubset.mpr hs)

theorem empty (x : Nil σ R) : Face ∅ x (Nil.base x) :=
  ⟨rfl, fun t ht => (ht.2 (empty_subset t)).elim⟩

theorem below (h : Face s x a) (h' : t ⊂ s) : Face t x 0 :=
  ⟨h.lower _ h', fun _ hu => h.lower _ (Finset.ssubset_of_subset_of_ssubset hu.1 h')⟩

theorem add (h : Face s x a) (k : Face s y b) : Face s (x+y) (a+b) :=
  ⟨congrArg₂ _ h.coeff k.coeff,
    fun _ ht => (congrArg₂ (·+·) (h.lower _ ht) (k.lower _ ht)).trans (zero_add _)⟩

theorem sub (h : Face s x a) (k : Face s y b) : Face s (x-y) (a-b) :=
  ⟨congrArg₂ _ h.coeff k.coeff,
    fun _ ht => (congrArg₂ (·-·) (h.lower _ ht) (k.lower _ ht)).trans (sub_self _)⟩

private theorem product (h : Face s x a) (y : Nil σ R) :
    (x*y).coeff s = a * Nil.base y := by
  classical
  rw [coeff_mul, sum_eq_single_of_mem _ (mem_powerset.mpr (Subset.refl s))]
  · rw [h.coeff, Finset.sdiff_self]; rfl
  · exact fun u hu e => by
      rw [h.lower u (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hu, e⟩), zero_mul]

theorem mul (h : Face s x a) (y : Nil σ R) : Face s (x*y) (a * Nil.base y) :=
  ⟨h.product y, fun _ ht => ((h.below ht).product y).trans (zero_mul _)⟩

theorem mul_left (h : Face s x a) (y : Nil σ R) : Face s (y*x) (Nil.base y * a) := by
  rw [mul_comm, mul_comm _ a]
  exact h.mul y

theorem single (s : Finset σ) (a : R) : Face s (Nil.single s a) a := by
  classical
  exact ⟨by simp, fun _ ht => by simp [ne_of_lt ht]⟩

theorem of_cut (h : Face s x a) (e : cut s y = cut s x) : Face s y a := by
  classical
  have k {t} (ht : t ⊆ s) : y.coeff t = x.coeff t := by
    simpa only [coeff_cut, ite_eq_left ht] using congrArg (fun z => Nil.coeff z t) e
  exact ⟨(k (Subset.refl s)).trans h.coeff, fun _ ht => (k ht.1).trans (h.lower _ ht)⟩

theorem cut_zero : Face s x 0 ↔ cut s x = 0 := by
  classical
  refine ⟨fun h => ?_, fun e => zero.of_cut (by rw [e, RingHom.map_zero])⟩
  ext t
  rw [coeff_cut, coeff_zero]; split
  case isTrue ht =>
    rcases eq_or_ne t s with rfl|k
    · exact h.coeff
    exact h.lower _ (Finset.ssubset_iff_subset_ne.mpr ⟨ht, k⟩)
  case isFalse => rfl

theorem univ [Fintype σ] (h : Face univ x a) : x = Nil.single univ a := by
  classical
  ext t; rw [coeff_single]
  split
  · subst t; exact h.coeff
  · rename_i hne
    exact h.lower _ (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hne⟩)

end Face
namespace FaceV

variable {x y : ι → Nil σ R} {a b : ι → R}

theorem zero : FaceV s (0 : ι → Nil σ R) 0 := fun _ => .zero

theorem coeff (h : FaceV s x a) : coeffV x s = a := funext fun i => (h i).coeff

theorem lower (h : FaceV s x a) (t : Finset σ) (ht : t ⊂ s) : coeffV x t = 0 :=
  funext fun i => (h i).lower _ ht

theorem add (h : FaceV s x a) (k : FaceV s y b) : FaceV s (x+y) (a+b) :=
  fun i => (h i).add (k i)

theorem sub (h : FaceV s x a) (k : FaceV s y b) : FaceV s (x-y) (a-b) :=
  fun i => (h i).sub (k i)

theorem mk (e : coeffV x s = a) (h : ∀ t, t ⊂ s → coeffV x t = 0) : FaceV s x a :=
  fun i => ⟨congrFun e i, fun _ ht => congrFun (h _ ht) i⟩

theorem of_cut (h : FaceV s x a) (e : vecMap (cut s) y = vecMap (cut s) x) : FaceV s y a :=
  fun i => (h i).of_cut (congrFun e i)

theorem agree (h : ∀ t, t ⊂ s → coeffV x t = coeffV y t) :
    FaceV s (x-y) (coeffV x s - coeffV y s) :=
  mk rfl (fun _ ht => sub_eq_zero.mpr (h _ ht))

theorem wave {x : Ten (Nil σ R)} {a : Ten R} (h : FaceV s x a) :
    FaceV s (Sheet.wave x) (Sheet.wave a) := by
  rintro (_|_|_|_)
  · exact h _
  all_goals exact Face.zero

end FaceV
end Nil

namespace Diff

/-- Small increments closed under differentiation and squaring to
zero after projection. -/
structure Square (D : Diff (Fin 4) R) where
  proj : R →+* R
  small : R → Prop
  zero : small 0
  add {x y} : small x → small y → small (x+y)
  mul (x) {y} : small y → small (x*y)
  diff (i) {x} : small x → small (D i x)
  sq {x y} : small x → small y → proj (x*y) = 0
  congr {x y} : proj x = proj y → ∀ i, proj (D i x) = proj (D i y)

namespace Square

variable {D : Diff (Fin 4) R} (q : D.Square)

theorem mul' {x} (h : q.small x) (y : R) : q.small (x*y) := by rw [mul_comm]; exact q.mul _ h

theorem neg {x} (h : q.small x) : q.small (-x) := by simpa only [neg_one_mul] using q.mul (-1) h

private theorem product {x y : R[ε]} (h : q.small x.snd) (k : q.small y.snd) :
    q.proj (x.fst+x.snd) * q.proj (y.fst+y.snd) = q.proj ((x*y).fst+(x*y).snd) := by
  rw [← RingHom.map_mul, TrivSqZeroExt.fst_mul, DualNumber.snd_mul, add_mul, mul_add, mul_add,
    RingHom.map_add, RingHom.map_add _ (_*y.fst) (x.snd * y.snd), q.sq h k, add_zero,
    ← RingHom.map_add, add_assoc]

variable [Algebra ℚ R]

/-- Relate infinitesimal to perturbed inputs, modulo projection. -/
def move : RateLink 0 D.onDual D where
  rel _ x y := q.small x.snd ∧ q.proj y = q.proj (x.fst+x.snd)
  zero' := ⟨q.zero, by simp⟩
  add' h k := ⟨q.add h.1 k.1, by
    rw [RingHom.map_add, h.2, k.2, ← RingHom.map_add, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add, add_add_add_comm]⟩
  mul' h k := ⟨by rw [DualNumber.snd_mul]; exact q.add (q.mul _ k.1) (q.mul' h.1 _),
    by rw [RingHom.map_mul, h.2, k.2, q.product h.1 k.1]⟩
  rat' _ := ⟨q.zero, (congrArg q.proj (add_zero _).symm)⟩
  diff' i h := ⟨q.diff i h.1, (q.congr h.2 i).trans (congrArg q.proj (D.add ..))⟩

open Ring (inverse)

theorem move_inverse {x : R[ε]} {y : R} (hx : IsUnit x) (hy : IsUnit y)
    (h : q.move.rel 0 x y) : q.move.rel 0 (inverse x) (inverse y) := by
  let a := inverse x
  have m : x * a = 1 := Ring.mul_inverse_cancel _ hx
  have n : x.fst * a.fst = 1 := congrArg TrivSqZeroExt.fst m
  have e : x.fst * a.snd = -(x.snd * a.fst) := by
    rw [eq_neg_iff_add_eq_zero, ← DualNumber.snd_mul, m]; rfl
  have k : q.small a.snd := by
    rw [← one_mul a.snd, ← n, mul_comm _ a.fst, mul_assoc, e]
    exact q.mul _ (q.neg (q.mul' h.1 _))

  refine ⟨k, (hy.map q.proj).mul_left_cancel ?_⟩
  rw [← RingHom.map_mul, Ring.mul_inverse_cancel _ hy, h.2, q.product h.1 k, m]
  simp

variable {x y : Sheet R}

theorem fields (hx : x.Good) (hy : y.Good) (h : ∀ i, q.small ((x-y) i)) :
    q.move.Fields (pairVar y (x-y)) x := by
  have g := hy.pairVar_good (x-y)
  have k : q.move.vec 0 (pairVar y (x-y)) x :=
    fun i => ⟨h i, congrArg q.proj (add_sub_cancel ..).symm⟩
  exact k.increment.fields (q.move_inverse g.det hx.det) (q.move_inverse g.u00 hx.u00)

private theorem extract {a} {w : ι → R[ε]} {x y z : ι → R} (h : q.move.vec a w x)
    (he : w = pairVar y z) : vecMap q.proj (x-y) = vecMap q.proj z := by
  subst w
  funext i
  have e : q.proj (x i) = q.proj (y i + z i) := (h i).2
  change q.proj (x i - y i) = q.proj (z i)
  rw [RingHom.map_sub, e, RingHom.map_add, add_sub_cancel_left]

variable (hx : x.Good) (hy : y.Good) (h : ∀ i, q.small ((x-y) i))
include hx hy h

theorem F : vecMap q.proj (x.F D - y.F D) = vecMap q.proj (y.linF D (x-y)) :=
  q.extract (q.fields hx hy h).F ((hy.pairVar_good (x-y)).dual_F D)

theorem C : vecMap q.proj (x.C D - y.C D) = vecMap q.proj (y.linC D (x-y)) :=
  q.extract (q.fields hx hy h).C ((hy.pairVar_good (x-y)).dual_C D)

theorem ein : vecMap q.proj (x.ein D - y.ein D) = vecMap q.proj (y.linEin D (x-y)) :=
  q.extract (q.fields hx hy h).ein ((hy.pairVar_good (x-y)).dual_ein D)

end Square

/-! ## Twisted triangular derivatives -/

open Nil

/-- Twisted first derivative. -/
def shift (D : Diff (Fin 4) R) (p : Four R) (i : Fin 4) (x : R) : R :=
  D i x + p i * x

/-- The matrix of each derivative is triangular for inclusion of slots,
with diagonal given by the background derivative plus frequency. -/
structure Tri (δ : Diff (Fin 4) (Nil σ R)) (D : Diff (Fin 4) R)
    (p : Finset σ → Four R) : Prop where
  empty : p ∅ = 0
  coeff (i) {s x a} : Face s x a → (δ i x).coeff s = D.shift (p s) i a

variable {D : Diff (Fin 4) R}

@[simp] theorem shift_zero (p : Four R) (i) : D.shift p i 0 = 0 := /-impl-/ by simp [shift]

@[simp] theorem shift_flat (i) (x) : D.shift 0 i x = D i x := by simp [shift]

namespace Tri

variable {δ : Diff (Fin 4) (Nil σ R)} {p : Finset σ → Four R} {s : Finset σ}
variable (h : δ.Tri D p)
include h

theorem diff (i : Fin 4) {x a} (hx : Face s x a) :
    Face s (δ i x) (D.shift (p s) i a) :=
  ⟨h.coeff i hx, fun _ ht => by rw [h.coeff i (hx.below ht), shift_zero]⟩

theorem base (i) (x) : Nil.base (δ i x) = D i (Nil.base x) := by
  rw [base_apply, h.coeff i (Face.empty x), h.empty, shift_flat]

theorem cut_congr {x y} (e : cut s x = cut s y) (i) :
    cut s (δ i x) = cut s (δ i y) := /-impl-/ by
  have a : Face s (x-y) 0 := Face.cut_zero.mpr (by rw [RingHom.map_sub, e, sub_self])
  have b := h.diff i a
  rw [shift_zero, Face.cut_zero, δ.sub, RingHom.map_sub] at b
  exact sub_eq_zero.mp b

def square (hs : s.Nonempty) : δ.Square where
  proj := cut s
  small x := ∃ a, Face s x a
  zero := ⟨_, Face.zero⟩
  add := fun ⟨_, hx⟩ ⟨_, hy⟩ => ⟨_, hx.add hy⟩
  mul x := fun ⟨_, hy⟩ => ⟨_, hy.mul_left x⟩
  diff i := fun ⟨_, hx⟩ => ⟨_, h.diff i hx⟩
  sq {x y} := by
    rintro ⟨_, hx⟩ ⟨_, hy⟩
    have k := hx.mul y
    rwa [hy.base hs, mul_zero, Face.cut_zero] at k
  congr := h.cut_congr

/-- Transfer a face through a square-zero law. For instance, if
an output change agrees (modulo projection) with a linearization,
only need the face coefficient of the linearization. -/
theorem transfer {α : Type} (hs : s.Nonempty) {u : α → Nil σ R} {v} (f : FaceV s u v)
    {x y : ι → Nil σ R} {z}
    (step : ∀ k : δ.Square, (∀ i, k.small (u i)) → vecMap k.proj x = vecMap k.proj y)
    (val : FaceV s y z) :
    FaceV s x z :=
  val.of_cut (step (h.square hs) (fun i => ⟨_, f i⟩))

end Tri

theorem nil_tri (D : Diff (Fin 4) R) : (D.nil (σ := σ)).Tri D (fun _ => 0) where
  empty := rfl
  coeff i _ _ _ h := by rw [shift_flat, D.nil_coeff, h.coeff]

end Diff

/-! ## Ledger of a face -/

open Nil
variable [Algebra ℚ R] {D : Diff (Fin 4) R} {s : Finset σ}

namespace RateLink

def faceGrades (D : Diff (Fin 4) R) (s : Finset σ) :
    MidGrades (D.nil (σ := σ)) D where
  p x y := base x = y
  q := Face s
  p_zero := RingHom.map_zero _
  q_zero := .zero
  rat _ := base_C _
  p_add h k := by rw [RingHom.map_add, h, k]
  p_mul h k := by rw [RingHom.map_mul, h, k]
  p_diff _ h := congrArg _ h
  q_add := Face.add
  q_mul h k := by rw [← h]; exact k.mul_left _
  q_diff i h := by simpa only [Diff.shift_flat] using D.nil_tri.diff i h

/-- Transfer tokens at grade zero via empty coefficient; at grade
one via face coefficient. A differential link when using untwisted
derivatives. -/
def face (D : Diff (Fin 4) R) (s : Finset σ) :
    RateLink 0 (D.nil (σ := σ)) D :=
  (faceGrades D s).link

theorem face_zero {x y} : (face D s).rel 0 x y ↔ base x = y := (faceGrades D s).link_zero ..

theorem face_one {x y} : (face D s).rel 1 x y ↔ Face s x y := (faceGrades D s).link_one ..

theorem face_vec {x : ι → Nil σ R} {y} : (face D s).vec 1 x y ↔ FaceV s x y :=
  forall_congr' fun _ => face_one

theorem vec.toFace {x : ι → Nil σ R} {y a} (h : (face D s).vec a x y) (e : a = 1) :
    FaceV s x y :=
  face_vec.mp (e ▸ h)

theorem face_fields (D : Diff (Fin 4) R) (s : Finset σ)
    {x : Sheet (Nil σ R)} {b : Sheet R}
    (g : x.Good) (e : coeffV x ∅ = b) : (face D s).Fields x b := by
  subst b
  have k := g.base_link D
  have v : (face D s).vec 0 x (coeffV x ∅) := fun _ => face_zero.mpr rfl
  exact v.increment.complete (fun i => face_zero.mpr (k.u i)) (face_zero.mpr k.r)

end RateLink

end

/-! ## Top coefficient changes -/

section
namespace ER.Sheet

open DualNumber Nil RateLink

variable {R : Type} [CommRing R] [Algebra ℚ R] {ι σ : Type}
variable {p q : Sheet (Nil σ R)} {s : Finset σ}

/-- At a nonempty face of a perturbation, nonlinear changes reduce
to linearized action on its face coefficient. -/
theorem delta_F (D : Diff (Fin 4) R) (hp : p.Good) (hq : q.Good)
    (hs : s.Nonempty) (lo : ∀ t, t ⊂ s → coeffV p t = coeffV q t) :
    coeffV (q.F D.nil) s - coeffV (p.F D.nil) s =
      linF (coeffV p ∅) D (coeffV q s - coeffV p s) := /-impl-/ by
  have f := FaceV.agree (fun t ht => (lo t ht).symm)
  refine (D.nil_tri.transfer hs f (·.F hq hp) ?_).coeff
  exact ((face_fields D s hp rfl).linF (face_vec.mpr f).increment).toFace (by simp)

theorem delta_C (D : Diff (Fin 4) R) (hp : p.Good) (hq : q.Good)
    (hs : s.Nonempty) (lo : ∀ t, t ⊂ s → coeffV p t = coeffV q t) :
    coeffV (q.C D.nil) s - coeffV (p.C D.nil) s =
      linC (coeffV p ∅) D (coeffV q s - coeffV p s) := /-impl-/ by
  have f := FaceV.agree (fun t ht => (lo t ht).symm)
  refine (D.nil_tri.transfer hs f (·.C hq hp) ?_).coeff
  exact ((face_fields D s hp rfl).linC (face_vec.mpr f).increment).toFace (by simp)

theorem delta_ein (D : Diff (Fin 4) R) (hp : p.Good) (hq : q.Good)
    (hs : s.Nonempty) (lo : ∀ t, t ⊂ s → coeffV p t = coeffV q t) :
    coeffV (q.ein D.nil) s - coeffV (p.ein D.nil) s =
      linEin (coeffV p ∅) D (coeffV q s - coeffV p s) := /-impl-/ by
  have f := FaceV.agree (fun t ht => (lo t ht).symm)
  refine (D.nil_tri.transfer hs f (·.ein hq hp) ?_).coeff
  exact ((face_fields D s hp rfl).linEin (face_vec.mpr f).increment).toFace (by simp)

-- begin internal

private def readOne (i : σ) : Nil σ R →+* DualNumber R where
  toFun x := ⟨Nil.base x, x.coeff {i}⟩
  map_zero' := rfl
  map_one' := by
    classical
    exact TrivSqZeroExt.ext (RingHom.map_one Nil.base)
      (show (1 : Nil σ R).coeff {i} = 0 by simp)
  map_add' _ _ := rfl
  map_mul' x y := by
    refine TrivSqZeroExt.ext (RingHom.map_mul Nil.base x y) ?_
    erw [DualNumber.snd_mul]
    exact Nil.coeff_mul_singleton x y i

omit [Algebra ℚ R] in
private theorem readOne_coeff {i : σ} {x : ι → Nil σ R} {y : ι → R[ε]} {p q}
    (h : ∀ j, readOne i (x j) = y j) (k : y = pairVar p q) : coeffV x {i} = q := by
  subst y
  exact funext fun j => congrArg TrivSqZeroExt.snd (h j)

-- end internal

theorem singleton_F (D : Diff (Fin 4) R) (hp : p.Good) (i : σ) :
    coeffV (p.F D.nil) {i} = linF (coeffV p ∅) D (coeffV p {i}) := /-impl-/ by
  have g := hp.map (readOne i)
  have h := hp.graph (D := D.nil) (E := D.onDual) (readOne i) (fun _ _ => rfl)
  exact readOne_coeff h.F (g.dual_F D)

theorem singleton_C (D : Diff (Fin 4) R) (hp : p.Good) (i : σ) :
    coeffV (p.C D.nil) {i} = linC (coeffV p ∅) D (coeffV p {i}) := /-impl-/ by
  have g := hp.map (readOne i)
  have h := hp.graph (D := D.nil) (E := D.onDual) (readOne i) (fun _ _ => rfl)
  exact readOne_coeff h.C (g.dual_C D)

end ER.Sheet
end

/-!
## On-shell and covariance rules

Exact algebra identities for the packed reduced equations, constraints,
and stress on differential algebras.
-/

namespace ER.Sheet

open DualNumber

variable {R : Type} [CommRing R] [Algebra ℚ R]
variable {D : Diff (Fin 4) R} {x : Sheet R} {m n : R}

section

-- Keep Algebra assumption here for consistency with other ledger rules.

set_option linter.unusedSectionVars false

theorem exact_inp (x : Sheet R) (D : Diff (Fin 4) R) :
    (x.inp D).Exact D := /-impl-/
  ⟨rfl, rfl, rfl⟩

theorem wave_inp (D : Diff (Fin 4) R) (t : Ten R) :
    (wave t).inp D = Inp.metricInput D t := /-impl-/ by
  funext i
  cases i with
  | data i =>
    cases i
    case da j _ => change D j 0 = 0; simp
    all_goals rfl
  | _ => rfl

theorem Scaled.inp (h : x.Scaled D m n) : (x.inp D).Scaled D m n := /-impl-/
  ⟨h.mul, h.grad⟩

end

/-! ## Stress and acceleration -/

namespace Good
variable (hg : x.Good)
include hg

theorem acc_unacc (t : Ten R) : x.acc (x.unacc t) = t := /-impl-/
  Raw.stressToF_right hg.inv hg.mul t

theorem unacc_acc (t : Ten R) : x.unacc (x.acc t) = t := /-impl-/
  Raw.stressToF_left hg.inv hg.mul t

theorem unacc_F (D : Diff (Fin 4) R) :
    x.unacc (x.F D) = x.ein D + x.lam • x.g + x.B D (x.C D) - x.f := /-impl-/ by
  have e : x.F D = x.acc ((x.inp D).stress x.u) := Inp.F_eq (j := x.inp D) hg.inv _
  rw [e, hg.unacc_acc]
  exact (x.exact_inp D).stress_eq hg.inv

theorem vac_iff (h₁ : x.lam = 0) (h₂ : x.f = 0) :
    x.Vacuum D ↔ x.C D = 0 ∧ x.ein D = 0 := /-impl-/ by
  have r := hg.unacc_F D
  rw [h₁, h₂, zero_smul, add_zero, sub_zero] at r
  constructor
  · intro hv
    rw [hv.F, hv.C, (hg.unacc_linear D).zero, (hg.B_linear D).zero, add_zero] at r
    exact ⟨hv.C, r.symm⟩
  · rintro ⟨hc, he⟩
    rw [hc, he, (hg.B_linear D).zero, add_zero] at r
    exact ⟨h₁, h₂, by rw [← hg.acc_unacc (x.F D), r, (hg.acc_linear D).zero], hc⟩

theorem cAux_eq (D : Diff (Fin 4) R) (c : Four R) :
    x.cAux D c = (-2 * x.r) • x.div D (x.B D c) := /-impl-/
  (x.exact_inp D).cAux_eq hg.inv _ _

theorem div_ein (hs : x.Scaled D m n) : x.div D (x.ein D) = 0 := /-impl-/
  (x.exact_inp D).divergence_ein hg.inv hs.inp

theorem linEin_J (hs : x.Scaled D m n) (v : Four R) :
    x.linEin D (wave (x.J D v)) = lieTen D v (x.ein D) := /-impl-/ by
  have lie (t : Ten R) : unpack (lieTen D v t) = D.lie v (unpack t) := by
    funext i j
    change ((∑ k, v k • Raw.physD t (d4 D t) 0 k) s(i, j)) +
      2*(half * (Raw.mv t (d4 D v i) j + Raw.mv t (d4 D v j) i)) = _
    rw [← mul_assoc, two_mul, half_add_half, one_mul]
    simp only [Diff.lie, Raw.mv, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Raw.physD, d4, Pi.zero_apply, mul_zero, zero_smul, add_zero, Pi.smul_apply, smul_eq_mul]
    rw [unpack_swap t j k]
    dsimp only [unpack]
    ring
  apply ext_ten
  intro i j
  unfold linEin
  rw [wave_inp, lie]
  exact congrFun (congrFun ((x.exact_inp D).linEin_J hg.inv hs.inp v) i) j

theorem xAux_eq (hs : x.Scaled D m n) (v : Four R) :
    x.xAux D v = x.r • Raw.mv x.u (x.linC D (wave (x.J D v))) := /-impl-/ by
  unfold linC
  rw [wave_inp]
  exact (x.exact_inp D).xAux_eq hg.inv hs.inp.closed _ _

theorem linC_J (hs : x.Scaled D m n) (v : Four R) :
    x.linC D (wave (x.J D v)) =
      unpack x.u 0 0 • Raw.mv x.g (x.xAux D v) := /-impl-/ by
  have pull (c : R) (t : Four R) : Raw.mv x.g (c • t) = c • Raw.mv x.g t := by
    funext i
    simp only [Raw.mv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  rw [hg.xAux_eq hs, pull, hg.inv.mv_mv, smul_smul, hg.mul, one_smul]

end Good

-- begin internal

private abbrev plusWave (x : Sheet R) (t : Ten R) : Sheet R[ε] :=
  pairVar x (wave t)

omit [Algebra ℚ R] in
set_option backward.isDefEq.respectTransparency.types false in
private theorem Scaled.plusWave (hs : x.Scaled D m n) (t : Ten R) :
    (plusWave x t).Scaled D.onDual ⟨m, 0⟩ ⟨n, 0⟩ where
  mul := TrivSqZeroExt.ext hs.mul (by simp)
  grad i := by
    let u : R[ε] := ⟨x.z i, 0⟩
    let k : R[ε] := ⟨m, 0⟩
    change D.onDual i k = 2 * u * k
    unfold u k
    exact TrivSqZeroExt.ext (hs.grad i) (by change D i 0 = _; rw [← one_add_one_eq_two]; simp)

-- end internal

namespace Vacuum
variable (hv : x.Vacuum D) (hg : x.Good)
include hv hg

theorem ein : x.ein D = 0 := /-impl-/
  ((hg.vac_iff hv.lam hv.f).mp hv).2

theorem unacc_linF (t : Ten R) :
    x.unacc (x.linF D (wave t)) =
      x.linEin D (wave t) + x.B D (x.linC D (wave t)) := /-impl-/ by
  have m := x.exact_inp D
  have e := m.linStress_eq hg.inv ((wave t).exact_inp D)
  have z : d4 D (0 : Four R) = 0 := funext fun i => funext fun _ => D.zero i
  rw [show (x.inp D).lam = 0 from hv.lam, show (x.inp D).C x.u = 0 from hv.C, z,
    show ((wave t).inp D).lam = 0 from rfl, show ((wave t).inp D).f = 0 from rfl,
    zero_smul, zero_smul, add_zero, add_zero, Raw.deltaB_zero, add_zero, sub_zero] at e
  unfold linF
  rw [Inp.linF_eq_of_solution (j := x.inp D) hg.inv hg.mul hv.F]
  exact (hg.unacc_acc _).trans e

theorem div_linEin (hs : x.Scaled D m n) (t : Ten R) :
    x.div D (x.linEin D (wave t)) = 0 := /-impl-/ by
  let y := plusWave x t
  have g : y.Good := good_dual.mpr hg
  have e : y.ein D.onDual = pairVar 0 (x.linEin D (wave t)) := by
    rw [g.dual_ein, show y.fst = x from rfl, hv.ein hg]
    rfl
  have p := (g.shadow D).div (RateLink.shadow_one.mpr e)
  rw [add_zero, g.div_ein (hs.plusWave t), RateLink.shadow_one] at p
  exact congrArg sndV p.symm

theorem ric (hs : x.Scaled D m n) :
    D.ric (unpack (m • x.g)) (unpack (n • x.u)) = 0 := /-impl-/ by
  have e := (x.exact_inp D).ric_vacuum hg.inv hs.inp hg.mul hv.F hv.C hv.f
  rw [show (x.inp D).lam = 0 from hv.lam, zero_smul] at e
  exact e

end Vacuum

/-! ## Covariance (including off shell) -/

namespace Repositions

variable {a c : Sheet R[ε]} {v : Four R} {l : R}
variable (h : a.Repositions D c v l) (good : a.Good)
include h good

/-- The Einstein tensor changes covariantly: the change in its
variation is the Lie derivative of the nominal tensor. -/
theorem ein (hs : a.fst.Scaled D m n) :
    c.ein D.onDual = a.ein D.onDual +
      pairVar 0 (lieTen D v (a.fst.ein D)) := /-impl-/ by
  let Δ := c.snd - a.snd
  let t := -(half*l)
  have g := good_dual.mp good
  have z : Δ.z = fun i => D i t := by
    funext i
    change c.snd.z i - a.snd.z i = D i (-(half*l))
    rw [h.scale, sub_sub_cancel_left, D.neg, D.mul, show D i half = 0 from D.rat i _,
      zero_mul, zero_add]
  have met : Δ.g + (2*t) • a.fst.g = a.fst.J D v := by
    change c.snd.g - a.snd.g + _ = _
    unfold t
    rw [h.metric, add_sub_cancel_left, act, mul_neg, ← mul_assoc, two_mul,
      half_add_half, one_mul, neg_smul, add_neg_cancel_right]
    rfl
  have step (w : Sheet R) (s : R) (hz : w.z = fun i => D i s) :
      unpack (a.fst.linEin D w) =
      D.dEin (unpack (m • a.fst.g)) (unpack (n • a.fst.u))
        (unpack (m • (w.g + (2*s) • a.fst.g))) :=
    (a.fst.exact_inp D).linEin_eq g.inv hs.inp (w.exact_inp D) s hz
  have e : a.fst.linEin D Δ = lieTen D v (a.fst.ein D) := by
    rw [← g.linEin_J hs]
    apply ext_ten
    rw [step Δ t z, met,
      step (wave (a.fst.J D v)) 0 (funext fun i => (D.zero i).symm), mul_zero,
      zero_smul, add_zero]
    exact fun _ _ => rfl
  have gc : c.Good := good_dual.mpr (h.same.symm ▸ g)
  rw [good.dual_ein, gc.dual_ein, h.same, ← e]
  have lin := (g.linEin_linear D).add a.snd Δ
  rw [show a.snd + Δ = c.snd from add_sub_cancel ..] at lin
  rw [lin]
  exact funext fun _ => TrivSqZeroExt.ext (add_zero _).symm rfl

-- begin internal

section
omit h good

open RateLink
variable (D)

private theorem lift_linear (f : Ten R → Ten R) (g : Ten R[ε] → Ten R[ε])
    (add : D.onDual.Linear g)
    (pure : ∀ u, pairVar (f u) 0 = g (pairVar u 0))
    (shadow : ∀ u, (shadow D).vec (0+1+0) (g (pairVar 0 u)) (f u))
    (p q : Ten R) :
    g (pairVar p q) = pairVar (f p) (f q) := by
  have split (x y : Ten R) : pairVar x y = pairVar x 0 + pairVar 0 y :=
    funext fun _ => TrivSqZeroExt.ext (add_zero _).symm (zero_add _).symm
  have sh := shadow q
  rw [add_zero, zero_add, shadow_one] at sh
  rw [split p q, add.add, ← pure, sh]
  exact (split _ _).symm

private abbrev inlLink : RateLink 0 D D.onDual :=
  graph (TrivSqZeroExt.inlHom R R) (fun i _ => TrivSqZeroExt.ext rfl (D.zero i).symm)

private theorem pairLie (p q : Ten R) :
    lieTen D.onDual (pairVar v 0) (pairVar p q) =
      pairVar (lieTen D v p) (lieTen D v q) := by
  refine lift_linear D _ _ (lieTen_linear ..) ?_ ?_ p q
  · intro u
    exact funext (vec.lieTen (P := inlLink D) (a := 0) (b := 0) (fun _ => rfl) (fun _ => rfl))
  · intro u
    exact vec.lieTen (shadow_zero.mpr rfl) (shadow_one.mpr rfl)

private theorem pairAct (hg : x.Good) (t : Ten R) :
    (plusWave x t).act D.onDual (pairVar v 0) ⟨l, 0⟩ (plusWave x t).g =
      pairVar (x.act D v l x.g) (x.act D v l t) := by
  let z : Sheet R[ε] := pairVar x 0
  have g : z.Good := good_dual.mpr hg
  change z.act _ _ _ (pairVar x.g t) = _
  refine lift_linear D (x.act D v l) _ (g.act_linear ..) ?_ ?_ x.g t
  · intro u
    have fields : (inlLink D).Fields x z := hg.graph _ _
    exact funext (fields.act (a := 0) (b := 0) (fun _ => rfl) rfl (fun _ => rfl))
  · intro u
    apply (g.shadow D).act (shadow_zero.mpr rfl) _ (shadow_one.mpr rfl)
    rw [add_zero]
    exact ((shade D).link_zero _ _).mpr rfl

/-- Make wave parameter inner and chart parameter outer. -/
private def cross (a : Sheet R[ε]) (t : Ten R[ε]) : Sheet R[ε][ε] :=
  pairVar (plusWave a.fst (fstV t)) (plusWave a.snd (sndV t))

private theorem crossed (good : a.Good) (t : Ten R[ε]) (i) :
    Beat.Jet.swing ((cross a t).ein D.onDual.onDual i) =
      (pairVar (a.ein D.onDual) (a.linEin D.onDual (wave t))) i := by
  have g : (cross a t).Good := good_dual.mpr (good_dual.mpr ((good_dual (x := a)).mp good))
  have k : (plusWave a t).Good := good_dual.mpr good
  have h : plusWave a t = fun i => Beat.Jet.swing (cross a t i) := by
    funext j
    cases j <;> rfl
  calc
    _ = (plusWave a t).ein D.onDual.onDual i := by
      rw [h]
      exact (g.graph (D := D.onDual.onDual) (E := D.onDual.onDual) Beat.Jet.swing
        (fun _ _ => rfl)).ein i
    _ = _ := congrFun (k.dual_ein D.onDual) i

omit [Algebra ℚ R] in
private theorem unswing {i} {x y x' y' : Ten R[ε]} {p q : Ten R}
    (h : pairVar x y i = pairVar x' y' i + Beat.Jet.swing (pairVar 0 (pairVar p q) i)) :
    y i = (y' + pairVar 0 q) i :=
  congrArg TrivSqZeroExt.snd h
end

-- end internal

/-- Infinitesimal wave version of `Repositions.ein`. If we
also reposition the wave (here `t`), the linearized tensor
changes covariantly. -/
theorem linEin (hs : a.fst.Scaled D m n) (t : Ten R[ε]) :
    c.linEin D.onDual (wave (t + pairVar 0 (a.fst.act D v l (fstV t)))) =
      a.linEin D.onDual (wave t) +
        pairVar 0 (lieTen D v (a.fst.linEin D (wave (fstV t)))) := /-impl-/ by
  -- Add an independent infinitesimal wave to both configurations.
  let X := cross a t
  let t' := t + pairVar 0 (a.fst.act D v l (fstV t))
  let Y := cross c t'
  have g := good_dual.mp good
  have G : X.Good := good_dual.mpr (good_dual.mpr g)
  have Xeq : X.fst = plusWave a.fst (fstV t) := rfl
  have cross_rep : X.Repositions D.onDual Y (pairVar v 0) ⟨l, 0⟩ := by
    constructor
    · change plusWave c.fst (fstV t') = plusWave a.fst (fstV t)
      rw [h.same, show fstV t' = fstV t from funext fun _ => add_zero _]
    · rw [Xeq, pairAct _ g]
      exact funext fun i => TrivSqZeroExt.ext (congrFun h.metric i) rfl
    · intro i
      refine TrivSqZeroExt.ext ?_ ?_
      · exact h.scale i
      · rw [TrivSqZeroExt.snd_sub, DualNumber.snd_mul]
        change 0 = 0 - ((half : R) * D i 0 + 0 * _)
        simp
  have e := cross_rep.ein G (hs.plusWave _)
  rw [(good_dual.mp G).dual_ein, pairLie] at e
  have gc : c.Good := good_dual.mpr (h.same.symm ▸ g)
  funext i
  -- Exchange the infinitesimals to read out the linearized tensors.
  have sw := congrArg Beat.Jet.swing (congrFun e i)
  rw [Pi.add_apply, RingHom.map_add, crossed _ gc, crossed _ good,
    show X.fst.fst = a.fst from rfl, show X.fst.snd = wave (fstV t) from rfl] at sw
  exact unswing sw

end Repositions

end ER.Sheet

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
