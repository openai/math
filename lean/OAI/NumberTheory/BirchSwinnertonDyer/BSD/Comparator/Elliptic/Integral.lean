module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.EllipticIntegral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Clock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Velocity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lattice
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
Real period as an explicit real integral.
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic

open BSDSpec.Elliptic Filter Topology MeasureTheory

namespace Integral

variable {E : WeierstrassCurve ℚ}

local notation "W" => (E.map (algebraMap ℚ ℝ))
local notation "A" => WeierstrassCurve.toAffine (E.baseChange ℝ)

private def x : Points E ℝ → ℝ
  | .zero => 0
  | .some x _ _ => x

private def y : Points E ℝ → ℝ
  | .zero => 0
  | .some _ y _ => y

private def d : Points E ℝ → ℝ
  | .zero => 0
  | .some x y _ => y - (A).negY x y

section Velocity

variable [E.IsElliptic]

open Common Cubic Arch
open scoped Analytic
local notation "wave" => Voice.wave E
local notation "ι" => Voice.π E
local notation "c" => Plane.xy.chart W

local notation "base" => RingHom.id ℝ

private lemma velocity :
    (grp W).HasVelocity (fun t => ι (wave t)) (-Y.dg W) := by
  simp only [Voice.wave_eq]
  exact (grp W).isExp_exp _

private lemma has_xy {P : Points E ℝ} (h : P ≠ 0) :
    ∃ e, ι P = Point.affine («W» := W) (x P) (y P) e := by
  cases P with
  | zero => contradiction
  | some _ _ e => exact ⟨e.1,ofPt_some E (algebraMap ℚ ℝ) e⟩

private lemma contains (P : Points E ℝ) :
    (c).contains (f := base) (ι P) ↔ P ≠ 0 := by
  rw [Plane.xy_contains]
  constructor
  · rintro ⟨u,v,e,h⟩ rfl
    rw [map_zero] at h
    exact Point.affine_ne_origin u v e (h.symm.trans Point.zero_eq_origin)
  · intro h
    exact ⟨_,_,has_xy h⟩

private lemma coords (P : Points E ℝ) (h : (c).contains (f := base) (ι P)) :
    (c).coord (f := base) (Plane.xy.x W) (ι P) = x P ∧
    (c).coord (f := base) (Plane.xy.y W) (ι P) = y P := by
  rw [(c).coord_of_contains h,(c).coord_of_contains h]
  apply Plane.lift_xy
  obtain ⟨e,m⟩ := has_xy ((contains _).mp h)
  rw [m]
  exact Point.coords_affine ..

private lemma cont (P : Points E ℝ) (hp : P ≠ 0) :
    ContinuousAt (fun t => x (P + wave t)) 0 ∧
    ContinuousAt (fun t => y (P + wave t)) 0 ∧
    ∀ᶠ t in 𝓝 0, P + wave t ≠ 0 := by
  have g : ContinuousAt (fun t => ι (P + wave t)) 0 := by
    simp only [map_add]
    exact continuousAt_const.add velocity.continuousAt
  obtain ⟨h,k⟩ := ((c).continuousAt_iff (x := fun t => ι (P + wave t)) (f := base)
    ((contains _).mpr (by simpa using hp))).mp g
  exact ⟨(k _).congr (h.mono fun _ e => (coords _ e).1),
    (k _).congr (h.mono fun _ e => (coords _ e).2),
    h.mono fun _ e => (contains _).mp e⟩

open Y

private lemma near :
    ∃ u v, HasDerivAt u (-1) 0 ∧ HasDerivAt v 0 0 ∧ u 0 = 0 ∧ v 0 = 0 ∧
      ∀ᶠ t in 𝓝 0, chart E (wave t) = some (-u t,v t) := by
  let k : (grp W).space.AffChart := Plane.xz.chart W
  obtain ⟨P,hc,hf,hj⟩ := k.exists_curve (f := base)
    (show k.contains (0 : (grp W).pt (.id _)) from (xz_iff _).mpr ⟨_,_,on_zero⟩) velocity
  obtain ⟨u,v,e⟩ := (xz_iff («W» := W) (f := curvesConst ℝ) P).mp hc
  have t := e.forward _ (curvesJet_const ℝ)
  change (grp W).map _ (curvesJet_const ℝ) P = (-dg W).val at hj
  rw [hj] at t
  obtain ⟨a,b⟩ := t.eq Voice.speed
  have du : deriv u.val 0 = -1 := congrArg TrivSqZeroExt.snd a
  have dv : deriv v.val 0 = 0 := congrArg TrivSqZeroExt.snd b
  refine ⟨_,_,du ▸ u.prop.hasDerivAt,v.prop.hasDerivAt.congr_deriv dv,
    congrArg TrivSqZeroExt.fst a,congrArg TrivSqZeroExt.fst b,?_⟩
  filter_upwards [hf] with r hr
  rw [Voice.chart, neg_neg, ← hr]
  exact e.forward (curvesEval ℝ r) rfl

end Velocity

open WeierstrassCurve.Affine

private lemma collinear (P Q : Points E ℝ) (hp : P ≠ 0) (hr : P + Q ≠ 0)
    (u v : ℝ) (h : chart E Q = some (-u,v)) :
    (x (P+Q) - x P) * (1 - y P * v) =
      (u - x P * v) * ((A).negY (x (P+Q)) (y (P+Q)) - y P) := by
  cases Q with
  | zero =>
    change some (0,0) = _ at h
    obtain ⟨a,b⟩ := Prod.mk.inj (Option.some.inj h)
    obtain rfl := neg_eq_zero.mp a.symm
    change (x (P+0) - _) * _ = _
    simp [← b]
  | some r s k =>
    cases P with
    | zero => contradiction
    | some p q j =>
      have g : ¬ (p = r ∧ q = (A).negY r s) := fun e => hr (Point.add_of_Y_eq e.1 e.2)
      have slope : (r-p) * (A).slope p r q s = s-q := by
        by_cases a : p = r
        · have b := Y_eq_of_Y_ne j.1 k.1 a (fun e => g ⟨a,e⟩)
          simp [a,b]
        · rw [slope_of_X_ne a, ← neg_sub p r, neg_mul, mul_div_cancel₀ _ (sub_ne_zero.mpr a),neg_sub]
      rw [Point.add_some g]
      simp only [x,y,addY,negY_negY,negAddY,add_sub_cancel_right]
      rw [chart] at h
      split at h
      · contradiction
      rename_i ne
      obtain ⟨hu,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [neg_div,neg_inj] at hu
      rw [← mul_assoc, mul_comm _ (1-q*_)]
      congr 1
      rw [← hu,← mul_div_assoc,mul_one,← mul_div_assoc,mul_one,← sub_div,
        div_mul_eq_mul_div,slope,sub_div,div_self ne]

private lemma mul_vanish {u v : ℝ → ℝ} (h : HasDerivAt u (-1) 0) (u0 : u 0 = 0)
    (k : ContinuousAt v 0) : HasDerivAt (fun t => u t * v t) (-v 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  rw [← neg_one_mul]
  apply (h.mul (k.tendsto.mono_left nhdsWithin_le_nhds)).congr (fun t => ?_)
  simp [_root_.slope,u0,mul_assoc]

private lemma d_id {P : Points E ℝ} (hp : P ≠ 0) :
    d P = y P - (A).negY (x P) (y P) := by
  cases P with
  | zero => contradiction
  | some => rfl

variable [E.IsElliptic]

/-- Differentiate the x-coordinate of the translated exponential.
Collinearity gives
`x(P+Q) - x(P) = (u - x(P) v) * continuous_factor`
for Q near infinity. First factor is 0 with derivative -1; second
factor is `-d(P)` at 0. -/
private lemma speed (P : Points E ℝ) (hp : P ≠ 0) :
    HasDerivAt (fun t => x (P + Voice.wave E t)) (d P) 0 ∧
    ContinuousAt (fun t => d (P + Voice.wave E t)) 0 := by
  let Q t := P + Voice.wave E t
  let n t := (A).negY (x (Q t)) (y (Q t))
  obtain ⟨cx,cy,g⟩ := cont P hp
  have cn : ContinuousAt n 0 := by unfold n Q negY; fun_prop
  refine ⟨?_, (cy.sub cn).congr (g.mono fun _ h => (d_id h).symm)⟩
  obtain ⟨u,v,du,dv,u0,v0,k⟩ := near (E := E)
  let i t := 1 - y P * v t
  have ci : ContinuousAt i 0 := continuousAt_const.sub (continuousAt_const.mul dv.continuousAt)
  have i0 : i 0 = 1 := by simp [i,v0]
  have hi : i 0 ≠ 0 := i0 ▸ one_ne_zero
  have a : HasDerivAt (fun t => u t - x P * v t) (-1) 0 := by
    simpa using! du.sub (dv.const_mul (x P))
  have b : ContinuousAt (fun t => (n t - y P) / i t) 0 := (cn.sub continuousAt_const).div ci hi
  have h := (mul_vanish a (by simp [u0,v0]) b).add_const (x P)
  rw [i0,div_one,neg_sub,show n 0 = (A).negY (x P) (y P) by simp [n,Q],← d_id hp] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [g,k,ci.eventually_ne hi] with t ht kt it
  rw [← mul_div_assoc,← sub_eq_iff_eq_add,eq_div_iff it]
  exact collinear _ _ hp ht _ _ kt

/-! Parametrize by a disjoint union of half-open intervals with gaps,
each interval bijectively parametrizing a coset under the exponential. -/

section Loop
open Set

variable {G : Type} [AddCommGroup G] {f : ℝ →+ G} {T : ℝ}

private lemma inj_Ico (per : IsLeast {t : ℝ | 0 < t ∧ f t = 0} T) (a : ℝ) :
    InjOn f (Ico a (a + T)) := by
  have h {t u : ℝ} (hu : u < a+T) (ht : a ≤ t) (e : f t = f u) : u ≤ t := by
    by_contra! g
    have : T ≤ u-t := per.2 ⟨sub_pos.mpr g,by rw [map_sub,e,sub_self]⟩
    linarith
  exact fun _ i _ j e => (h i.2 j.1 e.symm).antisymm (h j.2 i.1 e)

private lemma gaps {n : ℕ} (t : 0 < T) :
    ∃ (a : Fin n → ℝ) (V : Fin n → Set ℝ),
      (∀ i, IsOpen (V i)) ∧ (∀ i, Ico (a i) (a i + T) ⊆ V i) ∧
      Pairwise (Function.onFun Disjoint V) := by
  let a (i : Fin n) := (i.val : ℝ) * (T + 1)
  let V i := Ioo (a i - 1) (a i + T)
  have di {i j} (h : i < j) : Disjoint (V i) (V j) := by
    have g : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast h
    have q : a i + T ≤ a j - 1 := by unfold a; nlinarith
    exact disjoint_left.mpr fun _ l r => (l.2.trans_le q).not_ge r.1.le
  refine ⟨a,V,fun _ => isOpen_Ioo,?_,?_⟩
  · intro i x h
    exact ⟨(sub_one_lt _).trans_le h.1,h.2⟩
  · intro i j h
    exact (lt_or_gt_of_ne h).elim di (fun e => (di e).symm)

private lemma loop (per : IsLeast {t : ℝ | 0 < t ∧ f t = 0} T)
    (pos : 0 < f.range.index) :
    ∃ (S : Set ℝ) (p : ℝ → G), MeasurableSet S ∧ volume.real S = T * f.range.index ∧
      BijOn p S univ ∧ ∀ t ∈ S, ∀ᶠ u in 𝓝 t, p u = p t + f (u-t) := by
  classical
  have t : 0 < T := per.1.1
  have ft : f T = 0 := per.1.2
  let n := f.range.index
  obtain ⟨a,V,o,sub,dis⟩ := gaps (n := n) t
  let I i := Ico (a i) (a i + T)
  have ms (i) : MeasurableSet (I i) := measurableSet_Ico
  let q := QuotientAddGroup.mk' f.range
  have : Finite (G ⧸ f.range) := (Nat.card_pos_iff.mp pos).2
  let e : Fin n ≃ (G ⧸ f.range) := (Finite.equivFin _).symm
  choose r hr using fun i => QuotientAddGroup.mk'_surjective f.range (e i)
  let p x := (if h : ∃ i, x ∈ V i then r h.choose else 0) + f x
  have hp {x i} (h : x ∈ V i) : p x = r i + f x := by
    have k : ∃ i, x ∈ V i := ⟨_,h⟩
    have g : k.choose = i := by
      by_contra ne
      exact disjoint_left.mp (dis ne) k.choose_spec h
    simp [p,k,g]
  have qp {x i} (h : x ∈ I i) : q (p x) = e i := by
    rw [← hr,hp (sub _ h)]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [add_sub_cancel_left]
    exact ⟨_,rfl⟩
  refine ⟨⋃ i, I i,p,MeasurableSet.iUnion ms,?_,⟨fun _ _ => trivial,?_,?_⟩,?_⟩
  · have di : Pairwise (Function.onFun Disjoint I) :=
      fun _ _ h => Disjoint.mono (sub _) (sub _) (dis h)
    rw [measureReal_iUnion_fintype di ms (fun _ => measure_Ico_lt_top.ne)]
    simp [I,max_eq_left t.le,n,mul_comm]
  · intro x hx y hy h
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    have : i = j := e.injective (by rw [← qp hi,h,qp hj])
    subst j
    rw [hp (sub _ hi),hp (sub _ hj)] at h
    exact inj_Ico per _ hi hj (add_left_cancel h)
  · intro g _
    obtain ⟨i,h⟩ := e.surjective (q g)
    have : g - r i ∈ f.range :=
      QuotientAddGroup.eq_iff_sub_mem.mp ((hr i).trans h).symm
    obtain ⟨x,hx⟩ := this
    obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico t x (a i)
    refine ⟨_,mem_iUnion.mpr ⟨i,hm⟩,?_⟩
    rw [hp (sub _ hm),map_sub,hx,map_zsmul,ft,smul_zero,sub_zero,add_sub_cancel]
  · intro x hx
    obtain ⟨i,h⟩ := mem_iUnion.mp hx
    filter_upwards [(o i).mem_nhds (sub _ h)] with y hy
    rw [hp hy,hp (sub _ h),map_sub]
    abel

end Loop

open Set

section Sheets
omit [E.IsElliptic]

private lemma quad (r s : ℝ) :
    (A).Equation r s ↔ (s - (A).negY r s)^2 = radicand E r := by
  rw [equation_iff]
  dsimp only [negY,radicand,WeierstrassCurve.toAffine]
  constructor
  · intro h; linear_combination 4*h
  · intro h; linear_combination h/4

private lemma rad {P : Points E ℝ} (h : P ≠ 0) : radicand E (x P) = d P ^2 := by
  cases P with
  | zero => contradiction
  | some _ _ k => exact ((quad ..).mp k.1).symm

private lemma ext {P Q : Points E ℝ} (hp : P ≠ 0) (hq : Q ≠ 0)
    (e : x P = x Q) (g : d P = d Q) : P = Q := by
  cases P with
  | zero => contradiction
  | some r s _ =>
    cases Q with
    | zero => contradiction
    | some u v _ =>
      change r = u at e
      subst u
      have : s = v := by
        simp only [d,negY] at g
        linarith
      subst v
      rfl

open WeierstrassCurve in
private lemma radicals (E : WeierstrassCurve ℚ) :
    Set.Finite {x | radicand E x = 0} := by
  let C := (E.baseChange ℝ).twoTorsionPolynomial
  have h : C.toPoly ≠ 0 := fun e => by
    have h : C.toPoly.coeff 3 = 4 := Cubic.coeff_eq_a
    rw [e] at h
    norm_num at h
  apply (_root_.Polynomial.finite_setOfPred_isRoot h).subset
  intro x hx
  change radicand E x = 0 at hx
  change C.toPoly.eval x = 0
  rw [← hx]
  simp [C,twoTorsionPolynomial,b₂,b₄,b₆,Cubic.toPoly,radicand]
  ring

private lemma bad : Set.Finite {P : Points E ℝ | d P = 0} := by
  have h : Set.Finite {P : Points E ℝ | P ≠ 0 ∧ d P = 0} := by
    refine (radicals E).of_injOn (f := x) ?_ ?_
    · rintro P ⟨hp,h⟩
      show radicand _ _ = 0
      rw [rad hp,h]
      norm_num
    · rintro P ⟨hp,r⟩ Q ⟨hq,s⟩ e
      exact ext hp hq e (r.trans s.symm)
  exact (h.insert 0).subset fun P p =>
    (eq_or_ne P 0).imp id fun hp => ⟨hp,p⟩

private lemma off {σ : ℝ} {P : Points E ℝ} (hp : 0 < σ * d P) : P ≠ 0 := by
  rintro rfl
  exact hp.ne (mul_zero σ).symm

end Sheets

/-- The x-coordinate parametrizes each sheet (given by sign(d)). -/
private lemma sheet {σ : ℝ} (h : σ^2 = 1) :
    BijOn x {P : Points E ℝ | 0 < σ * d P} {x | 0 < radicand E x} := by
  have r {P : Points E ℝ} (hp : 0 < σ * d P) :
      radicand E (x P) = (σ * d P)^2 := by rw [rad (off hp),mul_pow,h,one_mul]
  refine ⟨?_,?_,?_⟩
  · intro P hp
    show 0 < radicand _ _
    rw [r hp]
    exact sq_pos_of_pos hp
  · intro P hp Q hq e
    have k := congrArg (fun t => Real.sqrt (radicand E t)) e
    rw [r hp,r hq,Real.sqrt_sq (le_of_lt hp),Real.sqrt_sq (le_of_lt hq)] at k
    have ne : σ ≠ 0 := by rintro rfl; norm_num at h
    exact ext (off hp) (off hq) e (mul_left_cancel₀ ne k)
  · intro u hu
    change 0 < radicand E u at hu
    let v := (σ * Real.sqrt (radicand E u) - (A).a₁*u - (A).a₃) / 2
    have hv : v - (A).negY u v = σ * Real.sqrt (radicand E u) := by unfold v negY; ring
    have : (E.baseChange ℝ).IsElliptic := inferInstanceAs (W).IsElliptic
    have g : (A).Nonsingular u v := by
      rw [← equation_iff_nonsingular,quad,hv,mul_pow,h,Real.sq_sqrt hu.le,one_mul]
    refine ⟨.some _ _ g,?_,rfl⟩
    show 0 < σ * (v - _)
    rw [hv,← mul_assoc,← pow_two,h,one_mul]
    exact Real.sqrt_pos.mpr hu

private lemma fast {p : ℝ → Points E ℝ} {t : ℝ} (ne : p t ≠ 0)
    (ht : ∀ᶠ u in 𝓝 t, p u = p t + Voice.wave E (u-t)) :
    HasDerivAt (x ∘ p) (d (p t)) t ∧ ContinuousAt (d ∘ p) t := by
  let f u := u-t
  have df : HasDerivAt f 1 t := (hasDerivAt_id' t).sub_const _
  have ft : f t = 0 := sub_self t
  obtain ⟨a,b⟩ := speed _ ne
  rw [← ft] at a b
  have g := a.comp t df
  rw [mul_one] at g
  exact ⟨g.congr_of_eventuallyEq (ht.mono fun _ e => congrArg x e),
    (b.comp df.continuousAt).congr (ht.mono fun _ e => congrArg d e.symm)⟩

/-- On a sheet, change of variables; the Jacobian cancels the square root. -/
private lemma changeVar {p : ℝ → Points E ℝ} {S : Set ℝ}
    (ms : MeasurableSet S) (b : BijOn p S univ)
    (g : ∀ t ∈ S, ∀ᶠ u in 𝓝 t, p u = p t + Voice.wave E (u-t))
    {σ : ℝ} (h : σ^2 = 1) :
    let R := S ∩ {t | 0 < σ * d (p t)}
    MeasurableSet R ∧ (∫ x in {x | 0 < radicand E x}, 2 / Real.sqrt (radicand E x)) =
      volume.real R * 2 := by
  intro R
  have pb : BijOn p R {P | 0 < σ * d P} := by
    rw [← univ_inter {P : Points E ℝ | 0 < σ * d P}]
    exact b.inter_mapsTo (fun _ => id) inter_subset_right
  have e := (sheet h).comp pb
  have mr : MeasurableSet R := by
    have k : R = S ∩ interior {t | 0 < σ * d (p t)} := by
      refine Subset.antisymm ?_ (inter_subset_inter_right _ interior_subset)
      rintro t ⟨tS,ht⟩
      have c : ContinuousAt (fun u => σ * d (p u)) t :=
        continuousAt_const.mul (fast (off ht) (g _ tS)).2
      exact ⟨tS,mem_interior_iff_mem_nhds.mpr (c (Ioi_mem_nhds ht))⟩
    rw [k]
    exact ms.inter isOpen_interior.measurableSet
  have df : ∀ t ∈ R, HasDerivWithinAt (x ∘ p) ((d ∘ p) t) R t := fun t ht =>
    (fast (off ht.2) (g _ ht.1)).1.hasDerivWithinAt
  refine ⟨mr,?_⟩
  rw [← e.image_eq,integral_image_eq_integral_abs_deriv_smul mr df e.injOn,
    ← smul_eq_mul, ← setIntegral_const]
  apply setIntegral_congr_fun mr
  intro t ht
  have hpos : 0 < radicand E (x (p t)) := e.mapsTo ht
  have hs : Real.sqrt (radicand E (x (p t))) = |d (p t)| := by
    rw [rad (off ht.2),Real.sqrt_sq_eq_abs]
  dsimp
  rw [← hs,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne']

lemma eq_integral {Ω : ℝ} (h : IsPeriod E Ω) (hp : 0 < Ω) :
    Ω = ∫ x in {x | 0 < radicand E x}, 2 / Real.sqrt (radicand E x) := by
  obtain ⟨f,hf,T,k,r⟩ := h
  have pos : 0 < f.range.index := Nat.pos_of_ne_zero fun e =>
    hp.ne' (by rw [r,e,Nat.cast_zero,mul_zero])
  obtain ⟨S,p,m,v,b,g⟩ := loop k pos
  obtain rfl := (Voice.wave_unique _ _).mp hf
  let R σ := S ∩ {t | 0 < σ * d (p t)}
  have union : S =ᵐ[volume] (R 1 ∪ R (-1) : Set ℝ) := by
    have a : ∀ᵐ t ∂volume, t ∈ S → d (p t) ≠ 0 := by
      rw [ae_iff]
      simp only [not_forall,not_not,Ne,exists_prop]
      apply Set.Finite.measure_zero
      exact bad.of_injOn (f := p) (fun _ e => e.2) (b.injOn.mono fun _ e => e.1)
    filter_upwards [a] with t ht
    refine propext ⟨?_, fun e => e.elim (·.1) (·.1)⟩
    intro ts
    rcases lt_or_gt_of_ne (ht ts) with i|i
    · exact Or.inr ⟨ts,by simpa using i⟩
    · exact Or.inl ⟨ts,by simpa using i⟩
  have dis : Disjoint (R 1) (R (-1)) := by
    apply disjoint_left.mpr
    simp [R]
    intros
    linarith
  have small : volume S < ⊤ := by
    rw [r,← v,Measure.real,ENNReal.toReal_pos_iff] at hp
    exact hp.2
  have fin (σ) : volume (R σ) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt small).ne
  obtain ⟨_,a⟩ := changeVar m b g (σ := 1) (by norm_num)
  obtain ⟨m',z⟩ := changeVar m b g (σ := -1) (by norm_num)
  rw [r,← v, measureReal_congr union,measureReal_union dis m' (fin _) (fin _)]
  linear_combination -a/2 - z/2

end Integral

open Common Common.Cubic Y in
theorem period_integral : PeriodIntegral := by
  intro E _ m
  have pos : 0 < (ec E).toAV.period := (ec E).toAV.period_pos
  have h := Integral.eq_integral ((period_iff m _).mpr rfl) pos
  constructor
  · by_contra hn
    exact pos.ne' (h.trans (integral_undef hn))
  · intro Ω
    rw [period_iff m,h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
