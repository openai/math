module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.CubicChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Isomorphisms preserve pole degrees

Explicit argument via a formal point at infinity.
Works even over nonreduced local rings.
See `Laurent.affine_formula`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {K : Type} [Field K]

namespace Laurent
open PowerSeries

/-- Leading Laurent term at infinity, for nonnegative pole degree. -/
def Lead (j : R⟦X⟧ →+* S) (x : S) (n : ℕ) (a : R) : Prop :=
  ∃ w, j X ^ n * x = j w ∧ constantCoeff w = a

namespace Lead
variable {j : R⟦X⟧ →+* S} {x y : S} {m n : ℕ} {a b : R}

lemma add (h : Lead j x n a) (k : Lead j y n b) : Lead j (x+y) n (a+b) :=
  let ⟨u,hu,ha⟩ := h
  let ⟨v,hv,hb⟩ := k
  ⟨u+v, by rw [mul_add,map_add,hu,hv], by rw [map_add,ha,hb]⟩

lemma mul (h : Lead j x n a) (k : Lead j y m b) : Lead j (x*y) (n+m) (a*b) :=
  let ⟨u,hu,ha⟩ := h
  let ⟨v,hv,hb⟩ := k
  ⟨u*v, by rw [pow_add,mul_mul_mul_comm,map_mul,hu,hv], by rw [map_mul,ha,hb]⟩

lemma const (j : R⟦X⟧ →+* S) (a : R) : Lead j (j (C a)) 0 a :=
  ⟨_, by rw [pow_zero, one_mul], by simp⟩

lemma weaken (h : Lead j x m a) (hm : m < n) : Lead j x n 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt hm
  obtain ⟨u,hu,-⟩ := h
  exact ⟨X^(d+1)*u, by rw [map_mul,map_pow,←hu]; ring, by simp⟩

lemma unique (h : Lead j x n a) (k : Lead j x n b) (hj : Function.Injective j) :
    a = b := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  rw [hj (hu.symm.trans hv)]

lemma poly (f : Polynomial R →+* S)
    (h : Lead j (f Polynomial.X) 2 1) (ha : ∀ a, f (Polynomial.C a) = j (C a))
    (p : Polynomial R) (d : ℕ) (hd : ∀ i, d < i → p.coeff i = 0) :
    Lead j (f p) (d*2) (p.coeff d) := by
  induction d generalizing p with
  | zero =>
    have : Polynomial.C (p.coeff 0) = p := by
      ext (_|i)
      · simp
      · simp [hd]
    rw [← congrArg f this,ha]
    exact const _ _
  | succ d ih =>
    have k := ih p.divX (by intro i hi; rw [Polynomial.coeff_divX]; exact hd _ (by omega))
    rw [← congrArg f p.X_mul_divX_add,map_add,map_mul,ha]
    simpa [Polynomial.coeff_divX, Nat.succ_mul, add_comm] using
      (h.mul k).add ((const j (p.coeff 0)).weaken (by omega))

lemma shed (h : Lead j x (n+1) a) (k : Lead j y (n+1) a)
    (hu : IsUnit (j X)) : ∃ b, Lead j (x-y) n b := by
  obtain ⟨v,hv,ev⟩ := h
  obtain ⟨w,hw,ew⟩ := k
  obtain ⟨z,hz⟩ : X ∣ v - w := X_dvd_iff.mpr (by rw [map_sub,ev,ew,sub_self])
  refine ⟨_,z,hu.mul_right_inj.mp ?_,rfl⟩
  rw [← mul_assoc, ← pow_succ', mul_sub,hv,hw, ← map_sub,hz,map_mul]

end Lead
open Plane

lemma scalar {W : WeierstrassCurve R} (f : xy.A W →+* S)
    {j : R⟦X⟧ →+* S} (hj : Function.Injective j)
    (hc : f.comp (xy.base W) = j.comp C)
    (hx : Lead j (f (xy.x W)) 2 1) (hy : Lead j (f (xy.y W)) 3 1)
    {g} {a : R} (h : Lead j (f g) 1 a) :
    ∃ r, g = xy.base W r := by
  obtain ⟨p,q,hg⟩ := WeierstrassCurve.Affine.CoordinateRing.exists_smul_basis_eq
    (show W.toAffine.CoordinateRing from g)
  let e := AdjoinRoot.of (xy.poly W)
  rw [Algebra.smul_def, Algebra.smul_def] at hg
  change e p * 1 + e q * xy.y W = g at hg
  rw [mul_one] at hg
  rw [← hg,map_add,map_mul] at h
  have P (r : Polynomial R) : Lead j (f (e r)) (r.natDegree*2) r.leadingCoeff :=
    Lead.poly (f.comp e) hx (DFunLike.congr_fun hc) _ _
      (fun _ => Polynomial.coeff_eq_zero_of_natDegree_lt)
  have q0 : q = 0 := by
    rcases lt_or_ge (p.natDegree*2) (q.natDegree*2+3) with d|d
    · have := (((P p).weaken d).add ((P q).mul hy)).unique (h.weaken (by omega)) hj
      simpa using this
    · have := ((P p).add (((P q).mul hy).weaken (by omega))).unique (h.weaken (by omega)) hj
      simp at this
      simp [this] at d
  subst q
  rw [map_zero,map_zero,zero_mul,add_zero] at h
  have pd : p.natDegree = 0 := by
    by_contra d
    have := (P p).unique (h.weaken (by omega)) hj
    simp at this; exact d (by simp [this])
  rw [← hg,map_zero,zero_mul,add_zero, Polynomial.eq_C_of_natDegree_eq_zero pd]
  exact ⟨_,rfl⟩

lemma linear {W : WeierstrassCurve R} (f : xy.A W →+* S)
    {j : R⟦X⟧ →+* S} (hj : Function.Injective j) (ju : IsUnit (j X))
    (hc : f.comp (xy.base W) = j.comp C)
    (hx : Lead j (f (xy.x W)) 2 1) (hy : Lead j (f (xy.y W)) 3 1)
    {x y} {b c : R} (h : Lead j (f x) 2 b) (k : Lead j (f y) 3 c) :
    ∃ r s t, x = xy.base W r + xy.base W b * (xy.x W) ∧
      y = xy.base W t + xy.base W s * (xy.x W) + xy.base W c * (xy.y W) := by
  have C' (a) : Lead j (f (xy.base W a)) 0 a := by
    rw [show f (xy.base W a) = _ from DFunLike.congr_fun hc a]
    exact Lead.const ..
  have J {z d} (m : Lead j (f z) 2 d) :
      ∃ r, z = xy.base W r + xy.base W d * xy.x W := by
    obtain ⟨a,e⟩ := m.shed (by simpa using ((C' d).mul hx)) ju
    rw [← map_mul, ← map_sub] at e
    obtain ⟨r,hr⟩ := scalar f hj hc hx hy e
    exact ⟨r,sub_eq_iff_eq_add.mp hr⟩
  obtain ⟨s,e⟩ := k.shed (by simpa using ((C' c).mul hy)) ju
  rw [← map_mul, ← map_sub] at e
  obtain ⟨r,hr⟩ := J h
  obtain ⟨t,ht⟩ := J e
  exact ⟨r,s,t,hr,sub_eq_iff_eq_add.mp ht⟩

private lemma root (a b c : R⟦X⟧) (ha : constantCoeff a = -1)
    (hb : constantCoeff b = 0) (hc : constantCoeff c = 0) :
    ∃ u : R⟦X⟧, constantCoeff u = 1 ∧ u^3 + (a*u^2+b*u+c)=0 := by
  let p := Polynomial.X ^ 3 + (Polynomial.C a * Polynomial.X ^ 2 +
    Polynomial.C b * Polynomial.X + Polynomial.C c)
  have hd : IsUnit (p.derivative.eval 1) := by
    rw [isUnit_iff_constantCoeff]
    simp [p,Polynomial.derivative_mul,ha,hb,map_ofNat]
    norm_num
  have hm : p.Monic := Polynomial.monic_X_pow_add (by compute_degree!)
  have hmemb (x : R⟦X⟧) : x ∈ Ideal.span {X} ↔ constantCoeff x = 0 :=
    Ideal.mem_span_singleton.trans X_dvd_iff
  obtain ⟨u,hu,e⟩ := HenselianRing.is_henselian p hm 1
    ((hmemb _).mpr (by simp [p,ha,hb,hc])) (hd.map _)
  refine ⟨u, ?_, ?_⟩
  · simpa [sub_eq_zero] using (hmemb _).mp e
  · simpa [p,Polynomial.IsRoot] using hu

lemma formal_z (V : WeierstrassCurve R⟦X⟧) :
    ∃ z : R⟦X⟧, constantCoeff z = 0 ∧ z * Point.factor V X z = X^3 := by
  obtain ⟨u,hu,e⟩ := root (-1 - V.a₁*X + V.a₂*X^2) ((V.a₄ * X - V.a₃)*X^3)
    (V.a₆*X^6) (by simp) (by simp) (by simp)
  have un : IsUnit u := isUnit_iff_constantCoeff.mpr (by simp [hu])
  obtain ⟨z,hz⟩ : u ∣ X^3 := un.dvd
  have hz' : z*u = X^3 := by rw [hz,mul_comm]
  refine ⟨z,?_,?_⟩
  · simpa [hu] using congrArg constantCoeff hz'
  suffices Point.factor V X z = u by rw [this,hz']
  apply (un.pow 2).mul_right_inj.mp
  unfold Point.factor
  rw [show (X^6:R⟦X⟧) = X^3 * X^3 by ring, hz] at e
  linear_combination -e

variable {V W : WeierstrassCurve R} [V.IsElliptic] [W.IsElliptic]
  (g : grp V ⟶ grp W)
  (inj : ∀ {S : Type} [CommRing S] (f : R →+* S), Function.Injective (g.app f))

lemma zero_near (x z : R⟦X⟧) (h : z * Point.factor (V.map C) x z = x^3)
    (i : R⟦X⟧ →+* S) :
    (grp V).map i (f := C) rfl (Point.near x z h) = 0 ↔ i x = 0 ∧ i z = 0 := by
  change (Point.near x z h).map i (map_triangle V rfl) = 0 ↔ _
  rw [Point.map_near, Point.zero_eq_origin, ← Point.near_zero, Point.near_eq_near]

omit [V.IsElliptic] in
lemma coefficient_factor (x z : R⟦X⟧) (hx : constantCoeff x = 0)
    (hz : constantCoeff z = 0) :
    constantCoeff (Point.factor (V.map C) x z) = 1 := by
  simp [Point.factor,hx,hz]

include inj in
lemma image [IsLocalRing R] (z : R⟦X⟧) (hz : constantCoeff z = 0)
    (h : z * Point.factor (V.map C) X z = X^3) :
    ∃ (x z' d : R⟦X⟧), ∃ k,
      g.app C (Point.near X z h) = (Point.near x z' k : Point (W.map C)) ∧
      constantCoeff (Point.factor (W.map C) x z') = 1 ∧ X = x*d := by
  let p := g.app C (Point.near X z h)
  have pc : (grp W).map constantCoeff rfl p = 0 := by
    rw [← g.naturality, (zero_near _ _ _ _).mpr ⟨by simp,hz⟩, map_zero]
  have : IsLocalHom (constantCoeff : R⟦X⟧ →+* R) :=
    ⟨fun _ => isUnit_iff_constantCoeff.mpr⟩
  obtain ⟨x,z',k,e⟩ := (xz_contains W p).mp (by
    rw [← (xz.chart W).contains_map_local_iff p constantCoeff rfl]
    have m : (space W).map constantCoeff rfl p = Point.origin _ :=
      pc.trans Point.zero_eq_origin
    rw [m]
    exact xz_contains_origin ..)
  rw [e, zero_near] at pc
  have hc := coefficient_factor (V := W) x z' pc.1 pc.2
  obtain ⟨d,hd⟩ : x ∣ X := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    let i := Ideal.Quotient.mk (Ideal.span {x})
    apply ((zero_near X z h i).mp _).1
    apply inj
    dsimp [p] at e
    rw [map_zero, g.naturality, e, zero_near]
    have xe : i x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    refine ⟨xe, ?_⟩
    have hu : IsUnit (i (Point.factor (W.map C) x z')) := (isUnit_iff_constantCoeff.mpr (by rw [hc]; exact isUnit_one)).map i
    apply hu.mul_left_inj.mp
    rw [← map_mul,k,map_pow,xe]
    simp
  exact ⟨_,_,d,k,e,hc,hd⟩

lemma puncture (x z d : R⟦X⟧) (h : z * Point.factor (V.map C) x z = x^3)
    (hc : constantCoeff (Point.factor (V.map C) x z) = 1)
    (hd : X = x*d) (j : R⟦X⟧ →+* S) (ju : IsUnit (j X)) :
    ∃ a b k,
      (grp V).map j (f := C) rfl (Point.near x z h) = aff V _ a b k ∧
      Lead j a 2 ((constantCoeff d)^2) ∧ Lead j b 3 ((constantCoeff d)^3) := by
  have zx : IsUnit (j z) := by
    rw [hd,map_mul,IsUnit.mul_iff] at ju
    exact (IsUnit.mul_iff.mp (by rw [← map_mul,h,map_pow]; exact ju.1.pow _)).1
  let p : Point (V.map (j.comp C)) :=
    (grp V).map j (f := C) rfl (Point.near x z h)
  have c : p.proj.Coords ![j x, 1, j z] := by
    have e := (Point.coords_near x z h).map j
    change p.proj.Coords (j ∘ _) at e
    rwa [WeierstrassCurve.Projective.comp_fin3,map_one] at e
  obtain ⟨a,b,k,e⟩ := p.inChart_iff.mp ((c.inChart_iff 2).mpr zx)
  refine ⟨a,b,k,e,?_⟩
  rw [e] at c
  have ca := (Point.coords_affine _ _ k).cross c 0 2
  have cb := (Point.coords_affine _ _ k).cross c 1 2
  simp at ca cb
  constructor
  · refine ⟨d^2 * Point.factor (V.map C) x z, zx.mul_left_inj.mp ?_, by simp [hc]⟩
    rw [mul_assoc,ca,hd,← map_mul, mul_assoc, mul_comm _ z, h, map_mul,
      map_mul,map_pow,map_pow]
    ring
  · refine ⟨d^3 * Point.factor (V.map C) x z, zx.mul_left_inj.mp ?_, by simp [hc]⟩
    rw [mul_assoc,cb,mul_one,hd,← map_mul, mul_assoc, mul_comm _ z, h, map_mul,
      map_mul,map_pow,map_pow]
    ring

include inj in
lemma image_aff (f : R →+* S) (x y : S) (h) :
    ∃ u v k, g.app f (aff V f x y h) = aff W f u v k := by
  apply (xy_contains W _).mp
  rintro _ ⟨z,rfl⟩

  let Z := Spec (CommRingCat.of S)
  let i := spPreimage (Z.fromSpecResidueField z)
  have : (xy.chart W).contains ((space W).map i rfl (g.app f (aff V f x y h))) := by
    apply (xy_contains W _).mpr
    change ∃ u v k, (grp W).map i rfl _ = aff W _ u v k
    rw [← g.naturality,map_aff]
    apply (aff_or_zero ..).resolve_right
    exact fun e => aff_ne_zero _ _ _ _ (inj _ (e.trans (map_zero _).symm))
  have := ((xy.chart W).contains_iff _).mp this
  have ez : spMap i (IsLocalRing.closedPoint _) = z := by
    rw [show spMap i = _ from spMap_spPreimage _]
    exact Scheme.fromSpecResidueField_apply z _
  rwa [Sch.support,Sch.probe_map,Scheme.Hom.comp_apply,ez] at this

include inj in
theorem affine_formula [IsLocalRing R] :
    ∃ r s t d : R, ∀ {S : Type} [CommRing S] (f : R →+* S)
    (x y : S) (h : (V.map f).toAffine.Equation x y),
    ∃ k, g.app f (aff V f x y h) =
      aff W f (f r + f d ^ 2 * x) (f t + f s * x + f d ^ 3 * y) k := by
  let A := Localization.Away (X : R⟦X⟧)
  let j := algebraMap R⟦X⟧ A
  have hj : Function.Injective j := IsLocalization.injective A
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_right.mpr
      (fun z hz => PowerSeries.mul_X_cancel (by simpa using hz))))
  have ju : IsUnit (j X) := IsLocalization.Away.algebraMap_isUnit ..
  obtain ⟨z,hz,h⟩ := formal_z (V.map C)
  obtain ⟨x',z',d,h',e,hc,hd⟩ := image g inj z hz h
  obtain ⟨a,b,k,p,ha,hb⟩ := puncture X z 1 h (coefficient_factor _ _ (by simp) hz)
    (mul_one _).symm j ju
  simp at ha hb
  obtain ⟨a',b',k',p',ha',hb'⟩ := puncture x' z' d h' hc hd j ju
  obtain ⟨u,v,k₀,e₀⟩ := image_aff g inj _ _ _ (xy_equation V)
  obtain ⟨i,hi,rfl,rfl⟩ := xy.exists_lift V _ _ _
    ((WeierstrassCurve.Projective.equation_some ..).mpr k)
  have E := g.naturality i hi (aff V _ _ _ (xy_equation V))
  rw [map_aff, e₀, map_aff, ← p,g.naturality,e,p',aff_eq_aff] at E
  obtain ⟨rfl,rfl⟩ := E
  obtain ⟨r,s,t,rfl,rfl⟩ := linear i hj ju hi ha hb ha' hb'
  refine ⟨r,s,t,constantCoeff d, ?_⟩
  intro S _ f x y H
  obtain ⟨l, rfl, rfl, rfl⟩ := xy.exists_lift V _ _ _
    ((WeierstrassCurve.Projective.equation_some ..).mpr H)
  have K := g.naturality l rfl (aff V _ _ _ (xy_equation V))
  rw [map_aff,e₀,map_aff] at K
  simp only [RingHom.comp_apply, ← map_pow l, ← map_pow (xy.base V), ← map_mul, ← map_add]
  exact ⟨k₀.map l,K⟩

end Laurent
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
