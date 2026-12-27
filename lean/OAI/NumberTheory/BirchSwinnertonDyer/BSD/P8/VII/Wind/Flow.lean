module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Curve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SurfaceAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution


noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind

open BSDSpec.P8.VII Polynomial

@[expose] public section

open BSD.Common CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

abbrev const (S : Type) [CommRing S] := algebraMap S (DualNumber S)
abbrev df (f : R →+* S) := (const S).comp f

lemma scale_comp (f : R →+* S) (a : S) : (DualNum.scale a).comp (df f) = df f := by
  rw [df, ← RingHom.comp_assoc, DualNum.scale_comp_algebraMap]

section

variable (G : GS R)

/-- Logarithmic tangent (dual point minus its reduction). -/
abbrev log (f : R →+* S) : G.pt (df f) →+ (G.bc f).Lie := (G.bc f).toLie

lemma log_val (f : R →+* S) (x : G.pt (df f)) :
    (log G f x).val = x -
      G.map (const S) rfl (G.map (DualNum.proj S) (g := f) rfl x) := rfl

lemma log_map {f : R →+* S} {g : R →+* T} (i : S →+* T) (h : i.comp f = g) (x : G.pt (df f)) :
    G.lieMap i h (log G f x) = log G g (G.map _ (GS.lieMap_triangle i h) x) := by
  apply GS.Lie.ext
  rw [G.lieMap_val, log_val, log_val, map_sub, G.map_map, G.map_map, G.map_map, G.map_map]
  congr 1
  exact G.map_apply_congr _ (by ext <;> simp [const])

lemma log_scale (f : R →+* S) (a : S) (x : G.pt (df f)) :
    log G f (G.map _ (scale_comp f a) x) = a • log G f x := by
  apply GS.Lie.ext
  change _ = G.map _ (scale_comp f a) ((log G f x).val)
  rw [log_val, log_val, map_sub, G.map_map, G.map_map, G.map_map, G.map_map]
  congr 1
  exact G.map_apply_congr _ (by ext <;> simp [const])

lemma log_const (f : R →+* S) (x : G.pt f) :
    log G f (G.map (const S) rfl x) = 0 := by
  apply GS.Lie.ext
  rw [log_val, GS.Lie.zero_val, sub_eq_zero]
  have e := G.map_map_eq (f := f) (g := df f) (k := f)
    (i := const S) (j := DualNum.proj S) (ij := .id S)
    (hi := rfl) (hj := rfl) (hij := rfl) rfl x
  exact congrArg (G.map (const S) rfl) (e.trans (G.map_id x)).symm

lemma log_all (f : R →+* S) (x : G.pt f) (v : (G.bc f).Lie) :
    ∃ z : G.pt (df f), G.map (DualNum.proj S) (g := f) rfl z = x ∧ log G f z = v := by
  let w : G.pt (df f) := v.val
  have wz : G.map (DualNum.proj S) (g := f) rfl w = 0 := v.reduce_eq_zero
  have wv : log G f w = v := GS.toLie_val v
  refine ⟨w + G.map (const S) rfl x, ?_, ?_⟩
  · rw [map_add, wz, zero_add, G.map_map]
    exact G.map_id _
  · rw [map_add, log_const, wv, add_zero]

end

def slope (x : S) := (derivative (quintic S)).eval x

lemma dual_eq (x y : DualNumber S) :
    y ^ 2 = (quintic _).eval x ↔
      y.fst ^ 2 = (quintic S).eval x.fst ∧ 2 * y.fst * y.snd = slope x.fst * x.snd := by
  rw [TrivSqZeroExt.ext_iff]
  apply and_congr
  · simp [quintic]
  · rw [slope, quintic_derivative]
    norm_num [quintic, TrivSqZeroExt.snd_pow]
    ring_nf

/-- Lift of a point to dual numbers along the tangent vector (2y, f'). -/
def gust (P : Cpt S) : Cpt (DualNumber S) where
  x := ⟨P.x, 2 * P.y⟩
  y := ⟨P.y, slope P.x⟩
  eqn := (dual_eq _ _).mpr ⟨P.eqn, mul_comm ..⟩

lemma gust_proj (P : Cpt S) : (gust P).map (DualNum.proj S) = P := rfl

lemma gust_map (i : S →+* T) (P : Cpt S) :
    (gust P).map (DualNum.map i) = gust (P.map i) := by
  have h : i (slope P.x) = slope (i P.x) := by
    rw [slope, ← eval_map_apply, ← derivative_map, quintic_map, slope]
  ext <;> simp [gust, map_ofNat, h]

lemma gust_unique (P : Cpt S) (Z : Cpt (DualNumber S))
    (hz : Z.map (DualNum.proj S) = P)
    (a : S) (hx : Z.x.snd = a * (2 * P.y)) (hy : Z.y.snd = a * slope P.x) :
    Z = (gust P).map (DualNum.scale a) := by
  subst P
  exact Cpt.ext (TrivSqZeroExt.ext rfl hx) (TrivSqZeroExt.ext rfl hy)

lemma gust_span {k : Type} [Field k] (P : Cpt k) (Z : Cpt (DualNumber k))
    (hz : Z.map (DualNum.proj k) = P)
    (h : slope P.x ≠ 0 ∨ 2 * P.y ≠ 0) :
    ∃ a : k, Z = (gust P).map (DualNum.scale a) := by
  have e : 2 * P.y * Z.y.snd = slope P.x * Z.x.snd := by
    subst P; exact ((dual_eq ..).mp Z.eqn).2
  rcases h with h | h
  · refine ⟨Z.y.snd / slope P.x, gust_unique _ _ hz _ ?_ ((div_mul_cancel₀ _ h).symm)⟩
    rw [div_mul_eq_mul_div, eq_div_iff h]
    linear_combination -e
  · refine ⟨Z.x.snd / (2 * P.y), gust_unique _ _ hz _ ((div_mul_cancel₀ _ h).symm) ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff h]
    linear_combination e

/-- Smooth locus on the affine chart. -/
abbrev SmoothCurve (R : Type) [CommRing R] := (curve.regular R).obj
abbrev Mark (f : R →+* S) := (SmoothCurve R).pt f
abbrev raw {f : R →+* S} (x : Mark f) : Cpt S := x.val

section

variable {f : R →+* S} {g : R →+* T}

/-- `gust`, restricted to the smooth locus. -/
def jet (x : Mark f) : Mark (df f) := by
  let z : (curve R).pt (df f) := gust (raw x)
  have h : (curve.regular R).contains ((curve R).map (DualNum.proj S) (g := f) rfl z) :=
    x.property
  rw [Sch.OpenSub.contains_iff, Sch.probe_map] at h
  refine ⟨z, (Sch.OpenSub.contains_iff _ _).mpr ?_⟩
  have hs : Function.Surjective (spMap (DualNum.proj S)) := Arch.spec_trivSq_surjective
  rintro _ ⟨b, rfl⟩
  obtain ⟨a, rfl⟩ := hs b
  exact h ⟨a, rfl⟩

lemma jet_map (i : S →+* T) (h : i.comp f = g) (x : Mark f) :
    (SmoothCurve R).map _ (GS.lieMap_triangle i h) (jet x) =
      jet ((SmoothCurve R).map i h x) :=
  Subtype.ext (gust_map i (raw x))

variable {G : GS R}

/-- Tangent of the group along this jet. -/
def speed (u : SmoothCurve R ⟶ G.space) (x : Mark f) : (G.bc f).Lie :=
  log G f (u.app _ (jet x))

lemma speed_map (u : SmoothCurve R ⟶ G.space)
    (i : S →+* T) (h : i.comp f = g) (x : Mark f) :
    G.lieMap i h (speed u x) = speed u ((SmoothCurve R).map i h x) := by
  rw [speed, log_map, speed, ← jet_map, u.naturality]
  rfl

lemma speed_span (u : SmoothCurve R ⟶ G.space) {k : Type} [Field k] {a : R →+* k}
    (x : Mark a) (z : Mark (df a))
    (h : (SmoothCurve R).map (DualNum.proj k) (g := a) rfl z = x) :
    ∃ t : k, log G a (u.app _ z) = t • speed u x := by
  obtain ⟨t, ht⟩ := gust_span (raw x) (raw z) (congrArg raw h)
    (((curve.contains _).mp x.property).imp IsUnit.ne_zero IsUnit.ne_zero)
  have hz : z = (SmoothCurve R).map _ (scale_comp a t) (jet x) := Subtype.ext ht
  refine ⟨t, ?_⟩
  rw [hz, u.naturality]
  exact log_scale ..

/-- Version on the whole affine curve. -/
def flow (u : curve R ⟶ G.space) (f : R →+* S) (P : Cpt S) : (G.bc f).Lie :=
  log G f (u.app _ (gust P))

lemma flow_map (u : curve R ⟶ G.space)
    (i : S →+* T) (h : i.comp f = g) (P : Cpt S) :
    G.lieMap i h (flow u f P) = flow u g (P.map i) := by
  rw [flow, log_map, flow, ← gust_map]
  exact congrArg (log G g) (u.naturality _ (GS.lieMap_triangle i h) _).symm

lemma flow_scale (u : curve R ⟶ G.space) (f : R →+* S) (t : S) (P : Cpt S) :
    log G f (u.app _ ((gust P).map (DualNum.scale t))) = t • flow u f P := by
  rw [flow, ← log_scale]
  exact congrArg (log G f) (u.naturality _ (scale_comp f t) _)

end

/-- A derivation, packaged as the corresponding map into dual numbers. -/
structure Draft (f : R →+* S) where
  d : S →+* DualNumber S
  fixed : d.comp f = df f
  proj : (DualNum.proj S).comp d = .id S

namespace Draft

variable {f : R →+* S} {g : R →+* T}

@[simp] lemma fst (D : Draft f) (x : S) : (D.d x).fst = x := RingHom.congr_fun D.proj x

/-- Logarithmic derivative of a group-valued point. -/
def map (D : Draft f) (G : GS R) : G.pt f →+ (G.bc f).Lie :=
  (log G f).comp (G.map _ D.fixed)

lemma compat (D : Draft f) (D' : Draft g)
    (i : S →+* T) (e : D'.d.comp i = (DualNum.map i).comp D.d)
    (G : GS R) (h : i.comp f = g) (x : G.pt f) :
    G.lieMap i h (D.map G x) = D'.map G (G.map i h x) := by
  rw [map, map, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, log_map, G.map_map, G.map_map]
  exact congrArg (log G g) (G.map_apply_congr x e.symm)

lemma run {G : GS R} (D : Draft f) (u : curve R ⟶ G.space)
    (P : Cpt S) (a : S) (hP : P.map D.d = (gust P).map (DualNum.scale a)) :
    D.map G (u.app f P) = a • flow u f P := by
  rw [map, AddMonoidHom.comp_apply, ← flow_scale, ← hP]
  exact congrArg (log G f) (u.naturality _ D.fixed _).symm

lemma span {G : GS R} {k : Type} [Field k] {a : R →+* k}
    (D : Draft a) (u : SmoothCurve R ⟶ G.space) (x : Mark a) :
    ∃ t : k, D.map G (u.app a x) = t • speed u x := by
  obtain ⟨t, ht⟩ := speed_span u x ((SmoothCurve R).map _ D.fixed x) (by
    rw [(SmoothCurve R).map_map_eq (hij := rfl) D.proj, Sch.map_id])
  rw [u.naturality] at ht
  exact ⟨t, ht⟩

lemma extend [Algebra S T] [Algebra.FormallySmooth S T] (D : Draft f) :
    ∃ D' : Draft ((algebraMap S T).comp f),
      D'.d.comp (algebraMap S T) = (DualNum.map (algebraMap S T)).comp D.d := by
  let i := algebraMap S T
  let := ((DualNum.map i).comp D.d).toAlgebra
  let π : DualNumber T →ₐ[S] T :=
    ⟨DualNum.proj T, fun x => congrArg i (D.fst x)⟩
  let l := Algebra.FormallySmooth.liftOfSurjective (.id S T) π
    (DualNum.proj_surjective _) (show IsNilpotent (RingHom.ker π) from DualNum.proj_nilpotent _)
  have hl : l.toRingHom.comp i = (DualNum.map i).comp D.d := RingHom.ext l.commutes
  refine ⟨⟨l.toRingHom, ?_, ?_⟩, hl⟩
  · rw [← RingHom.comp_assoc, hl, RingHom.comp_assoc, D.fixed]
    exact GS.lieMap_triangle _ rfl
  · apply RingHom.ext
    intro x
    change π (l x) = (AlgHom.id S T) x
    exact Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ _

end Draft

end

section

open BSD.Common CategoryTheory Module

/-! ## Looking at infinity -/
namespace Horizon

abbrev S := PowerSeries ℚ
abbrev F := FractionRing S

abbrev i := algebraMap S F
abbrev g := algebraMap ℚ S
abbrev φ := i.comp g
abbrev t₀ : S := PowerSeries.X
abbrev t : F := i t₀

lemma inj : Function.Injective i := IsFractionRing.injective _ _
lemma tne : t ≠ 0 := (map_eq_zero_iff _ inj).not.mpr PowerSeries.X_ne_zero

lemma unitRoot : ∃ u : S, IsUnit u ∧ u ^ 2 = 1 + (t₀ ^ 4 + t₀ ^ 6 + t₀ ^ 8 + t₀ ^ 10) := by
  let v := t₀ ^ 4 + t₀ ^ 6 + t₀ ^ 8 + t₀ ^ 10
  let b := PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)
  have p : b ^ 2 = 1 + PowerSeries.X := by
    unfold b
    rw [sq, ← PowerSeries.binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (↑(1 : ℕ) : ℚ) by norm_num,
      PowerSeries.binomialSeries_nat, pow_one]
  have cv : PowerSeries.constantCoeff v = 0 := by simp [v, t₀]
  have hv : PowerSeries.HasSubst v := .of_constantCoeff_zero cv
  have y : (PowerSeries.subst v b : S) ^ 2 = 1 + v := by
    rw [← PowerSeries.subst_pow hv, p, PowerSeries.subst_add hv, PowerSeries.subst_X hv,
      ← PowerSeries.coe_substAlgHom hv, map_one]
  refine ⟨_, ?_, y⟩
  apply isUnit_of_mul_isUnit_left (y := (PowerSeries.subst v b : S))
  rw [← sq]
  rw [y, PowerSeries.isUnit_iff_constantCoeff, map_add, cv, map_one, add_zero]
  exact isUnit_one

def D : Draft g where
  d := {
    toFun := fun a => ⟨a, PowerSeries.derivative (R := ℚ) a⟩
    map_zero' := by ext <;> simp
    map_one' := by ext <;> simp
    map_add' := by intros; ext <;> simp
    map_mul' := by intros; ext <;> simp [Derivation.leibniz, mul_comm] }
  fixed := Subsingleton.elim ..
  proj := rfl

lemma dt : (D.d t₀).snd = 1 := PowerSeries.derivative_X ..

lemma infinity : ∃ (P : Cpt F) (u : S),
    P.x = (t ^ 2)⁻¹ ∧ P.y * t ^ 5 = i u ∧ IsUnit u := by
  obtain ⟨u, hu, e⟩ := unitRoot
  refine ⟨⟨(t ^ 2)⁻¹, i u / t ^ 5, ?_⟩, u, rfl, div_mul_cancel₀ _ (pow_ne_zero _ tne), hu⟩
  rw [div_pow, ← map_pow, e]
  simp only [map_add, map_one, map_pow, show i t₀ = t from rfl, quintic,
    eval_add, eval_pow, eval_one, eval_X]
  have := tne
  field_simp
  ring

open scoped nonZeroDivisors

variable {G : GS ℚ} [G.IsSmooth]
  [AlgebraicGeometry.UniversallyClosed G.space.scheme.hom]
  (u : curve ℚ ⟶ G.space) {ι : Type} (b : Basis ι ℚ G.Lie) (j : ι)

local instance : CharZero F := charZero_of_injective_ringHom φ.injective

/-- At most a double pole. The group-valued Laurent series
extends to power series, so differentiate that; the logarithmic
tangent along d/dt has integral coordinates. -/
lemma bound (P : Cpt F) (v : S)
    (hx : P.x = (t ^ 2)⁻¹) (hy : P.y * t ^ 5 = i v) (hv : IsUnit v) :
    t ^ 2 * ((G.lieBasisBC φ b).repr (flow u φ P) j) ∈ i.range := by
  have : Algebra.FormallySmooth S F := .of_isLocalization S⁰
  obtain ⟨d, e⟩ := D.extend (T := F)
  have d1 : (d.d t).snd = 1 := by
    have : d.d t = DualNum.map i (D.d t₀) := RingHom.congr_fun e t₀
    rw [this, DualNum.map_snd, dt, map_one]
  have hy' : P.y ≠ 0 := by
    intro hf
    exact (hv.map i).ne_zero (by rw [← hy, hf, zero_mul])
  obtain ⟨a, ha⟩ := gust_span P (P.map d.d) (Cpt.ext (d.fst _) (d.fst _))
    (.inr (mul_ne_zero (by norm_num) hy'))
  have he : t ^ 2 = -(i v) * a := by
    have dx : (d.d P.x).snd = a * (2 * P.y) := congrArg (fun z => z.x.snd) ha
    have h : P.x * t ^ 2 = 1 := hx ▸ inv_mul_cancel₀ (pow_ne_zero _ tne)
    have e := congrArg (fun x => (d.d x).snd) h
    simp [sq, dx, d1] at e
    rw [← hy]
    linear_combination (t ^ 3 / 2) * e - t ^ 2 * h
  obtain ⟨x, hx⟩ := G.space.map_surjective_valuation (show i.comp g = φ from rfl) (u.app φ P)
  change G.map _ _ x = _ at hx
  have f := D.compat d i e G rfl x
  rw [hx, d.run u _ _ ha] at f
  rw [he, mul_assoc, ← smul_eq_mul a, ← Finsupp.smul_apply, ← map_smul, ← f,
    G.lieBasisBC_repr_lieMap]
  rw [← map_neg, ← map_mul]
  exact ⟨_, rfl⟩

/-- Pole order of A(t⁻²). -/
lemma pole (A : ℚ[X]) (hne : A ≠ 0) (y z : S) (hu : IsUnit y) (r s : ℕ)
    (e : t ^ r * A.eval₂ φ ((t ^ 2)⁻¹) * i y = t ^ s * i z) :
    2 * A.natDegree + s ≤ r := by
  by_contra! hf
  set n := A.natDegree
  obtain ⟨k, hk⟩ : ∃ k, 2 * n + s = r + (k + 1) := ⟨2 * n + s - r - 1, by omega⟩
  let := invertibleOfNonzero (inv_ne_zero (pow_ne_zero 2 tne))
  have rev := eval₂_reverse_mul_pow φ ((t ^ 2)⁻¹) A
  rw [invOf_eq_inv, inv_inv, inv_pow, ← div_eq_mul_inv,
    div_eq_iff (pow_ne_zero n (pow_ne_zero _ tne))] at rev
  have : A.reverse.eval₂ g (t₀ ^ 2) * y = t₀ ^ (k + 1) * z := by
    apply inj
    rw [map_mul, map_mul, hom_eval₂, map_pow, map_pow]
    change (A.reverse.eval₂ φ (t ^ 2)) * _ = t ^ (k + 1) * i z
    rw [rev]
    apply mul_left_cancel₀ (pow_ne_zero r tne)
    rw [← mul_assoc (t ^ r) (t ^ (k + 1)), ← pow_add, ← hk, pow_add, pow_mul]
    linear_combination (t ^ 2) ^ n * e
  let h : S →+* ℚ := PowerSeries.constantCoeff
  have h0 : h t₀ = 0 := by simp [h, t₀]
  have := congrArg h this
  rw [map_mul, hom_eval₂, map_mul, map_pow, map_pow, h0, sq, mul_zero, eval₂_at_zero,
    coeff_zero_reverse, zero_pow k.succ_ne_zero, zero_mul] at this
  exact mul_ne_zero ((_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hne))
    (hu.map h).ne_zero this

def coord : Coord ℚ :=
  (G.lieBasisBC _ b).repr (flow u (algebraMap ℚ (Coord ℚ)) (Coord.univ ℚ)) j

omit [AlgebraicGeometry.UniversallyClosed G.space.scheme.hom] in
lemma coords {T : Type} [CommRing T] (f : ℚ →+* T) (P : Cpt T) :
    (G.lieBasisBC f b).repr (flow u f P) j =
      (coord u b j).re.eval₂ f P.x + (coord u b j).im.eval₂ f P.x * P.y := by
  have := G.lieBasisBC_repr_lieMap b _ (Coord.evalPt_comp f P)
    (flow u _ (Coord.univ ℚ)) j
  rw [flow_map, Coord.evalPt_univ] at this
  rw [this, ← eval_map, ← eval_map]
  rfl

/-- Force both coefficient degree bounds using both square roots. -/
lemma low : (coord u b j).im = 0 ∧ (coord u b j).re.natDegree ≤ 1 := by
  obtain ⟨P, v, hx, hy, hv⟩ := infinity
  obtain ⟨a, e⟩ := bound u b j P v hx hy hv
  obtain ⟨b', d⟩ := bound u b j P.flip (-v) hx (by simp [hy]) hv.neg
  rw [coords, hx] at e
  rw [coords, Cpt.flip_x, Cpt.flip_y, hx] at d
  have two : IsUnit (2 : S) := by
    simpa [map_ofNat] using (show IsUnit (2 : ℚ) by norm_num).map g
  constructor
  · by_contra h
    have := pole _ h _ (a - b') (two.mul hv) 0 3 (by
      rw [map_sub, e, d, map_mul, map_ofNat, ← hy]; ring)
    omega
  · by_contra! h
    have := pole (coord u b j).re (fun hf => by simp [hf] at h) _ (a + b') two 2 0 (by
      rw [map_add, e, d, map_ofNat]; ring)
    omega

end Horizon

/-- Logarithmic tangent along (2y, f') has degree ≤ 1 in x (and no y). -/
public lemma horizon {G : GS ℚ} [G.IsSmooth]
    [AlgebraicGeometry.UniversallyClosed G.space.scheme.hom] (u : curve ℚ ⟶ G.space) :
    ∃ L M : G.Lie, ∀ {S : Type} [CommRing S] (f : ℚ →+* S) (P : Cpt S),
      flow u f P = G.lieBaseChange f L + P.x • G.lieBaseChange f M := by
  let b := Module.finBasis ℚ G.Lie
  choose b₁ b₀ eq using fun j => exists_eq_X_add_C_of_natDegree_le_one (Horizon.low u b j).2
  refine ⟨b.equivFun.symm b₀, b.equivFun.symm b₁, ?_⟩
  intro S _ f P
  apply (G.lieBasisBC f b).repr.injective
  ext j
  rw [Horizon.coords, (Horizon.low u b j).1, eq, map_add, map_smul, Finsupp.add_apply,
    Finsupp.smul_apply, G.lieBasisBC_repr, G.lieBasisBC_repr]
  change _ = f (b.equivFun (b.equivFun.symm b₀) j) +
    P.x * f (b.equivFun (b.equivFun.symm b₁) j)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, eval₂_add, eval₂_mul,
    eval₂_X, eval₂_C, eval₂_C, eval₂_zero, zero_mul, add_zero, mul_comm, add_comm]

end

@[expose] public section

open BSD.Common CategoryTheory Module

/-! ## The two coefficient vectors -/

def rise : curve ℚ ⟶ J.space where
  app f := J.α.app f
  naturality i h x := J.α.naturality i h x

def west : J.toGS.Lie := (horizon rise).choose

def east : J.toGS.Lie := (horizon rise).choose_spec.choose

lemma wind {S : Type} [CommRing S] (f : ℚ →+* S) (P : Cpt S) :
    flow rise f P = J.lieBaseChange f west + P.x • J.lieBaseChange f east :=
  (horizon rise).choose_spec.choose_spec f P

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

abbrev A := J.bc (algebraMap ℚ K)
abbrev N := (A K).localNeron.scheme
abbrev π := (A K).localNeron.generic
abbrev incK := algebraMap (LocalInt K) K

local notation "O" => LocalInt K

-- The Néron mapping property extends the Abel map from the generic fiber.
lemma exists_β :
    ∃ v : SmoothCurve O ⟶ (N K).space,
      v.bc (incK K) ≫ (π K).space =
        (curve.regular O).ι.bc (incK K) ≫ rise.bc (algebraMap ℚ K) := by
  exact ((A K).localNeron_spec.ump_scheme _ ⟨_, show AlgebraicGeometry.Smooth
    (SmoothCurve O).scheme.hom from inferInstance⟩).surjective _

/-- Extension of the Abel map to the smooth locus. -/
def β : SmoothCurve O ⟶ (N K).space := (exists_β K).choose

variable {S T : Type} [CommRing S] [CommRing T]

lemma β_π (f : K →+* S) (x : Mark (f.comp (incK K))) :
    (π K).app f ((β K).app _ x) = rise.app (f.comp (algebraMap ℚ K)) (raw x) :=
  congrArg (fun h => h.app f x) (exists_β K).choose_spec

/-- Transport to the generic fiber. -/
def tilt (z : J.toGS.Lie) : ((N K).bc (incK K)).Lie :=
  (GS.lieEquiv (asIso (π K))).symm (J.lieExtend K z)

lemma tilt_π (z : J.toGS.Lie) : (π K).lie (tilt K z) = J.lieExtend K z :=
  LinearEquiv.apply_symm_apply (GS.lieEquiv (asIso (π K))) _

lemma move_tilt (f : K →+* S) (z : J.toGS.Lie) :
    ((π K).bc f).lie ((N K).lieMap f rfl (tilt K z)) =
      J.lieBaseChange (f.comp (algebraMap ℚ K)) z := by
  refine ((π K).lie_baseChange f _).trans ?_
  rw [tilt_π]
  exact J.lieMap_lieBaseChange f rfl z

section

private lemma log_square {R R' T : Type} [CommRing R] [CommRing R'] [CommRing T]
    {G : GS R} {H : GS R'} {a : R →+* T} {b : R' →+* T}
    (v : G.bc a ⟶ H.bc b) (f : T →+* S)
    (x : G.pt (df (f.comp a))) (y : H.pt (df (f.comp b)))
    (h : v.app (df f) x = y) :
    (v.bc f).lie (log G (f.comp a) x) = log H (f.comp b) y := by
  subst y
  exact (v.bc f).lie_toLie x

end

lemma speed_π (f : K →+* S) (x : Mark (f.comp (incK K))) :
    ((π K).bc f).lie (speed (G := N K) (f := f.comp (incK K)) (β K) x) =
      flow (G := J.toGS) rise (f.comp (algebraMap ℚ K)) (raw x) := by
  unfold speed flow
  exact log_square (H := J.toGS) (b := algebraMap ℚ K) (π K) f _ _
    (β_π K (df f) (jet (f := f.comp (incK K)) x))

lemma tilt_speed (f : K →+* S) (x : Mark (f.comp (incK K))) :
    speed (β K) x = (N K).lieMap f rfl (tilt K west) +
      (raw x).x • (N K).lieMap f rfl (tilt K east) := by
  have : IsIso ((π K).bc f) := inferInstanceAs (IsIso ((GS.baseChange f).map (π K)))
  have hinj : Function.Injective ((π K).bc f).lie :=
    (GS.lieEquiv (asIso ((π K).bc f))).injective
  apply hinj
  rw [map_add, map_smul, move_tilt, move_tilt]
  exact (speed_π K f x).trans (wind _ _)

section

open scoped LocalNorm
local notation "Ω" => AlgebraicClosure K
local notation "I" => LocalInt (AlgebraicClosure K)
local notation "κ" => algebraMap K (AlgebraicClosure K)

abbrev shelf : O →+* I := LocalInt.map κ (norm_algebraMap' Ω)
abbrev view : I →+* Ω := algebraMap I Ω

/-- Two smooth test points over the ring of integers of the algebraic closure. -/
lemma posts : ∃ x y : Mark (shelf K), (raw x).x = 0 ∧ (raw y).x = -1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) (show 0 < 2 by decide)
  have zm : ‖z‖ ≤ 1 := by
    by_contra! h
    have hu : 1 < ‖z ^ 2‖ := by rw [norm_pow]; exact one_lt_pow₀ h (by decide)
    simp [hz] at hu
  let w : I := ⟨z, zm⟩
  have hw : w ^ 2 = -1 := Subtype.ext hz
  let y : Cpt I := ⟨-1, w, by rw [hw]; norm_num [quintic]⟩
  refine ⟨⟨_, curve.contains_seed _⟩, ⟨y, (curve.contains _).mpr ?_⟩, rfl, rfl⟩
  rw [show (derivative (quintic I)).eval y.x = 7 by norm_num [quintic_derivative, y]]
  have ww : IsUnit w := isUnit_iff_exists_inv.mpr ⟨-w, by rw [mul_neg, ← sq, hw, neg_neg]⟩
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (show (7 : I) + 2 * (-3) = 1 by ring) with h | h
  · left; exact h
  · right; exact (isUnit_of_mul_isUnit_left h).mul ww

lemma integral_view (l : (N K).Lie →ₗ[O] O) (x : Mark (shelf K)) :
    ‖κ ((N K).lieDualBC _ l (tilt K west)) + view K (raw x).x *
      κ ((N K).lieDualBC _ l (tilt K east))‖ ≤ 1 := by
  have e : (view K).comp (shelf K) = (κ).comp (incK K) := rfl
  let y := (SmoothCurve O).map _ e x
  have h := (N K).lieDualBC_lieMap l _ e (speed (β K) x)
  rw [speed_map, tilt_speed K κ y, map_add, map_smul, smul_eq_mul,
    GS.lieDualBC_lieMap, GS.lieDualBC_lieMap] at h
  exact (congrArg norm h).trans_le (((N K).lieDualBC _ l (speed (β K) x)).property)

/-- Both vectors are integral, testing on any integral dual form
with the help of these two points. -/
lemma integral_tilt (z : J.toGS.Lie) (hz : z = west ∨ z = east) :
    ∃ v, (N K).lieBaseChange (incK K) v = tilt K z := by
  apply ((N K).mem_range_lieMap (f := .id O) (incK K) rfl _).mpr
  intro l
  obtain ⟨x, y, hx, hy⟩ := posts K
  have h := integral_view K l x
  have h' := integral_view K l y
  let a := (N K).lieDualBC _ l (tilt K west)
  let b := (N K).lieDualBC _ l (tilt K east)
  rw [hx, map_zero, zero_mul, add_zero, norm_algebraMap'] at h
  rw [hy, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, ← map_sub, norm_algebraMap'] at h'
  let c : O := ⟨a, h⟩
  let d : O := ⟨a - b, h'⟩
  rcases hz with rfl | rfl
  · exact ⟨c, rfl⟩
  · exact ⟨c - d, sub_sub_cancel a b⟩

end

/-- Integral version of west. -/
def vane₀ : (N K).Lie := (integral_tilt K west (.inl rfl)).choose
/-- Integral version of east. -/
def vane₁ : (N K).Lie := (integral_tilt K east (.inr rfl)).choose

lemma vane₀_tilt : (N K).lieBaseChange (incK K) (vane₀ K) = tilt K west :=
  (integral_tilt K west (.inl rfl)).choose_spec

lemma vane₁_tilt : (N K).lieBaseChange (incK K) (vane₁ K) = tilt K east :=
  (integral_tilt K east (.inr rfl)).choose_spec

lemma vane₀_lie : (A K).localNeron.lie (vane₀ K) = J.lieExtend K west :=
  (congrArg (π K).lie (vane₀_tilt K)).trans (tilt_π K west)

lemma vane₁_lie : (A K).localNeron.lie (vane₁ K) = J.lieExtend K east :=
  (congrArg (π K).lie (vane₁_tilt K)).trans (tilt_π K east)

variable {K} {f : LocalInt K →+* S} {g : LocalInt K →+* T}

open scoped TensorProduct

/-- Tangent formula over the integers. Extend the generic identity by flatness. -/
lemma true_speed [IsLocalRing S] (x : Mark f) :
    speed (β K) x = (N K).lieBaseChange f (vane₀ K) + (raw x).x •
      (N K).lieBaseChange f (vane₁ K) := by
  obtain ⟨c, hc⟩ := (SmoothCurve O).exists_affChart_contains x
  obtain ⟨i, w, rfl⟩ := c.exists_lift hc
  have eq : speed (β K) c.pt =
      (N K).lieBaseChange c.a (vane₀ K) + (raw c.pt).x • (N K).lieBaseChange c.a (vane₁ K) := by
    let := c.a.toAlgebra
    have : Algebra.Smooth O c.S := c.smooth
    let b : c.S →ₐ[O] K ⊗[O] c.S := Algebra.TensorProduct.includeRight
    let a := algebraMap K (K ⊗[O] c.S)
    have e : b.toRingHom.comp c.a = a.comp (incK K) :=
      b.comp_algebraMap.trans (IsScalarTower.algebraMap_eq _ _ _)
    apply (N K).lieMap_injective _ e (Algebra.TensorProduct.includeRight_injective
      (show Function.Injective (incK K) from Subtype.val_injective))
    rw [speed_map, tilt_speed, ← vane₀_tilt, ← vane₁_tilt, map_add, LinearMap.map_smulₛₗ,
      GS.lieMap_lieBaseChange, GS.lieMap_lieBaseChange, GS.lieMap_lieBaseChange,
      GS.lieMap_lieBaseChange]
    rfl
  rw [← speed_map, eq, map_add, LinearMap.map_smulₛₗ,
    GS.lieMap_lieBaseChange, GS.lieMap_lieBaseChange]
  rfl

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind
