module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.CartierLine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Dimension
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# Local divisor theory at a rational point on a smooth integral curve

The stalk is a DVR. At a DVR stalk, `Equation.ord` identifies equation classes
with ℤ; thus a Cartier divisor on a curve has an integer coefficient at each
rational point (`Cartier.coeff`). For a nonzero section its divisor
`Section.cDiv` has coefficients given by orders along arcs (`order_coeff`).
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Common


namespace Sch
open IsDiscreteValuationRing IsLocalRing PowerSeries

variable {R : Type} [CommRing R] {X : Sch R} [AlgebraicGeometry.IsIntegral X.scheme.left]
variable (p : X.scheme.left)


theorem eqn_regular_zero_iff {f : X.ffˣ} {a : X.stalk p} (e : X.stalkFF p a = f.val) :
    eqn p f = 0 ↔ IsUnit a := by
  rw [eqn_zero_iff]
  constructor
  · rintro ⟨u,rfl⟩
    have : a = u.val := X.stalkFF_injective p e
    exact this ▸ u.isUnit
  · rintro ⟨u,rfl⟩; exact ⟨u,Units.ext e⟩

theorem eqn_regular_pos {f : X.ffˣ} {a : X.stalk p} (e : X.stalkFF p a = f.val)
    (h : ¬ IsUnit a) : 0 < eqn p f :=
  lt_of_le_of_ne (eqn_nonneg.mpr ⟨a,e⟩) (Ne.symm (mt (eqn_regular_zero_iff p e).mp h))

@[simp] theorem eqn_zpow (f : X.ffˣ) (n : ℤ) :
    eqn p (f ^ n) = n • eqn p f := rfl

@[simp] theorem eqn_pow (f : X.ffˣ) (n : ℕ) :
    eqn p (f ^ n) = n • eqn p f := rfl

section
variable [IsDiscreteValuationRing (X.stalk p)]

theorem zsmul_surjective_of_irreducible {f : X.ffˣ} {a : X.stalk p}
    (h : Irreducible a) (e : X.stalkFF p a = f.val) :
    Function.Surjective (fun n : ℤ => n • eqn p f) := by
  intro b
  obtain ⟨g,rfl⟩ := eqn_surjective p b
  obtain ⟨n,u,hu⟩ := exists_units_eq_smul_zpow_of_irreducible h g.ne_zero
  have : g = ffUnit p u * f ^ n := by
    apply Units.ext
    rw [hu, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.smul_def, Algebra.smul_def, ← e]
    rfl
  exact ⟨n, by simp [this]⟩

theorem nonempty_equation_iso : Nonempty (OrderAddMonoidIso (Equation p) ℤ) := by
  obtain ⟨a,h⟩ := exists_irreducible (X.stalk p)
  let f : X.ffˣ := Units.mk0 _ ((map_ne_zero_iff _ (X.stalkFF_injective p)).mpr h.ne_zero)
  have pos : 0 < eqn p f := eqn_regular_pos p rfl h.not_isUnit
  let o := (zsmul_left_strictMono pos).orderIsoOfSurjective _
    (zsmul_surjective_of_irreducible p h rfl)
  let e : OrderAddMonoidIso ℤ (Equation p) := { o with
    map_le_map_iff' := o.le_iff_le
    map_add' := fun i j => add_zsmul (eqn p f) i j }
  exact ⟨e.symm⟩

def Equation.ord : OrderAddMonoidIso (Equation p) ℤ :=
  Classical.choice (nonempty_equation_iso p)

theorem Equation.ord_irreducible {f : X.ffˣ} {a : X.stalk p}
    (h : Irreducible a) (e : X.stalkFF p a = f.val) :
    ord p (eqn p f) = 1 := by
  have pos : 0 < ord p (eqn p f) := by
    rw [← map_zero (ord p), map_lt_map_iff]
    exact eqn_regular_pos p e h.not_isUnit
  obtain ⟨b,hb⟩ := (ord p).surjective 1
  obtain ⟨n,rfl⟩ := zsmul_surjective_of_irreducible p h e b
  rw [map_zsmul,zsmul_eq_mul] at hb
  exact Int.eq_one_of_dvd_one pos.le (Dvd.intro_left _ hb)
end
end Sch

namespace Sch
open IsDiscreteValuationRing IsLocalRing PowerSeries

variable {K : Type} [Field K] {X : Sch K}
variable (x : X.pts K)


theorem Param.support_arc {x : X.pts K} (p : X.Param x) :
    X.support p.arc = X.support x := by
  have : IsLocalHom (constantCoeff (R := K)) :=
    ⟨fun _ => isUnit_iff_constantCoeff.mpr⟩
  refine Eq.trans ?_ (congrArg X.support p.center)
  rw [Sch.center,support_map]

variable [SmoothOfRelativeDimension 1 X.scheme.hom]

theorem Param.exists_generator {x : X.pts K} (p : X.Param x) :
    ∃ (i : X.stalk (X.support x) →+* K⟦X⟧)
      (e : i.comp (algebraMap K _) = algebraMap K K⟦X⟧)
      (t : X.stalk (X.support x)),
      X.map i e (X.localPt _) = p.arc ∧ Ideal.span {t} = maximalIdeal _ ∧ (i t).order = 1 := by
  obtain ⟨i,e,h,j⟩ := exists_map_localPt_of_eq p.support_arc
  have : Mono (X.probe (X.localPt (X.support x))) := by rw [probe_localPt]; infer_instance
  obtain ⟨t,a,b⟩ := exists_arc_generator (X.localPt (X.support x)) i e (by rw [h];exact p.regular)
  exact ⟨i,e,t,h,a,b⟩

variable [AlgebraicGeometry.IsIntegral X.scheme.left]

instance : IsDiscreteValuationRing (X.stalk (X.support x)) := by
  have := SmoothOfRelativeDimension.smooth 1 X.scheme.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
  have : IsNoetherianRing (X.stalk (X.support x)) := by unfold stalk; infer_instance
  obtain ⟨p⟩ := X.nonempty_param x
  obtain ⟨i,e,t,-,m,h⟩ := p.exists_generator
  have hfield : ¬ IsField (X.stalk (X.support x)) := by
    rw [isField_iff_maximalIdeal_eq, ← m, Ideal.span_singleton_eq_bot]
    rintro rfl
    simp at h
  apply ((TFAE _ hfield).out 5 1).mp
  exact ⟨⟨t,m.symm⟩⟩

theorem support_ne_generic_curve :
    X.support x ≠ genericPoint X.scheme.left := by
  intro e
  have b : Function.Bijective (X.stalkFF (X.support x)) := by rw [e]; exact X.stalkFF_generic
  exact not_isField (X.stalk (X.support x))
    ((RingEquiv.ofBijective _ b).isField (Field.toIsField _))

namespace Cartier

/-- Integer order at a rational point. -/
def coeff (D : X.Cartier) (x : X.pts K) : ℤ :=
  Equation.ord _ (D (X.support x))

variable {x}

@[simp] theorem coeff_zero : (0 : X.Cartier).coeff x = 0 :=
  map_zero (Equation.ord _)

@[simp] theorem coeff_add (D E : X.Cartier) :
    (D+E).coeff x = D.coeff x + E.coeff x :=
  map_add (Equation.ord _) _ _

@[simp] theorem coeff_neg (D : X.Cartier) :
    (-D).coeff x = -D.coeff x :=
  map_neg (Equation.ord _) _

@[simp] theorem coeff_sub (D E : X.Cartier) :
    (D-E).coeff x = D.coeff x - E.coeff x :=
  map_sub (Equation.ord _) _ _

theorem coeff_mono {D E : X.Cartier} (h : D ≤ E) :
    D.coeff x ≤ E.coeff x :=
  (map_le_map_iff _).mpr (h _)

theorem coeff_eq_zero {D : X.Cartier} :
    D.coeff x = 0 ↔ D (X.support x) = 0 :=
  (map_eq_zero_iff _ (Equation.ord _).injective)

end Cartier
end Sch

namespace LineBundle
open Sch
namespace Section

variable {R : Type} [CommRing R] {X : Sch R} [AlgebraicGeometry.IsIntegral X.scheme.left]
  {L M : LineBundle X} {s : L.Section}


theorem app_eta_ne_zero (h : s ≠ 0) : s.app X.eta ≠ 0 :=
  fun e => h (ext_eta e)

def rframe (s : L.Section) (h : s ≠ 0) : L.RFrame :=
  .ofNe _ (app_eta_ne_zero h)

theorem ne_zero_of_eta {t : L.RFrame} (e : s.app X.eta = t.val) : s ≠ 0 :=
  fun h => ((L.fiber X.eta).isFrame_field _).mp t.spans (by rw [← e,h];rfl)

/-- Divisor of zeros. -/
def cDiv (s : L.Section) (h : s ≠ 0) : X.Cartier :=
  L.div (s.rframe h)

theorem cDiv_nonneg (h : s ≠ 0) : 0 ≤ s.cDiv h :=
  (div_nonneg _).mpr ⟨s,rfl⟩

theorem cDiv_apply_zero (h : s ≠ 0) (p) :
    s.cDiv h p = 0 ↔ p ∈ s.basicOpen.opens :=
  (div_apply_zero _).trans s.basisAt_iff

theorem cDiv_of_eta {t : L.RFrame} (e : s.app X.eta = t.val) :
    s.cDiv (ne_zero_of_eta e) = L.div t :=
  congrArg L.div (LineMod.Frame.ext e)

theorem cDiv_iso (u : Iso L M) (h : s ≠ 0) :
    (u.sections s).cDiv ((map_ne_zero_iff _ u.sections.injective).mpr h) = s.cDiv h :=
  u.div_map (s.rframe h)

theorem ne_zero_mul_integral {t : M.Section} (h : s ≠ 0) (k : t ≠ 0) : s.mul t ≠ 0 :=
  ne_zero_of_eta (L := L*M) (t := (s.rframe h).mul (t.rframe k)) rfl

theorem cDiv_mul {t : M.Section} (h : s ≠ 0) (k : t ≠ 0) :
    (s.mul t).cDiv (ne_zero_mul_integral h k) = s.cDiv h + t.cDiv k :=
  div_mul (s.rframe h) (t.rframe k)

theorem exists_cDiv_local (h : s ≠ 0) (p : X.scheme.left) (e : (L.fiber (X.localPt p)).Frame) :
    ∃ f : X.ffˣ, X.stalkFF p (e.coord (s.app _)) = f.val ∧ eqn p f = s.cDiv h p := by
  rw [cDiv, div_apply _ e]
  refine ⟨_, ?_, rfl⟩
  rw [← rationalCoord_germFF, germFF_app]
  rfl

end Section

namespace Section

open PowerSeries IsDiscreteValuationRing
variable {K : Type} [Field K] {X : Sch K} [SmoothOfRelativeDimension 1 X.scheme.hom]
  [AlgebraicGeometry.IsIntegral X.scheme.left] {L : LineBundle X} {s : L.Section}

theorem order_coeff (h : s ≠ 0) (x : X.pts K) :
    ∃ n : ℕ, s.order x = n ∧ (s.cDiv h).coeff x = n := by
  obtain ⟨p⟩ := X.nonempty_param x
  obtain ⟨i,e,t,r,m,o⟩ := p.exists_generator
  have irr := (irreducible_iff_uniformizer t).mpr m.symm
  let z := X.localPt (X.support x)
  let a : (L.fiber z).Frame := Classical.ofNonempty
  obtain ⟨f,hf,g⟩ := exists_cDiv_local h _ a
  obtain ⟨n,u,hu⟩ := eq_unit_mul_pow_irreducible
    (show a.coord (s.app z) ≠ 0 from fun v => f.ne_zero (by rw [← hf,v,map_zero])) irr
  refine ⟨n, ?_, ?_⟩
  · rw [order_param_smooth _ p ((L.map i e r).frame a)]
    change (PowerSeries.order (((L.map i e r).frame a).coord (s.app p.arc))) = _
    rw [← s.naturality i e r, ← LineMod.Trans.coord, hu, map_mul,map_pow,
      PowerSeries.order_mul, PowerSeries.order_pow, o, _root_.PowerSeries.order_zero_of_isUnit (u.isUnit.map i)]
    simp
  · let b := Units.mk0 _ ((map_ne_zero_iff _ (X.stalkFF_injective _)).mpr irr.ne_zero)
    have : f = ffUnit _ u * b ^ n := by
      apply Units.ext
      rw [← hf, hu, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
      rfl
    rw [Cartier.coeff, ← g, this, eqn_mul, eqn_ffUnit, zero_add, eqn_pow,
      map_nsmul, Equation.ord_irreducible _ irr rfl]
    simp

theorem order_ne_top_integral (h : s ≠ 0) (x : X.pts K) : s.order x ≠ ⊤ := by
  obtain ⟨n,e,-⟩ := order_coeff h x
  simp [e]

theorem coeff_cDiv (h : s ≠ 0) (x : X.pts K) :
    (s.cDiv h).coeff x = (s.order x).toNat := by
  obtain ⟨n,e,k⟩ := order_coeff h x
  simp [e,k]

theorem cDiv_coeff_zero (h : s ≠ 0) (x : X.pts K) :
    (s.cDiv h).coeff x = 0 ↔ s.app x ≠ 0 := by
  obtain ⟨n,e,k⟩ := order_coeff h x
  simp [← order_eq_zero,e,k]

end Section
end LineBundle
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
