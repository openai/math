module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineGen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Sha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Arc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Speed

/-!
# Canonical height comparison

For a Weierstrass curve the quadrics Q, Z², with Q given by `x³ = Q(x,y,1)`,
form a height test of weight 3. Its height is three times the naïve x-height.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic


open BSD.Common Cubic BSDSpec.Elliptic CategoryTheory Filter Topology
open scoped Classical
open P6.Star

namespace Snow

open PowerSeries Y

section
variable {K : Type} [Field K] (E : WeierstrassCurve K) [E.IsElliptic]

@[instance_reducible]
def H : LineBundle (grp E).space :=
  (PS.hyperplane K (Fin 3)).pull (embed E)

def sq (i j : Fin 3) : (H E * H E).Section :=
  ((PS.coord K i).pull (embed E)).mul ((PS.coord K j).pull (embed E))

def q : (H E * H E).Section :=
  sq E 1 1 + E.a₁ • sq E 0 1 + E.a₃ • sq E 1 2 - E.a₂ • sq E 0 0 - E.a₄ • sq E 0 2 - E.a₆ • sq E 2 2

def r : (H E * H E).Section := sq E 2 2

def pair : Fin 2 → (H E * H E).Section := ![q E, r E]

variable {E} {S : Type} [CommRing S] {f : K →+* S} {P : (grp E).pt f} {v : Fin 3 → S}

def frame (h : P.proj.Coords v) : ((H E * H E).fiber P).Frame :=
  h.frame.mul h.frame


lemma coord_sq (h : P.proj.Coords v) (i j) :
    (frame h).coord ((sq E i j).app P) = v i * v j :=
  (h.frame.coord_mul h.frame (P.proj.coord i) (P.proj.coord j)).trans (by rw [h.frame_coord,h.frame_coord])

lemma coord_r (h : P.proj.Coords v) :
    (frame h).coord ((r E).app P) = v 2 ^ 2 := by rw [r, coord_sq, pow_two]

lemma coord_q (h : P.proj.Coords v) :
    (frame h).coord ((q E).app P) =
      v 1 * v 1 + f E.a₁ * (v 0 * v 1) + f E.a₃ * (v 1 * v 2) -
      f E.a₂ * (v 0 * v 0) - f E.a₄ * (v 0 * v 2) - f E.a₆ * (v 2 * v 2) := by
  simp [q, coord_sq]

lemma at_zero :
    ∃ e : ((H E * H E).fiber (0 : (grp E).pt f)).Frame,
      e.coord ((q E).app (0 : (grp E).pt f)) = 1 ∧ e.coord ((r E).app (0 : (grp E).pt f)) = 0 :=
  ⟨frame on_zero, by rw [coord_q]; simp, by rw [coord_r]; simp⟩

lemma at_aff (x y : S) (h : (E.map f).toAffine.Equation x y) :
    ∃ e : ((H E * H E).fiber (aff E f x y h)).Frame,
      e.coord ((q E).app (aff E f x y h)) = x^3 ∧ e.coord ((r E).app (aff E f x y h)) = 1 := by
  refine ⟨frame (Point.coords_affine ..), ?_, by rw [coord_r]; simp⟩
  rw [coord_q]
  rw [WeierstrassCurve.Affine.equation_iff] at h
  simp at h ⊢
  linear_combination h

lemma nz {F : Type} [Field F] {f : K →+* F} {P : (grp E).pt f} (h : P ≠ 0) : (r E).app P ≠ 0 := by
  obtain ⟨x,y,t,rfl⟩ := (aff_or_zero ..).resolve_right h
  obtain ⟨e,-,v⟩ := at_aff x y t
  intro z
  rw [z,map_zero] at v
  exact zero_ne_one v

lemma gen : LineBundle.Generated (pair E) := by
  refine LineBundle.Generated.of_field _ fun {F} _ {f} P => ?_
  by_cases h : P = (0 : (grp E).pt f)
  · subst P
    refine ⟨0, fun (z : (q E).app (0 : (grp E).pt f) = 0) => ?_⟩
    obtain ⟨e,v,-⟩ := at_zero (E:=E) (f:=f)
    rw [z,map_zero] at v
    exact zero_ne_one v
  exact ⟨1,nz h⟩

lemma calcOrder {c : (grp E).pt C} {x z : K⟦X⟧} (h : On c x z)
    (hx : constantCoeff x = 0) (hz : constantCoeff z = 0)
    (e : ((H E * H E).fiber c).Frame) :
    ((H E * H E).taylor c e (r E)).order = 6 * x.order := by
  refine (LineBundle.order_taylor_eq (X:=(grp E).space) (L:=H E * H E) c e
    (frame (E:=E) (P:=c) h) (r E)).trans ?_
  change ((frame h).coord ((r E).app c)).order = _
  rw [coord_r]
  change (z ^ 2).order = _
  have u : IsUnit (Point.factor (E.map C) x z) := isUnit_iff_constantCoeff.mpr (by simp [Point.factor,hx,hz])
  have t := congrArg order h.cube
  rw [order_mul, _root_.PowerSeries.order_zero_of_isUnit u, add_zero, order_pow] at t
  rw [order_pow,t]
  norm_num [nsmul_eq_mul, ← mul_assoc]

open Plane

lemma order_r : (r E).order (0 : (grp E).pts K) = 6 := by
  apply le_antisymm
  · obtain ⟨P,t⟩ := Arc.exists_tangent ((1:K) • dg E)
    obtain ⟨x,z,h,hx,g,hz⟩ := coords t
    refine ((r E).order_le P t.start (frame h)).trans ?_
    have o : x.order ≤ 1 := order_le _ (by rw [g]; exact one_ne_zero)
    rw [calcOrder h hx hz]
    exact (mul_le_mul_right o _).trans (by rw [mul_one])
  · refine LineBundle.Section.le_order fun (P : (grp E).pt C) hc e => ?_
    change (grp E).map constantCoeff (g:=.id K) _ P = 0 at hc
    have : IsLocalHom (constantCoeff : K⟦X⟧ →+* K) := ⟨fun _ => isUnit_iff_constantCoeff.mpr⟩
    have hx : (xz.chart E).contains P := by
      apply ((xz.chart E).contains_map_local_iff P constantCoeff
        (g := .id K) (by ext; simp)).mp
      change (xz.chart E).contains ((grp E).map constantCoeff (g:=.id K) (by ext; simp) P)
      rw [hc]
      exact (xz_iff _).mpr ⟨_,_,on_zero⟩
    obtain ⟨x,z,h⟩ := (xz_iff P).mp hx
    have h' := h.forward constantCoeff (g:=.id K) (by ext; simp)
    rw [hc] at h'
    obtain ⟨hx,hz⟩ := h'.eq on_zero
    rw [calcOrder h hx hz]
    exact (mul_one _).symm.trans_le (mul_le_mul_right (one_le_order_iff_constCoeff_eq_zero.mpr hx) _)

end

section
variable {K : Type} [Field K] (E : WeierstrassCurve K) [E.IsElliptic]

def test : (ec E).HeightTest where
  m := 3
  pos := by decide
  L := H E * H E
  origin := by
    let W := E.map (algebraMap K (AlgebraicClosure K))
    exact ⟨r W, (order_r (E:=W)).trans (by norm_num),
      fun P h => LineBundle.Section.order_eq_zero.mpr (nz (E:=W) h)⟩
  n := 2
  s := pair E
  gen := gen

variable [NumberField K]

lemma high (P : (ec E).pts K) :
    ∃ a, (test E).height P a = 3 * Height.logHeight₁ (x P) := by
  change ∃ e : ((H E * H E).fiber P).Frame,
    Height.logHeight (fun i => e.coord ((pair E i).app P)) = _
  rcases aff_or_zero E _ P with ⟨a,b,h,rfl⟩ | rfl
  · obtain ⟨e,g,r⟩ := at_aff a b h
    have : (fun i => e.coord ((pair E i).app _)) = ![a ^ 3, 1] := by
      ext i; fin_cases i
      · exact g
      · exact r
    refine ⟨e, ?_⟩
    rw [x_aff, this, ← Height.logHeight₁_eq_logHeight, Height.logHeight₁_pow]; norm_num
  · obtain ⟨e,g,r⟩ := at_zero (E:=E) (f:=algebraMap K K)
    have : (fun i => e.coord ((pair E i).app _)) = ![1, 0] := by
      ext i; fin_cases i
      · exact g
      · exact r
    refine ⟨e, ?_⟩
    rw [this, ← Height.logHeight₁_div_eq_logHeight]
    rw [show x (0 : (ec E).pts K) = 0 from x_zero]
    simp

end
end Snow

section
variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic]

public theorem logHeight₁_bounded : ∃ C, ∀ P : (ec E).pts K,
    |(ec E).pairing P P - Height.logHeight₁ (x P)| ≤ C := by
  obtain ⟨C,h⟩ := (ec E).pairing_canonical.bounded (Snow.test E)
  refine ⟨C/3, fun P => ?_⟩
  obtain ⟨a,g⟩ := Snow.high E P
  have t := h P a
  rw [g, show (Snow.test E).m=3 from rfl, Nat.cast_ofNat, ← mul_sub, abs_mul] at t
  norm_num at t
  linarith only [t]

public theorem logHeight₁_tendsto (P : (ec E).pts K) :
    Tendsto (fun n : ℕ => Height.logHeight₁ (x ((2^n : ℕ) • P)) / 4^n) atTop
      (𝓝 ((ec E).pairing P P)) := by
  obtain ⟨C,h⟩ := logHeight₁_bounded E
  have lim : Tendsto (fun n : ℕ => C / 4^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
  specialize h ((2^n : ℕ) • P)
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply,
      nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, Nat.cast_pow, ← mul_pow] at h
  norm_num at h
  rwa [dist_comm,Real.dist_eq,sub_div' (by positivity),abs_div,
       abs_of_pos (show (0:ℝ)<4^n by positivity),div_le_div_iff_of_pos_right (by positivity),mul_comm]

end

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

public theorem naive_eq (P : MW E) :
    naiveHeight E P = Height.logHeight₁ (x (mw E P)) := by
  cases P with
  | zero =>
    change Height.logHeight (![1,0] : Fin 2 → ℚ) = Height.logHeight₁ (x (Point.origin _))
    rw [← Height.logHeight₁_div_eq_logHeight, x_origin, div_zero]
  | some a b h =>
    change Height.logHeight ![a,1] =
      Height.logHeight₁ (x (aff E (algebraMap ℚ ℚ) a b h.1))
    rw [x_aff, Height.logHeight₁_eq_logHeight]

public theorem naive_tendsto (P : MW E) :
    Tendsto (fun n : ℕ => naiveHeight E ((2^n : ℕ) • P) / 4^n) atTop
      (𝓝 ((ec E).pairing (mw E P) (mw E P))) := by
  simp_rw [naive_eq, map_nsmul]
  exact logHeight₁_tendsto E (mw E P)

public theorem canonical_eq (P : MW E) :
    canonicalHeight E P = (ec E).pairing (mw E P) (mw E P) :=
  (naive_tendsto E P).limUnder_eq

public theorem pairing_eq (P Q : MW E) :
    pairing E P Q = (ec E).pairing (mw E P) (mw E Q) := by
  simp only [pairing, canonical_eq, map_add, LinearMap.add_apply]
  rw [(ec E).pairing_canonical.symm (mw E Q) (mw E P)]
  ring

public theorem regulator_eq {r : ℕ} (P : Fin r → MW E) (h : IsBasis E P) :
    regulator E P = (ec E).regulator := by
  simp_rw [regulator,pairing_eq]
  exact ((ec E).regulator_eq_det ((isBasis_iff E P).mp h)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
