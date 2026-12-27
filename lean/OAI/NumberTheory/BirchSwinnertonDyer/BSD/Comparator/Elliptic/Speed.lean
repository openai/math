module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Compat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Arc.Arc

/-!
Velocity vector ∂(X/Y), and bound on velocity for wide arcs at minimal equations.
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic

open BSD.Common Cubic CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace Y

/-- Coordinates on the patch containing infinity. -/
@[expose] def On {W : WeierstrassCurve R} (P : Point W) (x z : R) : Prop :=
  P.proj.Coords ![x,1,z]

variable {W : WeierstrassCurve R} {P Q : Point W} {x z y d : R}

lemma On.unq (h : On P x z) (k : On Q x z) : P = Q :=
  Point.ext (PS.Point.Coords.unique h k)

lemma On.eq (h : On P x z) (k : On P y d) : x = y ∧ z = d := by
  have c := PS.Point.Coords.cross h k
  constructor
  · simpa using c 0 1
  · simpa using c 2 1

lemma On.map (h : On P x z) (i : R →+* S) {V : WeierstrassCurve S} (e : W.map i = V) :
    On (P.map i e) (i x) (i z) := by
  rw [On,Point.proj_map]
  simpa [← Function.comp_def, WeierstrassCurve.Projective.comp_fin3]
    using PS.Point.Coords.map h i

lemma origin (W : WeierstrassCurve R) : On (Point.origin W) 0 0 := Point.coords_origin W

lemma On.cube (h : On P x z) : z * Point.factor W x z = x^3 :=
  (Point.equation_xz ..).mp (Point.valid_of_coords h)

/-- Construction of tangent point over arbitrary base. -/
lemma nil (W : WeierstrassCurve R) (x : R) (h : x^3 = 0) : ∃ P : SmPoint W, On P.val x 0 := by
  let Q : Point W := .mkCoords ![x,1,0] (Point.span_top _ 1 rfl)
    ((Point.equation_xz ..).mpr (by rw [zero_mul,h]))
  have c : On Q x 0 := PS.Point.coords_mkPts _ (Point.span_top _ 1 rfl)
  refine ⟨⟨Q,Point.regular_of_field fun {F} _ i => ?_⟩,c⟩
  have t := c.map i rfl
  have e : i x = 0 := by
    by_contra ne
    exact pow_ne_zero 3 ne (by rw [← map_pow,h,map_zero])
  rw [e,map_zero] at t
  rw [t.unq (origin _)]
  exact @Point.regular_origin _ _ _

@[expose] def ε (x : R) : DualNumber R := ⟨0,x⟩

lemma exists_d (W : WeierstrassCurve R) :
    ∃ w : (sm W).Lie, On w.val.val (ε 1) 0 := by
  obtain ⟨P,c⟩ := nil (W.map (algebraMap R (DualNumber R))) (ε 1)
    (by ext <;> simp [ε,pow_succ])
  refine ⟨⟨P,SmPoint.ext ?_⟩, c⟩
  rw [val_zero]
  have t := c.map (DualNum.proj R) rfl
  rw [map_zero] at t
  exact t.unq (origin _)

def ds (W : WeierstrassCurve R) : (sm W).Lie := (exists_d W).choose

lemma on_ds (W : WeierstrassCurve R) : On (ds W).val.val (ε 1) 0 := (exists_d W).choose_spec

variable (W) in
lemma ds_bc (f : R →+* S) : (sm W).lieBaseChange f (ds W) = ds (W.map f) := by
  apply GS.Lie.ext
  apply SmPoint.ext
  have t := (on_ds W).map (DualNum.map f) (show _ = (W.map f).map (algebraMap S _) by
    rw [WeierstrassCurve.map_map,WeierstrassCurve.map_map, DualNum.map_comp_algebraMap])
  rw [map_zero,show DualNum.map f (ε 1) = ε 1 by ext <;> simp [ε]] at t
  exact t.unq (on_ds _)

variable (W) [W.IsElliptic]

def dg : (grp W).Lie := (upgrade W).hom.lie (ds W)

lemma on_dg : On (dg W).val (ε 1) 0 := by
  change On ((upgrade W).hom.app _ _) _ _
  rw [upgrade_hom]
  exact on_ds W

lemma dg_bc (f : R →+* S) : (grp W).lieBaseChange f (dg W) = dg (W.map f) := by
  unfold dg
  rw [← GS.NatHom.lie_baseChange,ds_bc]
  rfl

lemma dg_ne [Nontrivial R] : dg W ≠ 0 := by
  intro h
  have t := on_dg W
  rw [h,GS.Lie.zero_val] at t
  have z : On (0 : (grp W).pts (DualNumber R)) 0 0 := by
    rw [Point.zero_eq_origin]
    exact origin _
  exact one_ne_zero (congrArg TrivSqZeroExt.snd (t.eq z).1)

lemma on_smul (a : R) : On (a • dg W).val (ε a) 0 := by
  rw [GS.Lie.smul_val]
  have e : (W.map (algebraMap R (DualNumber R))).map (DualNum.scale a) = W.map (algebraMap R _) := by
    rw [WeierstrassCurve.map_map,DualNum.scale_comp_algebraMap]
  have t := (on_dg W).map _ e
  rw [map_zero,show DualNum.scale a (ε 1) = ε a by ext <;> simp [ε]] at t
  exact t

variable {W} {f : R →+* S} {g : R →+* T}

lemma on_zero : On (0 : (grp W).pt f) 0 0 := by
  rw [Point.zero_eq_origin]
  exact origin _

lemma On.forward {q : (grp W).pt f} {u v : S} (c : On q u v)
    (i : S →+* T) (hi : i.comp f = g) : On ((grp W).map i hi q) (i u) (i v) := by
  subst g
  exact c.map i rfl

lemma On.crossAff {x y u v : S} {h} (c : On (aff W f x y h) u v) :
    u = x*v ∧ 1 = y*v := by
  have k : (aff W f x y h).proj.Coords ![x,y,1] := Point.coords_affine ..
  constructor
  · simpa [mul_comm] using PS.Point.Coords.cross c k 0 2
  · simpa [mul_comm] using PS.Point.Coords.cross c k 1 2

open Plane

lemma xz_iff (q : (grp W).pt f) :
    (xz.chart W).contains q ↔ ∃ u v, On q u v := by
  refine ⟨fun h => ⟨_,_,xz.coords_lift W h⟩,?_⟩
  rintro ⟨u,v,c⟩
  rw [xz.chart_contains]
  exact (PS.Point.Coords.inChart_iff c _).mpr isUnit_one

lemma xy_iff (q : (grp W).pt f) :
    (xy.chart W).contains q ↔ ∃ x y h, q = aff W f x y h := by
  rw [xy.chart_contains]
  exact Point.inChart_iff _

lemma chart_test {A : Sch R} (c : A.AffChart) : Sch.TestedByFields c.contains :=
  (Sch.OpenSub.ofOpens c.opens).testedByFields

lemma affine (q : (grp W).pt f) (h : ∀ (F : Type) [Field F] (i : S →+* F),
    (grp W).map i rfl q ≠ 0) : ∃ x y t, q = aff W f x y t := by
  refine (xy_iff q).mp ((chart_test (xy.chart W) (a := f) q).mpr fun {F} _ i => ?_)
  exact (xy_iff ((grp W).map i rfl q)).mpr ((aff_or_zero ..).resolve_right (h F i))

open Arc PowerSeries

lemma coords [IsLocalRing R] {q : (grp W).pt C} {a : R}
    (t : Tangent q (a • dg W)) :
    ∃ x z, On q x z ∧ constantCoeff x = 0 ∧ coeff 1 x = a ∧ constantCoeff z = 0 := by
  have : IsLocalHom (constantCoeff : R⟦X⟧ →+* R) := ⟨fun _ => isUnit_iff_constantCoeff.mpr⟩
  have hx : (xz.chart W).contains q := by
    apply ((xz.chart W).contains_map_local_iff q constantCoeff
      (g := .id R) (by ext; simp)).mp
    change (xz.chart W).contains ((grp W).map constantCoeff (g:=.id R) (by ext; simp) q)
    rw [t.start]
    exact (xz_iff _).mpr ⟨_,_,on_zero⟩
  obtain ⟨x,z,c⟩ := (xz_iff q).mp hx
  have d := c.forward jet jet_C
  rw [t] at d
  obtain ⟨e,g⟩ := d.eq (on_smul W a)
  exact ⟨x,z,c,by rw [← jet_fst,e]; rfl, by rw [← jet_snd,e]; rfl, by rw [← jet_fst,g]; rfl⟩

open Disk

lemma generalAff {F : Type} [Field F] {j : R →+* F}
    {x y z u v w : F} {a b c}
    (h : Triple (aff W j x u a) (aff W j y v b) (aff W j z w c)) :
    General x y z u v w := by
  classical
  rw [← triple_equiv (ofPt W j).symm,ofPt_symm_aff,ofPt_symm_aff,ofPt_symm_aff] at h
  exact general h
end Y

open Y Arc Disk PowerSeries
variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve (Padic p)} [W.IsElliptic]

private lemma heads {a : ℚ_[p]} (ne : a ≠ 0) {x z : ℚ_[p]⟦X⟧}
    (hx : constantCoeff x = 0) (hz : constantCoeff z = 0) (e : coeff 1 x = a)
    (V : WeierstrassCurve ℚ_[p]⟦X⟧) (c : z * Point.factor V x z = x ^ 3) :
    Head (inj p x) 1 a ∧ Head (inj p z) 3 (a^3) := by
  have Xh : Head (inj p x) 1 a := by
    refine Head.of_coeff ?_ ne fun j h => ?_
    · rw [inj_coeff]; simpa
    · rw [inj_coeff]; split
      · rfl
      · obtain rfl : j = 0 := by omega
        simpa
  refine ⟨Xh,?_⟩
  have U : Head (inj p (Point.factor V x z)) 0 1 := by
    refine Head.of_coeff ?_ one_ne_zero fun j h => by rw [inj_coeff,_root_.ite_eq_left h]
    rw [inj_coeff]
    simp [Point.factor,hx,hz]
  have d := ((Xh.mul Xh).mul Xh).div U
  rw [mul_assoc, ← pow_three, mul_assoc, ← pow_three, div_one] at d
  have hc := congrArg (inj p) c
  rw [map_mul,map_pow] at hc
  rw [← hc,mul_div_cancel_right₀ _ U.ne] at d
  exact d

private lemma project {a : ℚ_[p]} (ne : a ≠ 0) {u v x y : Laurent p}
    (h : Head u 1 a) (k : Head v 3 (a^3)) (e : u = x*v) (g : 1 = y*v) :
    Head x (-2) (a⁻¹^2) ∧ Head y (-3) (a⁻¹^3) := by
  have Xh := h.div k
  have Yh := Head.one.div k
  rw [e,mul_div_cancel_right₀ _ k.ne,show a/a^3 = a⁻¹^2 by field_simp] at Xh
  rw [g,mul_div_cancel_right₀ _ k.ne, one_div, ← inv_pow] at Yh
  exact ⟨Xh,Yh⟩

private lemma position {x y : D p} {e}
    (h : let P := aff W (const p) x y e
         ∀ (F : Type) [Field F] (i : D p →+* F),
           Triple ((grp W).map i rfl P) ((grp W).map i rfl (turn P))
             ((grp W).map i rfl (turn (turn P)))) :
    Distinct x y := by
  apply distinct
  intro F _ i
  have t := h F i
  simp only [turn,map_aff] at t
  exact generalAff t

theorem speed_bound (m : W.IsMinimal ℤ_[p]) {a : ℚ_[p]}
    (h : Wide (a • dg W)) : ‖a‖ ≤ 1 := by
  by_cases ne : a = 0
  · simp [ne]
  obtain ⟨P,Q,t,b,k⟩ := h
  obtain ⟨x,y,e,rfl⟩ := affine P (fun F _ i => (k F i).1)
  have d := position (W := W) (e := e) (fun F _ i => (k F i).2)
  obtain ⟨u,v,c,h₁,h₂,h₃⟩ := coords t
  obtain ⟨U,V⟩ := heads ne h₁ h₃ h₂ _ c.cube
  have g := c.forward (inj p) rfl
  rw [← b,map_aff] at g
  obtain ⟨g₁,g₂⟩ := g.crossAff
  obtain ⟨Xh,Yh⟩ := project ne U V g₁ g₂
  exact derivative_bound d ne Xh Yh m e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
