module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Differential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ChartTopology

/-!
# Topology of the coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

open Common Common.Cubic

open Comparator.Elliptic.Y WeierstrassCurve Filter Topology Plane
open scoped Analytic

section

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]
variable (V : WeierstrassCurve R) [V.IsElliptic] {f : R →+* S}

/-- The `Y=1` chart. -/
abbrev atInf : (grp V).space.AffChart := xz.chart V

def ct : (atInf V).S := -(xz.x V)
def czInf : (atInf V).S := xz.y V

theorem inf_zero : (atInf V).contains (0 : (grp V).pt f) :=
  (xz_iff _).mpr ⟨_,_,on_zero⟩

theorem on_inf {P : (grp V).pt f} (h : (atInf V).contains P) :
    On P (- (atInf V).coord (ct V) P) ((atInf V).coord (czInf V) P) := by
  rw [(atInf V).coord_of_contains h, (atInf V).coord_of_contains h, ct, map_neg, neg_neg]
  exact xz.coords_lift V h

variable {g : R →+* K}

theorem inf_coord {P : (grp V).pt g} (h : (atInf V).contains P) :
    (atInf V).coord (ct V) P = t P ∧
    (atInf V).coord (czInf V) P = (y P)⁻¹ ∧ (P = 0 ∨ y P ≠ 0) := by
  have c := on_inf V h
  rcases aff_or_zero V _ P with ⟨a,b,e,rfl⟩|rfl
  · obtain ⟨r,s⟩ := c.crossAff
    rw [t, x_aff, y_aff]
    have hb : b ≠ 0 := by rintro rfl; simp at s
    refine ⟨?_, ?_, .inr hb⟩
    · rw [eq_div_iff hb]
      linear_combination -b*r + a*s
    · rw [← one_div, eq_div_iff hb, mul_comm, ← s]
  · obtain ⟨r,s⟩ := c.eq on_zero
    rw [neg_eq_zero] at r
    simp only [r, s, t_zero, y_zero]
    simp

abbrev atAff : (grp V).space.AffChart := xy.chart V

theorem mem_aff {P : (grp V).pt g} (h : P ≠ 0) : (atAff V).contains P :=
  (xy_iff _).mpr ((aff_or_zero ..).resolve_right h)

theorem aff_coord {P : (grp V).pt g} (h : (atAff V).contains P) :
    (atAff V).coord (xy.x V) P = x P ∧
    (atAff V).coord (xy.y V) P = y P := by
  obtain ⟨_,_,e,rfl⟩ := (xy_iff _).mp h
  rw [(atAff V).coord_of_contains h, (atAff V).coord_of_contains h, x_aff, y_aff]
  exact xy.lift_xy V h (Point.coords_affine _ _ e)

theorem dlie_inf (v : ((grp V).bc f).Lie) :
    (atInf V).dlieAt (inf_zero V) (ct V) v = dt (V.map f) v ∧
    (atInf V).dlieAt (inf_zero V) (czInf V) v = 0 := by
  have c := on_dt (V.map f) v
  have h : (atInf V).contains (f := (algebraMap S (DualNumber S)).comp f) v.val :=
    (xz_iff _).mpr ⟨_,_,c⟩
  obtain ⟨r,s⟩ := (on_inf V h).eq c
  rw [(atInf V).dlieAt_apply, (atInf V).dlieAt_apply, s, neg_eq_iff_eq_neg.mp r]
  simp [ε]

end

variable {R K : Type} [CommRing R] [NontriviallyNormedField K]
variable {V : WeierstrassCurve R} [V.IsElliptic] {f : R →+* K}
variable {P : (grp V).pt f}

theorem continuousAt_x (h : P ≠ 0) :
    ContinuousAt (fun Q : (grp V).pt f => x Q) P := by
  apply ((atAff V).continuousAt_coord (mem_aff V h) (xy.x V)).congr
  exact ((atAff V).eventually_contains (mem_aff V h)).mono fun _ hq => (aff_coord V hq).1

theorem continuousAt_y (h : P ≠ 0) :
    ContinuousAt (fun Q : (grp V).pt f => y Q) P := by
  apply ((atAff V).continuousAt_coord (mem_aff V h) (xy.y V)).congr
  exact ((atAff V).eventually_contains (mem_aff V h)).mono fun _ hq => (aff_coord V hq).2

theorem eventually_y_ne : ∀ᶠ P : (grp V).pt f in 𝓝 0, P = 0 ∨ y P ≠ 0 :=
  ((atInf V).eventually_contains (inf_zero V)).mono fun _ h => (inf_coord V h).2.2

theorem continuousAt_t :
    ContinuousAt (fun Q : (grp V).pt f => t Q) 0 := by
  apply ((atInf V).continuousAt_coord (inf_zero V) (ct V)).congr
  exact ((atInf V).eventually_contains (inf_zero V)).mono fun _ h => (inf_coord V h).1

theorem continuousAt_inv_y :
    ContinuousAt (fun Q : (grp V).pt f => (y Q)⁻¹) 0 := by
  apply ((atInf V).continuousAt_coord (inf_zero V) (czInf V)).congr
  exact ((atInf V).eventually_contains (inf_zero V)).mono fun _ h => (inf_coord V h).2.1

/-- Unit near infinity in the principal part expansions for x and y. -/
def brim (P : (grp V).pt f) := Point.factor (V.map f) (-t P) (y P)⁻¹

theorem continuousAt_brim : ContinuousAt brim (0 : (grp V).pt f) := by
  have t₀ := continuousAt_t (V := V) (f := f)
  have z₀ := continuousAt_inv_y (V := V) (f := f)
  unfold brim Point.factor
  fun_prop

theorem brim_zero : brim (0 : (grp V).pt f) = 1 := by simp [brim, Point.factor]

theorem principal : ∀ᶠ P : (grp V).pt f in 𝓝 0, P ≠ 0 →
    t P ^ 2 * x P = brim P ∧ t P ^ 3 * y P = -brim P := by
  filter_upwards [(atInf V).eventually_contains (inf_zero V)] with P h hp
  have c := on_inf V h
  rw [(inf_coord V h).1, (inf_coord V h).2.1] at c
  have e : (y P)⁻¹ * brim P = (-t P)^3 := c.cube
  have ne := (inf_coord V h).2.2.resolve_left hp
  field_simp at e
  have j : t P * y P = -x P := div_mul_cancel₀ _ ne
  constructor
  · linear_combination -e + t P^2 * j
  · linear_combination e

theorem continuousAt_inv_x :
    ContinuousAt (fun Q : (grp V).pt f => (x Q)⁻¹) 0 := by
  have h : brim (0 : (grp V).pt f) ≠ 0 := by rw [brim_zero]; exact one_ne_zero
  apply ((continuousAt_t.pow 2).div continuousAt_brim h).congr
  filter_upwards [principal, continuousAt_brim.eventually_ne h] with P hP ne
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  have e := (hP hp).1
  have hx := right_ne_zero_of_mul (e.symm ▸ ne)
  change t P^2 / brim P = _
  rw [← one_div, div_eq_div_iff ne hx, e, one_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
