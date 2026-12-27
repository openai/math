module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Zoom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ample

/-!
# Picard of the projective line and power endomorphism
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open CategoryTheory AlgebraicGeometry Common Land

namespace ruler

section

open LineBundle

variable (k : Type) [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
theorem coord_ne (i : Bool) : PS.coord k i ≠ 0 := by
  have h := PLine.order_center (K := k) i
  intro hn
  rw [hn, Section.order_zero] at h
  exact absurd h (by decide)

theorem deg_one : (PS.hyperplane k Bool).degree = 1 := by
  classical
  have e : (PS.coord k false).zeros = Finsupp.single (PLine.std true 0) 1 := by
    ext x
    have h := Section.order_eq_zeros (coord_ne k false) x
    by_cases hx : x = PLine.std true 0
    · subst x
      erw [PLine.order_center false] at h
      simpa using h.symm
    · rw [PLine.order_else _ hx] at h
      simpa [hx] using h.symm
  simp [Section.degree_eq_zeroCount (coord_ne k false), Section.zeroCount, e]

omit [IsAlgClosed k] in
theorem grew (n : ℕ) :
    Module.finrank k ((PS.hyperplane k Bool)^n).Section <
    Module.finrank k ((PS.hyperplane k Bool)^(n+1)).Section := by
  let f : ((PS.hyperplane k Bool)^n).Section →ₗ[k] ((PS.hyperplane k Bool)^(n+1)).Section :=
    Section.mulLinear.flip (PS.coord k false)
  have hf : Function.Injective f :=
    (injective_iff_map_eq_zero _).mpr fun s h =>
      ((Section.mul_eq_zero s _).mp h).resolve_right (coord_ne k false)
  have hnf : ¬Function.Surjective f := by
    intro h
    obtain ⟨s,hs⟩ := h ((PS.coord k true).pow (n+1))
    let x : (PS k Bool).pts k := PLine.std true 0
    have hx : (PS.coord k true).order x = 0 := by
      rw [Section.order_eq_zero, ← Section.spansAt_field, PS.spansAt]
      exact PLine.inChart true (0 : k)
    change s.mul _ = _ at hs
    have e : (s.mul (PS.coord k false)).order x = ((PS.coord k true).pow (n+1)).order x :=
      congrArg (fun t => Section.order t x) hs
    have hc : (PS.coord k false).order x = 1 := PLine.order_center false
    rw [Section.order_mul, hc, Section.order_pow, hx] at e
    simp at e
  exact lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hf) fun e =>
    hnf ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp hf)

/-- Growth from two coordinates gives genus zero. -/
theorem genus_zero : (PS k Bool).genus = 0 := by
  have h (n : ℕ) : n+1 ≤ Module.finrank k ((PS.hyperplane k Bool)^n).Section := by
    induction n with
    | zero => rw [LineBundle.pow_zero, finrank_one]
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (grew ..))
  let n := 2 * (PS k Bool).genus
  have hn := h n
  have hd : ((PS.hyperplane k Bool)^n).degree = n := by
    rw [degree_pow, deg_one, mul_one]
  have he := finrank_large (L := (PS.hyperplane k Bool)^n) (by rw [hd]; omega)
  omega

omit [IsAlgClosed k] in
def picDeg : (PS k Bool).Pics →+ ℤ where
  toFun := Quotient.lift LineBundle.degree (fun _ _ h => h.some.degree_eq)
  map_zero' := degree_one
  map_add' c d := by
    induction c using Sch.Pics.induction
    induction d using Sch.Pics.induction
    exact degree_mul _ _

theorem picDeg_injective : Function.Injective (picDeg k) := by
  rw [injective_iff_map_eq_zero]
  intro c
  induction c using Sch.Pics.induction with
  | _ L =>
    intro h
    change L.degree = 0 at h
    have hl := finrank_lower L
    rw [genus_zero] at hl
    have : Nontrivial L.Section :=
      Module.finrank_pos_iff.mp (show 0 < Module.finrank k L.Section by omega)
    obtain ⟨s,hs⟩ := exists_ne (0 : L.Section)
    exact (s.frame_of_degree_zero hs h).trivialize.cl

theorem line_bijective :
    Function.Bijective (fun n : ℤ => n • (PS.hyperplane k Bool).cl) := by
  have h (n : ℤ) : picDeg k (n • (PS.hyperplane k Bool).cl) = n := by
    rw [map_zsmul, show picDeg k (PS.hyperplane k Bool).cl = 1 from deg_one k]
    simp
  exact ⟨Function.LeftInverse.injective h, fun c => ⟨_, picDeg_injective k (h _)⟩⟩

theorem line_cover (n : ℕ) (hn : 0 < n) (φ : PS k Bool ⟶ PS k Bool)
    (h : φ.pullCls (PS.hyperplane k Bool).cl = n • (PS.hyperplane k Bool).cl) :
    0 < φ.curveDegree := by
  have e := congrArg (picDeg k) h
  rw [map_nsmul] at e
  change ((PS.hyperplane k Bool).pull φ).degree = n • (PS.hyperplane k Bool).degree at e
  rw [degree_pull, deg_one, mul_one, nsmul_eq_mul, mul_one] at e
  omega

end

open LineBundle

theorem exists_power (n : ℕ) (hn : 0 < n) :
    ∃ φ : PS ℤ Bool ⟶ PS ℤ Bool,
      φ.pullCls (PS.hyperplane ℤ Bool).cl = n • (PS.hyperplane ℤ Bool).cl := by
  have h : Generated (fun i : Bool => (PS.coord ℤ i).pow n) := by
    refine Generated.of_field _ ?_
    intro k _ f x
    obtain ⟨i,hi⟩ := PS.Point.exists_inChart x
    refine ⟨i,?_⟩
    rw [← Section.mem_basicOpen_field, Section.basicOpen_pow_pos _ _ hn,
      Section.mem_basicOpen_field, ← Section.spansAt_field, PS.spansAt]
    exact hi
  exact ⟨h.toPS, h.iso.cl.trans (cl_pow _ _)⟩

def realize (φ : PS ℤ Bool ⟶ PS ℤ Bool) : ruler ⟶ ruler :=
  arrow φ.scheme.left

theorem realize_at {k : Type} [Field k] [Countable k]
    (φ : PS ℤ Bool ⟶ PS ℤ Bool) (u : PS.Point Bool k) :
    target u ≫ realize φ = target ((φ.bc (Int.castRingHom k)).onPts k u) := by
  apply arrow_ext
  rw [comp_scm, target_scm, realize, arrow_scm, target_scm]
  exact (Sch.probe_app (f := Int.castRingHom k) φ u).symm

theorem realized (n : ℕ) (hn : 0 < n) (φ : PS ℤ Bool ⟶ PS ℤ Bool)
    (h : φ.pullCls (PS.hyperplane ℤ Bool).cl = n • (PS.hyperplane ℤ Bool).cl)
    (x : ruler.Pt) :
    (∃ y, realize φ y = x) ∧ {y | realize φ y = x}.Finite := by
  obtain ⟨c,x⟩ := x
  let k := Ω c
  let i := Int.castRingHom k
  let ψ : PS k Bool ⟶ PS k Bool := φ.bc i
  have hd : 0 < ψ.curveDegree := by
    apply line_cover k n hn
    have e := congrArg ((PS ℤ Bool).bcCls i) h
    rw [Sch.bcCls_pullCls, map_nsmul] at e
    exact e
  obtain ⟨u,rfl⟩ := target_bijective.2 x
  constructor
  · obtain ⟨v,hv⟩ := ψ.curve_surjective hd u
    subst u
    exact ⟨⟨c,target v⟩, congrArg (Pt.mk c) (realize_at φ v)⟩
  · refine ((ψ.finite_fiber hd u).image (fun v => (⟨c,target v⟩ : ruler.Pt))).subset ?_
    rintro ⟨d,y⟩ (e : Pt.mk d (y ≫ realize φ) = _)
    obtain rfl : d = c := congrArg Pt.color e
    obtain ⟨v,rfl⟩ := target_bijective.2 y
    rw [realize_at] at e
    exact ⟨v,target_bijective.1 (by injection e),rfl⟩

theorem realize_absolute (φ : PS ℤ Bool ⟶ PS ℤ Bool) :
    (realize φ).absolute ≫ focus = focus ≫ φ := by
  apply Sch.hom_ext
  intro S _ i x
  obtain rfl : i = Int.castRingHom S := Subsingleton.elim _ _
  change zoom (x ≫ (realize φ).scm) = φ.app (Int.castRingHom S) (zoom x)
  apply zoom.symm.injective
  rw [Equiv.symm_apply_apply, realize, arrow_scm]
  change _ = (PS ℤ Bool).probe _
  rw [Sch.probe_app]
  exact congrArg (· ≫ _) (zoom.symm_apply_apply x).symm

theorem powered (n : ℕ) (hn : 0 < n) :
    ∃ f : ruler ⟶ ruler, FinMap f ∧ Function.Surjective f ∧ f.pic horizon = n • horizon := by
  obtain ⟨φ,h⟩ := exists_power n hn
  have hr := realized n hn φ h
  have hp : Proper (realize φ) :=
    Proper.of_comp (by rw [comp_endpt]; exact proper) proper.sepMap
  refine ⟨realize φ, FinMap.ofProper hp (fun x => (hr x).2), fun x => (hr x).1, ?_⟩
  rw [Arrow.pic, horizon, Sch.pullCls_pullCls, realize_absolute, ← Sch.pullCls_pullCls,
    h, map_nsmul]

end ruler

theorem pullCls_bijective {R : Type} [CommRing R] {X Y : Sch R} (φ : X ⟶ Y) [IsIso φ] :
    Function.Bijective φ.pullCls :=
  (show Y.Pics ≃ X.Pics from
    ⟨φ.pullCls,(inv φ).pullCls,fun x => by simp, fun x => by simp⟩).bijective

namespace IsRuler

variable {X Y : Land}

/-- Power operation on the relative projective line. -/
public theorem powered {f : X ⟶ Y} {z : X ⟶ ruler} (h : IsRuler f z) (n : ℕ) (hn : 0 < n) :
    ∃ k : X ⟶ X, FinMap k ∧ Function.Surjective k ∧ k ≫ f = f ∧
      k.pic (z.pic ruler.horizon) = n • z.pic ruler.horizon := by
  obtain ⟨j,hj,sj,cj⟩ := ruler.powered n hn
  let k := h.lift f (z ≫ j)
  have e : k ≫ f = f := h.lift_base ..
  have w : k ≫ z = z ≫ j := h.lift_coord ..
  have hp : PB z k j z := PB.of_bot (by rw [e, comp_endpt]; exact h.pb) w.symm h.pb
  exact ⟨k, hj.bc hp, fun x => (hp.mem_range x).mpr (sj _), e,
    by rw [pic_pic, w, ← pic_pic, cj, map_nsmul]⟩

/-- Over an algebraically closed field, the horizon gives a basis of Pic. -/
public theorem pic_bijective {k : Type} [Field k] [IsAlgClosed k] [Countable k]
    {f : X ⟶ spec k} {z : X ⟶ ruler} (h : IsRuler f z) :
    Function.Bijective (fun n : ℤ => n • z.pic ruler.horizon) := by
  have := h.zoom_iso
  have h' := f.viewPic.symm.bijective.comp
    ((pullCls_bijective (f.zoom z)).comp (ruler.line_bijective k))
  unfold Function.comp at h'
  simp only [map_zsmul, ← ruler.view_horizon, AddEquiv.symm_apply_apply] at h'
  exact h'

end IsRuler

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
