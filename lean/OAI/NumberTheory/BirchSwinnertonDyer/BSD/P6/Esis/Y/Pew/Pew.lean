module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Double presentation of a cubic on local points

Charts t,e with e²=rhs(t) in the two projective patches.
For short Weierstrass equation, no choice of 2-torsion required.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Esis.Y.Pew

open BSD.Common BSD.Common.Cubic WeierstrassCurve

variable {R S : Type} [CommRing R] [CommRing S]
  (W : WeierstrassCurve R)

lemma short [W.IsShortNF] (i : R →+* S) : (W.map i).IsShortNF :=
  ⟨by simp,by simp [a₂_of_isShortNF],by simp⟩

def hat (t : R) := 1 + W.a₄*t^2 + W.a₆*t^3

def rhs (i : Bool) (t : R) : R :=
  if i then t * hat W t else t^3 + W.a₄*t + W.a₆

theorem map_rhs (i : Bool) (t : R) (f : R →+* S) :
    f (rhs W i t) = rhs (W.map f) i (f t) := by
  cases i <;> simp [rhs,hat]

lemma affine_eq [W.IsShortNF] (t e : R) :
    W.toAffine.Equation t e ↔ e^2 = rhs W false t := by
  simp [Affine.equation_iff,rhs,a₂_of_isShortNF]

variable {W} {p : Point W} {t u e g x y : R}

def South (p : Point W) (t e : R) : Prop := ∃ h, p = Point.affine t e h

def North (p : Point W) (t e : R) : Prop :=
  ∃ ξ, t = hat W t * ξ^2 ∧ e = hat W t * ξ ∧ p.proj.Coords ![ξ,1,t*ξ]

/-- The double chart expression, defined when the corresponding
projective patch applies. -/
def At (p : Point W) (i : Bool) (t e : R) : Prop :=
  if i then North p t e ∨ (∃ x y, South p x y ∧ t*x=1 ∧ e=t^2*y)
  else South p t e

lemma South.coords (h : South p t e) : p.proj.Coords ![t,e,1] := by
  obtain ⟨_,rfl⟩ := h
  exact Point.coords_affine ..

lemma South.unique (h : South p t e) (k : South p u g) : t = u ∧ e = g := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,hk⟩ := k
  exact Point.affine_eq_affine.mp hk

lemma South.map (h : South p t e) (f : R →+* S) :
    South (p.map f rfl) (f t) (f e) := by
  obtain ⟨_,rfl⟩ := h
  exact ⟨_,Point.map_affine ..⟩

lemma North.map (h : North p t e) (f : R →+* S) :
    North (p.map f rfl) (f t) (f e) := by
  obtain ⟨ξ,ht,he,h⟩ := h
  refine ⟨f ξ,?_,?_,?_⟩
  · simpa [hat] using congrArg f ht
  · simpa [hat] using congrArg f he
  · simpa [← Function.comp_def,Projective.comp_fin3] using h.map f

lemma At.map {i} (h : At p i t e) (f : R →+* S)
    {V} (hf : W.map f = V) : At (p.map f hf) i (f t) (f e) := by
  subst V
  cases i with
  | false => exact South.map h _
  | true =>
    simp only [At, ↓reduceIte] at h ⊢
    rcases h with h|⟨x,y,h,k,rfl⟩
    · exact .inl (h.map _)
    · exact .inr ⟨_,_,h.map _,by rw [← map_mul,k,map_one], by simp⟩

lemma At.meet (h : At p true t e) (k : South p x y) :
    t*x=1 ∧ e=t^2*y := by
  simp only [At, ↓reduceIte] at h
  rcases h with ⟨ξ,ht,rfl,h⟩|⟨_,_,h,a,b⟩
  · have a : ξ*y = x := by simpa using h.cross k.coords 0 1
    have b : 1 = t*ξ*y := by simpa using h.cross k.coords 1 2
    constructor
    · rw [← a,← mul_assoc,← b]
    · linear_combination (hat W t*ξ) * b - t*y*ht
  · obtain ⟨rfl,rfl⟩ := h.unique k
    exact ⟨a,b⟩

lemma North.unique (h : North p t e) (k : North p u g) : t=u ∧ e=g := by
  obtain ⟨ξ,a,rfl,h⟩ := h
  obtain ⟨ζ,b,rfl,k⟩ := k
  have : ξ=ζ := by simpa using h.cross k 0 1
  subst ζ
  have c : t*ξ = u*ξ := by simpa using h.cross k 2 1
  have tu : t=u := by
    unfold hat at a b
    linear_combination a-b + ξ*(W.a₄*(t+u)+W.a₆*(t^2+t*u+u^2))*c
  rw [tu]; trivial

lemma At.unique {i} (h : At p i t e) (k : At p i u g) : t=u ∧ e=g := by
  cases i with
  | false => exact South.unique h k
  | true =>
    by_cases r : ∃ x y, South p x y
    · obtain ⟨x,y,hxy⟩ := r
      obtain ⟨a,rfl⟩ := h.meet hxy
      obtain ⟨b,rfl⟩ := k.meet hxy
      have : t=u := by linear_combination u*a - t*b
      rw [this]; trivial
    · simp only [At, ↓reduceIte] at h k
      exact North.unique (h.resolve_right (by rintro ⟨_,_,v,-⟩; exact r ⟨_,_,v⟩))
        (k.resolve_right (by rintro ⟨_,_,v,-⟩; exact r ⟨_,_,v⟩))

lemma At.two (h : At p true t e) (u : IsUnit t) : ∃ x y, South p x y := by
  simp only [At, ↓reduceIte] at h
  rcases h with ⟨ξ,a,-,h⟩|⟨_,_,h,-⟩
  · apply p.inChart_iff.mp
    apply (h.inChart_iff 2).mpr
    refine u.mul ?_
    rw [a,IsUnit.mul_iff,sq,IsUnit.mul_iff] at u
    exact u.2.1
  · exact ⟨_,_,h⟩

lemma At.change {i} (h : At p i t e) (a : t*u=1) :
    At p (!i) u (u^2*e) := by
  cases i with
  | false =>
    simp only [Bool.not_false, At, ↓reduceIte]
    exact .inr ⟨t,e,h,by rw [mul_comm,a],rfl⟩
  | true =>
    obtain ⟨x,y,hxy⟩ := h.two (isUnit_iff_exists_inv.mpr ⟨_,a⟩)
    obtain ⟨b,rfl⟩ := h.meet hxy
    have : x=u := by linear_combination u*b-x*a
    subst x
    rw [← mul_assoc, ← mul_pow,mul_comm u,a,one_pow,one_mul]
    exact hxy

lemma At.point {q : Point W} {i} (h : At p i t e) (k : At q i t e) : p=q := by
  have sou {x y : R} (h : South p x y) (k : South q x y) : p=q :=
    Point.ext (h.coords.unique k.coords)
  cases i with
  | false => exact sou h k
  | true =>
    by_cases a : IsUnit t
    · obtain ⟨u,b⟩ := isUnit_iff_exists_inv.mp a
      exact sou (h.change b) (k.change b)
    · simp only [At, ↓reduceIte] at h k
      obtain ⟨ξ,hξ,rfl,cp⟩ := h.resolve_right
        (by rintro ⟨_,_,_,b,_⟩; exact a (isUnit_iff_exists_inv.mpr ⟨_,b⟩))
      obtain ⟨ζ,-,b,k⟩ := k.resolve_right
        (by rintro ⟨_,_,_,b,_⟩; exact a (isUnit_iff_exists_inv.mpr ⟨_,b⟩))
      have u : IsUnit (hat W t) := by
        refine isUnit_iff_exists_inv.mpr ⟨1-(W.a₄*t+W.a₆*t^2)*ξ^2,?_⟩
        unfold hat at *
        linear_combination (W.a₄*t+W.a₆*t^2)*hξ
      rw [u.mul_left_cancel b] at cp
      exact Point.ext (cp.unique k)

lemma step (a : t*x=1) : rhs W true t = t^4 * rhs W false x := by
  simp [rhs,hat]
  linear_combination -(t*(1+t*x+t^2*x^2)+W.a₄*t^3)*a

variable [W.IsShortNF]

lemma South.square (h : South p t e) : e^2 = rhs W false t :=
  (affine_eq ..).mp h.choose

lemma At.square {i} (h : At p i t e) : e^2 = rhs W i t := by
  cases i with
  | false => exact South.square h
  | true =>
    simp only [At, ↓reduceIte] at h
    rcases h with ⟨ξ,hξ,rfl,-⟩|⟨x,y,h,a,rfl⟩
    · change _ = t*hat W t
      linear_combination -hat W t*hξ
    · rw [step a, ← h.square]
      ring

lemma proj_eq (v : Fin 3 → R) :
    W.toProjective.Equation v ↔ (v 1^2-W.a₄*v 0*v 2-W.a₆*v 2^2)*v 2 = v 0^3 := by
  simp [Projective.equation_iff,a₂_of_isShortNF]
  constructor <;> intro h <;> linear_combination h

variable [IsLocalRing R]

omit [W.IsShortNF] in
private lemma hat_unit (a : ¬ IsUnit t) : IsUnit (hat W t) := by
  apply (IsLocalRing.isUnit_or_isUnit_of_add_one
    (show hat W t + (-(W.a₄*t+W.a₆*t^2))*t = 1 by unfold hat; ring)).resolve_right
  exact fun b => a (IsUnit.mul_iff.mp b).2

theorem make {i} (k : e^2 = rhs W i t) : ∃ p : Point W, At p i t e := by
  have mk {x y} (k : y^2 = rhs W false x) : ∃ p : Point W, At p false x y :=
    ⟨_,(show South _ _ _ from ⟨(affine_eq ..).mpr k,rfl⟩)⟩
  cases i with
  | false => exact mk k
  | true =>
    by_cases a : IsUnit t
    · obtain ⟨x,hx⟩ := isUnit_iff_exists_inv.mp a
      obtain ⟨y,rfl⟩ := (a.pow 2).dvd (a := e)
      rw [step hx,mul_pow, ← pow_mul] at k
      obtain ⟨p,h⟩ := mk ((a.pow 4).mul_left_cancel k)
      exact ⟨p,h.change (by rw [mul_comm,hx])⟩
    · have u : IsUnit (hat W t) := hat_unit a
      obtain ⟨ξ,rfl⟩ := u.dvd (a := e)
      have b : t=hat W t*ξ^2 := by
        apply u.mul_left_cancel
        change _ = t*hat W t at k
        linear_combination -k
      have eq : W.toProjective.Equation ![ξ,1,t*ξ] := by
        rw [proj_eq]
        simp
        unfold hat at b
        linear_combination ξ*b
      refine ⟨Point.mkCoords _ (Point.span_top _ 1 rfl) eq,?_⟩
      simp only [At, ↓reduceIte]
      exact .inl ⟨ξ,b,rfl,PS.Point.coords_mkPts _ (Point.span_top _ 1 rfl)⟩

theorem cover (p : Point W) : ∃ i t e, At p i t e := by
  by_cases a : p.proj.InChart 2
  · obtain ⟨t,e,h⟩ := p.inChart_iff.mp a
    exact ⟨false,t,e,h⟩
  obtain ⟨i,h⟩ := p.proj.exists_inChart
  let z := h.normed 2
  have nz : ¬ IsUnit z := (h.coords.inChart_iff 2).not.mp a
  have eq := (proj_eq _).mp (Point.valid_of_coords h.coords)
  have i1 : i = 1 := by
    fin_cases i
    · have : IsUnit (h.normed 0 ^ 3) := by rw [show h.normed 0 = 1 from h.self]; simp
      rw [← eq] at this
      exact (nz (IsUnit.mul_iff.mp this).2).elim
    · rfl
    · exact (a h).elim
  subst i
  let ξ := h.normed 0
  let d := 1-W.a₄*ξ*z-W.a₆*z^2
  rw [h.self,one_pow] at eq
  change d*z = ξ^3 at eq
  have u : IsUnit d := (IsLocalRing.isUnit_or_isUnit_of_add_one
    (show d+(W.a₄*ξ+W.a₆*z)*z=1 by dsimp [d]; ring)).resolve_right
      fun b => nz (IsUnit.mul_iff.mp b).2
  obtain ⟨t,ht⟩ := u.dvd (a := ξ^2)
  have c : z=t*ξ := by
    apply u.mul_left_cancel
    linear_combination eq + ξ*ht
  refine ⟨true,t,hat W t*ξ,?_⟩
  simp only [At, ↓reduceIte]
  refine .inl ⟨ξ,?_,rfl,?_⟩
  · unfold d at ht; rw [c] at ht
    unfold hat
    linear_combination -ht
  · rw [← c,← h.self, Projective.fin3_def]
    exact h.coords

end BSD.P6.Esis.Y.Pew

namespace BSD.P6.Esis.Y.Pew

open BSD.Common BSD.Common.Cubic

variable {R S : Type} [CommRing R] [CommRing S]
 {W : WeierstrassCurve R} {p : Point W}

def row (i : Bool) (t : R) (j : Bool) := if i = j then (1 : R) else t

@[simp] lemma row_self (i : Bool) (t : R) : row i t i = 1 := by simp [row]
@[simp] lemma row_other (i : Bool) (t : R) : row i t (!i) = t := by cases i <;> rfl

lemma row_flip {q : PS.Point Bool R} {i : Bool} {t u : R}
    (h : q.Coords (row i t)) (a : t*u=1) : q.Coords (row (!i) u) := by
  have b : q.InChart (!i) := (h.inChart_iff _).mpr (by
    rw [row_other]; exact isUnit_iff_exists_inv.mpr ⟨_,a⟩)
  refine (b.coords_iff _ (row_self ..)).mpr ?_
  ext j
  have c := h.cross b.coords j (!i)
  rw [row_other,b.self] at c
  by_cases d : j = i
  · subst j; rw [row_self] at c
    rw [show row (!i) u i = u by cases i <;> rfl]
    linear_combination -(u*c + b.normed i * a)
  · have : j=(!i) := by cases i <;> cases j <;> simp_all
    rw [this,row_self,b.self]

variable [W.IsShortNF] [IsLocalRing R]

private theorem exists_ray (p : Point W) :
    ∃ q : PS.Point Bool R, ∀ {i t e}, At p i t e → q.Coords (row i t) := by
  obtain ⟨i,t,e,h⟩ := cover p
  have span : Ideal.span (Set.range (row i t)) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨_,row_self ..⟩)
  refine ⟨PS.Point.mkPts _ span, ?_⟩
  intro j u f k
  have ht := PS.Point.coords_mkPts _ span
  cases i <;> cases j
  · rw [← (h.unique k).1]; exact ht
  · exact row_flip ht ((mul_comm ..).trans (k.meet h).1)
  · exact row_flip ht (h.meet k).1
  · rw [← (h.unique k).1]; exact ht

/-- The line projection. -/
@[no_expose] def ray (p : Point W) : PS.Point Bool R := (exists_ray p).choose

lemma At.coords {i t e} (h : At p i t e) : (ray p).Coords (row i t) :=
  (exists_ray p).choose_spec h

lemma At.inChart {i t e} (h : At p i t e) : (ray p).InChart i :=
  (h.coords.inChart_iff i).mpr (by simp)

lemma ray_map [IsLocalRing S] (p : Point W) (f : R →+* S)
    {V : WeierstrassCurve S} [V.IsShortNF] (a : W.map f = V) :
    ray (p.map f a) = (ray p).map f := by
  obtain ⟨i,t,e,h⟩ := cover p
  refine (h.map f a).coords.unique ?_
  convert h.coords.map f using 1
  ext; simp [row,apply_ite f]

lemma exists_at {i} (k : (ray p).InChart i) : ∃ t e, At p i t e := by
  obtain ⟨j,t,e,h⟩ := cover p
  by_cases a : i=j
  · subst j; exact ⟨_,_,h⟩
  have b : i=(!j) := by cases i <;> cases j <;> simp_all
  subst i
  rw [h.coords.inChart_iff, row_other] at k
  obtain ⟨u,c⟩ := isUnit_iff_exists_inv.mp k
  exact ⟨_,_,h.change c⟩

end BSD.P6.Esis.Y.Pew

end OAI.NumberTheory.BirchSwinnertonDyer
