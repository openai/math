module

public import OAI.NumberTheory.BSD.Base
public import OAI.NumberTheory.ShaFiniteness.Green.Base
public import OAI.NumberTheory.BSD.C15.PK.Basic
import OAI.NumberTheory.ShaFiniteness.Green.Defined

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C15.PK

open RankCircuits.EC

namespace Weier

variable {E : Geo}

theorem value_mem (P : ShaFiniteness.Algebraic E) : E.T.x P ∈ ShaFiniteness.alg ∧ E.T.y P ∈ ShaFiniteness.alg :=
  ShaFiniteness.mem_defined.mp P.property

/-- x or y-coordinate in the affine chart (with zero default at infinity). -/
def value : Weier → (P : ShaFiniteness.Algebraic E) → Kalg
  | .X, P => ⟨E.T.x P, (value_mem P).1⟩
  | .Y, P => ⟨E.T.y P, (value_mem P).2⟩

open Classical in
/-- Coordinate value, including the common point at infinity. -/
def coord (c : Weier) (P : ShaFiniteness.Algebraic E) : Option Kalg :=
  if P = 0 then none else some (c.value P)

theorem coord_some (c : Weier) {P : ShaFiniteness.Algebraic E} (hp : P ≠ 0) :
    c.coord P = some (c.value P) := ite_eq_right hp

@[simp] theorem coord_zero (c : Weier) : c.coord (0 : ShaFiniteness.Algebraic E) = none :=
  ite_eq_left rfl

@[simp] theorem coord_eq_none (c : Weier) {P : ShaFiniteness.Algebraic E} :
    c.coord P = none ↔ P = 0 := by
  simp [coord]

@[simp] theorem value_X_coe (P : ShaFiniteness.Algebraic E) :
    (X.value P : ℂ) = E.T.x P := rfl

@[simp] theorem value_Y_coe (P : ShaFiniteness.Algebraic E) :
    (Y.value P : ℂ) = E.T.y P := rfl

@[simp] theorem value_X_neg (P : ShaFiniteness.Algebraic E) : X.value (-P) = X.value P := by
  ext; simp

@[simp] theorem value_Y_neg (P : ShaFiniteness.Algebraic E) : Y.value (-P) = -Y.value P := by
  ext; simp

@[simp] theorem coord_X_neg (P : ShaFiniteness.Algebraic E) : X.coord (-P) = X.coord P := by
  by_cases h : P = 0
  · subst P; simp
  have h' : -P ≠ 0 := neg_eq_zero.not.mpr h
  rw [coord_some _ h', coord_some _ h, value_X_neg]

/-- The two branches over x are related by the short Weierstrass equation. -/
theorem value_eqn {P : ShaFiniteness.Algebraic E} (hp : P ≠ 0) :
    Y.value P ^ 2 = X.value P ^ 3 + E.a * X.value P + E.b := by
  have h : (P : Pt) ≠ 0 := fun e => hp (Subtype.ext e)
  apply Subtype.ext
  simpa [On] using E.on h

/-- Finite-place tests supply rationality of each coordinate.
This gives the rational point on the curve being treated. -/
theorem coordRat {P : ShaFiniteness.Algebraic E}
    (h : ∀ c : Weier, ∀ α, c.coord P = some α → ∃ r : ℚ, (r : Kalg) = α) :
    (P : Pt) ∈ ShaFiniteness.Defined E ⊥ := by
  by_cases hP : P = 0
  · subst P; exact (ShaFiniteness.Defined E ⊥).zero_mem
  have H (c : Weier) : (c.value P : ℂ) ∈ (⊥ : ShaFiniteness.Amb) := by
    obtain ⟨r, hr⟩ := h c _ (c.coord_some hP)
    rw [← hr]
    norm_cast
    exact (⊥ : ShaFiniteness.Amb).algebraMap_mem r
  exact ShaFiniteness.mem_defined.mpr ⟨H X,H Y⟩

/-- Surjectivity onto projective x-coordinates. -/
theorem coord_X_surj (E : Geo) :
    Function.Surjective (fun P : ShaFiniteness.Algebraic E => X.coord P) := by
  rintro (_ | a)
  · exact ⟨0, coord_zero X⟩
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (a^3 + E.a * a + E.b) (n := 2) (by decide)
  have eq : (b : ℂ)^2 = (a : ℂ)^3 + E.T.A * (a : ℂ) + E.T.B := by
    simpa [E.fits.A,E.fits.B] using congrArg (fun z : Kalg => (z : ℂ)) hb
  obtain ⟨p,hp,hx,hy⟩ := E.T.xy_surj eq
  let P : ShaFiniteness.Algebraic E := ⟨p,ShaFiniteness.mem_defined.mpr <| by rw [hx,hy]; exact ⟨a.property,b.property⟩⟩
  have hP : P ≠ 0 := fun e => hp (congrArg Subtype.val e)
  exact ⟨P, (coord_some X hP).trans (congrArg some (Subtype.ext hx))⟩

end Weier

section Identities

open Weier

variable {W A : Type*} [AddCommMonoid W] [CommRing A] {S : Sections W A} {E : Geo}
  {d : W}

section
variable {k : Type*} [CommSemiring k] [Algebra k A]

theorem Sections.Pair.evalPencil_of_const {p : Fin 2 → A} (hp : S.Pair d p)
    {o : Option k} (ho : ∀ a, o = some a → S.Sec 0 (algebraMap k A a)) :
    S.Sec d (evalPencil o p) := by
  cases o with
  | none => exact hp 0
  | some a =>
    rw [evalPencil_some, Algebra.smul_def]
    exact (hp 1).sub ((hp 0).const_mul (ho a rfl))

/-- Transfer of an affine or infinite coordinate test across a bracket,
before cancelling the extra pencil. -/
theorem Test.Kill.transfer_evalPencil {p q : Fin 2 → A} {a b : W}
    {T : Test S} {u v : ℚ} {o : Option k}
    (he : T.Kill a (evalPencil o p) u)
    (hb : T.Kill (a+b) (bracket p q) v) (hq : S.Pair b q)
    (ho : ∀ α, o = some α → S.Sec 0 (algebraMap k A α))
    (i : Fin 2) :
    T.Kill (a+b) (p i * evalPencil o q) (u+v) := by
  have h := he.mul (hq i)
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · cases o with
    | none =>
      exact h.mono (le_add_of_nonneg_right hb.pos.le)
    | some α =>
      exact (h.add hb).congr rfl (by simp only [evalPencil_some, Algebra.smul_def, bracket]; ring)

  · cases o with
    | none =>
      exact (h.sub hb).congr rfl (by simp only [evalPencil_none, bracket]; ring)
    | some α =>
      exact (h.add (hb.const_mul (ho α rfl))).congr rfl
        (by simp only [evalPencil_some, Algebra.smul_def, bracket]; ring)

end

variable [Algebra Kalg A]

/-- Divisibility identity at a candidate point. Used whenever the section
predicates include algebraic constants (e.g., generically). -/
theorem y_tests_prod (P : ShaFiniteness.Algebraic E)
    {x y : Fin 2 → A} (hx : S.Pair (2 • d) x)
    (hy₀ : y 0 ^ 2 = x 0 ^ 3)
    (hy₁ : y 1 ^ 2 = x 1 ^ 3 + E.a * x 1 * x 0 ^ 2 + E.b * x 0 ^ 3)
    (hc : ∀ α, S.Sec 0 (algebraMap Kalg A α)) :
    ∃ g, S.Sec (4 • d) g ∧
      evalPencil (Y.coord P) y * evalPencil (Y.coord (-P)) y =
      evalPencil (X.coord P) x * g := by
  have h44 : (2:ℕ) • (2 • d) = 4 • d := by rw [← mul_smul]; rfl
  by_cases hP : P = 0
  · subst P
    refine ⟨_,((hx 0).pow 2).congr h44 rfl,?_⟩
    simp only [neg_zero, coord_zero, evalPencil_none, ← pow_two, hy₀]
    ring
  let ι := algebraMap Kalg A
  let α := ι (X.value P)
  let β := ι (Y.value P)
  let v := α * x 0
  have hv : S.Sec (2 • d) v := (hx 0).const_mul (hc _)

  have hv2 := ((hx 1).mul hv).congr (two_smul ℕ _).symm rfl
  have hv3 := ((hx 0).pow 2).const_mul (S.intCast E.a)
  refine ⟨_,(((((hx 1).pow 2).add hv2).add (hv.pow 2)).add hv3).congr h44 rfl,?_⟩
  have heq : β^2 = α^3 + E.a * α + E.b := by
    simpa only [map_add, map_mul, map_pow, map_intCast] using congrArg ι (value_eqn hP)
  rw [coord_some _ hP, coord_some _ (neg_eq_zero.not.mpr hP), coord_some _ hP,
    evalPencil_some, evalPencil_some, evalPencil_some, value_Y_neg, neg_smul, sub_neg_eq_add]
  simp only [Algebra.smul_def]
  change (y 1 - β*y 0)*(y 1 + β*y 0) = (x 1 - α*x 0) * _
  calc
    _ = y 1 ^ 2 - β ^ 2 * y 0 ^ 2 := by ring
    _ = _ := by rw [hy₀,hy₁,heq]; dsimp only [v]; ring

end Identities

section Prefix

/-! To transfer support from a product of factors, pick off one factor at the first vanishing
prefix. This avoids repeated changes of width in the application. -/

open Weier

variable {W A : Type*} [AddCommMonoid W] [CommRing A] {S : Sections W A} {d : W}
  {T : Test S} {e : ℚ}

/-- First vanishing prefix among powers. -/
theorem Test.Kill.pick_pow {s : A} {r : ℚ}
    (h : T.Kill d s r) (he : 0 < e) (hne : ¬ T.Kill 0 1 e) :
    ∃ i : ℕ, (i : ℚ) * e < r ∧ ¬ T.Kill (i • d) (s^i) e ∧
      T.Kill (i • d + d) (s^i * s) e := by
  classical
  let p (n : ℕ) := T.Kill (n • d) (s^n) e
  have all (n : ℕ) (hn : r ≤ n * e) : p n := (h.mono hn).pow
  have ex : ∃ n, p n := ⟨_, all _ <| (div_le_iff₀ he).mp (Nat.le_ceil (r/e))⟩
  match hi : Nat.find ex with
  | 0 =>
    have hx := Nat.find_spec ex
    simp only [hi,p,zero_smul,pow_zero] at hx
    contradiction
  | i+1 =>
    have hni := Nat.find_min ex (show i < Nat.find ex by rw [hi]; exact Nat.lt_succ_self _)
    refine ⟨i, lt_of_not_ge (fun hi => hni (all i hi)), hni, ?_⟩
    simpa only [p,hi,succ_nsmul,pow_succ] using Nat.find_spec ex

private lemma sec_prod {ι : Type*} {xs : List ι} {f : ι → A}
    (hf : ∀ x, S.Sec d (f x)) :
    S.Sec (xs.length • d) (xs.map f).prod := by
  induction xs with
  | nil => rw [List.length_nil,zero_smul]; exact S.one
  | cons a xs ih =>
    rw [List.length_cons,succ_nsmul,List.map_cons,List.prod_cons,add_comm]
    exact (hf a).mul ih

/-- Pick off one factor of a vanishing product, leaving nonvanishing prefix.
(Products read right-to-left.) -/
theorem Test.Kill.pick_list {ι : Type*} {xs : List ι} {f : ι → A}
    (h : T.Kill (xs.length • d) (xs.map f).prod e) (hne : ¬ T.Kill 0 1 e)
    (hf : ∀ x, S.Sec d (f x)) :
    ∃ x ∈ xs, ∃ i < xs.length, ∃ t, S.Sec (i • d) t ∧ ¬ T.Kill (i • d) t e ∧
      T.Kill (i • d + d) (t * f x) e := by
  induction xs with
  | nil => rw [List.length_nil,zero_smul] at h; exact (hne h).elim
  | cons a xs ih =>
    by_cases hk : T.Kill (xs.length • d) (xs.map f).prod e
    · obtain ⟨x,hx,i,hi,ht⟩ := ih hk
      exact ⟨x,List.mem_cons_of_mem a hx,i,hi.trans (Nat.lt_succ_self _),ht⟩
    · refine ⟨a,List.mem_cons_self,_,Nat.lt_succ_self _,_,sec_prod hf,hk,?_⟩
      rw [List.length_cons,succ_nsmul,List.map_cons,List.prod_cons,mul_comm] at h
      exact h

variable [Algebra Kalg A] {E : Geo}

/--
From a vanishing product of x-tests, find a point whose **both** coordinate tests each
cause an abrupt vanishing: some product ending in this test vanishes but the product up
to (not including) that test does not vanish.
The point is among a preselected lift of some list member or its negative.
-/
theorem Test.Kill.pick_point
    {xs : List (Option Kalg)} {p : Weier → Fin 2 → A}
    (h : T.Kill (xs.length • (2 • d)) (xs.map (evalPencil · (p X))).prod e)
    (hne : ¬ T.Kill 0 1 e)
    (hp : ∀ c, S.Pair (c.degree • d) (p c))
    (hy₀ : p Y 0 ^ 2 = p X 0 ^ 3)
    (hy₁ : p Y 1 ^ 2 = p X 1 ^ 3 + E.a * p X 1 * p X 0 ^ 2 + E.b * p X 0 ^ 3)
    (hc : ∀ α, S.Sec 0 (algebraMap Kalg A α))
    {lift : Option Kalg → ShaFiniteness.Algebraic E} (hl : ∀ o, X.coord (lift o) = o) :
    ∃ o ∈ xs, ∃ P, (P = lift o ∨ P = -lift o) ∧ ∀ c : Weier,
      ∃ k < 2 * xs.length + 3, ∃ t,
        S.Sec (k • d) t ∧ ¬ T.Kill (k • d) t e ∧
        T.Kill (k • d + c.degree • d) (t * evalPencil (c.coord P) (p c)) e := by
  have hsec (c : Weier) (o : Option Kalg) :
      S.Sec (c.degree • d) (evalPencil o (p c)) :=
    (hp c).evalPencil_of_const fun a _ => hc a
  obtain ⟨o,ho,i,hi,t,ht,nt,hk⟩ := h.pick_list hne (hsec X)
  rw [← mul_smul] at ht nt hk
  rw [← hl o] at hk
  have hib : i * 2 < 2 * xs.length + 3 := by omega
  refine ⟨o,ho,?_⟩
  by_cases hy : T.Kill ((i*2) • d + 3 • d) (t * evalPencil (Y.coord (lift o)) (p Y)) e
  · refine ⟨lift o,Or.inl rfl,?_⟩
    rintro (_|_)
    · exact ⟨_,hib,t,ht,nt,hk⟩
    · exact ⟨_,hib,t,ht,nt,hy⟩
  · refine ⟨-lift o,Or.inr rfl,?_⟩
    rintro (_|_)
    · rw [coord_X_neg]
      exact ⟨_,hib,t,ht,nt,hk⟩
    refine ⟨i*2+3,by omega,?_⟩
    rw [add_smul]
    refine ⟨_,ht.mul (hsec Y _),hy,?_⟩
    obtain ⟨g,hg,eq⟩ := y_tests_prod (lift o) (hp X) hy₀ hy₁ hc
    rw [mul_assoc,eq,← mul_assoc]
    exact (hk.mul hg).congr (by rw [degree_Y,← add_smul,← add_smul,← add_smul,← add_smul,
      show i*2+2+4=i*2+3+3 by omega]) rfl

end Prefix

end OAI.NumberTheory.BSD.C15.PK
