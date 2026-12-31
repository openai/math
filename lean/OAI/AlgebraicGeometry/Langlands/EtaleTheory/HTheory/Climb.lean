module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Ink

/-!
# Comparing Chern numbers by going up

On a connected variety we can compare numbers involving Chern character
classes by using splitting on projective bundles and knowing divisor numbers.
When going up we need not know the trace scaling: we keep a reference pair
of classes known how to integrate upstairs and downstairs (`Ink`).

The core induction uses a test condition on a pair of classes: their
ordinary integrals against arbitrary pairs of divisor
product expressions are equal and rational, even after pullback. We show
that cupping with Chern character preserves this condition.

-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

open Function

variable {R S : Type} [Field R] [Field S]

private lemma match_div {M : Type*} [AddCommGroup M] [Module R M]
    {f : M →ₗ[R] R} (inj : Injective f) (g : M →ₗ[R] R) {x : M} (hx : x ≠ 0) (y : M) :
    g y = f y / f x * g x := by
  have : y = (f y / f x) • x := by
    apply inj
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ((map_ne_zero_iff f inj).mpr hx)]
  exact (congrArg g this).trans (map_smul g _ _)


lemma RatPair.transfer [CharZero R] [CharZero S]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    {f f' : M →ₗ[R] R} {g g' : N →ₗ[S] S} (inf : Injective f) (ing : Injective g)
    {r : M} {s : N} (hr : r ≠ 0) (hs : s ≠ 0)
    (a : RatPair (f r) (g s)) (b : RatPair (f' r) (g' s))
    {x y} (v : RatPair (f x) (g y)) :
    RatPair (f' x) (g' y) := by
  rw [match_div inf f' hr,match_div ing g' hs]
  exact (v.div a).mul b

variable {K : Type} [Field K]
  (T : HTheory K R) (U : HTheory K S)
  {X Y : Over (spec K)} {d n i j k : ℕ}

structure SPDC (X : Over (spec K)) (d : ℕ) : Prop extends SPD X d where
  connected : ConnectedSpace X.left.Pt

variable {T}
lemma Numerical.hyper_ne [CharZero R] (t : T.Numerical)
    (s : SPDC X d) {l} (h : IsHyperplane X l) :
    T.integral X d ((T.H X).pow (T.c X l) d) ≠ 0 := by
  obtain ⟨_,m,_,hm,e⟩ := t.positive s.toSPD s.connected _ h
  intro eq
  rw [eq,mul_zero] at e
  exact hm.ne' (by exact_mod_cast e.symm)


lemma Numerical.int_inj [CharZero R] [ProjectiveFacts K]
    (t : T.Numerical) (s : SPDC X d) : Injective (T.integral X d) := by
  obtain ⟨l,h⟩ := s.emb
  have ne : T.integral X d ≠ 0 := fun e => t.hyper_ne s h (by rw [e]; rfl)
  have := t.finite s.toSPD (2*d)
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (LinearMap.surjective_of_ne_zero ne)
  let a : R →ₗ[R] T.H X 0 := LinearMap.toSpanSingleton _ _ (T.H X).one
  have e := (LinearEquiv.ofBijective a (t.connected s.toSP s.connected)).finrank_eq
  exact (t.mirrors s.toSPD (Nat.add_zero _)).trans e.symm

variable (T)

/-- Lift a top class multiplying by a relative class. -/
def relay (d : ℕ) (f : Y ⟶ X) (u : T.H Y (2*n)) :
    T.H X (2*d) →ₗ[R] T.H Y (2*(d+n)) :=
  (((T.H Y).cup (Nat.mul_add ..).symm).flip u).comp (T.pull f _)

def Checks (X : Over (spec K)) (d : ℕ) {i : ℕ} (x : T.H X i) (y : U.H X i) : Prop :=
  ∀ ⦃j⦄ (e : i+j=2*d) ⦃a b⦄, Ink T U X a b →
    RatPair (T.integral X d ((T.H X).cup e x a))
      (U.integral X d ((U.H X).cup e y b))


def Checked (X : Over (spec K)) {i : ℕ} (x : T.H X i) (y : U.H X i) : Prop :=
  ∀ ⦃Y d⦄, SPDC Y d → ∀ f : Y ⟶ X, Checks T U Y d (T.pull f _ x) (U.pull f _ y)

/-- Going-up input for the splitting principle applied to numbers. -/
structure Climbing : Prop where
  t : T.Numerical
  u : U.Numerical
  numbers ⦃X : _⦄ ⦃d : _⦄ (s : SPDC X d) ⦃x : _⦄ ⦃y : _⦄ : Ink T U X x y →
    RatPair (T.integral X d x) (U.integral X d y)
  climb ⦃X : _⦄ ⦃d : _⦄ (s : SPDC X d) {n : ℕ} {V : QC X.left} (h : V.HasRank (n+1)) (k : ℕ) :
    ∃ (Y : Over (spec K)) (f : Y ⟶ X), SPDC Y (d+n) ∧
      (∃ u v, Ink T U Y u v ∧ Injective (T.relay (n:=n) d f u) ∧
        Injective (U.relay d f v)) ∧
      (∃ W : QC Y.left, W.HasRank n ∧
        ∃ a b, Ink T U Y a b ∧
          T.pull f _ (T.ch X V (n+1) k) = a + T.ch Y W n k ∧
          U.pull f _ (U.ch X V (n+1) k) = b + U.ch Y W n k)

variable {T U} {x : T.H X i} {y : U.H X i}

lemma Checked.pull (h : Checked T U X x y) (f : Y ⟶ X) :
    Checked T U Y (T.pull f _ x) (U.pull f _ y) := by
  intro Z d s g
  simpa [pull_comp_apply] using h s (g ≫ f)


lemma Checks.cup (h : Checks T U X d x y) {a b} (v : Ink T U X a b)
    (e : i+j=k) :
    Checks T U X d ((T.H X).cup e x a) ((U.H X).cup e y b) := by
  intro l ee u w p
  rw [GAlg.cup_assoc _ _ _ rfl,GAlg.cup_assoc _ _ _ rfl]
  exact h _ (v.cup p rfl)

variable [CharZero R] [CharZero S]

lemma Checks.add (h : Checks T U X d x y) {a b} (v : Checks T U X d a b) :
    Checks T U X d (x+a) (y+b) := by
  intro l e u w p
  simpa using (h e p).add (v e p)

namespace Climbing

variable [ProjectiveFacts K] (c : Climbing T U)
include c

lemma descend (s : SPDC X d) (r : SPDC Y (d+n)) (f : Y ⟶ X)
    (m : ∃ u v, Ink T U Y u v ∧ Injective (T.relay (n:=n) d f u) ∧
      Injective (U.relay d f v))
    (h : Checks T U Y (d+n) (T.pull f _ x) (U.pull f _ y)) :
    Checks T U X d x y := by
  obtain ⟨l,hl⟩ := s.emb
  obtain ⟨u,v,ink,it,iu⟩ := m
  let g := (T.integral Y (d+n)).comp (T.relay d f u)
  let g' := (U.integral Y (d+n)).comp (U.relay d f v)
  have ig : Injective g := (c.t.int_inj r).comp it
  have ig' : Injective g' := (c.u.int_inj r).comp iu
  have ref := Ink.power T U X l d
  have pullInk {j a b} (m : Ink T U X (i:=j) a b) :
      Ink T U Y (T.pull f _ a) (U.pull f _ b) :=
    m.pull c.t.toBasic c.u.toBasic s.toSP r.toSP f
  intro j e a b test
  refine RatPair.transfer ig ig' (ne_zero_of_map (c.t.hyper_ne s hl))
    (ne_zero_of_map (c.u.hyper_ne s hl)) ?_ (c.numbers s ref) ?_
  · exact c.numbers r ((pullInk ref).cup ink (Nat.mul_add ..).symm)
  · simp only [g,g',LinearMap.comp_apply,relay,LinearMap.flip_apply,GAlg.Hom.map_cup]
    rw [GAlg.cup_assoc _ _ _ rfl,GAlg.cup_assoc _ _ _ rfl]
    exact h _ ((pullInk test).cup ink rfl)


lemma cup_ch (s : SPDC X d) (h : Checked T U X x y)
    {V : QC X.left} (v : V.HasRank n) (e : i+2*j=k) :
    Checks T U X d
      ((T.H X).cup e x (T.ch X V n j))
      ((U.H X).cup e y (U.ch X V n j)) := by
  induction n generalizing X d with
  | zero =>
    rw [ch_zero_rank,ch_zero_rank,map_zero,map_zero]
    intro m em a b z
    simpa using RatPair.zero (R:=R) (S:=S)
  | succ n ih =>
    obtain ⟨Y,f,r,m,W,w,a,b,z,eqT,eqU⟩ := c.climb s v j
    apply c.descend s r f m
    rw [GAlg.Hom.map_cup,GAlg.Hom.map_cup,eqT,eqU,map_add,map_add]
    exact ((h r f).cup z e).add (ih r (h.pull f) w)

lemma checked_ch (s : SP X) {V : QC X.left} (v : V.HasRank n) (j : ℕ) :
    Checked T U X (T.ch X V n j) (U.ch X V n j) := by
  intro Y d r f
  rw [c.t.pull_ch c.t.bundles r.toSP s f v, c.u.pull_ch c.u.bundles r.toSP s f v]
  have one : Checked T U Y (T.H Y).one (U.H Y).one := by
    intro Z d' s' g
    rw [GAlg.Hom.map_one,GAlg.Hom.map_one]
    intro k eq a b z
    obtain rfl : 2*d'=k := by omega
    simpa using c.numbers s' z
  simpa using c.cup_ch r one (v.pull f.left) (Nat.zero_add (2*j))


lemma agrees (s : SPDC X d)
    {V W : QC X.left} (v : V.HasRank n) (w : W.HasRank k)
    (e : 2*i+2*j=2*d) :
    RatPair (T.integral X d ((T.H X).cup e (T.ch X V n i) (T.ch X W k j)))
      (U.integral X d ((U.H X).cup e (U.ch X V n i) (U.ch X W k j))) := by
  simpa using c.cup_ch s (c.checked_ch s.toSP v i) w e rfl Ink.one

end Climbing
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
