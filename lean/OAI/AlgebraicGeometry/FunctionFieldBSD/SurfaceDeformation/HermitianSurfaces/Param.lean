module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.HermitianSurfaces.Model

/-!
# Polynomial parametrisations

For q=p^e and d=q+1, the y+w=1 chart of the Fermat equation is
covered by a family of polynomial images of affine 2-space. Works
on field points over the algebraically closed base as soon as
t-x has a q-th root.

Pick c with c^q+c=−1. Given a with t−x = a^q, change variables:
* X = x − c a^q,
* v = −w − c + a X,
* D = a^{q²}−a.

The equation becomes v^q+v+D X = 0, parametrized by

    v = r + D b,   X = −D^{q−1} b^q − b

where r^q+r = 0 (varying r so as to also cover D = 0).
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Fermat

open Plane BFlag

variable {k : Type} [Field k]

variable {K : Type} [Field K]
    {R : Type} [CommRing R]

private def D (q : ℕ) (a : R) := (a^q)^q - a
private def ans (q : ℕ) (d b : R) := -(d^(q-1) * b^q + b)

variable {q : ℕ}

section
open Polynomial

private lemma trace_degree (hq : 1 < q) (b : k) :
    0 < (X^q + X + C b).degree := by
  rw [add_assoc, degree_add_eq_left_of_degree_lt]
  · rw [degree_X_pow]
    exact_mod_cast (show 0 < q by omega)
  · rw [degree_X_pow]
    exact (degree_add_le ..).trans_lt (max_lt (by rw [degree_X]; exact_mod_cast hq)
      (degree_C_le.trans_lt (by exact_mod_cast (show 0 < q by omega))))

private lemma trace_neg_one [IsAlgClosed k] (hq : 1 < q) :
    ∃ c : k, c^q + c = -1 := by
  obtain ⟨c,h⟩ := IsAlgClosed.exists_root _ (trace_degree hq (1 : k)).ne'
  refine ⟨c, eq_neg_of_add_eq_zero_left ?_⟩
  simpa [Polynomial.IsRoot] using h

private lemma trace_range [IsAlgClosed k] (hq : 1 < q) (f : k →+* K)
    {r : K} (hr : r^q + r = 0) : r ∈ f.range := by
  have n : (X^q + X + C (0 : k)) ≠ 0 :=
    ne_zero_of_degree_gt (trace_degree hq (0 : k))
  exact (IsAlgClosed.splits _).mem_range_of_isRoot n (by simpa [Polynomial.IsRoot])

end

private lemma mul_ans (hq : 1 < q) (d b : R) :
    d * ans q d b = -((d*b)^q + d*b) := by
  rw [ans, mul_pow, mul_neg, mul_add, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hq.le]

private lemma solve [IsAlgClosed k] (hq : 1 < q) (f : k →+* K) (d X v : K)
    (h : v^q + v + d * X = 0) :
    ∃ (r : k) (b : K), r^q + r = 0 ∧ v = f r + d*b ∧ X = ans q d b := by
  by_cases z : d = 0
  · subst d
    rw [zero_mul, add_zero] at h
    obtain ⟨r,rfl⟩ := trace_range hq f h
    refine ⟨r,-X,f.injective ?_,by simp,?_⟩
    · rw [map_add, map_pow, h, map_zero]
    · simp [ans,zero_pow (Nat.sub_pos_of_lt hq).ne']
  · have eq := mul_div_cancel₀ v z
    refine ⟨0,v/d,by rw [zero_pow (by omega), add_zero],
      by rw [map_zero, zero_add, eq],mul_left_cancel₀ z ?_⟩
    rw [mul_ans hq, eq]
    linear_combination h

abbrev PlaneRing (k : Type) [Field k] := MvPolynomial (Fin 2) k

variable {p e : ℕ} [Fact p.Prime]

local notation "Q" => p^e
open MvPolynomial

private lemma change_vars [CharP R p] (c a X W : R) (hc : c^Q + c = -1) :
    let w := -(W + c)
    let x := X + c * a^Q
    let v := W + a*X
    form (Q+1) x (1-w) w (x+a^Q) = v^Q + v + D Q a * X := by
  have pair (X b : R) :
      (X+c*b+b)^(Q+1) - (X+c*b)^(Q+1) = X^Q*b + X*b^Q := by
    rw [pow_succ, pow_succ, add_pow_char_pow, add_pow_char_pow, mul_pow]
    linear_combination b^Q*b*hc
  dsimp only
  have pw := pair W 1
  rw [mul_one, mul_one, one_pow, mul_one] at pw
  rw [form,sub_neg_eq_add, add_comm 1, neg_neg,D]
  rw [add_pow_char_pow W (a*X), mul_pow]
  linear_combination pair X (a^Q) + pw

private lemma param_core [CharP k p] [IsAlgClosed k] (hq : 1 < Q)
    (f : k →+* K) (a U v : K) (h : v^Q + v + D Q a * U = 0) :
    ∃ (g : PlaneRing k →+* K) (a' U' v' : PlaneRing k),
      g.comp C = f ∧ g a' = a ∧ g U' = U ∧ g v' = v ∧ v'^Q + v' + D Q a'*U' = 0 := by
  obtain ⟨r,b,hr,rfl,rfl⟩ := solve hq f _ _ _ h
  refine ⟨eval₂Hom f ![a,b], X 0, ans Q (D Q (X 0)) (X 1),
    C r + D Q (X 0) * X 1,
    by ext; simp, by simp, by simp [ans, D], by simp [D], ?_⟩
  have hc := congrArg (C : k →+* PlaneRing k) hr
  rw [map_add,map_pow,map_zero] at hc
  rw [add_pow_char_pow,mul_ans hq]
  linear_combination hc

private lemma param_form [CharP k p] [IsAlgClosed k] (hq : 1 < Q)
    (f : k →+* K) {x y w t a : K}
    (h : form (Q+1) x y w t = 0)
    (hz : y+w = 1) (ha : a^Q = t-x) :
    ∃ (g : PlaneRing k →+* K) (x' y' w' t' : PlaneRing k),
      g.comp C = f ∧ g x' = x ∧ g y' = y ∧ g w' = w ∧ g t' = t ∧
      y'+w' = 1 ∧ form (Q+1) x' y' w' t' = 0 := by
  have := CharP.of_ringHom_of_ne_zero f p (Fact.out : p.Prime).ne_zero
  obtain ⟨c,hc⟩ := trace_neg_one (k := k) hq
  have ey : y = 1 - w := eq_sub_of_add_eq hz
  have et : t = x + a^Q := by rw [ha]; abel
  subst y t
  obtain ⟨U,rfl⟩ : ∃ U, x = U + f c * a^Q := ⟨x-_,(sub_add_cancel ..).symm⟩
  obtain ⟨W,rfl⟩ : ∃ W, w = -(W + f c) := ⟨-w-f c, by abel⟩
  have E := change_vars (f c) a U W (p := p) (e := e) (by simpa using congrArg f hc)
  dsimp only at E
  obtain ⟨g,a',U',v',gc,ga,gu,gv,h'⟩ := param_core hq f a U _ (E.symm.trans h)
  let W' := v' - a'*U'
  let w' := -(W' + C c)
  let x' := U' + C c * a'^Q
  have gcc : g (C c) = f c := DFunLike.congr_fun gc _
  have gx : g x' = U + f c * a^Q := by simp [x', gu, gcc, ga]
  have gw : g w' = -(W+f c) := by simp [w', W', gu, gcc, ga, gv]
  refine ⟨g,x',1-w',w',x'+a'^Q,
    gc,gx,by simp [gw],gw,by simp [ga,gx],by simp,?_⟩
  have e' := change_vars (p := p) (e := e) (C c) a' U' W' (by
    simpa using congrArg (C : k →+* PlaneRing k) hc)
  exact e'.trans (by simpa [W'])

/-- Over the locus y+w=1, any field point factors through affine
2-space after Frobenius pullback. No perfectness of K required. -/
lemma Model.factor [CharP k p] [IsAlgClosed k] [CharP K p]
    (hq : 1 < Q) (M : Model k (Q+1))
    (s : M.X.pt K) (hz : s.eval M.Fg.z = 1) :
    ∃ (b : M.X.pt (PlaneRing k)) (g : PlaneRing k →+* K),
      s.map (iterateFrobenius K p e) = b.map g := by
  let a := s.map (iterateFrobenius K p e)
  obtain ⟨g,x,y,w,t,c,gx,gy,gw,gt,z,h⟩ := param_form hq (M.s.pt a).toRingHom
    (M.form_eval a)
    (by rw [← map_add, ← BFlag.z, Scheme.pt.eval_map,hz,map_one])
    (a := s.eval (M.t - M.Fg.x))
    (by rw [← map_sub]; exact ((s.eval_map ..).trans (iterateFrobenius_def ..)).symm)
  obtain ⟨b,sb,rb⟩ := M.lift (Sp.pt C) (by
    intro u
    right
    apply IsLocalRing.isUnit_or_isUnit_of_isUnit_add
    rw [← Pi.add_apply, ← map_add,z,map_one,Pi.one_apply]
    exact isUnit_one) h
  refine ⟨b,g,?_⟩
  have m := rb.map g
  rw [gx,gy,gw,gt] at m
  refine (M.rep_eval a).unique m ?_
  rw [Scheme.pt.pt_map _ b g,sb]
  apply Sp.ptEquiv.injective
  simpa [Sp.ptEquiv] using c.symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Fermat
