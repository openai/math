module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Core

/-!
# Relations respected by curvature polynomials

We use a generic fact: if a binary relation between coefficient rings
is closed under ring operations and relates $1/2$ to $1/2$, then the
curvature polynomials preserve it as well. Actually we state it for
filtered relations, meaning the relation takes a further argument
(a natural number). Think of taking larger and larger filtered pieces
of the product ring. Products add the indices; applying a polynomial over $\mathbb Z[1/2]$ of
degree at most $d$ we can therefore charge the degree (multiply the
index by $d$).

For example we can apply this to:
* the graph of a ring homomorphism (ordinary naturality);
* the predicate of lying in a certain graded or closed class (ignore
  the second argument);
* a condition saying two values each have a given price bound, and are
  close to each other up to that bound times a small parameter.

The degree fees here need not be optimal; notably we treat the inverse
metric as an independent input of degree one.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE

set_option autoImplicit false

noncomputable section

open scoped Matrix

structure Rel (R S : Type) [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] where
  r : ℕ → R → S → Prop
  mono {p q a b} : r p a b → p ≤ q → r q a b
  add {p a b c d} : r p a c → r p b d → r p (a + b) (c + d)
  mul {p q a b c d} : r p a c → r q b d → r (p + q) (a * b) (c * d)
  neg {p a b} : r p a b → r p (-a) (-b)
  zero : r 0 0 0
  one : r 0 1 1
  half : r 0 EE.half EE.half

namespace Rel

variable {ι R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
variable (P : Rel R S) {p q : ℕ}

abbrev vec (p : ℕ) (a : ι → R) (b : ι → S) := ∀ i, P.r p (a i) (b i)

abbrev mat {κ : Type} (p : ℕ) (a : Matrix ι κ R) (b : Matrix ι κ S) :=
  ∀ i j, P.r p (a i j) (b i j)

theorem sub {a b : R} {c d : S} (ha : P.r p a c) (hb : P.r p b d) :
    P.r p (a - b) (c - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact P.add ha (P.neg hb)

theorem two : P.r 0 2 2 := by
  simpa only [one_add_one_eq_two] using P.add P.one P.one

theorem natCast (n : ℕ) : P.r 0 ↑n ↑n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero]; exact P.zero
  | succ n h => rw [Nat.cast_succ, Nat.cast_succ]; exact P.add h P.one

theorem intCast (n : ℤ) : P.r 0 ↑n ↑n := by
  cases n with
  | ofNat m => simpa using P.natCast m
  | negSucc m =>
    rw [Int.cast_negSucc, Int.cast_negSucc]
    exact P.neg (P.natCast (m + 1))

theorem sum [Fintype ι] {a : ι → R} {b : ι → S} (h : ∀ i, P.r p (a i) (b i)) :
    P.r p (∑ i, a i) (∑ i, b i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact P.mono P.zero (Nat.zero_le p)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact P.add (h i) ih

theorem prod [Fintype ι] {a : ι → R} {b : ι → S} (h : ∀ i, P.r p (a i) (b i)) :
    P.r (Fintype.card ι * p) (∏ i, a i) (∏ i, b i) := by
  classical
  rw [← Finset.card_univ]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Finset.card_empty, zero_mul]
    exact P.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      add_mul, one_mul, add_comm]
    exact P.mul (h i) ih

section Matrix

variable {κ : Type} {A B : Matrix ι κ R} {A' B' : Matrix ι κ S}

theorem mono_mat (h : P.mat p A A') (hle : p ≤ q) : P.mat q A A' :=
  fun i j => P.mono (h i j) hle

theorem add_mat (ha : P.mat p A A') (hb : P.mat p B B') : P.mat p (A + B) (A' + B') :=
  fun i j => P.add (ha i j) (hb i j)

theorem sub_mat (ha : P.mat p A A') (hb : P.mat p B B') : P.mat p (A - B) (A' - B') :=
  fun i j => P.sub (ha i j) (hb i j)

theorem neg_mat (h : P.mat p A A') : P.mat p (-A) (-A') :=
  fun i j => P.neg (h i j)

theorem smul_mat {c : R} {c' : S} (hc : P.r p c c') (ha : P.mat q A A') :
    P.mat (p + q) (c • A) (c' • A') :=
  fun i j => P.mul hc (ha i j)

theorem mul_mat {l : Type} {C : Matrix κ l R} {C' : Matrix κ l S}
    [Fintype κ] (ha : P.mat p A A') (hc : P.mat q C C') :
    P.mat (p + q) (A * C) (A' * C') := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact P.sum fun k => P.mul (ha i k) (hc k j)

theorem dotProduct [Fintype ι] {v w : ι → R} {v' w' : ι → S}
    (hv : P.vec p v v') (hw : P.vec q w w') :
    P.r (p + q) (v ⬝ᵥ w) (v' ⬝ᵥ w') :=
  P.sum fun k => P.mul (hv k) (hw k)

theorem mulVec [Fintype κ] {v : κ → R} {v' : κ → S}
    (ha : P.mat p A A') (hv : P.vec q v v') :
    P.vec (p + q) (A *ᵥ v) (A' *ᵥ v') :=
  fun i => P.dotProduct (ha i) hv

end Matrix

/-! Matrix polynomials. (Charge even the adjugate at the same cost.) -/
variable {g h u t s : Matrix ι ι R} {g' h' u' t' s' : Matrix ι ι S}

theorem mul_left {a b : R} {c d : S} (ha : P.r 0 a c) (hb : P.r p b d) :
    P.r p (a * b) (c * d) := by
  simpa only [zero_add] using P.mul ha hb

theorem det [Fintype ι] [DecidableEq ι] (hg : P.mat p g g') :
    P.r (Fintype.card ι * p) g.det g'.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  refine P.sum fun σ => ?_
  exact P.mul_left (P.intCast _) (P.prod fun i => hg (σ i) i)

theorem adjugate [Fintype ι] [DecidableEq ι] (hg : P.mat p g g') :
    P.mat (Fintype.card ι * p) g.adjugate g'.adjugate := by
  intro i j
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  apply P.det
  intro a b
  by_cases ha : a = j
  · subst a
    rw [Matrix.updateRow_self, Matrix.updateRow_self]
    by_cases hb : b = i
    · subst b
      rw [Pi.single_eq_same, Pi.single_eq_same]
      exact P.mono P.one (Nat.zero_le p)
    · rw [Pi.single_eq_of_ne hb, Pi.single_eq_of_ne hb]
      exact P.mono P.zero (Nat.zero_le p)
  · rw [Matrix.updateRow_ne ha, Matrix.updateRow_ne ha]
    exact hg a b

/-! Curvature polynomials. -/

theorem sym {v w : ι → R} {v' w' : ι → S} (hv : P.vec p v v') (hw : P.vec q w w') :
    P.mat (p + q) (EE.sym v w) (EE.sym v' w') := by
  intro i j
  exact P.add (P.mul (hv i) (hw j)) (P.mono (P.mul (hw i) (hv j)) (by omega))

variable [Fintype ι]

theorem pair (hg : P.mat p g g') (hh : P.mat q h h') :
    P.r (p + q) (EE.pair g h) (EE.pair g' h') :=
  P.sum fun i => P.sum fun j => P.mul (hg i j) (hh i j)

theorem rev (hg : P.mat p g g') (hu : P.mat p u u') (hh : P.mat q h h') :
    P.mat (2 * p + q) (EE.rev g u h) (EE.rev g' u' h') :=
  P.sub_mat (P.mono_mat hh (by omega))
    (P.mono_mat (P.smul_mat (P.mul_left P.half (P.pair hu hh)) hg) (by omega))

theorem raise (hu : P.mat p u u') (hh : P.mat q h h') :
    P.mat (2 * p + q) (EE.raise u h) (EE.raise u' h') :=
  P.mono_mat (P.mul_mat (P.mul_mat hu hh) hu) (by omega)

theorem linInv (hu : P.mat p u u') (hh : P.mat q h h') :
    P.mat (2 * p + q) (EE.linInv u h) (EE.linInv u' h') :=
  P.neg_mat (P.raise hu hh)

variable {Λ μ : R} {Λ' μ' : S}

theorem linVol (hμ : P.r p μ μ') (hu : P.mat p u u') (hh : P.mat p h h') :
    P.r (3 * p) (EE.linVol μ u h) (EE.linVol μ' u' h') :=
  P.mono (P.mul (P.mul_left P.half hμ) (P.pair hu hh)) (by omega)

variable {dg dh : ι → Matrix ι ι R} {dg' dh' : ι → Matrix ι ι S}
variable {ddg ddh : ι → ι → Matrix ι ι R} {ddg' ddh' : ι → ι → Matrix ι ι S}

theorem christ (hu : P.mat p u u') (hdg : ∀ i, P.mat q (dg i) (dg' i)) (i j k : ι) :
    P.r (p + q) (EE.christ u dg i j k) (EE.christ u' dg' i j k) :=
  P.mul_left P.half (P.sum fun a =>
    P.mul (hu i a) (P.sub (P.add (hdg ..) (hdg ..)) (hdg ..)))

theorem linChrist (hu : P.mat p u u') (hdg : ∀ i, P.mat p (dg i) (dg' i))
    (hh : P.mat p h h') (hdh : ∀ i, P.mat p (dh i) (dh' i)) (i j k : ι) :
    P.r (4 * p) (EE.linChrist u dg h dh i j k) (EE.linChrist u' dg' h' dh' i j k) :=
  P.add (P.mono (P.christ hu hdh i j k) (by omega))
    (P.mono (P.christ (P.linInv hu hh) hdg i j k) (by omega))

omit [Fintype ι] in
theorem curl {U : ι → ι → ι → ι → R} {U' : ι → ι → ι → ι → S}
    (hU : ∀ i j k l, P.r p (U i j k l) (U' i j k l)) (i j k l : ι) :
    P.r p (EE.curl U i j k l) (EE.curl U' i j k l) :=
  P.sub (hU ..) (hU ..)

variable {Γ Δ : ι → ι → ι → R} {Γ' Δ' : ι → ι → ι → S}

theorem wedge (hΓ : ∀ i j k, P.r p (Γ i j k) (Γ' i j k))
    (hΔ : ∀ i j k, P.r q (Δ i j k) (Δ' i j k)) (i j k l : ι) :
    P.r (p + q) (EE.wedge Γ Δ i j k l) (EE.wedge Γ' Δ' i j k l) :=
  P.sum fun a => P.sub (P.mul (hΓ i k a) (hΔ ..)) (P.mul (hΓ ..) (hΔ ..))

theorem contract {W : ι → ι → ι → ι → R} {W' : ι → ι → ι → ι → S}
    (hW : ∀ i j k l, P.r p (W i j k l) (W' i j k l)) :
    P.mat p (EE.contract W) (EE.contract W') :=
  fun j l => P.sum fun i => hW i j i l

section Curvature

variable (hΛ : P.r p Λ Λ') (hμ : P.r p μ μ')
variable (hg : P.mat p g g') (hu : P.mat p u u')
variable (hdg : ∀ i, P.mat p (dg i) (dg' i))
variable (hddg : ∀ i j, P.mat p (ddg i j) (ddg' i j))

include hu hdg hddg

theorem dChrist (i j k l : ι) :
    P.r (4 * p) (EE.dChrist u dg ddg i j k l) (EE.dChrist u' dg' ddg' i j k l) :=
  P.linChrist hu hdg (hdg i) (hddg i) j k l

theorem riemannUp (i j k l : ι) :
    P.r (4 * p) (EE.riemannUp u dg ddg i j k l) (EE.riemannUp u' dg' ddg' i j k l) :=
  P.add (P.curl (P.dChrist hu hdg hddg) i j k l)
    (P.mono (P.wedge (P.christ hu hdg) (P.christ hu hdg) i j k l) (by omega))

include hg in
theorem riemann (i j k l : ι) :
    P.r (5 * p) (EE.riemann g u dg ddg i j k l) (EE.riemann g' u' dg' ddg' i j k l) :=
  P.sum fun a => P.mono (P.mul (hg i a) (P.riemannUp hu hdg hddg a j k l)) (by omega)

theorem ricci : P.mat (4 * p) (EE.ricci u dg ddg) (EE.ricci u' dg' ddg') :=
  P.contract (P.riemannUp hu hdg hddg)

theorem scalar : P.r (5 * p) (EE.scalar u dg ddg) (EE.scalar u' dg' ddg') :=
  P.mono (P.pair hu (P.ricci hu hdg hddg)) (by omega)

include hΛ hg in
theorem einstein :
    P.mat (6 * p) (EE.einstein Λ g u dg ddg) (EE.einstein Λ' g' u' dg' ddg') :=
  P.add_mat (P.mono_mat (P.ricci hu hdg hddg) (by omega))
    (P.mono_mat (P.smul_mat
      (P.sub (P.mono hΛ (by omega)) (P.mul_left P.half (P.scalar hu hdg hddg))) hg) (by omega))

include hΛ hμ hg in
theorem density :
    P.mat (9 * p) (EE.density Λ μ g u dg ddg) (EE.density Λ' μ' g' u' dg' ddg') :=
  P.mono_mat (P.smul_mat (P.mul_left P.two hμ)
    (P.raise hu (P.einstein hΛ hg hu hdg hddg))) (by omega)

include hΛ hμ in
theorem lagr : P.r (6 * p) (EE.lagr Λ μ u dg ddg) (EE.lagr Λ' μ' u' dg' ddg') :=
  P.mono (P.mul (P.mul_left (P.neg P.two) hμ)
    (P.sub (P.scalar hu hdg hddg) (P.mono (P.mul_left P.two hΛ) (by omega)))) (by omega)

/-! Linearization. -/

variable (hh : P.mat p h h')
variable (hdh : ∀ i, P.mat p (dh i) (dh' i))
variable (hddh : ∀ i j, P.mat p (ddh i j) (ddh' i j))

include hh

omit hdg hddg in
theorem linRaise (ht : P.mat q t t') (hs : P.mat (q + 2 * p) s s') :
    P.mat (q + 4 * p) (EE.linRaise u h t s) (EE.linRaise u' h' t' s') :=
  P.add_mat (P.add_mat
    (P.mono_mat (P.raise hu hs) (by omega))
    (P.mono_mat (P.mul_mat (P.mul_mat (P.linInv hu hh) ht) hu) (by omega)))
    (P.mono_mat (P.mul_mat (P.mul_mat hu ht) (P.linInv hu hh)) (by omega))

include hdh hddh

theorem linDChrist (i j k l : ι) :
    P.r (6 * p) (EE.linDChrist u dg ddg h dh ddh i j k l)
      (EE.linDChrist u' dg' ddg' h' dh' ddh' i j k l) :=
  P.add (P.add
    (P.mono (P.linChrist hu (hddg i) hh (hddh i) j k l) (by omega))
    (P.mono (P.christ (P.linInv hu (hdg i)) hdh j k l) (by omega)))
    (P.mono (P.christ (P.neg_mat (P.linRaise hu hh (hdg i)
      (P.mono_mat (hdh i) (by omega)))) hdg j k l) (by omega))

theorem linRiemannUp (i j k l : ι) :
    P.r (6 * p) (EE.linRiemannUp u dg ddg h dh ddh i j k l)
      (EE.linRiemannUp u' dg' ddg' h' dh' ddh' i j k l) :=
  let hΓ := P.christ hu hdg
  let hΔ := P.linChrist hu hdg hh hdh
  P.add (P.add
    (P.curl (P.linDChrist hu hdg hddg hh hdh hddh) i j k l)
    (P.mono (P.wedge hΔ hΓ i j k l) (by omega)))
    (P.mono (P.wedge hΓ hΔ i j k l) (by omega))

theorem linRicci :
    P.mat (6 * p) (EE.linRicci u dg ddg h dh ddh) (EE.linRicci u' dg' ddg' h' dh' ddh') :=
  P.contract (P.linRiemannUp hu hdg hddg hh hdh hddh)

theorem linScalar :
    P.r (7 * p) (EE.linScalar u dg ddg h dh ddh) (EE.linScalar u' dg' ddg' h' dh' ddh') :=
  P.add (P.mono (P.pair hu (P.linRicci hu hdg hddg hh hdh hddh)) (by omega))
    (P.mono (P.pair (P.linInv hu hh) (P.ricci hu hdg hddg)) (by omega))

include hΛ hg in
theorem linEinstein :
    P.mat (8 * p) (EE.linEinstein Λ g u dg ddg h dh ddh)
      (EE.linEinstein Λ' g' u' dg' ddg' h' dh' ddh') :=
  P.sub_mat (P.add_mat
    (P.mono_mat (P.linRicci hu hdg hddg hh hdh hddh) (by omega))
    (P.mono_mat (P.smul_mat
      (P.sub (P.mono hΛ (by omega)) (P.mul_left P.half (P.scalar hu hdg hddg))) hh) (by omega)))
    (P.mono_mat (P.smul_mat
      (P.mul_left P.half (P.linScalar hu hdg hddg hh hdh hddh)) hg) (by omega))

include hΛ hμ hg in
theorem linDensity :
    P.mat (11 * p) (EE.linDensity Λ μ g u dg ddg h dh ddh)
      (EE.linDensity Λ' μ' g' u' dg' ddg' h' dh' ddh') :=
  let hE := P.einstein hΛ hg hu hdg hddg
  let hδ := P.linEinstein hΛ hg hu hdg hddg hh hdh hddh
  P.add_mat
    (P.mono_mat (P.smul_mat (P.mul_left P.two hμ)
      (P.linRaise hu hh hE (P.mono_mat hδ (by omega)))) (by omega))
    (P.mono_mat (P.smul_mat (P.mul_left P.two (P.linVol hμ hu hh))
      (P.raise hu hE)) (by omega))

include hΛ hμ in
theorem linLagr :
    P.r (8 * p) (EE.linLagr Λ μ u dg ddg h dh ddh)
      (EE.linLagr Λ' μ' u' dg' ddg' h' dh' ddh') :=
  P.add
    (P.mono (P.mul (P.mul_left (P.neg P.two) hμ)
      (P.linScalar hu hdg hddg hh hdh hddh)) (by omega))
    (P.mono (P.mul (P.mul_left (P.neg P.two) (P.linVol hμ hu hh))
      (P.sub (P.scalar hu hdg hddg) (P.mono (P.mul_left P.two hΛ) (by omega)))) (by omega))

omit hddg hddh
include hμ

theorem boundary (i : ι) :
    P.r (6 * p) (EE.boundary μ u dg h dh i) (EE.boundary μ' u' dg' h' dh' i) :=
  let hΔ := P.linChrist hu hdg hh hdh
  P.mono (P.mul (P.mul_left (P.neg P.two) hμ)
    (P.sum fun a => P.sum fun b =>
      P.sub (P.mul (hu ..) (hΔ i a b)) (P.mul (hu ..) (hΔ ..)))) (by omega)

end Curvature

/-! A variant where the fee pays for differentiations rather than for degree. -/
section DifferentialOrder

variable (hΛ : P.r (2 * p) Λ Λ') (hμ : P.r 0 μ μ')
variable (hg : P.mat 0 g g') (hu : P.mat 0 u u')
variable (hdg : ∀ i, P.mat p (dg i) (dg' i))
variable (hddg : ∀ i j, P.mat (2 * p) (ddg i j) (ddg' i j))

include hu hdg hddg

theorem riemannUp_order (i j k l : ι) :
    P.r (2 * p) (EE.riemannUp u dg ddg i j k l) (EE.riemannUp u' dg' ddg' i j k l) := by
  refine P.add (P.curl (fun a b c d => ?_) i j k l)
    (P.mono (P.wedge (P.christ hu hdg) (P.christ hu hdg) i j k l) (by omega))
  exact P.add (P.mono (P.christ hu (hddg a) b c d) (by omega))
    (P.mono (P.christ (P.linInv hu (hdg a)) hdg b c d) (by omega))

theorem ricci_order : P.mat (2 * p) (EE.ricci u dg ddg) (EE.ricci u' dg' ddg') :=
  P.contract (P.riemannUp_order hu hdg hddg)

include hΛ hg
theorem einstein_order :
    P.mat (2 * p) (EE.einstein Λ g u dg ddg) (EE.einstein Λ' g' u' dg' ddg') :=
  let hr := P.ricci_order hu hdg hddg
  P.add_mat hr (P.smul_mat
    (P.sub hΛ (P.mul_left P.half (P.mono (P.pair hu hr) (by omega)))) hg)

include hμ
theorem density_order :
    P.mat (2 * p) (EE.density Λ μ g u dg ddg) (EE.density Λ' μ' g' u' dg' ddg') :=
  P.mono_mat (P.smul_mat (P.mul_left P.two hμ)
    (P.raise hu (P.einstein_order hΛ hg hu hdg hddg))) (by omega)

end DifferentialOrder

/-! Covariant operations. -/
section Cov

variable {X : ι → R} {X' : ι → S} {dX : ι → ι → R} {dX' : ι → ι → S}
variable (hΓ : ∀ i j k, P.r p (Γ i j k) (Γ' i j k))

include hΓ in
theorem nabla (hh : P.mat q h h') (hdh : ∀ i, P.mat q (dh i) (dh' i)) (i : ι) :
    P.mat (p + q) (EE.nabla Γ h dh i) (EE.nabla Γ' h' dh' i) :=
  fun j k => P.sub (P.mono (hdh i j k) (by omega))
    (P.sum fun a => P.add (P.mul (hΓ a i j) (hh a k)) (P.mul (hΓ ..) (hh ..)))

include hΓ in
theorem nablaCov (hX : P.vec q X X') (hdX : ∀ i, P.vec q (dX i) (dX' i)) (i j : ι) :
    P.r (p + q) (EE.nablaCov Γ X dX i j) (EE.nablaCov Γ' X' dX' i j) :=
  P.sub (P.mono (hdX i j) (by omega)) (P.sum fun a => P.mul (hΓ a i j) (hX a))

include hΓ in
theorem nablaVec (hX : P.vec q X X') (hdX : ∀ i, P.vec q (dX i) (dX' i)) (i j : ι) :
    P.r (p + q) (EE.nablaVec Γ X dX i j) (EE.nablaVec Γ' X' dX' i j) :=
  P.add (P.mono (hdX i j) (by omega)) (P.sum fun a => P.mul (hΓ j i a) (hX a))

theorem divCov {r : ℕ} (hu : P.mat r u u') (hΓ : ∀ i j k, P.r p (Γ i j k) (Γ' i j k))
    (hh : P.mat q h h') (hdh : ∀ i, P.mat q (dh i) (dh' i)) (i : ι) :
    P.r (r + (p + q)) (EE.divCov u Γ h dh i) (EE.divCov u' Γ' h' dh' i) :=
  P.sum fun a => P.sum fun b => P.mul (hu a b) (P.nabla hΓ hh hdh a b i)

include hΓ in
theorem divDen (hh : P.mat q h h') (hdh : ∀ i, P.mat q (dh i) (dh' i)) (i : ι) :
    P.r (p + q) (EE.divDen Γ h dh i) (EE.divDen Γ' h' dh' i) :=
  P.add (P.mono (P.sum fun a => hdh a a i) (by omega))
    (P.sum fun a => P.sum fun b => P.mul (hΓ i a b) (hh a b))

theorem lieCov (hX : P.vec p X X') (hdX : ∀ i, P.vec p (dX i) (dX' i))
    (hh : P.mat q h h') (hdh : ∀ i, P.mat q (dh i) (dh' i)) :
    P.mat (p + q) (EE.lieCov X dX h dh) (EE.lieCov X' dX' h' dh') :=
  fun i j => P.sum fun a => P.add (P.add (P.mul (hX a) (hdh a i j))
    (P.mul (hdX i a) (hh a j))) (P.mul (hdX j a) (hh i a))

theorem lieDen (hX : P.vec p X X') (hdX : ∀ i, P.vec p (dX i) (dX' i))
    (hh : P.mat q h h') (hdh : ∀ i, P.mat q (dh i) (dh' i)) :
    P.mat (p + q) (EE.lieDen X dX h dh) (EE.lieDen X' dX' h' dh') :=
  fun i j => P.sum fun a =>
    P.sub (P.sub (P.add (P.mul (hX a) (hdh a i j)) (P.mul (hdX a a) (hh i j)))
      (P.mul (hdX a i) (hh a j))) (P.mul (hdX a j) (hh i a))

end Cov

section Symbol

variable {k : ι → R} {k' : ι → S} {r : ℕ}
  (hg : P.mat p g g') (hu : P.mat p u u') (hk : P.vec q k k') (hh : P.mat r h h')

include hu hk hh

theorem gaugeSymbol :
    P.vec (p + q + r) (EE.gaugeSymbol u k h) (EE.gaugeSymbol u' k' h') :=
  fun i => P.sub (P.mono (P.mulVec hh (P.mulVec hu hk) i) (by omega))
    (P.mono (P.mul (P.mul_left P.half (P.pair hu hh)) (hk i)) (by omega))

theorem ricciSymbol :
    P.mat (p + 2 * q + r) (EE.ricciSymbol u k h) (EE.ricciSymbol u' k' h') :=
  P.sub_mat (P.mono_mat (P.smul_mat (P.dotProduct hk (P.mulVec hu hk)) hh) (by omega))
    (P.mono_mat (P.sym hk (P.gaugeSymbol hu hk hh)) (by omega))

include hg in
theorem symbol :
    P.mat (5 * p + 2 * q + r) (EE.symbol g u k h) (EE.symbol g' u' k' h') :=
  P.mono_mat (P.raise hu (P.rev hg hu (P.ricciSymbol hu hk hh))) (by omega)

end Symbol

end Rel

/-! ## Naturality under ring maps -/

section Map

variable {ι R S F : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
variable [FunLike F R S] [RingHomClass F R S] (f : F)

theorem map_half : f half = half :=
  RingHom.congr_fun (Subsingleton.elim
    ((RingHomClass.toRingHom f).comp (algebraMap ℚ R)) (algebraMap ℚ S)) _

def Rel.graph : Rel R S where
  r _ x y := f x = y
  mono h _ := h
  add := by rintro _ _ _ _ _ rfl rfl; exact map_add ..
  mul := by rintro _ _ _ _ _ _ rfl rfl; exact map_mul ..
  neg := by rintro _ _ _ rfl; exact map_neg ..
  zero := map_zero f
  one := map_one f
  half := map_half f

variable [Fintype ι]
variable (Λ μ : R)
  (g u : Matrix ι ι R) (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)
  (h : Matrix ι ι R) (dh : ι → Matrix ι ι R) (ddh : ι → ι → Matrix ι ι R)

theorem map_linInv :
    (linInv u h).map f = linInv (u.map f) (h.map f) := by
  ext i j
  apply (Rel.graph f).linInv (p := 0) (q := 0) <;> (repeat' intro) <;> exact rfl

theorem map_linVol :
    f (linVol μ u h) = linVol (f μ) (u.map f) (h.map f) := by
  apply (Rel.graph f).linVol (p := 0) <;> (repeat' intro) <;> exact rfl

theorem map_christ (i j k : ι) :
    f (christ u dg i j k) =
      christ (u.map f) (fun i => (dg i).map f) i j k := by
  apply (Rel.graph f).christ (p := 0) (q := 0) <;> (repeat' intro) <;> exact rfl

theorem map_dChrist (i j k l : ι) :
    f (dChrist u dg ddg i j k l) =
      dChrist (u.map f) (fun i => (dg i).map f) (fun i j => (ddg i j).map f) i j k l := by
  apply (Rel.graph f).dChrist (p := 0) <;> (repeat' intro) <;> exact rfl

theorem map_riemannUp (i j k l : ι) :
    f (riemannUp u dg ddg i j k l) =
      riemannUp (u.map f) (fun i => (dg i).map f) (fun i j => (ddg i j).map f) i j k l := by
  apply (Rel.graph f).riemannUp (p := 0) <;> (repeat' intro) <;> exact rfl

theorem map_riemann (i j k l : ι) :
    f (riemann g u dg ddg i j k l) =
      riemann (g.map f) (u.map f) (fun i => (dg i).map f) (fun i j => (ddg i j).map f) i j k l := by
  apply (Rel.graph f).riemann (p := 0) <;> (repeat' intro) <;> exact rfl

theorem map_ricci :
    (ricci u dg ddg).map f =
      ricci (u.map f) (fun i => (dg i).map f) (fun i j => (ddg i j).map f) := by
  ext i j
  apply (Rel.graph f).ricci (p := 0) <;> (repeat' intro) <;> exact rfl

theorem map_scalar :
    f (scalar u dg ddg) =
      scalar (u.map f) (fun i => (dg i).map f) (fun i j => (ddg i j).map f) := by
  apply (Rel.graph f).scalar (p := 0) <;> (repeat' intro) <;> exact rfl

theorem map_einstein :
    (einstein Λ g u dg ddg).map f =
      einstein (f Λ) (g.map f) (u.map f) (fun i => (dg i).map f) (fun i j => (ddg i j).map f) := by
  ext i j
  apply (Rel.graph f).einstein (p := 0) <;> (repeat' intro) <;> exact rfl

theorem map_density :
    (density Λ μ g u dg ddg).map f =
      density (f Λ) (f μ) (g.map f) (u.map f) (fun i => (dg i).map f)
        (fun i j => (ddg i j).map f) := by
  ext i j
  apply (Rel.graph f).density (p := 0) <;> (repeat' intro) <;> exact rfl

theorem map_lagr :
    f (lagr Λ μ u dg ddg) =
      lagr (f Λ) (f μ) (u.map f) (fun i => (dg i).map f) (fun i j => (ddg i j).map f) := by
  apply (Rel.graph f).lagr (p := 0) <;> (repeat' intro) <;> exact rfl

theorem map_linChrist (i j k : ι) :
    f (linChrist u dg h dh i j k) =
      linChrist (u.map f) (fun i => (dg i).map f) (h.map f) (fun i => (dh i).map f) i j k := by
  apply (Rel.graph f).linChrist (p := 0) <;> (repeat' intro) <;> exact rfl

theorem map_linDChrist (i j k l : ι) :
    f (linDChrist u dg ddg h dh ddh i j k l) =
      linDChrist (u.map f) (fun i => (dg i).map f) (fun i j => (ddg i j).map f)
        (h.map f) (fun i => (dh i).map f) (fun i j => (ddh i j).map f) i j k l := by
  apply (Rel.graph f).linDChrist (p := 0) <;> (repeat' intro) <;> exact rfl

theorem map_linRiemannUp (i j k l : ι) :
    f (linRiemannUp u dg ddg h dh ddh i j k l) =
      linRiemannUp (u.map f) (fun i => (dg i).map f) (fun i j => (ddg i j).map f)
        (h.map f) (fun i => (dh i).map f) (fun i j => (ddh i j).map f) i j k l := by
  apply (Rel.graph f).linRiemannUp (p := 0) <;> (repeat' intro) <;> exact rfl

theorem map_linRicci :
    (linRicci u dg ddg h dh ddh).map f =
      linRicci (u.map f) (fun i => (dg i).map f) (fun i j => (ddg i j).map f)
        (h.map f) (fun i => (dh i).map f) (fun i j => (ddh i j).map f) := by
  ext i j
  apply (Rel.graph f).linRicci (p := 0) <;> (repeat' intro) <;> exact rfl

theorem map_linScalar :
    f (linScalar u dg ddg h dh ddh) =
      linScalar (u.map f) (fun i => (dg i).map f) (fun i j => (ddg i j).map f)
        (h.map f) (fun i => (dh i).map f) (fun i j => (ddh i j).map f) := by
  apply (Rel.graph f).linScalar (p := 0) <;> (repeat' intro) <;> exact rfl

theorem map_linEinstein :
    (linEinstein Λ g u dg ddg h dh ddh).map f =
      linEinstein (f Λ) (g.map f) (u.map f) (fun i => (dg i).map f) (fun i j => (ddg i j).map f)
        (h.map f) (fun i => (dh i).map f) (fun i j => (ddh i j).map f) := by
  ext i j
  apply (Rel.graph f).linEinstein (p := 0) <;> (repeat' intro) <;> exact rfl

theorem map_linDensity :
    (linDensity Λ μ g u dg ddg h dh ddh).map f =
      linDensity (f Λ) (f μ) (g.map f) (u.map f)
        (fun i => (dg i).map f) (fun i j => (ddg i j).map f)
        (h.map f) (fun i => (dh i).map f) (fun i j => (ddh i j).map f) := by
  ext i j
  apply (Rel.graph f).linDensity (p := 0) <;> (repeat' intro) <;> exact rfl

theorem map_linLagr :
    f (linLagr Λ μ u dg ddg h dh ddh) =
      linLagr (f Λ) (f μ) (u.map f) (fun i => (dg i).map f) (fun i j => (ddg i j).map f)
        (h.map f) (fun i => (dh i).map f) (fun i j => (ddh i j).map f) := by
  apply (Rel.graph f).linLagr (p := 0) <;> (repeat' intro) <;> exact rfl

theorem map_boundary (i : ι) :
    f (boundary μ u dg h dh i) =
      boundary (f μ) (u.map f) (fun i => (dg i).map f) (h.map f) (fun i => (dh i).map f) i := by
  apply (Rel.graph f).boundary (p := 0) <;> (repeat' intro) <;> exact rfl

end Map

/-! ## Family version

For the polynomial on the right we often want to work pointwise on a family.
For example, when proving regularity on passing to the ring of germs,
or preserving a choice of representatives. We provide convenience lemmas here
(these also illustrate a short pattern for making further such lemmas).
-/

namespace Rel

variable {ι R S X : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
variable (P : Rel R (X → S)) {p q : ℕ}

def eval (x : X) : Rel (X → S) S :=
  graph (Pi.evalRingHom _ x)

theorem family {a : R} {b c : X → S} (h : P.r p a b)
    (e : ∀ x, (eval x).r p b (c x)) : P.r p a c := by
  have f : b = c := funext e
  exact f ▸ h

abbrev mat_pi {κ : Type} (p : ℕ) (a : Matrix ι κ R) (b : X → Matrix ι κ S) :=
  P.mat p a (Matrix.of fun i j x => b x i j)

abbrev vec_pi (p : ℕ) (a : ι → R) (b : X → ι → S) :=
  P.vec p a (fun i x => b x i)

variable {Λ μ : R} {Λ' μ' : X → S}
variable {g u h : Matrix ι ι R} {g' u' h' : X → Matrix ι ι S}
variable {dg dh : ι → Matrix ι ι R} {dg' dh' : X → ι → Matrix ι ι S}
variable {ddg ddh : ι → ι → Matrix ι ι R} {ddg' ddh' : X → ι → ι → Matrix ι ι S}

variable [Fintype ι]

theorem det_pi [DecidableEq ι] (hg : P.mat_pi p g g') :
    P.r (Fintype.card ι * p) g.det (fun x => (g' x).det) := by
  refine P.family (P.det hg) fun x => ?_
  apply (eval x).det (p := p)
  intro i j
  rfl

theorem adjugate_pi [DecidableEq ι] (hg : P.mat_pi p g g') :
    P.mat_pi (Fintype.card ι * p) g.adjugate (fun x => (g' x).adjugate) := by
  intro i j
  refine P.family (P.adjugate hg i j) fun x => ?_
  apply (eval x).adjugate (p := p)
  intro k l
  rfl

variable (hΛ : P.r p Λ Λ') (hμ : P.r p μ μ')
variable (hg : P.mat_pi p g g') (hu : P.mat_pi p u u')
variable (hdg : ∀ i, P.mat_pi p (dg i) (fun x => dg' x i))
variable (hddg : ∀ i j, P.mat_pi p (ddg i j) (fun x => ddg' x i j))
variable {Γ : ι → ι → ι → R} {Γ' : X → ι → ι → ι → S}
variable {v : ι → R} {v' : X → ι → S} {dv : ι → ι → R} {dv' : X → ι → ι → S}
variable (hΓ : ∀ i j k, P.r p (Γ i j k) (fun x => Γ' x i j k))
variable (hv : P.vec_pi p v v') (hdv : ∀ i, P.vec_pi p (dv i) (fun x => dv' x i))
variable (hh : P.mat_pi p h h')
variable (hdh : ∀ i, P.mat_pi p (dh i) (fun x => dh' x i))
variable (hddh : ∀ i j, P.mat_pi p (ddh i j) (fun x => ddh' x i j))

include hΛ hμ hg hu hdg hddg in
theorem density_pi :
    P.mat_pi (9 * p) (EE.density Λ μ g u dg ddg)
      (fun x => EE.density (Λ' x) (μ' x) (g' x) (u' x) (dg' x) (ddg' x)) := by
  intro i j
  refine P.family (P.density hΛ hμ hg hu hdg hddg i j) fun x => ?_
  apply (eval x).density (p := p) <;> (repeat' intro) <;> rfl

include hg hh in
theorem pair_pi :
    P.r (p + p) (EE.pair g h)
      (fun x => EE.pair (g' x) (h' x)) := by
  refine P.family (P.pair hg hh) fun x => ?_
  apply (eval x).pair (p := p) (q := p) <;> (repeat' intro) <;> rfl

include hu hh in
theorem raise_pi :
    P.mat_pi (2 * p + p) (EE.raise u h)
      (fun x => EE.raise (u' x) (h' x)) := by
  intro i j
  refine P.family (P.raise hu hh i j) fun x => ?_
  apply (eval x).raise (p := p) (q := p) <;> (repeat' intro) <;> rfl

include hg hu hh in
theorem rev_pi :
    P.mat_pi (2 * p + p) (EE.rev g u h)
      (fun x => EE.rev (g' x) (u' x) (h' x)) := by
  intro i j
  refine P.family (P.rev hg hu hh i j) fun x => ?_
  apply (eval x).rev (p := p) (q := p) <;> (repeat' intro) <;> rfl

include hu hh in
theorem linInv_pi :
    P.mat_pi (2 * p + p) (EE.linInv u h)
      (fun x => EE.linInv (u' x) (h' x)) := by
  intro i j
  refine P.family (P.linInv hu hh i j) fun x => ?_
  apply (eval x).linInv (p := p) (q := p) <;> (repeat' intro) <;> rfl

include hμ hu hh in
theorem linVol_pi :
    P.r (3 * p) (EE.linVol μ u h)
      (fun x => EE.linVol (μ' x) (u' x) (h' x)) := by
  refine P.family (P.linVol hμ hu hh) fun x => ?_
  apply (eval x).linVol (p := p) <;> (repeat' intro) <;> rfl

include hu hdg in
theorem christ_pi (i j k : ι) :
    P.r (p + p) (EE.christ u dg i j k)
      (fun x => EE.christ (u' x) (dg' x) i j k) := by
  refine P.family (P.christ hu hdg i j k) fun x => ?_
  apply (eval x).christ (p := p) (q := p) <;> (repeat' intro) <;> rfl

include hu hdg hddg in
theorem dChrist_pi (i j k l : ι) :
    P.r (4 * p) (EE.dChrist u dg ddg i j k l)
      (fun x => EE.dChrist (u' x) (dg' x) (ddg' x) i j k l) := by
  refine P.family (P.dChrist hu hdg hddg i j k l) fun x => ?_
  apply (eval x).dChrist (p := p) <;> (repeat' intro) <;> rfl

include hu hdg hddg in
theorem riemannUp_pi (i j k l : ι) :
    P.r (4 * p) (EE.riemannUp u dg ddg i j k l)
      (fun x => EE.riemannUp (u' x) (dg' x) (ddg' x) i j k l) := by
  refine P.family (P.riemannUp hu hdg hddg i j k l) fun x => ?_
  apply (eval x).riemannUp (p := p) <;> (repeat' intro) <;> rfl

include hg hu hdg hddg in
theorem riemann_pi (i j k l : ι) :
    P.r (5 * p) (EE.riemann g u dg ddg i j k l)
      (fun x => EE.riemann (g' x) (u' x) (dg' x) (ddg' x) i j k l) := by
  refine P.family (P.riemann hg hu hdg hddg i j k l) fun x => ?_
  apply (eval x).riemann (p := p) <;> (repeat' intro) <;> rfl

include hu hdg hddg in
theorem ricci_pi :
    P.mat_pi (4 * p) (EE.ricci u dg ddg)
      (fun x => EE.ricci (u' x) (dg' x) (ddg' x)) := by
  intro i j
  refine P.family (P.ricci hu hdg hddg i j) fun x => ?_
  apply (eval x).ricci (p := p) <;> (repeat' intro) <;> rfl

include hu hdg hddg in
theorem scalar_pi :
    P.r (5 * p) (EE.scalar u dg ddg)
      (fun x => EE.scalar (u' x) (dg' x) (ddg' x)) := by
  refine P.family (P.scalar hu hdg hddg) fun x => ?_
  apply (eval x).scalar (p := p) <;> (repeat' intro) <;> rfl

include hΛ hg hu hdg hddg in
theorem einstein_pi :
    P.mat_pi (6 * p) (EE.einstein Λ g u dg ddg)
      (fun x => EE.einstein (Λ' x) (g' x) (u' x) (dg' x) (ddg' x)) := by
  intro i j
  refine P.family (P.einstein hΛ hg hu hdg hddg i j) fun x => ?_
  apply (eval x).einstein (p := p) <;> (repeat' intro) <;> rfl

include hΛ hμ hu hdg hddg in
theorem lagr_pi :
    P.r (6 * p) (EE.lagr Λ μ u dg ddg)
      (fun x => EE.lagr (Λ' x) (μ' x) (u' x) (dg' x) (ddg' x)) := by
  refine P.family (P.lagr hΛ hμ hu hdg hddg) fun x => ?_
  apply (eval x).lagr (p := p) <;> (repeat' intro) <;> rfl

include hu hdg hh hdh in
theorem linChrist_pi (i j k : ι) :
    P.r (4 * p) (EE.linChrist u dg h dh i j k)
      (fun x => EE.linChrist (u' x) (dg' x) (h' x) (dh' x) i j k) := by
  refine P.family (P.linChrist hu hdg hh hdh i j k) fun x => ?_
  apply (eval x).linChrist (p := p) <;> (repeat' intro) <;> rfl

include hu hdg hddg hh hdh hddh in
theorem linDChrist_pi (i j k l : ι) :
    P.r (6 * p) (EE.linDChrist u dg ddg h dh ddh i j k l)
      (fun x => EE.linDChrist (u' x) (dg' x) (ddg' x) (h' x) (dh' x) (ddh' x) i j k l) := by
  refine P.family (P.linDChrist hu hdg hddg hh hdh hddh i j k l) fun x => ?_
  apply (eval x).linDChrist (p := p) <;> (repeat' intro) <;> rfl

include hu hdg hddg hh hdh hddh in
theorem linRiemannUp_pi (i j k l : ι) :
    P.r (6 * p) (EE.linRiemannUp u dg ddg h dh ddh i j k l)
      (fun x => EE.linRiemannUp (u' x) (dg' x) (ddg' x) (h' x) (dh' x) (ddh' x) i j k l) := by
  refine P.family (P.linRiemannUp hu hdg hddg hh hdh hddh i j k l) fun x => ?_
  apply (eval x).linRiemannUp (p := p) <;> (repeat' intro) <;> rfl

include hu hdg hddg hh hdh hddh in
theorem linRicci_pi :
    P.mat_pi (6 * p) (EE.linRicci u dg ddg h dh ddh)
      (fun x => EE.linRicci (u' x) (dg' x) (ddg' x) (h' x) (dh' x) (ddh' x)) := by
  intro i j
  refine P.family (P.linRicci hu hdg hddg hh hdh hddh i j) fun x => ?_
  apply (eval x).linRicci (p := p) <;> (repeat' intro) <;> rfl

include hu hdg hddg hh hdh hddh in
theorem linScalar_pi :
    P.r (7 * p) (EE.linScalar u dg ddg h dh ddh)
      (fun x => EE.linScalar (u' x) (dg' x) (ddg' x) (h' x) (dh' x) (ddh' x)) := by
  refine P.family (P.linScalar hu hdg hddg hh hdh hddh) fun x => ?_
  apply (eval x).linScalar (p := p) <;> (repeat' intro) <;> rfl

include hΛ hg hu hdg hddg hh hdh hddh in
theorem linEinstein_pi :
    P.mat_pi (8 * p) (EE.linEinstein Λ g u dg ddg h dh ddh)
      (fun x => EE.linEinstein (Λ' x) (g' x) (u' x) (dg' x) (ddg' x) (h' x) (dh' x) (ddh' x)) := by
  intro i j
  refine P.family (P.linEinstein hΛ hg hu hdg hddg hh hdh hddh i j) fun x => ?_
  apply (eval x).linEinstein (p := p) <;> (repeat' intro) <;> rfl

include hΛ hμ hg hu hdg hddg hh hdh hddh in
theorem linDensity_pi :
    P.mat_pi (11 * p) (EE.linDensity Λ μ g u dg ddg h dh ddh)
      (fun x => EE.linDensity (Λ' x) (μ' x) (g' x) (u' x) (dg' x) (ddg' x)
        (h' x) (dh' x) (ddh' x)) := by
  intro i j
  refine P.family (P.linDensity hΛ hμ hg hu hdg hddg hh hdh hddh i j) fun x => ?_
  apply (eval x).linDensity (p := p) <;> (repeat' intro) <;> rfl

include hΛ hμ hu hdg hddg hh hdh hddh in
theorem linLagr_pi :
    P.r (8 * p) (EE.linLagr Λ μ u dg ddg h dh ddh)
      (fun x => EE.linLagr (Λ' x) (μ' x) (u' x) (dg' x) (ddg' x) (h' x) (dh' x) (ddh' x)) := by
  refine P.family (P.linLagr hΛ hμ hu hdg hddg hh hdh hddh) fun x => ?_
  apply (eval x).linLagr (p := p) <;> (repeat' intro) <;> rfl

include hμ hu hdg hh hdh in
theorem boundary_pi (i : ι) :
    P.r (6 * p) (EE.boundary μ u dg h dh i)
      (fun x => EE.boundary (μ' x) (u' x) (dg' x) (h' x) (dh' x) i) := by
  refine P.family (P.boundary hμ hu hdg hh hdh i) fun x => ?_
  apply (eval x).boundary (p := p) <;> (repeat' intro) <;> rfl

include hΓ hh hdh in
theorem nabla_pi (i j k : ι) :
    P.r (p + p) (EE.nabla Γ h dh i j k)
      (fun x => EE.nabla (Γ' x) (h' x) (dh' x) i j k) := by
  refine P.family (P.nabla hΓ hh hdh i j k) fun x => ?_
  apply (eval x).nabla (p := p) (q := p) <;> (repeat' intro) <;> rfl

include hΓ hv hdv in
theorem nablaCov_pi (i j : ι) :
    P.r (p + p) (EE.nablaCov Γ v dv i j)
      (fun x => EE.nablaCov (Γ' x) (v' x) (dv' x) i j) := by
  refine P.family (P.nablaCov hΓ hv hdv i j) fun x => ?_
  apply (eval x).nablaCov (p := p) (q := p) <;> (repeat' intro) <;> rfl

include hΓ hv hdv in
theorem nablaVec_pi (i j : ι) :
    P.r (p + p) (EE.nablaVec Γ v dv i j)
      (fun x => EE.nablaVec (Γ' x) (v' x) (dv' x) i j) := by
  refine P.family (P.nablaVec hΓ hv hdv i j) fun x => ?_
  apply (eval x).nablaVec (p := p) (q := p) <;> (repeat' intro) <;> rfl

include hu hΓ hh hdh in
theorem divCov_pi (i : ι) :
    P.r (p + (p + p)) (EE.divCov u Γ h dh i)
      (fun x => EE.divCov (u' x) (Γ' x) (h' x) (dh' x) i) := by
  refine P.family (P.divCov hu hΓ hh hdh i) fun x => ?_
  apply (eval x).divCov (p := p) (q := p) (r := p) <;> (repeat' intro) <;> rfl

include hΓ hh hdh in
theorem divDen_pi (i : ι) :
    P.r (p + p) (EE.divDen Γ h dh i)
      (fun x => EE.divDen (Γ' x) (h' x) (dh' x) i) := by
  refine P.family (P.divDen hΓ hh hdh i) fun x => ?_
  apply (eval x).divDen (p := p) (q := p) <;> (repeat' intro) <;> rfl

include hv hdv hh hdh in
theorem lieCov_pi :
    P.mat_pi (p + p) (EE.lieCov v dv h dh)
      (fun x => EE.lieCov (v' x) (dv' x) (h' x) (dh' x)) := by
  intro i j
  refine P.family (P.lieCov hv hdv hh hdh i j) fun x => ?_
  apply (eval x).lieCov (p := p) (q := p) <;> (repeat' intro) <;> rfl

include hv hdv hh hdh in
theorem lieDen_pi :
    P.mat_pi (p + p) (EE.lieDen v dv h dh)
      (fun x => EE.lieDen (v' x) (dv' x) (h' x) (dh' x)) := by
  intro i j
  refine P.family (P.lieDen hv hdv hh hdh i j) fun x => ?_
  apply (eval x).lieDen (p := p) (q := p) <;> (repeat' intro) <;> rfl

end Rel

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE
