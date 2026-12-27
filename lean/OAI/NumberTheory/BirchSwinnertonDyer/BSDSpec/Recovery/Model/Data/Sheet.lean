module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Cut
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.DualNumber

/-!
# Standard étale coordinates

A page's surface is a standard étale algebra over the polynomial
ring in g variables. Conversely a standard étale presentation
over that polynomial ring gives this part of the certificate
(for any nonzero algebra so presented).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data

variable {n N : ℕ} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
open scoped Polynomial

abbrev Floor (n : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin n) R

abbrev stack : Clay n R ≃ₐ[R] Polynomial (Floor n R) :=
  MvPolynomial.finSuccEquiv R n

def spine (n) (z : R) (r : Root) : Polynomial (Floor n R) :=
  stack (rootPoly n z r)

/-! ## The leading term -/

section spines
open MvPolynomial

private def short (n d : ℕ) (t : Script) : Script :=
  t.filter (fun p => p.2.countP (fun i => min i n == 0) ≤ d)

private lemma short_eq (d t) :
    short n d t = t.filter (fun p => powers (var n) p.2 0 ≤ d) := by
  simp [short,powers_apply,Fin.ext_iff,var, Bool.beq_eq_decide_eq]

private lemma spine_eq (z : R) (r) :
    spine n z r = Polynomial.X ^ (r.1+1) +
      stack (printPoly n z (short n r.1 r.2)) := by
  have vz : var n 0 = 0 := var_val 0
  have e : rootPoly n z r = X 0 ^ (r.1+1) + printPoly n z (short n r.1 r.2) := by
    simp [rootPoly,printPoly,headTerms,spell,evalTerms,ink,short,vz]
  rw [spine,e,map_add,map_pow,stack,finSuccEquiv_X_zero]

lemma spine_degree [Nontrivial R] (z : R) (r) :
    Polynomial.IsMonicOfDegree (spine n z r) (r.1+1) := by
  rw [spine_eq]
  apply (Polynomial.isMonicOfDegree_X_pow _ _).add_right
  rw [stack,natDegree_finSuccEquiv,Nat.lt_succ_iff,degreeOf_le_iff,short_eq]
  intro m h
  obtain ⟨a,l,hl,rfl⟩ := support_spell _ _ h
  simpa using (List.mem_filter.mp hl).2

lemma rootPoly_ne [Nontrivial R] (z : R) (r) : rootPoly n z r ≠ 0 := by
  intro h
  exact (spine_degree (n := n) z r).monic.ne_zero (by rw [spine,h,map_zero])

lemma exists_spine {z : R} (hz : Function.Surjective (ink z))
    {f : Polynomial (Floor n R)} (hf : f.Monic) (hd : 0 < f.natDegree) :
    ∃ r, spine n z r = f := by
  obtain ⟨d,e⟩ : ∃ d, f.natDegree = d+1 := ⟨_-1, Nat.sub_add_cancel hd |>.symm⟩
  obtain ⟨q,h,hq⟩ :=
    Polynomial.IsMonicOfDegree.exists_natDegree_lt (Nat.succ_ne_zero d) ⟨e,hf⟩
  obtain ⟨p,rfl⟩ := stack.surjective q
  rw [stack,natDegree_finSuccEquiv,Nat.lt_succ_iff,degreeOf_le_iff] at hq
  obtain ⟨t,ht,hp⟩ := exists_spell hz var_surjective p
  have : short n d t = t := by
    rw [short_eq]
    exact List.filter_eq_self.mpr fun a ha => decide_eq_true (hq _ (hp a ha))
  exact ⟨(d,t),by rw [spine_eq]; dsimp only; rw [this,printPoly,ht,← h]⟩

end spines

open Polynomial

/-! ## Simple roots -/

private def Only (f g : R[X]) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra R A] (x y : A),
    aeval x f = 0 → IsUnit (aeval x g) → aeval y f = 0 →
    (y-x)^2 = 0 → y = x

private lemma only_standard (P : StandardEtalePair R) : Only P.f P.g := by
  intro A _ _ x y hx hu hy h
  have unit := StandardEtalePair.HasMap.isUnit_derivative_f P (x := x) ⟨hx,hu⟩
  have t := aeval_add_of_sq_eq_zero P.f x _ h
  rw [add_sub_cancel,hy,hx,zero_add] at t
  exact sub_eq_zero.mp (unit.mul_right_eq_zero.mp t.symm)

open DualNumber in
private lemma dual [Algebra R A] {f g : R[X]} (h : Only f g)
    (p : R[X] →ₐ[R] A)
    (hf : p f = 0) (hd : p (derivative f) = 0) (hg : IsUnit (p g)) :
    Subsingleton A := by
  let q := (IsScalarTower.toAlgHom R A A[ε]).comp p
  have hf' : aeval (q X) f = 0 := by rw [aeval_algHom_apply]; simp [q,hf]
  have hg' : IsUnit (aeval (q X) g) := by
    rw [aeval_algHom_apply,aeval_X_left_apply]
    exact hg.map (algebraMap A A[ε])
  have hy : aeval (q X + ε) f = 0 := by
    rw [aeval_add_of_sq_eq_zero f _ _ eps_pow_two,hf',aeval_algHom_apply]
    simp [q,hd]
  have e : (ε : A[ε]) = 0 := by simpa using h _ _ _ hf' hg' hy (by simp)
  have : (1 : A) = 0 := congrArg TrivSqZeroExt.snd e
  exact subsingleton_of_zero_eq_one this.symm

private lemma only_cond {f g : R[X]} (h : Only f g) :
    ∃ a b k, derivative f * a + f * b = g ^ k := by
  let I := Ideal.span {derivative f, f}
  let π := Ideal.Quotient.mkₐ R I
  let q := IsScalarTower.toAlgHom R (R[X] ⧸ I) (Localization.Away (π g))
  have hz (x) (hx : x ∈ ({derivative f,f} : Set R[X])) : q.comp π x = 0 := by
    have : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hx)
    rw [AlgHom.comp_apply,this,map_zero]
  have hu := dual h (q.comp π) (hz _ (by simp)) (hz _ (by simp))
    (IsLocalization.Away.algebraMap_isUnit (π g))
  obtain ⟨k,hk⟩ := (IsLocalization.subsingleton_iff (M := .powers (π g))).mp hu
  have : π (g ^ k) = 0 := by rw [map_pow]; exact hk
  obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp (show g ^ k ∈ I from Ideal.Quotient.eq_zero_iff_mem.mp this)
  exact ⟨a,b,k,by rw [mul_comm _ a, mul_comm _ b,e]⟩

def SimpleRoots (n : ℕ) (z : R) (s : Surface) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra R A] x y, Simple (n := n) (algebraMap R A z) s x y

lemma stack_eval [Algebra R A] [Algebra (Floor n R) A] [IsScalarTower R (Floor n R) A]
    (x : Vec n A)
    (h : ∀ j, x (Fin.succ j) = algebraMap (Floor n R) A (MvPolynomial.X j)) (p) :
    aeval (x 0) (stack p) = MvPolynomial.aeval (R := R) x p := by
  have : ((aeval (R := Floor n R) (x 0)).restrictScalars R).comp stack.toAlgHom =
      MvPolynomial.aeval x := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [MvPolynomial.aeval_X]
    change aeval (x 0) (stack (MvPolynomial.X j)) = x j
    cases j using Fin.cases with
    | zero => rw [stack,MvPolynomial.finSuccEquiv_X_zero,aeval_X]
    | succ j => rw [stack,MvPolynomial.finSuccEquiv_X_succ,aeval_C,h]
  exact DFunLike.congr_fun this p

private lemma simple_iff_only (n) (z : R) (s : Surface) :
    SimpleRoots n z s ↔ Only (spine n z s.1) (stack (printPoly n z s.2)) := by
  unfold spine
  constructor
  · intro h A _ _ x y hx hu hy hsq
    let := Algebra.compHom A (algebraMap R (Floor n R))
    have : IsScalarTower R (Floor n R) A := .of_algebraMap_eq' rfl
    let v (b) : Vec n A := Fin.cons b (fun j => algebraMap (Floor n R) A (MvPolynomial.X j))
    have eval (b p) : aeval b (stack p) = MvPolynomial.aeval (R := R) (v b) p := by
      simpa [v] using stack_eval (R := R) (v b) (by simp [v]) p
    rw [eval,aeval_root] at hx hy
    rw [eval,aeval_print] at hu
    let w : Vec (n+1) A := Fin.cons (↑(hu.unit⁻¹) : A) (v x)
    have tw : rowTail w = v x := by ext; simp [w,rowTail]
    have hw : OnSurface (algebraMap R A z) s w := by
      rw [OnSurface,tw]
      exact ⟨hx,by simp [w]⟩
    have e := h A w (v y) hw hy
    rw [tw] at e
    simpa [v] using e (by simp [v]) (by simpa [v])
  · intro h A _ _ x y hx hy he hs
    let f : Floor n R →ₐ[R] A := MvPolynomial.aeval fun j => rowTail x j.succ
    let := f.toAlgebra
    have : IsScalarTower R (Floor n R) A := .of_algebraMap_eq' f.comp_algebraMap.symm
    have hw (j) : rowTail x (Fin.succ j) = algebraMap (Floor n R) A (MvPolynomial.X j) :=
      by change _ = f _; simp [f]
    refine h A _ _ ?_ ?_ ?_ hs
    · rw [stack_eval _ hw,aeval_root]
      exact hx.1
    · rw [stack_eval _ hw,aeval_print]
      exact IsUnit.of_mul_eq_one _ hx.2
    · rw [stack_eval y (fun j => (he j).trans (hw j)),aeval_root]
      exact hy

/-! ## The presentation -/

abbrev Stair (f g : A[X]) := Localization.Away (AdjoinRoot.mk f g)

/-- A standard étale presentation over the n-variable polynomial ring. -/
def HasStair (n : ℕ) (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∃ P : StandardEtalePair (Floor n R), Nonempty (S ≃ₐ[R] Stair P.f P.g)

lemma hasStair_of_standard [Algebra R S] [Algebra (Floor n R) S]
    [IsScalarTower R (Floor n R) S] [Algebra.IsStandardEtale (Floor n R) S] :
    HasStair n R S := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation (Floor n R) S) := inferInstance
  exact ⟨P.P,⟨(P.equivRing.trans P.P.equivAwayAdjoinRoot).restrictScalars R⟩⟩

private lemma loc_equiv [Algebra R A] [Algebra R S] (e : A ≃ₐ[R] S)
    (x : A) (y : S) (he : e x = y) :
    Nonempty (Localization.Away x ≃ₐ[R] Localization.Away y) :=
  ⟨IsLocalization.algEquivOfAlgEquiv (M := .powers x) (T := .powers y) _ _ e
    (by rw [Submonoid.map_powers,he])⟩

private lemma sheet_stair (n) (z : R) (s : Surface) :
    Nonempty (SheetRing n z s ≃ₐ[R] Stair (spine n z s.1) (stack (printPoly n z s.2))) := by
  let e : (sheet n z s).Ring ≃ₐ[R] AdjoinRoot (spine n z s.1) :=
    Ideal.quotientEquivAlg _ _ stack (by simp [Cut.ideal,sheet,spine,Ideal.map_span])
  refine loc_equiv e _ _ ?_
  rfl

variable {s : Surface} {z : R}

lemma stair_of_simple [Nontrivial R] (h : SimpleRoots n z s) :
    HasStair n R (SheetRing n z s) := by
  rw [simple_iff_only] at h
  exact ⟨⟨_,(spine_degree _ _).monic,_,only_cond h⟩,sheet_stair ..⟩

private lemma pos (P : StandardEtalePair A) [Nontrivial (Stair P.f P.g)] :
    0 < P.f.natDegree := by
  apply P.monic_f.natDegree_pos.mpr
  let f := (algebraMap _ (Stair P.f P.g)).comp (AdjoinRoot.mk P.f)
  have : f P.f = 0 := by rw [RingHom.comp_apply,AdjoinRoot.mk_self,map_zero]
  intro h
  exact one_ne_zero ((f.map_one).symm.trans ((congrArg f h.symm).trans this))

lemma exists_surface [Algebra R S] [Nontrivial S] (hz : Function.Surjective (ink z))
    (h : HasStair n R S) :
    ∃ s, SimpleRoots n z s ∧ Nonempty (S ≃ₐ[R] SheetRing n z s) := by
  obtain ⟨P,⟨e⟩⟩ := h
  have := Function.Injective.nontrivial e.injective
  obtain ⟨r,hr⟩ := exists_spine hz P.monic_f (pos P)
  obtain ⟨u,hu⟩ := (stack.surjective.comp (print_surjective hz)) P.g
  have hu' : stack (printPoly n z u) = P.g := hu
  refine ⟨(r,u),?_,?_⟩
  · rw [simple_iff_only]
    simpa only [hr,hu'] using only_standard P
  · have aux := sheet_stair n z (r,u)
    dsimp only at aux
    rw [hr,hu'] at aux
    exact aux.map fun e' => e.trans e'.symm

/-! ## Page ↔ presentation -/

variable {M : Data} {i : M.Ix} {p : Page}

lemma SoundPage.simple (hp : M.SoundPage N i p) (hz : z*N=1) :
    SimpleRoots M.g z (pageSurface p) :=
  fun _ _ _ => (hp _ _ (sent hz _)).2

lemma SoundPage.presentation [Nontrivial R] (hp : M.SoundPage N i p) (hz : z*N=1) :
    HasStair M.g R (M.FaceRing i z p.1) := by
  obtain ⟨e⟩ := M.rings_equivalent hp hz
  obtain ⟨P,⟨e'⟩⟩ := stair_of_simple (hp.simple hz)
  exact ⟨P,⟨e.trans e'⟩⟩

lemma page_of_presentation {u} [Nontrivial (M.FaceRing i (slot N) u)]
    (h : HasStair M.g (Base N) (M.FaceRing i (slot N) u)) :
    ∃ p, M.SoundPage N i p ∧ p.1 = u := by
  obtain ⟨s,hs,⟨e⟩⟩ := exists_surface ink_slot_surjective h
  exact M.exists_page e hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
