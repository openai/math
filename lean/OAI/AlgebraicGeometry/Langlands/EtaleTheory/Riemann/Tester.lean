module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Extend
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Interpolating endpoint places -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

namespace Tester

variable {L M : Type} [Field L] [Field M]

abbrev PS (A : Type) [CommRing A] := PowerSeries A
abbrev family (L : Type) [Field L] := PS (Polynomial L)

abbrev const (L : Type) [Field L] : PS L →+* family L := PowerSeries.map Polynomial.C

abbrev atPt (a : L) : family L →+* PS L := PowerSeries.map (Polynomial.evalRingHom a)

def line (L : Type) [Field L] : family L := PowerSeries.C Polynomial.X

@[simp] lemma at_const (a : L) (s : PS L) : atPt a (const L s) = s := by
  ext; simp [atPt,const]

@[simp] lemma at_line (a : L) : atPt a (line L) = PowerSeries.C a := by
  simp [line,atPt]

lemma many {S : Set L} (h : S.Infinite) {y : family L} (k : ∀ a ∈ S, atPt a y = 0) :
    y = 0 := by
  ext n : 1
  rw [map_zero]
  exact Polynomial.eq_zero_of_infinite_isRoot _ (h.mono (fun a m => by
    simpa [atPt] using congrArg (PowerSeries.coeff n) (k a m)))

variable (j : PS L →+* M)

abbrev evals (a) := j.comp (atPt a)

@[simp] lemma evals_const (a : L) (s : PS L) : evals j a (const L s) = j s := by simp [evals]

inductive LC : ℕ → (L → M) → Prop
  | zero : LC 0 0
  | add {n g} (c : M) (y : family L) (h : LC n g) :
      LC (n+1) (fun a => g a + c * evals j a y)

variable {j} {n m : ℕ} {g h : L → M}

lemma LC.plus (hg : LC j n g) (hh : LC j m h) : LC j (n+m) (g+h) := by
  induction hh with
  | zero => simpa
  | add c y _ ih =>
    rw [← Nat.add_assoc]
    convert LC.add c y ih using 1
    funext a
    exact (add_assoc ..).symm

lemma LC.term (hg : LC j n g) (c : M) (y : family L) :
    LC j n (fun a => g a * (c * evals j a y)) := by
  induction hg with
  | zero => simp; exact .zero
  | add d z _ ih =>
    convert LC.add (d*c) (z*y) ih using 1
    funext a; rw [map_mul,add_mul,mul_mul_mul_comm d]

lemma LC.mul (hg : LC j n g) (hh : LC j m h) : LC j (n*m) (g*h) := by
  induction hh with
  | zero => simp; exact .zero
  | add c y _ ih =>
    rw [Nat.mul_succ]
    convert ih.plus (hg.term c y) using 1
    exact funext fun _ => mul_add ..

lemma LC.elimTerm (hg : LC j n g) (b : L) (y : family L) :
    LC j n (fun a => g a * evals j b y - g b * evals j a y) := by
  induction hg with
  | zero => simp; exact .zero
  | add c z _ ih =>
    convert LC.add c (z*const L (atPt b y) - const L (atPt b z)*y) ih using 1
    funext a
    rw [map_sub,map_mul,map_mul,evals_const,evals_const]
    simp only [evals,RingHom.comp_apply]
    ring

lemma rigid (hj : Function.Injective j) {S : Set L} (hs : S.Infinite)
    (hg : LC j n g) (van : ∀ a ∈ S, g a = 0) (a) : g a = 0 := by
  induction n generalizing g with
  | zero => cases hg; rfl
  | succ n ih =>
    cases hg with
    | @add _ g c y h =>
      dsimp only at van ⊢
      by_cases k : ∀ b ∈ S, atPt b y = 0
      · rw [many hs k] at van ⊢
        simp only [map_zero,mul_zero,add_zero] at van ⊢
        exact ih h van
      push Not at k
      obtain ⟨b,m,nb⟩ := k
      have e (t) : g t * evals j b y - g b * evals j t y =
          (g t + c * evals j t y) * evals j b y := by
        rw [eq_neg_of_add_eq_zero_left (van b m)]
        ring
      have z := ih (h.elimTerm b y) (fun t m => (e t).trans (by rw [van t m,zero_mul]))
      exact (mul_eq_zero.mp ((e a).symm.trans z)).resolve_right
        ((map_ne_zero_iff _ hj).mpr nb)

lemma lc_unit (j : PS L →+* M) (c) (y) : LC j 1 (fun a => c * evals j a y) := by
  simpa using LC.add (j := j) c y LC.zero

variable (j)

def ring (j : PS L →+* M) : Subalgebra M (L → M) where
  carrier := { g | ∃ n, LC j n g }
  add_mem' := fun ⟨_,h⟩ ⟨_,k⟩ => ⟨_,h.plus k⟩
  mul_mem' := fun ⟨_,h⟩ ⟨_,k⟩ => ⟨_,h.mul k⟩
  algebraMap_mem' c := ⟨1,by change LC j 1 (fun _ => c); simpa using lc_unit j c 1⟩

variable [Infinite L] (hj : Function.Injective j)
include hj in
lemma domain : IsDomain (ring j) := by
  have : NoZeroDivisors (ring j) := ⟨fun {x y} e => by
    let S := { a | x.val a = 0 }
    by_cases h : S.Infinite
    · obtain ⟨_,m⟩ := x.property
      exact Or.inl (Subtype.ext (funext (rigid hj h m (fun _ g => g))))
    · obtain ⟨_,m⟩ := y.property
      have k : Sᶜ.Infinite := (Set.not_infinite.mp h).infinite_compl
      exact Or.inr (Subtype.ext (funext (rigid hj k m (fun a g =>
        (mul_eq_zero.mp (congrFun (congrArg Subtype.val e) a)).resolve_left g))))⟩
  exact NoZeroDivisors.to_isDomain _

def read : family L →+* ring j :=
  (RingHom.pi (evals j)).codRestrict (ring j) (fun y => ⟨1,by
    change LC j 1 (fun a => evals j a y)
    simpa only [one_mul] using lc_unit j 1 y⟩)

def endpt (a : L) : ring j →ₐ[M] M :=
  (Pi.evalAlgHom M (fun _ : L => M) a).comp (ring j).val

include hj in
lemma read_inj : Function.Injective (read j) :=
  (injective_iff_map_eq_zero _).mpr (fun _ h => many (Set.infinite_univ) (fun a _ =>
    hj ((congrFun (congrArg Subtype.val h) a).trans (map_zero j).symm)))

def param : Polynomial M →ₐ[M] ring j := Polynomial.aeval (read j (line L))

lemma param_inj : Function.Injective (param j) := by
  refine (injective_iff_map_eq_zero _).mpr (fun p h => ?_)
  apply Polynomial.eq_zero_of_infinite_isRoot
  let f := j.comp PowerSeries.C
  refine (Set.infinite_range_of_injective f.injective).mono ?_
  rintro _ ⟨a,rfl⟩
  have e : (endpt j a).comp (param j) = Polynomial.aeval (f a) := by
    ext
    rw [AlgHom.comp_apply,param,Polynomial.aeval_X,Polynomial.aeval_X]
    change j _ = _
    rw [at_line]; rfl
  simpa using (show Polynomial.aeval (f a) p = 0 by rw [← e,AlgHom.comp_apply,h,map_zero])

/-- Parameters in a big field. -/
structure Screen (j : PS L →+* M) (T : Type) [Field T] [Algebra (RatFunc M) T] where
  showFamily : family L →+* T
  inj : Function.Injective showFamily
  time : showFamily (line L) = algebraMap (RatFunc M) T RatFunc.X
  here (s) : showFamily (const L s) = algebraMap (RatFunc M) T (RatFunc.C (j s))
  place (a : L) : Place T M
  base (a y) :
    algebraMap (RatFunc M) T (RatFunc.C y) ∈ (place a).dom ∧
    place a (algebraMap (RatFunc M) T (RatFunc.C y)) = y
  view (a y) :
    showFamily y ∈ (place a).dom ∧ place a (showFamily y) = j (atPt a y)

variable [IsAlgClosed M]
include hj

lemma screen_aux {T : Type} [Field T] (e : ring j →+* T) (he : Function.Injective e) :
    ∃ _ : Algebra (RatFunc M) T, Nonempty (Screen j T) := by
  let f := e.comp (param j).toRingHom
  have hi : Function.Injective f := he.comp (param_inj j)
  have hf : nonZeroDivisors _ ≤ (nonZeroDivisors T).comap f := by
    intro x m
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero m))
  let r := RatFunc.liftRingHom f hf
  have c (x) : r (RatFunc.C x) = e (algebraMap M _ x) :=
    (RatFunc.liftRingHom_C ..).trans (congrArg e ((param j).commutes x))
  choose p g using fun a => Place.along e he (endpt j a).toRingHom
  let := r.toAlgebra
  refine ⟨r.toAlgebra, e.comp (read j), he.comp (read_inj j hj), ?_, ?_, p, ?_, fun a y => g a _⟩
  · exact ((RatFunc.liftRingHom_X f hf).trans (congrArg e (Polynomial.aeval_X _))).symm
  · intro s
    refine Eq.trans ?_ (c _).symm
    change e _ = _
    exact congrArg e (Subtype.ext (funext fun a => evals_const j a s))
  · intro a y
    change r _ ∈ _ ∧ p a (r _) = _
    rw [c]; exact g a _

omit hj [IsAlgClosed M] in
lemma embed (R : Type) [CommRing R] [IsDomain R] :
    ∃ (T : Type) (_ : Field T) (_ : IsAlgClosed T) (f : R →+* T), Function.Injective f := by
  let S := FractionRing R
  let T := AlgebraicClosure S
  exact ⟨T,inferInstance,inferInstance,(algebraMap S T).comp (algebraMap R S),
    (algebraMap S T).injective.comp (IsFractionRing.injective ..)⟩

lemma screen :
    ∃ (T : Type) (_ : Field T) (_ : Algebra (RatFunc M) T) (_ : IsAlgClosed T),
      Nonempty (Screen j T) := by
  have := domain j hj
  obtain ⟨T,_,_,e,h⟩ := embed (ring j)
  obtain ⟨_,s⟩ := screen_aux j hj e h
  exact ⟨_,_,_,inferInstance,s⟩

end Tester
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

