module

public import OAI.NumberTheory.Beal.Cone.Batch
public import OAI.NumberTheory.Beal.Gauss.Valid
public import OAI.NumberTheory.Beal.Gauss.Coefficients
public import OAI.NumberTheory.Beal.Cone.Costs

/-!
## Tensor presentations of trials and batches

Place tap labels alongside tensor products of trial coefficients; the total
over assignments is the polynomial tensor used at a finite rear stage.
For batches take products first and sum only over prescribed assignment words.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Trial
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis

variable {A B ν X : Type} [Field A] [Field B]
    (T : Trial A ν X)

abbrev gears : Fam (MvPolynomial ν A) X :=
  Fam.tpi (fun s => .atom (T.site s) (T.coeff s))

theorem gears_unit : ∃ k, ∀ x, T.gears.coeff x k = 1 := by
  choose k hk using T.unit
  exact ⟨k, fun x => Finset.prod_eq_one (fun s _ => hk s x)⟩

variable [Finite X] (R : Rows X) (r : ℝ)

def listen : View Plane X := T.tap ⊔ R.backs r

omit [Finite X] in
theorem listen_sep : (T.listen R r).Separates := fun _ _ h =>
  T.sep _ _ fun a => (h a).1

def tape : Fam (MvPolynomial ν A) X :=
  (Fam.view _ (T.listen R r)).tmul T.gears

variable {n : ℕ}

def batchTape (s : Finset (Fin n → X)) :=
  (T.tape R r).batch s

theorem tape_ne [Nonempty X] : (T.tape R r).total ≠ 0 := by
  obtain ⟨k,hk⟩ := T.gears_unit
  let x : X := Classical.ofNonempty
  unfold tape
  refine Function.ne_iff.mpr ⟨((T.listen R r).encode x, k), ?_⟩
  rw [Fam.total_view_tmul_encode _ (T.listen_sep R r), hk]
  exact one_ne_zero

theorem batchTape_ne {s : Finset (Fin n → X)} (hs : s.Nonempty) :
    (T.batchTape R r s).total ≠ 0 := by
  obtain ⟨w,hw⟩ := hs
  obtain ⟨k,hk⟩ := T.gears_unit
  unfold batchTape tape
  refine Function.ne_iff.mpr ⟨(fun i => ((T.listen R r).encode (w i), k)), ?_⟩
  rw [Fam.total_batch_encode _ (T.listen_sep R r) w hw (fun _ => k)]
  rw [Finset.prod_eq_one (fun i _ => hk (w i))]
  exact one_ne_zero

theorem tape_coeff_int (x : X) (i) : (T.tape R r).coeff x i ∈ intPoly ν A := by
  refine (intPoly ν A).mul_mem ?_ ((intPoly ν A).prod_mem (fun s _ => T.integral s _ _))
  simp only [Fam.view, Fam.basis]
  split
  · exact (intPoly ν A).one_mem
  · exact (intPoly ν A).zero_mem

theorem tape_int (i) : (T.tape R r).total i ∈ intPoly ν A := by
  let := Fintype.ofFinite X
  rw [Fam.total_apply]
  exact (intPoly ν A).sum_mem fun _ _ => T.tape_coeff_int ..

theorem batchTape_int (s : Finset (Fin n → X)) (i) :
    (T.batchTape R r s).total i ∈ intPoly ν A := by
  rw [Fam.total_apply]
  refine (intPoly ν A).sum_mem fun w _ => ?_
  change ∏ j, (T.tape R r).coeff (w.val j) (i j) ∈ _
  exact (intPoly ν A).prod_mem fun _ _ => T.tape_coeff_int ..

variable [Finite ν] (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)

omit [Finite X] in
theorem gears_gen :
    (∑ s, (T.leg a p w s).atSite (T.site s)).Gen (T.gears.mapCoeff (a.eval w)) := by
  refine (Body.gen_sum fun s => (T.gen_leg a p w s).atSite (T.site s)).reindex
    (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  intro x i
  exact (map_prod (a.eval w) _ _).symm

theorem tape_gen : ((T.body a p w).backed R r).Gen
    ((Fam.view _ (T.listen R r)).tmul (T.gears.mapCoeff (a.eval w))) := by
  rw [Body.backed, body, add_right_comm, ← Body.view_sup]
  exact (Body.view_gen _ _).add (T.gears_gen ..)

variable [Costs]

theorem tape_ord :
    ((T.body a p w).backed R r).ord =
    poly a p (T.tape R r).lay (T.tape R r).total w := by
  rw [Costs.ord_eq (T.tape_gen ..)]
  exact congrArg (p.price.real (T.tape R r).lay)
    (funext fun _ => Fam.total_view_tmul_map T.gears (a.eval w) _)

theorem batchTape_ord (s : Finset (Fin n → X)) :
    (((T.body a p w).backed R r).batch s).ord =
    poly a p (T.batchTape R r s).lay (T.batchTape R r s).total w := by
  rw [Costs.ord_eq ((T.tape_gen ..).batch s)]
  exact congrArg (p.price.real (T.batchTape R r s).lay)
    (funext fun _ => Fam.total_batch_map T.gears (a.eval w) s _)

end OAI.NumberTheory.Beal.Gauss.Trial
