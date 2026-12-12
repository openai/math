import OAI.CategoryTheory.BigradedDG.Morita.TensorFractions

/-!
For commuting actions, local nilpotence of their difference on algebra generators extends to the
algebra they generate.
-/

/-! ## Commuting perturbations -/

namespace OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open TensorFractions (KilledByPower)

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {p q : Module.End ℂ V}

lemma nilpotentAt_of_step {x} (h : KilledByPower p (p x)) : KilledByPower p x := by
  obtain ⟨n, e⟩ := h
  exact ⟨n+1, e⟩

lemma nilpotentAt_mul (c : Commute p q) {x}
    (h : KilledByPower q x) : KilledByPower (p*q) x := by
  obtain ⟨n, e⟩ := h
  refine ⟨n, ?_⟩
  rw [← Module.End.pow_apply, c.mul_pow, Module.End.mul_apply,
    Module.End.pow_apply q, e, map_zero]

lemma function_commute (c : Commute p q) : Function.Commute p q :=
  fun x => DFunLike.congr_fun c.eq x

lemma nilpotentAt_add (c : Commute p q) {x}
    (h : KilledByPower p x) (k : KilledByPower q x) : KilledByPower (p+q) x := by
  obtain ⟨n, e⟩ := h
  obtain ⟨m, d⟩ := k
  induction n generalizing x m with
  | zero =>
    change x = 0 at e
    rw [e]; exact TensorFractions.killedByPower_zero _
  | succ n ih =>
    induction m generalizing x with
    | zero =>
      change x = 0 at d
      rw [d]; exact TensorFractions.killedByPower_zero _
    | succ m ih' =>
      apply nilpotentAt_of_step
      rw [LinearMap.add_apply]
      apply KilledByPower.add
      · apply ih (m := m+1) e
        rw [← (function_commute c).iterate_right, d, map_zero]
      · apply ih' _ d
        rw [(function_commute c).iterate_left, e, map_zero]

lemma locallyNilpotent_mul (c : Commute p q) (h : Morita.LocallyNilpotent q) :
    Morita.LocallyNilpotent (p*q : Module.End ℂ V) :=
  fun x => nilpotentAt_mul c (h x)

lemma locallyNilpotent_add (c : Commute p q) (h : Morita.LocallyNilpotent p)
    (k : Morita.LocallyNilpotent q) :
    Morita.LocallyNilpotent (p+q : Module.End ℂ V) := fun x => nilpotentAt_add c (h x) (k x)

section

variable {R : Type} [CommRing R] [_root_.Algebra ℂ R]
  (f g : R →ₐ[ℂ] Module.End ℂ V) (c : ∀ x y, Commute (f x) (g y))

private lemma commute_image (a b) : Commute (f a) (f b) :=
  (Commute.all _ _).map f

include c

private lemma commute_sub (x y) :
    Commute (f x - g x) (f y - g y) :=
  Commute.sub_left ((commute_image f _ _).sub_right (c _ _))
    ((c _ _).symm.sub_right (commute_image g _ _))

/-- Agreement locus up to locally nilpotent commuting difference. -/
def agreementSubalgebra (c : ∀ x y, Commute (f x) (g y)) : Subalgebra ℂ R where
  carrier := {x | LocallyNilpotent (f x - g x : Module.End ℂ V)}
  algebraMap_mem' a := by
    change Morita.LocallyNilpotent (f _ - g _ : Module.End ℂ V)
    rw [f.commutes, g.commutes, sub_self]
    intro; exact ⟨1, rfl⟩
  add_mem' := by
    intro a b ha hb
    change Morita.LocallyNilpotent (f (a+b) - g (a+b) : Module.End ℂ V)
    rw [map_add, map_add, add_sub_add_comm]
    exact locallyNilpotent_add (commute_sub f g c ..) ha hb
  mul_mem' := by
    intro a b ha hb
    change Morita.LocallyNilpotent (f (a*b) - g (a*b) : Module.End ℂ V)
    have cg (a b) : Commute (g b) (f a - g a) :=
      (c _ _).symm.sub_right (commute_image g _ _)
    have cf (a b) : Commute (f a) (f b - g b) :=
      (commute_image f _ _).sub_right (c _ _)
    rw [show f (a*b) - g (a*b) =
        g b * (f a - g a) + f a * (f b - g b) by
        rw [map_mul, map_mul, mul_sub, mul_sub, (c ..).eq, (commute_image g a b).eq]
        abel]
    refine locallyNilpotent_add ?_ (locallyNilpotent_mul (cg _ _) ha)
      (locallyNilpotent_mul (cf _ _) hb)
    exact ((c _ _).symm.mul_right (cg _ _)).mul_left
      ((cf _ _).symm.mul_right (commute_sub f g c ..))
  zero_mem' := by
    change Morita.LocallyNilpotent (f _ - g _ : Module.End ℂ V); rw [map_zero, map_zero, sub_self]; intro; exact ⟨1, rfl⟩
  one_mem' := by
    change Morita.LocallyNilpotent (f _ - g _ : Module.End ℂ V); rw [map_one, map_one, sub_self]; intro; exact ⟨1, rfl⟩

omit c in
lemma locallyNilpotent_polynomial {σ : Type} (f g : MvPolynomial σ ℂ →ₐ[ℂ] Module.End ℂ V)
    (commute : ∀ x y, Commute (f x) (g y))
    (h : ∀ i, Morita.LocallyNilpotent (f (MvPolynomial.X i) - g (MvPolynomial.X i) :
          Module.End ℂ V))
    (x) :
    Saturation.NilpotentDifference (f x) (g x) := by
  refine ⟨function_commute (commute ..), ?_⟩
  let S := agreementSubalgebra f g commute
  change x ∈ S
  induction x using MvPolynomial.induction_on with
  | C a => exact S.algebraMap_mem _
  | add => apply S.add_mem <;> assumption
  | mul_X _ i ih => exact S.mul_mem ih (h i)

end

/-! ## DG actions -/

section
variable {I : Type} {C : IndexedCategory I} {i j : I}
  {R : Type} [CommRing R] [_root_.Algebra ℂ R]

def postcompose : CohomologyEnd C j →ₐ[ℂ] Module.End ℂ (C.cohomHom i j) := by
  let f : CohomologyEnd C j →ₗ[ℂ] Module.End ℂ (C.cohomHom i j) := C.mul
  exact AlgHom.ofLinearMap f
    (DFunLike.ext _ _ (fun x => id_cohomComp x))
    (fun a b => DFunLike.ext _ _ (fun x => cohomComp_assoc a.val b.val x))

def precompose (f : R →ₐ[ℂ] CohomologyEnd C i) :
    R →ₐ[ℂ] Module.End ℂ (C.cohomHom i j) := by
  let m : CohomologyEnd C i →ₗ[ℂ] Module.End ℂ (C.cohomHom i j) := C.mul.flip
  refine AlgHom.ofLinearMap (m.comp f.toLinearMap) ?_ ?_
  · change m (f 1) = _
    rw [map_one]
    exact DFunLike.ext _ _ fun x => cohomComp_id _
  · intro a b
    change m (f (a*b)) = _
    rw [mul_comm, map_mul]
    exact DFunLike.ext _ _ fun x => (cohomComp_assoc x (f b).val (f a).val).symm

lemma commute_actions (a : CohomologyEnd C j) (f : R →ₐ[ℂ] CohomologyEnd C i) (b : R) :
    Commute (postcompose a) (precompose f b) :=
  DFunLike.ext _ _ fun x => (cohomComp_assoc a.val x (f b).val).symm

lemma locallyNilpotentCommutator_polynomial {σ : Type}
    (f : MvPolynomial σ ℂ →ₐ[ℂ] CohomologyEnd C i)
    (g : MvPolynomial σ ℂ →ₐ[ℂ] CohomologyEnd C j)
    (h : ∀ k, C.LocallyNilpotentCommutator (f (MvPolynomial.X k)).val (g (MvPolynomial.X k)).val)
    (x : MvPolynomial σ ℂ) :
    C.LocallyNilpotentCommutator (f x).val (g x).val :=
  (locallyNilpotent_polynomial (postcompose.comp g) (precompose f) (fun _ _ => commute_actions ..) h
      x).gap

open scoped IsMulCommutative in
lemma locallyNilpotentCommutator_adjoin {s : Set (CohomologyEnd C i × CohomologyEnd C j)}
    (commute : ∀ x ∈ s, ∀ y ∈ s, Commute x y)
    (h : ∀ x ∈ s, C.LocallyNilpotentCommutator x.1.val x.2.val)
    (x) (hx : x ∈ Algebra.adjoin ℂ s) :
    C.LocallyNilpotentCommutator x.1.val x.2.val := by
  let S := Algebra.adjoin ℂ s
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin ℂ (fun _ a _ b _ => commute _ a _ b)
  let f := (AlgHom.fst ..).comp S.val
  let g := (AlgHom.snd ..).comp S.val
  let W := agreementSubalgebra (postcompose.comp g) (precompose f) (fun _ _ => commute_actions ..)
  have hs : S ≤ W.map S.val := Algebra.adjoin_le fun y hy =>
    ⟨⟨y, Algebra.subset_adjoin hy⟩, h y hy, rfl⟩
  obtain ⟨u, hu, rfl⟩ := hs hx
  exact hu

end

lemma locallyNilpotentCommutator_pullback {I J : Type} {C : IndexedCategory I}
    {D : IndexedCategory J} {f : I → J} (F : QuasiFunctor C D f)
    {i j} (inj : Function.Injective (F.mapCohomology (i := i) (i' := j)))
    {x : C.cohomHom i i} {y : C.cohomHom j j} (h : D.LocallyNilpotentCommutator (F.mapCohomology x)
        (F.mapCohomology y)) : C.LocallyNilpotentCommutator x y := by
  have step : Function.Semiconj F.mapCohomology (fun z => y ⋄ z - z ⋄ x)
      (fun z => F.mapCohomology y ⋄ z - z ⋄ F.mapCohomology x) :=
    fun _ => by rw [map_sub,F.mapCohomology_mul,F.mapCohomology_mul]
  intro z
  obtain ⟨n, e⟩ := h (F.mapCohomology z)
  exact ⟨n, inj (((step.iterate_right n z).trans e).trans (map_zero _).symm)⟩

end

end OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence
