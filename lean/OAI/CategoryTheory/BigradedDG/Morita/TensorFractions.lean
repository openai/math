import OAI.CategoryTheory.BigradedDG.Morita.Kunneth

/-!
Tensor products of two systems of denominators satisfy the fraction criterion on the tensor product
category.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function CentralFractions

attribute [local irreducible] QuasiFunctor.compose

section
variable {I J : Type} {A B C : IndexedCategory I}
variable {S T : Set (EndFamily A)} {F : QuasiFunctor A B id}

namespace TensorFractions
variable {i j : I}

lemma mul_cls (s t : EndFamily A) (i) : ((s*t) i).val = (s i).val ⋄ (t i).val := rfl

lemma left_bijective (x : CohomologyEnd A j) (h : IsUnit x) :
    Bijective (fun y : A.cohomHom i j => x.val ⋄ y) := by
  obtain ⟨v, hv, hv'⟩ := (invertible_iff_isUnit x.val).mpr h
  refine ⟨LeftInverse.injective (g := fun y => v ⋄ y) fun y => ?_, fun y => ⟨v ⋄ y, ?_⟩⟩
  · dsimp only
    rw [← cohomComp_assoc, hv', id_cohomComp]
  · dsimp only
    rw [← cohomComp_assoc, hv, id_cohomComp]

def IsTorsion (S : Set (EndFamily A)) (x : A.cohomHom i j) : Prop :=
  ∃ s ∈ S, (s j).val ⋄ x = 0

def ClearsDenominators (S : Set (EndFamily A)) (F : QuasiFunctor A B id) (y : B.cohomHom i j) :
    Prop :=
  ∃ s ∈ S, ∃ x, F.mapCohomology (s j).val ⋄ y = F.mapCohomology x

lemma IsTorsion.add (ore : OreSystem S) {x x' : A.cohomHom i j}
    (h : IsTorsion S x) (h' : IsTorsion S x') : IsTorsion S (x+x') := by
  obtain ⟨s, hs, e⟩ := h
  obtain ⟨t, ht, e'⟩ := h'
  refine ⟨s*t, ore.mul_mem hs ht, ?_⟩
  rw [map_add]
  conv_rhs => rw [← add_zero (0 : A.cohomHom i j)]
  apply congrArg₂
  · rw [ore.comm hs ht, mul_cls, cohomComp_assoc, e, map_zero]
  · rw [mul_cls, cohomComp_assoc, e', map_zero]

lemma ClearsDenominators.add (ore : OreSystem S) {y y' : B.cohomHom i j}
    (h : ClearsDenominators S F y) (h' : ClearsDenominators S F y') : ClearsDenominators S F
      (y+y') := by
  obtain ⟨s, hs, x, e⟩ := h
  obtain ⟨t, ht, x', e'⟩ := h'
  refine ⟨s*t, ore.mul_mem hs ht, (t j).val ⋄ x + (s j).val ⋄ x', ?_⟩
  rw [map_add, map_add]
  apply congrArg₂
  · rw [ore.comm hs ht, mul_cls, F.mapCohomology_mul, cohomComp_assoc, e, F.mapCohomology_mul]
    rfl
  · rw [mul_cls, F.mapCohomology_mul, cohomComp_assoc, e', F.mapCohomology_mul]
    rfl

lemma localization (ore : OreSystem S) (inv : InvertsAll S F)
    (ker : ∀ i j (x : A.cohomHom i j), F.mapCohomology x = 0 → IsTorsion S x)
    (sur : ∀ i j (y : B.cohomHom i j), ClearsDenominators S F y) : IsLocalization S F :=
  ⟨ore, inv, fun i j => ⟨fun s hs => left_bijective _ (inv s hs j), ker i j, sur i j⟩⟩

end TensorFractions

open TensorFractions

def TensorFractions.push (F : QuasiFunctor A B id) (s : EndFamily A) : EndFamily B :=
  fun i => F.onEnd i (s i)

attribute [local irreducible] QuasiFunctor.mapCohomology in
lemma IsLocalization.comp (l : IsLocalization S F) (sub : S ⊆ T) (ore : OreSystem T)
    {G : QuasiFunctor B C id} (m : IsLocalization (push F '' T) G) : IsLocalization T
      (F.compose G) := by
  let W : QuasiFunctor A C id := F.compose G
  change IsLocalization T W
  have comp {i j} (x : A.cohomHom i j) :
      W.mapCohomology x = G.mapCohomology (F.mapCohomology x) := F.compose_h ..
  refine TensorFractions.localization ore ?_ ?_ ?_
  · intro t ht i
    rw [show W.onEnd i (t i) = G.onEnd i (push F t i) from F.compose_h ..]
    exact m.inverts _ ⟨t, ht, rfl⟩ i
  · intro i j x hx
    rw [comp] at hx
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := (m.post i j).kernel_torsion _ hx
    have e' : F.mapCohomology ((t j).val ⋄ x) = 0 := by rw [F.mapCohomology_mul]; exact e
    obtain ⟨s, hs, e⟩ := (l.post i j).kernel_torsion _ e'
    exact ⟨s*t, ore.mul_mem (sub hs) ht, by rw [mul_cls, cohomComp_assoc]; exact e⟩
  · intro i j z
    obtain ⟨_, ⟨t, ht, rfl⟩, y, e⟩ := (m.post i j).clearsDenominators z
    obtain ⟨s, hs, x, e'⟩ := (l.post i j).clearsDenominators y
    refine ⟨s*t, ore.mul_mem (sub hs) ht, x, ?_⟩
    change G.mapCohomology (F.mapCohomology (t j).val) ⋄ z = G.mapCohomology y at e
    change F.mapCohomology (s j).val ⋄ y = F.mapCohomology x at e'
    rw [comp, comp, mul_cls, F.mapCohomology_mul, G.mapCohomology_mul, ←e']
    refine (cohomComp_assoc ..).trans (Eq.trans ?_ (G.mapCohomology_mul ..).symm)
    exact congrArg (C.mul _) e

def TensorFractions.pull (f : J → I) (s : EndFamily A) : EndFamily (A.restrict f) :=
  fun j => s (f j)

lemma OreSystem.restrict (h : OreSystem S) (f : J → I) : OreSystem (pull f '' S) where
  one_mem := ⟨1, h.one_mem, rfl⟩
  mul_mem := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩; exact ⟨_, h.mul_mem hs ht, rfl⟩
  comm := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩; exact congrArg (pull f) (h.comm hs ht)
  degree := by
    rintro _ ⟨s, hs, rfl⟩; obtain ⟨n, hn⟩ := h.degree hs; exact ⟨n, fun _ => hn _⟩
  locallyNilpotent := by
    rintro _ ⟨s, hs, rfl⟩ i j; exact h.locallyNilpotent hs (f i) (f j)

lemma IsLocalization.restrict (l : IsLocalization S F) (f : J → I) :
    IsLocalization (pull f '' S) (F.sub f f id) := by
  refine TensorFractions.localization (l.ore.restrict f) ?_ ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩ i
    exact l.inverts s hs (f i)
  · intro i j x hx
    obtain ⟨s, hs, h⟩ := (l.post (f i) (f j)).kernel_torsion x hx
    exact ⟨_, ⟨s, hs, rfl⟩, h⟩
  · intro i j y
    obtain ⟨s, hs, h⟩ := (l.post (f i) (f j)).clearsDenominators y
    exact ⟨_, ⟨s, hs, rfl⟩, h⟩

lemma TensorFractions.empty_localization (A : IndexedCategory I) :
    IsLocalization {1} A.identity := by
  have e {i j} (x : A.cohomHom i j) : A.identity.mapCohomology x = x := by
    have y : A.one j ⋄ A.identity.mapCohomology x = x ⋄ A.one i := A.identity.lift_mark x
    exact (id_cohomComp _).symm.trans (y.trans (cohomComp_id _))
  refine TensorFractions.localization ⟨rfl, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_
  · simp
  · simp
  · rintro _ rfl
    exact ⟨0, A.one_degree⟩
  · rintro _ rfl i j x
    exact ⟨1, sub_eq_zero.mpr ((id_cohomComp x).trans (cohomComp_id x).symm)⟩
  · rintro _ rfl i; exact IsUnit.map _ isUnit_one
  · intro i j x hx
    exact ⟨1, rfl, (id_cohomComp _).trans ((e x).symm.trans hx)⟩
  · intro i j y
    exact ⟨1, rfl, y, by rw [e, e]; exact id_cohomComp _⟩

end

/-! ## Tensor product -/

namespace TensorFractions

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
variable [Module ℂ X] [Module ℂ Y] [Module ℂ Z]

def KilledByPower (d : Module.End ℂ Z) (z : Z) := ∃ n, d^[n] z = 0

lemma killedByPower_zero (d : Module.End ℂ Z) : KilledByPower d 0 := ⟨0, rfl⟩

lemma KilledByPower.add {d : Module.End ℂ Z} {z z'} (h : KilledByPower d z)
    (h' : KilledByPower d z') :
    KilledByPower d (z+z') := by
  obtain ⟨n, a⟩ := h
  obtain ⟨m, b⟩ := h'
  refine ⟨m+n, ?_⟩
  rw [←Module.End.pow_apply, map_add, Module.End.pow_apply,
    iterate_add_apply, a, iterate_fixed (map_zero d), zero_add,
    Module.End.pow_apply, add_comm, iterate_add_apply, b, iterate_fixed (map_zero d)]

lemma killedByPower_crossProduct (f : X →ₗ[ℂ] Y →ₗ[ℂ] Z) (d : Module.End ℂ Z)
    (d₁ l : Module.End ℂ X) (d₂ r : Module.End ℂ Y)
    (p : Function.Commute l d₁) (q : Function.Commute r d₂)
    (step : ∀ x y, d (f x y) = f (d₁ x) (r y) + f (l x) (d₂ y))
    (x y) (hx : KilledByPower d₁ x) (hy : KilledByPower d₂ y) : KilledByPower d (f x y) := by
  obtain ⟨n, h⟩ := hx
  obtain ⟨m, k⟩ := hy
  induction n generalizing x y m with
  | zero => change x = 0 at h; simp [h, killedByPower_zero]
  | succ n ihn =>
    induction m generalizing x y with
    | zero => change y = 0 at k; simp [k, killedByPower_zero]
    | succ m ihm =>
      suffices KilledByPower d (d (f x y)) by
        obtain ⟨a, ha⟩ := this; exact ⟨a+1, ha⟩
      rw [step]
      apply KilledByPower.add
      · apply ihn (m := m+1) _ _ h
        rw [←q.iterate_right, k, map_zero]
      · exact ihm _ _ (by rw [←p.iterate_right, h, map_zero]) k

end TensorFractions

section
variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}
variable {i i' i'' : I} {j j' j'' : J}

namespace TensorFractions

def EvenAntidiagonal (x : Cohomology (A.homComplex i i')) : Prop :=
  ∃ n, Homogeneous (antidiagonal n) x

def tensorClass : A.cohomHom i i' →ₗ[ℂ] B.cohomHom j j' →ₗ[ℂ] (A ⊠ B).cohomHom (i, j) (i', j') :=
  crossProduct

@[elab_as_elim] lemma induction_tensorClass (p : (A ⊠ B).cohomHom (i, j) (i', j') → Prop)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (braid : ∀ x y, p (TensorFractions.tensorClass x y)) (z) : p z :=
  Kunneth.induction p zero add braid z

lemma pure_one : EvenAntidiagonal (A.one i) := ⟨0, A.one_degree i⟩

lemma crossProduct_mul (x : A.cohomHom i' i'') (y : B.cohomHom j' j'') (z : A.cohomHom i i')
    (w : B.cohomHom j j')
    (h : EvenAntidiagonal y ∨ EvenAntidiagonal z) :
    (A ⊠ B).mul (i := (i, j)) (j := (i', j')) (k := (i'', j''))
      (TensorFractions.tensorClass x y) (TensorFractions.tensorClass z w) =
        TensorFractions.tensorClass (x ⋄ z) (y ⋄ w) := by
  rcases h with ⟨n,g⟩ | ⟨n,g⟩
  · induction z using (A.homComplex i i').coh.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ h =>
      have e := Kunneth.tensor_mul x g h w
      rw [antidiagonal_cross, one_smul] at e
      exact e
  · induction y using (B.homComplex j' j'').coh.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ h =>
      have e := Kunneth.tensor_mul x h g w
      rw [koszulSign_comm, antidiagonal_cross, one_smul] at e
      exact e

lemma crossProduct_unit {x : CohomologyEnd A i} {y : CohomologyEnd B j} (h : IsUnit x)
    (k : IsUnit y) :
    IsUnit (toEnd (A := A ⊠ B) (i := (i, j)) (TensorFractions.tensorClass x.val y.val)) := by
  let x' : AlgebraCohomology (A.endAlgebra i) := x
  let y' : AlgebraCohomology (B.endAlgebra j) := y
  change IsUnit (Morita.tensorClass x' y')
  rw [Kunneth.tensorClass_eq]
  have h' : IsUnit x' := h
  have k' : IsUnit y' := k
  exact (h'.map _).mul (k'.map _)

def commutator (s : A.cohomHom i i) (t : A.cohomHom i' i') : Module.End ℂ (A.cohomHom i i') :=
  A.mul t - A.mul.flip s

lemma commutator_eq (s : A.cohomHom i i) (t : A.cohomHom i' i') (x) :
    commutator s t x = t ⋄ x - x ⋄ s := rfl

lemma locallyNilpotent_crossProduct {s : A.cohomHom i i} {t : A.cohomHom i' i'}
    {u : B.cohomHom j j} {v : B.cohomHom j' j'}
    (h : A.LocallyNilpotentCommutator s t) (k : B.LocallyNilpotentCommutator u v)
    (gs : EvenAntidiagonal s) (gv : EvenAntidiagonal v) :
    (A ⊠ B).LocallyNilpotentCommutator (i := (i, j)) (j := (i', j'))
      (TensorFractions.tensorClass s u) (TensorFractions.tensorClass t v) := by
  let d :=
    commutator (A := A ⊠ B) (i := (i, j)) (i' := (i', j')) (TensorFractions.tensorClass s u)
      (TensorFractions.tensorClass t v)
  intro z
  change KilledByPower d z
  induction z using induction_tensorClass with
  | zero => exact killedByPower_zero _
  | add _ _ a b => exact a.add b
  | braid x y =>
    refine killedByPower_crossProduct TensorFractions.tensorClass d (commutator s t) (A.mul t)
      (commutator u v) (B.mul.flip u)
      ?_ ?_ ?_ x y (h x) (k y)
    · intro a
      rw [commutator_eq, commutator_eq, map_sub, cohomComp_assoc]
    · intro a
      rw [commutator_eq, commutator_eq, map_sub]
      change (v ⋄ a) ⋄ u - (a ⋄ u) ⋄ u = _
      rw [cohomComp_assoc v]
      rfl
    · intro a b
      dsimp only [d, LinearMap.flip_apply]
      rw [commutator_eq, commutator_eq, commutator_eq,
        crossProduct_mul _ _ _ _ (.inl gv), crossProduct_mul _ _ _ _ (.inr gs),
        map_sub, LinearMap.sub_apply, map_sub]
      abel

def pair (s : EndFamily A) (t : EndFamily B) : EndFamily (A ⊠ B) :=
  fun p => TensorFractions.tensorClass (s p.1).val (t p.2).val

lemma pair_one : pair (1 : EndFamily A) (1 : EndFamily B) = 1 := rfl

lemma pair_mul (s s' : EndFamily A) (t t' : EndFamily B)
    (h : ∀ j, EvenAntidiagonal (t j).val) :
    pair s t * pair s' t' = pair (s*s') (t*t') :=
  funext fun _ => crossProduct_mul _ _ _ _ (.inl (h _))

def pairs (S : Set (EndFamily A)) (T : Set (EndFamily B)) :=
  Set.image2 pair S T

end TensorFractions

open TensorFractions
variable {S : Set (EndFamily A)} {T : Set (EndFamily B)}

lemma OreSystem.exists_degree (h : OreSystem S) {s} (hs : s ∈ S) :
    ∃ n, ∀ i, Homogeneous (antidiagonal n) (s i).val := by
  obtain ⟨n, g⟩ := h.degree hs
  rw [antidiagonal_rev] at g
  exact ⟨_, g⟩

lemma OreSystem.antidiagonal (h : OreSystem S) {s} (hs : s ∈ S) (i) :
    EvenAntidiagonal (s i).val := by
  obtain ⟨n, g⟩ := h.exists_degree hs
  exact ⟨n, g i⟩

lemma OreSystem.tensor (a : OreSystem S) (b : OreSystem T) : OreSystem (pairs S T) where
  one_mem := ⟨_, a.one_mem, _, b.one_mem, pair_one⟩
  mul_mem := by
    rintro _ _ ⟨s, hs, t, ht, rfl⟩ ⟨s', hs', t', ht', rfl⟩
    rw [pair_mul _ _ _ _ (b.antidiagonal ht)]
    exact ⟨_, a.mul_mem hs hs', _, b.mul_mem ht ht', rfl⟩
  comm := by
    rintro _ _ ⟨s, hs, t, ht, rfl⟩ ⟨s', hs', t', ht', rfl⟩
    rw [pair_mul _ _ _ _ (b.antidiagonal ht), pair_mul _ _ _ _ (b.antidiagonal ht'),
      a.comm hs hs', b.comm ht ht']
  degree := by
    rintro _ ⟨s, hs, t, ht, rfl⟩
    obtain ⟨n, gn⟩ := a.exists_degree hs
    obtain ⟨m, gm⟩ := b.exists_degree ht
    exact ⟨-(n+m), fun _ => by
      rw [antidiagonal_rev, neg_neg, antidiagonal_add]
      exact (gn _).crossProduct (gm _)⟩
  locallyNilpotent := by
    rintro _ ⟨s, hs, t, ht, rfl⟩ i j
    exact locallyNilpotent_crossProduct (a.locallyNilpotent hs _ _) (b.locallyNilpotent ht _ _)
      (a.antidiagonal hs _) (b.antidiagonal ht _)

namespace TensorFractions

variable {C : IndexedCategory I} {D : IndexedCategory J}

def cohomMap (F : QuasiFunctor A C id) : A.cohomHom i i' →ₗ[ℂ] C.cohomHom i i' :=
  F.mapCohomology.toLinearMap

lemma cohomMap_tensorClass (F : QuasiFunctor A C id) (G : QuasiFunctor B D id)
    (x : A.cohomHom i i') (y : B.cohomHom j j') :
    cohomMap (F.tensor G) (TensorFractions.tensorClass x y) = TensorFractions.tensorClass
      (cohomMap F x) (cohomMap G y) :=
  Kunneth.crossProduct_h F G x y

lemma pseudo_inverse {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module ℂ X] [Module ℂ Y] (f : X →ₗ[ℂ] Y) :
    ∃ g : Y →ₗ[ℂ] X, ∀ x, f (g (f x)) = f x := by
  obtain ⟨u, hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  obtain ⟨g, hg⟩ := u.exists_extend
  refine ⟨g, fun x => ?_⟩
  have e := LinearMap.congr_fun hg (f.rangeRestrict x)
  change g (f x) = _ at e
  rw [e]
  exact congrArg Subtype.val (LinearMap.congr_fun hu (f.rangeRestrict x))

open scoped TensorProduct

def tensorEquiv :
    (A.cohomHom i i' ⊗[ℂ] B.cohomHom j j') ≃ₗ[ℂ] (A ⊠ B).cohomHom (i, j) (i', j') :=
  LinearEquiv.ofBijective (Kunneth.tensorComparison (A.homComplex i i') (B.homComplex j j')).map
    Kunneth.tensorComparison_bijective

lemma tensorEquiv_tmul (x : A.cohomHom i i') (y : B.cohomHom j j') :
    tensorEquiv (x ⊗ₜ[ℂ] y) = TensorFractions.tensorClass x y := rfl

lemma tensor_cohomMap_map (f : A.cohomHom i i' →ₗ[ℂ] C.cohomHom i i')
    (g : B.cohomHom j j' →ₗ[ℂ] D.cohomHom j j') :
    ∃ u : (A ⊠ B).cohomHom (i, j) (i', j') →ₗ[ℂ] (C ⊠ D).cohomHom (i, j) (i', j'),
      ∀ x y, u (TensorFractions.tensorClass x y) = TensorFractions.tensorClass (f x) (g y) := by
  refine ⟨tensorEquiv.toLinearMap ∘ₗ TensorProduct.map f g ∘ₗ tensorEquiv.symm.toLinearMap,
    fun x y => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, ←tensorEquiv_tmul, LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul, tensorEquiv_tmul]

variable {F : QuasiFunctor A C id} {G : QuasiFunctor B D id}

lemma tensor_isTorsion (a : IsLocalization S F) (b : IsLocalization T G)
    {z : (A ⊠ B).cohomHom (i, j) (i', j')}
    (hz : cohomMap (F.tensor G) z = 0) :
    IsTorsion (pairs S T) z := by
  obtain ⟨f, hf⟩ := pseudo_inverse (cohomMap (i := i) (i' := i') F)
  obtain ⟨g, hg⟩ := pseudo_inverse (cohomMap (i := j) (i' := j') G)
  obtain ⟨u, hu⟩ := tensor_cohomMap_map f g
  have ore := a.ore.tensor b.ore
  suffices IsTorsion (pairs S T) (z - u (cohomMap (F.tensor G) z)) by
    rwa [hz, map_zero, sub_zero] at this
  clear hz
  induction z using induction_tensorClass with
  | zero =>
    rw [map_zero, map_zero, sub_zero]
    exact ⟨_, ore.one_mem, map_zero _⟩
  | add _ _ h k =>
    rw [map_add, map_add, add_sub_add_comm]
    exact h.add ore k
  | braid x y =>
    rw [cohomMap_tensorClass, hu]
    have ex : cohomMap F (x - f (cohomMap F x)) = 0 := by rw [map_sub,hf,sub_self]
    have ey : cohomMap G (y - g (cohomMap G y)) = 0 := by rw [map_sub,hg,sub_self]
    obtain ⟨s, hs, e⟩ := (a.post _ _).kernel_torsion _ ex
    obtain ⟨t, ht, e'⟩ := (b.post _ _).kernel_torsion _ ey
    simp only [map_sub, sub_eq_zero] at e e'

    refine ⟨_, ⟨s, hs, t, ht, rfl⟩, ?_⟩
    change TensorFractions.tensorClass (s i').val (t j').val ⋄ _ = 0
    have gt := b.ore.antidiagonal ht j'
    rw [map_sub, crossProduct_mul _ _ _ _ (.inl gt), crossProduct_mul _ _ _ _ (.inl gt), e, e',
        sub_self]

lemma EvenAntidiagonal.map {x : A.cohomHom i i'} (h : EvenAntidiagonal x)
    (F : QuasiFunctor A C id) :
    EvenAntidiagonal (cohomMap F x) :=
  let ⟨n, g⟩ := h
  ⟨n, F.mapCohomology.map_degree g⟩

lemma tensor_clearsDenominators (a : IsLocalization S F) (b : IsLocalization T G)
    (z : (C ⊠ D).cohomHom (i, j) (i', j')) :
    ClearsDenominators (pairs S T) (F.tensor G) z := by
  have ore := a.ore.tensor b.ore
  induction z using induction_tensorClass with
  | zero =>
    exact ⟨_, ore.one_mem, 0, (map_zero _).trans (map_zero _).symm⟩
  | add _ _ h k => exact h.add ore k
  | braid x y =>
    obtain ⟨s, hs, p, e⟩ := (a.post _ _).clearsDenominators x
    obtain ⟨t, ht, q, e'⟩ := (b.post _ _).clearsDenominators y
    refine ⟨_, ⟨s, hs, t, ht, rfl⟩, TensorFractions.tensorClass p q, ?_⟩
    change cohomMap (F.tensor G) (TensorFractions.tensorClass _ _) ⋄ _ = cohomMap (F.tensor G) _
    rw [cohomMap_tensorClass, cohomMap_tensorClass, crossProduct_mul _ _ _ _
        (.inl ((b.ore.antidiagonal ht _).map G))]
    exact congrArg₂ (fun x y => TensorFractions.tensorClass x y) e e'

end TensorFractions
variable {C : IndexedCategory I} {D : IndexedCategory J} {F : QuasiFunctor A C id}
  {G : QuasiFunctor B D id}

lemma IsLocalization.externalTensor (a : IsLocalization S F) (b : IsLocalization T G) :
    IsLocalization (pairs S T) (F.tensor G) := by
  refine TensorFractions.localization (a.ore.tensor b.ore) ?_
    (fun _ _ _ h => tensor_isTorsion a b h)
    (fun _ _ z => tensor_clearsDenominators a b z)
  rintro _ ⟨s, hs, t, ht, rfl⟩ ⟨i, j⟩
  change IsUnit (toEnd (cohomMap (F.tensor G) (TensorFractions.tensorClass (s i).val (t j).val)))
  rw [cohomMap_tensorClass]
  exact crossProduct_unit (a.inverts s hs i) (b.inverts t ht j)

end

/-! ## DGA tensor product -/

open TensorFractions

namespace TensorFractions
variable {A B : Morita.DGAlgebra}
variable {X : Set (AlgebraCohomology A)} {Y : Set (AlgebraCohomology B)}

def factors (X : Set (AlgebraCohomology A)) (Y : Set (AlgebraCohomology B)) :=
  (includeLeft A B).ring '' X ∪ (includeRight A B).ring '' Y

lemma of_closure (x : AlgebraCohomology A) (hx : x ∈ Submonoid.closure X)
    (f : AlgebraCohomology A →ₐ[ℂ] AlgebraCohomology B) (h : f '' X ⊆ Y) :
    f x ∈ Submonoid.closure Y := by
  induction hx using Submonoid.closure_induction with
  | mem z hz => exact Submonoid.subset_closure (h ⟨z,hz,rfl⟩)
  | one => rw [map_one]; exact Submonoid.one_mem _
  | mul _ _ _ _ a b => rw [map_mul]; exact Submonoid.mul_mem _ a b

lemma generatedFamilies_le {S : Set (EndFamily A)} (ore : OreSystem S)
    (h : ∀ x ∈ X, (fun _ => x : EndFamily A) ∈ S) : generatedFamilies X ⊆ S := by
  intro s hs
  change (fun _ => s ()) ∈ S
  change s () ∈ Submonoid.closure X at hs
  exact Submonoid.closure_induction h ore.one_mem (fun _ _ _ _ a b => ore.mul_mem a b) hs

lemma factors_eq (a : OreSystem (generatedFamilies X)) (b : OreSystem (generatedFamilies Y)) :
    generatedFamilies (factors X Y) =
      pull (fun _ : Unit => ((), ())) '' pairs (generatedFamilies X) (generatedFamilies Y) := by
  apply Set.Subset.antisymm
  · apply generatedFamilies_le ((a.tensor b).restrict _)
    rintro _ (⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩)
    · rw [includeLeft_apply]
      have : (fun _ => x : EndFamily A) ∈ generatedFamilies X := Submonoid.subset_closure hx
      exact ⟨_, ⟨_, this, _, b.one_mem, rfl⟩, rfl⟩
    · rw [includeRight_apply]
      have : (fun _ => y : EndFamily B) ∈ generatedFamilies Y := Submonoid.subset_closure hy
      exact ⟨_, ⟨_, a.one_mem, _, this, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    change Morita.tensorClass (s ()) (t ()) ∈ Submonoid.closure (factors X Y)
    rw [Kunneth.tensorClass_eq]
    exact Submonoid.mul_mem _ (of_closure _ (X := X) hs _ (fun _ => Or.inl))
      (of_closure _ (X := Y) ht _ (fun _ => Or.inr))

end TensorFractions

lemma IsLocalization.tensor {A B C D : Morita.DGAlgebra} {X : Set (AlgebraCohomology A)}
    {Y : Set (AlgebraCohomology B)}
    {F : AlgebraMorphism A C} {G : AlgebraMorphism B D} (a : IsLocalization (generatedFamilies X) F)
      (b : IsLocalization (generatedFamilies Y) G) :
    IsLocalization (generatedFamilies (factors X Y)) (AlgebraMorphism.prod F G) := by
  rw [factors_eq a.ore b.ore]
  exact (a.externalTensor b).restrict _

lemma TensorFractions.constantFamilies_eq {A : Morita.DGAlgebra} {X : Set (AlgebraCohomology A)}
    (h : OreSystem (constantFamilies X)) : constantFamilies X = generatedFamilies X :=
  Set.Subset.antisymm (fun _ hx => Submonoid.subset_closure hx)
    (generatedFamilies_le h (fun _ hx => hx))

lemma IsLocalization.of_generated {A B : Morita.DGAlgebra} {F : AlgebraMorphism A B}
    {X : Set (AlgebraCohomology A)}
    (a : IsLocalization (constantFamilies X) F) : IsLocalization (generatedFamilies X) F := by rwa [←constantFamilies_eq a.ore]

end

end OAI.CategoryTheory.BigradedDG.Morita
