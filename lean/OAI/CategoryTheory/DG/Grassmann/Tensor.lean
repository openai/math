import OAI.CategoryTheory.DG.Grassmann.ChainMaps

/-!
The tensor pairing of envelopes is universal for maps even-linear in each variable.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

namespace Grassmann
variable {X Y Z : Cochain}

section
variable {R : Type*} [AddCommMonoid R] [Module ℂ R]
  (f : Support → Support → X →ₗ[ℂ] Y →ₗ[ℂ] R)

def extend₂ : Grassmann X →ₗ[ℂ] Grassmann Y →ₗ[ℂ] R :=
  extend (fun s => (extend (fun t => (f s t).flip)).flip)

lemma extend₂_monomial {s t} {x : X} {y : Y}
    (hx : X.parity x = paritySign s • x)
    (hy : Y.parity y = paritySign t • y) :
    extend₂ f (monomial s x) (monomial t y) = f s t x y := by
  rw [extend₂, extend_monomial hx, LinearMap.flip_apply, extend_monomial hy, LinearMap.flip_apply]

end

def pairLinear : Grassmann X →ₗ[ℂ] Grassmann Y →ₗ[ℂ] Grassmann (X ⊗ Y) :=
  extend₂ (fun s t => wedgeSign s t •
    (((LinearMap.llcomp ℂ Y (X ⊗ Y : Cochain) (Grassmann (X ⊗ Y)))
      (monomial (s ∆ t))).comp (product X Y).e))

/-- Pair into tensor product. -/
def pair (x : Grassmann X) (y : Grassmann Y) : Grassmann (X ⊗ Y) := pairLinear x y

abbrev tensorVec : X →ₗ[ℂ] Y →ₗ[ℂ] (X ⊗ Y : Cochain) := (product X Y).e

lemma pair_monomial {s t} {x : X} {y : Y}
    (hx : X.parity x = paritySign s • x)
    (hy : Y.parity y = paritySign t • y) :
    pair (monomial s x) (monomial t y) =
      wedgeSign s t • monomial (s ∆ t) (tensorVec x y) := by
  rw [pair, pairLinear, extend₂_monomial _ hx hy]; rfl

@[simp] lemma pair_zero (x : Grassmann X) : pair x (0 : Grassmann Y) = 0 :=
  map_zero (pairLinear x)

@[simp] lemma zero_pair (y : Grassmann Y) : pair (0 : Grassmann X) y = 0 :=
  map_zero (pairLinear.flip y)

@[simp] lemma pair_add (x : Grassmann X) (y z : Grassmann Y) :
    pair x (y+z) = pair x y + pair x z := _root_.map_add (pairLinear x) _ _

@[simp] lemma add_pair (x u : Grassmann X) (y : Grassmann Y) :
    pair (x+u) y = pair x y + pair u y := _root_.map_add (pairLinear.flip y) _ _

@[simp] lemma pair_smul (x : Grassmann X) (c : ℂ) (y : Grassmann Y) :
    pair x (c • y) = c • pair x y := _root_.map_smul (pairLinear x) _ _

@[simp] lemma smul_pair (c : ℂ) (x : Grassmann X) (y : Grassmann Y) :
    pair (c • x) y = c • pair x y := _root_.map_smul (pairLinear.flip y) _ _

@[fun_prop] lemma evenLinear_pair_left (y : Grassmann Y) :
    EvenLinear (fun x : Grassmann X => pair x y) := by
  apply EvenLinear.mkLinear (pairLinear.flip y)
  intro r hr x
  change pair (wedgeMul r x) y = wedgeMul r (pair x y)
  induction x using induction with
  | add => simp [*]
  | gen s x hx =>
    induction y using induction with
    | add => simp [*]
    | gen t y hy =>
      have hx' : X.parity x = paritySign (r ∆ s) • x := by
        rw [paritySign_symmDiff, hr, one_mul, hx]
      rw [wedgeMul_monomial hr, pair_monomial hx hy, smul_pair, pair_monomial hx' hy,
          _root_.map_smul, wedgeMul_monomial hr,
        smul_smul, smul_smul, wedgeSign_assoc, symmDiff_assoc]

@[fun_prop] lemma evenLinear_pair_right (x : Grassmann X) :
    EvenLinear (fun y : Grassmann Y => pair x y) := by
  apply EvenLinear.mkLinear (pairLinear x)
  intro r hr y
  change pair x (wedgeMul r y) = wedgeMul r (pair x y)
  induction x using induction with
  | add => simp [*]
  | gen s x hx =>
    induction y using induction with
    | add => simp [*]
    | gen t y hy =>
      have hy' : Y.parity y = paritySign (r ∆ t) • y := by
        rw [paritySign_symmDiff, hr, one_mul, hy]
      rw [wedgeMul_monomial hr, pair_monomial hx hy, pair_smul, pair_monomial hx hy',
          _root_.map_smul, wedgeMul_monomial hr,
        smul_smul, smul_smul, ← wedgeSign_assoc, ← wedgeSign_assoc,
        ← symmDiff_assoc, ← symmDiff_assoc, symmDiff_comm r s, wedgeSign_even hr s]

lemma paritySign_d {s} {x : X} (hx : X.parity x = paritySign s • x) (a : ℝ) :
    X.parity (X.d x) = paritySign ({a} ∆ s) • X.d x := by
  rw [X.parity_d, hx, _root_.map_smul, paritySign_symmDiff, paritySign_singleton, neg_one_mul,
      neg_smul]

lemma d_tensorVec (x : X) (y : Y) :
    (X ⊗ Y : Cochain).d (tensorVec x y) = tensorVec (X.d x) y + tensorVec (X.parity x) (Y.d y) :=
  (product X Y).deriv x y

lemma wedgeDiff_pair (a) (x : Grassmann X) (y : Grassmann Y) :
    wedgeDiff a (pair x y) = pair (wedgeDiff a x) y + pair x (wedgeDiff a y) := by
  induction x using induction with
  | add => simp [*]; abel
  | gen s x hx =>
    induction y using induction with
    | add => simp [*]; abel
    | gen t y hy =>
      rw [pair_monomial hx hy, _root_.map_smul, wedgeDiff_monomial, wedgeDiff_monomial,
          wedgeDiff_monomial, smul_pair, pair_smul,
        pair_monomial (paritySign_d hx a) hy, pair_monomial hx (paritySign_d hy a), d_tensorVec, hx,
        _root_.map_smul, LinearMap.smul_apply, _root_.map_add, _root_.map_smul]
      rw [smul_smul, smul_smul, smul_smul, ← wedgeSign_assoc ({a}) s t,
        ← wedgeSign_assoc s {a} t, smul_add, ← symmDiff_assoc, ← symmDiff_assoc]
      congr 1
      rw [wedgeSign_odd (paritySign_singleton a) s, symmDiff_comm s {a}, smul_smul]
      congr 1
      rcases paritySign_cases s with h | h <;> rw [h] <;> ring

lemma wedgeDiff_pair_wedgeDiff (a) (x : Grassmann X) (y : Grassmann Y) :
    pair (wedgeDiff a x) (wedgeDiff a y) = 0 := by
  have h := wedgeDiff_sq a (pair x y)
  rw [wedgeDiff_pair, _root_.map_add, wedgeDiff_pair, wedgeDiff_pair, wedgeDiff_sq, wedgeDiff_sq,
      zero_pair, pair_zero,
    zero_add, add_zero, ← two_smul ℂ, smul_eq_zero] at h
  exact h.resolve_left (by norm_num)

lemma tensorVec_mem {i j} {x : X} {y : Y} (hx : x ∈ X.G i) (hy : y ∈ Y.G j) :
    tensorVec x y ∈ (X ⊗ Y : Cochain).G (i+j) := (product X Y).deg hx hy

@[simp] lemma transform_pair (u : Symmetry) (x : Grassmann X) (y : Grassmann Y) :
    transform u (pair x y) = pair (transform u x) (transform u y) := by
  induction x using induction_graded with
  | add => simp [*]
  | gen s i x hx hs =>
    induction y using induction_graded with
    | add => simp [*]
    | gen t j y hy ht =>
      have k := pair_monomial (matchesParity hx hs) (matchesParity hy ht)
      cases u with
      | flip =>
        rw [transform_flip, transform_flip, smul_pair, pair_smul, k, _root_.map_smul,
            transform_flip, generatorSign_symmDiff]
        module
      | weight =>
        rw [transform_weight hx, transform_weight hy, smul_pair, pair_smul, k, _root_.map_smul,
          transform_weight (tensorVec_mem hx hy), weight_add]
        module
      | diff =>
        simp only [transform_diff, wedgeDiff_pair, add_pair, pair_add, smul_pair, pair_smul,
            wedgeDiff_pair_wedgeDiff]
        module

end Grassmann

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

namespace Grassmann
variable {X Y Z W : Cochain}

@[simp] lemma map_hom_inv (e : X ≅ Y) (x : Grassmann X) :
    map e.inv (map e.hom x) = x := by rw [← map_comp,e.hom_inv_id,map_id]

@[simp] lemma map_inv_hom (e : X ≅ Y) (y : Grassmann Y) :
    map e.hom (map e.inv y) = y := by rw [← map_comp,e.inv_hom_id,map_id]

lemma paritySign_map {s} {x : X} (f : X ⟶ Y)
    (hx : X.parity x = paritySign s • x) :
    Y.parity (chainHom f x) = paritySign s • chainHom f x := by
  rw [← X.hom_parity, hx, CochainMap.map_smul]

@[simp] lemma map_tensorHom (f : X ⟶ Y) (g : Z ⟶ W) (x : Grassmann X) (z : Grassmann Z) :
    map (f ⊗ₘ g) (pair x z) = pair (map f x) (map g z) := by
  induction x using induction with
  | add => simp [*]
  | gen s x hx =>
    induction z using induction with
    | add => simp [*]
    | gen t z hz =>
      rw [pair_monomial hx hz, Grassmann.map_smul, map_monomial, map_monomial, map_monomial,
        pair_monomial (paritySign_map f hx) (paritySign_map g hz)]
      rfl

@[simp] lemma map_whiskerLeft (f : Y ⟶ Z) (x : Grassmann X) (y : Grassmann Y) :
    map (X ◁ f) (pair x y) = pair x (map f y) := by
  simpa only [map_id] using! map_tensorHom (𝟙 X) f x y

@[simp] lemma map_whiskerRight (f : X ⟶ Y) (x : Grassmann X) (z : Grassmann Z) :
    map (f ▷ Z) (pair x z) = pair (map f x) z := by
  simpa only [map_id] using! map_tensorHom f (𝟙 Z) x z

lemma wedgeSign_cross {i j : Degree} {s t} (hs : sign ℂ i = paritySign s)
    (ht : sign ℂ j = paritySign t) :
    wedgeSign s t = wedgeSign t s * koszulSign i j := by
  rw [koszulSign, zpow_mul]
  change wedgeSign s t = wedgeSign t s * sign ℂ i ^ j.1
  rw [hs]
  rcases paritySign_cases s with e | e
  · rw [e, one_zpow, mul_one]
    exact wedgeSign_even e t
  · rw [e, wedgeSign_odd e t, ← ht, mul_comm]; rfl

@[simp] lemma map_braiding (x : Grassmann X) (y : Grassmann Y) :
    map (β_ X Y).hom (pair x y) = pair y x := by
  induction x using induction_graded with
  | add => simp [*]
  | gen s i x hx hs =>
    induction y using induction_graded with
    | add => simp [*]
    | gen t j y hy ht =>
      have a := matchesParity hx hs
      have b := matchesParity hy ht
      have e : chainHom (β_ X Y).hom (tensorVec x y) = koszulSign i j • tensorVec y x :=
        Tensor.symmH_eq X Y hx hy
      rw [pair_monomial a b, pair_monomial b a, Grassmann.map_smul, map_monomial, e,
          _root_.map_smul, smul_smul,
        wedgeSign_cross ht hs, koszulSign_comm, symmDiff_comm]

@[simp] lemma map_braiding_inv (x : Grassmann X) (y : Grassmann Y) :
    map (β_ Y X).inv (pair x y) = pair y x := map_braiding x y

lemma paritySign_tensorVec {s t} {x : X} {y : Y}
    (hx : X.parity x = paritySign s • x)
    (hy : Y.parity y = paritySign t • y) :
    (X ⊗ Y : Cochain).parity (tensorVec x y) = paritySign (s ∆ t) • tensorVec x y := by
  have h : (X ⊗ Y : Cochain).parity (tensorVec x y) = tensorVec (X.parity x) (Y.parity y) :=
    (product X Y).parity_e x y
  rw [h, hx, hy, _root_.map_smul (tensorVec (paritySign s • x)), _root_.map_smul,
    LinearMap.smul_apply, smul_smul, paritySign_symmDiff, mul_comm]

@[simp] lemma map_associator (x : Grassmann X) (y : Grassmann Y) (z : Grassmann Z) :
    map (α_ X Y Z).hom (pair (pair x y) z) = pair x (pair y z) := by
  induction x using induction with
  | add => simp [*]
  | gen s x hx =>
    induction y using induction with
    | add => simp [*]
    | gen t y hy =>
      induction z using induction with
      | add => simp [*]
      | gen u z hz =>
        rw [pair_monomial hx hy, pair_monomial hy hz, smul_pair, pair_smul,
          pair_monomial (paritySign_tensorVec hx hy) hz, pair_monomial hx (paritySign_tensorVec hy hz),
          smul_smul, smul_smul, wedgeSign_assoc, Grassmann.map_smul, map_monomial, symmDiff_assoc]
        rfl

@[simp] lemma map_associator_inv (x : Grassmann X) (y : Grassmann Y) (z : Grassmann Z) :
    map (α_ X Y Z).inv (pair x (pair y z)) = pair (pair x y) z := by
  rw [← map_associator, map_hom_inv]

lemma transform_invariant {x : X} (hx : x ∈ X.G 0) (hd : X.d x = 0) (t : Symmetry) :
    transform t (monomial ∅ x) = monomial ∅ x := by
  cases t with
  | flip => simp [transform_flip,generatorSign]
  | weight => simp [transform_weight hx]
  | diff => simp [transform_diff,wedgeDiff_monomial,hd]

section
variable {x : Grassmann X} (hx : ∀ t, transform t x = x)
include hx

lemma invariant_monomial : monomial ∅ (coeff ∅ x) = x :=
  isolate _ _ (by simp [hx, generatorSign])

lemma invariant_mem : coeff ∅ x ∈ X.G 0 :=
  coeff_graded _ _ (by simp [hx]) _

lemma invariant_closed : X.d (coeff ∅ x) = 0 := by
  have h := hx (.diff 0 1)
  rw [transform_diff, one_smul, add_eq_left] at h
  rw [← invariant_monomial hx, wedgeDiff_monomial, wedgeSign_empty_right, one_smul] at h
  rw [← coeff_same (paritySign_d (coeff_spec ∅ x) 0), h, map_zero]

end

def unitCoeff : (𝟙_ Cochain) := (1 : ℂ)

lemma unitCoeff_mem : unitCoeff ∈ (𝟙_ Cochain).G 0 := DGCat.TensorUnit.mem_degree_zero _

lemma paritySign_unitVec : (𝟙_ Cochain).parity unitCoeff = paritySign ∅ • unitCoeff :=
  matchesParity unitCoeff_mem (by simp)

def unitVec : Grassmann (𝟙_ Cochain) := monomial ∅ unitCoeff

@[simp] lemma map_leftUnitor_inv (x : Grassmann X) :
    map (λ_ X).inv x = pair unitVec x := by
  induction x using induction with
  | add => simp [*]
  | gen s x hx =>
    rw [unitVec, pair_monomial paritySign_unitVec hx, wedgeSign_empty, one_smul, map_monomial,
      show (∅ : Support) ∆ s = s from bot_symmDiff _]
    rfl

@[simp] lemma map_leftUnitor (x : Grassmann X) :
    map (λ_ X).hom (pair unitVec x) = x := by
  rw [← map_leftUnitor_inv, map_inv_hom]

@[simp] lemma map_rightUnitor (x : Grassmann X) :
    map (ρ_ X).hom (pair x unitVec) = x := by
  change map ((β_ X (𝟙_ Cochain)).hom ≫ (λ_ X).hom) (pair x unitVec) = x
  rw [map_comp, map_braiding, map_leftUnitor]

@[simp] lemma map_rightUnitor_inv (x : Grassmann X) :
    map (ρ_ X).inv x = pair x unitVec := by
  conv => lhs; rw [← map_rightUnitor x, map_hom_inv]

/-- Extensionality on the tensor unit, in arbitrary soft contexts. -/
lemma unitVec_ext {f g : Grassmann (𝟙_ Cochain) → Grassmann X}
    (hf : EvenLinear f) (hg : EvenLinear g) (h : f unitVec = g unitVec) (x) : f x = g x := by
  induction x using induction with
  | add => rw [hf.add,hg.add]; congr 1
  | gen s x _ =>
    by_cases hs : paritySign s = 1
    · let c : ℂ := x
      have e : monomial s x = c • wedgeMul s unitVec := by
        rw [unitVec, wedgeMul_monomial hs, wedgeSign_empty_right, one_smul,
          show s ∆ ∅ = s from symmDiff_bot _, ← _root_.map_smul]
        congr 1
        change c = c * 1
        rw [mul_one]
      rw [e, hf.smul, hg.smul, hf.wedgeMul hs, hg.wedgeMul hs, h]
    · have k : x ∈ (𝟙_ Cochain).G 0 := DGCat.TensorUnit.mem_degree_zero _
      rw [monomial_mismatch k (by simpa using Ne.symm hs), hf.zero, hg.zero]

end Grassmann

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

namespace Grassmann
variable {X Y Z : Cochain}

@[elab_as_elim]
lemma tensor_induction (z : Grassmann (X ⊗ Y)) {P : Grassmann (X ⊗ Y) → Prop}
    (gen : ∀ s i j (x : X) (y : Y), x ∈ X.G i → y ∈ Y.G j →
      sign ℂ (i+j) = paritySign s → P (monomial s (tensorVec x y)))
    (add : ∀ u v, P u → P v → P (u + v)) : P z := by
  have hz : P 0 := by
    simpa using gen ∅ 0 0 0 0 (by simp) (by simp) (by simp)
  refine induction z (fun s v hv => ?_) add
  clear hv
  refine Tensor.ind (X := X) (Y := Y) v (p := fun v => P (monomial s v))
    (fun x y i j hx hy => ?_) (fun u v hu hv => ?_)
  · change P (monomial s (tensorVec x y))
    by_cases h : sign ℂ (i+j) = paritySign s
    · exact gen _ _ _ _ _ hx hy h
    · rw [monomial_mismatch (tensorVec_mem hx hy) h]
      exact hz
  · rw [_root_.map_add]
    exact add _ _ hu hv

lemma split_composePair (a : OddPair) (i : Degree) :
    ∃ l r, sign ℂ i = paritySign l ∧ sign ℂ i = paritySign r ∧ l ∆ r = a.support ∧ wedgeSign l r =
      1 := by
  rcases eps_cases i with h | h
  · exact ⟨∅, a.support, h.trans paritySign_empty.symm, h.trans a.paritySign_support.symm,
      bot_symmDiff _, wedgeSign_empty _⟩
  · exact ⟨a.l, a.r, h.trans a.left_odd.symm, h.trans a.right_odd.symm, rfl, a.wedgeSign_one⟩

lemma wedgedLift_pair (a : OddPair) {i j} {x : X} {y : Y}
    (hx : x ∈ X.G i) (hy : y ∈ Y.G j) {s} (hs : sign ℂ (i+j) = paritySign s) :
    ∃ u v, wedgeMul a.support (monomial s (tensorVec x y)) = pair u v := by
  obtain ⟨l, r, hl, hr, e, h⟩ := split_composePair a i
  have k : sign ℂ j = paritySign (r ∆ s) := by
    rw [paritySign_symmDiff, ← hr, ← hs, sign_add, ← mul_assoc, sign_sq, one_mul]
  refine ⟨monomial l x, wedgeSign r s • monomial (r ∆ s) y, ?_⟩
  rw [wedgeMul_monomial a.paritySign_support, pair_smul, pair_monomial (matchesParity hx hl)
      (matchesParity hy k),
    smul_smul, ← wedgeSign_assoc, h, one_mul, ← symmDiff_assoc, e]

/-- Extensionality from pairs, in arbitrary soft contexts. -/
lemma pair_ext {f g : Grassmann (X ⊗ Y) → Grassmann Z}
    (hf : EvenLinear f) (hg : EvenLinear g)
    (h : ∀ x y, f (pair x y) = g (pair x y)) (z) : f z = g z := by
  induction z using tensor_induction with
  | add => rw [hf.add,hg.add]; congr 1
  | gen s i j x y hx hy hs =>
    refine OddPair.ext_wedgeMul (fun a => ?_)
    obtain ⟨u, v, e⟩ := wedgedLift_pair a hx hy hs
    rw [← hf.wedgeMul a.paritySign_support, ← hg.wedgeMul a.paritySign_support, e, h]

lemma hom_pair_ext {f g : X ⊗ Y ⟶ Z}
    (h : ∀ x y, map f (pair x y) = map g (pair x y)) :
    f = g :=
  faithful (pair_ext (evenLinear_map f) (evenLinear_map g) h)

section
variable (f : Grassmann X → Grassmann Y → Grassmann Z)
  (le : ∀ y, EvenLinear (fun x => f x y)) (ri : ∀ x, EvenLinear (fun y => f x y))

include le ri

private def partialLift (l r : Support) : Grassmann (X ⊗ Y) →ₗ[ℂ] Grassmann Z :=
  extend (fun s => wedgeSign r s • Tensor.linear
    (LinearMap.mk₂ ℂ (fun x y => f (monomial l x) (monomial (r ∆ s) y))
      (by intros; rw [_root_.map_add, (le _).add])
      (by intros; rw [_root_.map_smul, (le _).smul])
      (by intros; rw [_root_.map_add, (ri _).add])
      (by intros; rw [_root_.map_smul,(ri _).smul])))

private lemma partialLift_monomial (l r) {i j} {x : X} {y : Y}
    (hx : x ∈ X.G i) (hy : y ∈ Y.G j) {s} (hs : sign ℂ (i+j) = paritySign s) :
    partialLift f le ri l r (monomial s (tensorVec x y)) =
      wedgeSign r s • f (monomial l x) (monomial (r ∆ s) y) := by
  rw [partialLift, extend_monomial (matchesParity (tensorVec_mem hx hy) hs)]
  rfl

private lemma partialLift_evenLinear (l r) : EvenLinear (partialLift f le ri l r) := by
  apply EvenLinear.mkLinear
  intro s hs z
  induction z using tensor_induction with
  | add => simp [*]
  | gen t i j x y hx hy ht =>
    have h : sign ℂ (i+j) = paritySign (s ∆ t) := by rw [paritySign_symmDiff,hs,one_mul,ht]
    rw [wedgeMul_monomial hs, _root_.map_smul, partialLift_monomial f le ri _ _ hx hy ht,
      partialLift_monomial f le ri _ _ hx hy h, _root_.map_smul,
      ← (ri _).wedgeMul hs, wedgeMul_monomial hs, (ri _).smul,
      smul_smul, smul_smul, ← wedgeSign_assoc, ← wedgeSign_assoc,
      ← symmDiff_assoc, ← symmDiff_assoc, symmDiff_comm s r, wedgeSign_even hs r]

private lemma partialLift_pair (a : OddPair) (l r) (hlr : paritySign l = paritySign r)
    (e : l ∆ r = a.support) (good : wedgeSign l r = 1)
    {i j} {x : X} {y : Y} (hx : x ∈ X.G i) (hy : y ∈ Y.G j)
    {s t} (hs : sign ℂ i = paritySign s) (ht : sign ℂ j = paritySign t) :
    partialLift f le ri l r (pair (monomial s x) (monomial t y)) =
      if paritySign s = paritySign l then wedgeMul a.support (f (monomial s x) (monomial t y)) else
        0 := by
  have h : sign ℂ (i+j) = paritySign (s ∆ t) := by rw [sign_add,paritySign_symmDiff,hs,ht]
  rw [pair_monomial (matchesParity hx hs) (matchesParity hy ht),
    _root_.map_smul, partialLift_monomial f le ri _ _ hx hy h]
  split
  · rename_i k
    have g : paritySign (r ∆ s) = 1 := by rw [paritySign_symmDiff,k,hlr,paritySign_mul_self]
    rw [smul_smul, ← wedgeSign_assoc, mul_smul, ← symmDiff_assoc, ← (ri _).smul,
      ← wedgeMul_monomial g, (ri _).wedgeMul g, ← (le _).wedgeMul g, wedgeMul_monomial g,
      ← (le _).smul, wedgeSign_even g l, symmDiff_comm _ l, smul_smul, ← wedgeSign_assoc,
      ← symmDiff_assoc, e, good, one_mul, ← wedgeMul_monomial a.paritySign_support, (le _).wedgeMul a.paritySign_support]
  · rename_i k
    rw [monomial_mismatch hx (show sign ℂ i ≠ paritySign l from hs.symm ▸ k),
      (le _).zero, smul_zero, smul_zero]

private def wedgedLift (a : OddPair) (z : Grassmann (X ⊗ Y)) : Grassmann Z :=
  partialLift f le ri ∅ a.support z + partialLift f le ri a.l a.r z

private lemma wedgedLift_evenLinear (a : OddPair) : EvenLinear (wedgedLift f le ri a) :=
  (partialLift_evenLinear f le ri _ _).fun_add (partialLift_evenLinear f le ri _ _)

private lemma wedgedLift_spec (a : OddPair) (x : Grassmann X) (y : Grassmann Y) :
    wedgedLift f le ri a (pair x y) = wedgeMul a.support (f x y) := by
  induction x using induction_graded with
  | add => rw [add_pair,(wedgedLift_evenLinear ..).add,(le _).add,_root_.map_add]; congr 1
  | gen s i x hx hs =>
    induction y using induction_graded with
    | add => rw [pair_add,(wedgedLift_evenLinear ..).add,(ri _).add,_root_.map_add]; congr 1
    | gen t j y hy ht =>
      rw [wedgedLift, partialLift_pair f le ri a ∅ a.support
          (paritySign_empty.trans a.paritySign_support.symm)
          (bot_symmDiff _) (wedgeSign_empty _) hx hy hs ht,
        partialLift_pair f le ri a _ _ (a.left_odd.trans a.right_odd.symm) rfl a.wedgeSign_one hx hy hs ht,
        paritySign_empty, a.left_odd]
      rcases paritySign_cases s with k | k <;> rw [k] <;> norm_num

private lemma wedgedLift_compatible (z : Grassmann (X ⊗ Y)) (a b : OddPair) :
    wedgeMul a.support (wedgedLift f le ri b z) = wedgeMul b.support (wedgedLift f le ri a z) := by
  refine pair_ext
    ((EvenLinear.fun_wedgeMul a.paritySign_support).comp (wedgedLift_evenLinear f le ri b))
    ((EvenLinear.fun_wedgeMul b.paritySign_support).comp (wedgedLift_evenLinear f le ri a)) ?_ z
  intro x y
  rw [wedgedLift_spec, wedgedLift_spec, wedgeMul_comm a.paritySign_support b.paritySign_support]

/-- Soft extension from pairs. -/
def tensorLift (z : Grassmann (X ⊗ Y)) : Grassmann Z :=
  (OddPair.exists_of_compatible (fun a => wedgedLift f le ri a z)
      (wedgedLift_compatible f le ri z)).choose

private lemma wedgedLift_tensorLift (z : Grassmann (X ⊗ Y)) (a : OddPair) :
    wedgeMul a.support (tensorLift f le ri z) = wedgedLift f le ri a z :=
  (OddPair.exists_of_compatible _ (wedgedLift_compatible f le ri z)).choose_spec _

@[simp] lemma tensorLift_pair (x : Grassmann X) (y : Grassmann Y) :
    tensorLift f le ri (pair x y) = f x y :=
  OddPair.ext_wedgeMul (fun a => (wedgedLift_tensorLift _ _ _ _ a).trans (wedgedLift_spec ..))

@[fun_prop] lemma evenLinear_tensorLift : EvenLinear (tensorLift f le ri) where
  add x y := OddPair.ext_wedgeMul (by
    intro a
    rw [_root_.map_add, wedgedLift_tensorLift, wedgedLift_tensorLift, wedgedLift_tensorLift, (wedgedLift_evenLinear ..).add])
  smul c x := OddPair.ext_wedgeMul (by
    intro a
    rw [_root_.map_smul, wedgedLift_tensorLift, wedgedLift_tensorLift, (wedgedLift_evenLinear ..).smul])
  wedgeMul h x := OddPair.ext_wedgeMul (by
    intro a
    rw [wedgeMul_comm a.paritySign_support h, wedgedLift_tensorLift, wedgedLift_tensorLift, (wedgedLift_evenLinear ..).wedgeMul h])

end

/-- Generators up to soft extensionality. -/
def Determining {α : Sort*} (p : α → Grassmann X) : Prop :=
  ∀ {W : Cochain} {f g : Grassmann X → Grassmann W}, EvenLinear f → EvenLinear g →
    (∀ a, f (p a) = g (p a)) → ∀ x, f x = g x

variable {α : Sort*} {p : α → Grassmann X}

/-- When comparing across a turn, test on generators. -/
lemma Determining.transform_ext (hp : Determining p)
    {f g : Grassmann X → Grassmann Y} (t : Symmetry) (hf : EvenLinear f) (hg : EvenLinear g)
    (h : ∀ a, transform t (f (p a)) = g (transform t (p a))) (x) :
    transform t (f x) = g (transform t x) := by
  have e := hp hf (hg.conj t) (fun a => by rw [← h, transform_retract]) x
  rw [e, transform_cancel]

lemma Determining.external (hp : Determining p) (f : Grassmann Y → Grassmann X → Grassmann Z)
    (hf : ∀ y, EvenLinear (f y)) (h : ∀ a, EvenLinear (fun y => f y (p a))) (x) :
    EvenLinear (fun y => f y x) where
  add y v := hp (hf _) ((hf y).fun_add (hf v)) (fun a => (h a).add y v) x
  smul c y := hp (hf _) ((hf y).fun_smul c) (fun a => (h a).smul c y) x
  wedgeMul k y := hp (hf _) ((EvenLinear.fun_wedgeMul k).comp (hf y)) (fun a => (h a).wedgeMul k y) x

lemma pair_determining : Determining (fun a : Grassmann X × Grassmann Y => pair a.1 a.2) :=
  fun hf hg h => pair_ext hf hg (fun x y => h (x, y))

lemma unitVec_determining : Determining (fun _ : Unit => unitVec) :=
  fun hf hg h => unitVec_ext hf hg (h ())

/-- Build a chain map out of a tensor product. -/
def pairingMap (f : Grassmann X → Grassmann Y → Grassmann Z)
    (le : ∀ y, EvenLinear (fun x => f x y)) (ri : ∀ x, EvenLinear (fun y => f x y))
    (ht : ∀ t x y, transform t (f x y) = f (transform t x) (transform t y)) :
    X ⊗ Y ⟶ Z :=
  form (tensorLift f le ri) (evenLinear_tensorLift ..) (fun t =>
    pair_determining.transform_ext t (evenLinear_tensorLift ..) (evenLinear_tensorLift ..) (by simp [ht]))

@[simp] lemma map_pairingMap (f : Grassmann X → Grassmann Y → Grassmann Z) (le ri ht) (x y) :
    map (pairingMap f le ri ht) (pair x y) = f x y := by
  rw [pairingMap, map_form, tensorLift_pair]

end Grassmann

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

namespace Grassmann
variable {U V W X Y Z : Cochain}

def tensorLiftOfPair (p : Pairing X Y Z) : X ⊗ Y ⟶ Z := Tensor.lift p

def bi (p : Pairing X Y Z) (x : Grassmann X) (y : Grassmann Y) : Grassmann Z :=
  map (tensorLiftOfPair p) (pair x y)

@[fun_prop] lemma evenLinear_bi_left (p : Pairing X Y Z) (y : Grassmann Y) :
    EvenLinear (fun x => bi p x y) := by unfold bi; fun_prop

@[fun_prop] lemma evenLinear_bi_right (p : Pairing X Y Z) (x : Grassmann X) :
    EvenLinear (bi p x) := by unfold bi; fun_prop

@[simp] lemma transform_bi (t : Symmetry) (p : Pairing X Y Z) (x : Grassmann X) (y : Grassmann Y) :
    transform t (bi p x y) = bi p (transform t x) (transform t y) := by simp [bi]

lemma bi_monomial (p : Pairing X Y Z) {s t} {x : X} {y : Y}
    (hx : X.parity x = paritySign s • x)
    (hy : Y.parity y = paritySign t • y) :
    bi p (monomial s x) (monomial t y) = wedgeSign s t • monomial (s ∆ t) (p.e x y) := by
  rw [bi, pair_monomial hx hy, Grassmann.map_smul, map_monomial]; rfl

lemma vec_ext2 {f g : X ⊗ Y ⟶ Z}
    (h : ∀ x y, chainHom f (tensorVec x y) = chainHom g (tensorVec x y)) : f = g := by
  apply CochainMap.eq_of_apply_eq; intro z
  induction z using Tensor.induction with
  | _prod => exact h _ _
  | _zero => simp
  | _add => simp [*]

lemma map_pair_eq_iff (f g : X ⊗ Y ⟶ Z) :
    (∀ x y, map f (pair x y) = map g (pair x y)) ↔
    (∀ x y, chainHom f (tensorVec x y) = chainHom g (tensorVec x y)) :=
  ⟨fun h => by rw [hom_pair_ext h]; intros; rfl,
   fun h => by rw [vec_ext2 h]; intros; rfl⟩

lemma pair_naturality_iff (p : Pairing X Y Z) (q : Pairing U V W)
    (f : X ⟶ U) (g : Y ⟶ V) (k : Z ⟶ W) :
    (∀ x y, map k (bi p x y) = bi q (map f x) (map g y)) ↔
    (∀ x y, chainHom k (p.e x y) = q.e (chainHom f x) (chainHom g y)) := by
  simpa only [bi, map_comp, map_tensorHom] using!
    map_pair_eq_iff (tensorLiftOfPair p ≫ k) ((f ⊗ₘ g) ≫ tensorLiftOfPair q)

lemma map_triple_eq_iff (f g : (X ⊗ Y) ⊗ Z ⟶ W) :
    (∀ x y z, map f (pair (pair x y) z) = map g (pair (pair x y) z)) ↔
    (∀ x y z, chainHom f (tensorVec (tensorVec x y) z) = chainHom g
        (tensorVec (tensorVec x y) z)) := by
  constructor
  · intro h
    suffices f = g by rw [this]; intros; rfl
    apply hom_pair_ext; intro v z; revert v
    exact pair_ext (by fun_prop) (by fun_prop) (fun x y => h x y z)
  · intro h
    suffices f = g by rw [this]; intros; rfl
    apply vec_ext2; intro v z
    induction v using Tensor.induction with
    | _prod => exact h _ _ _
    | _zero => simp
    | _add => simp [*]

lemma assoc_iff (p : Pairing X Y U) (q : Pairing U Z W)
    (r : Pairing Y Z V) (s : Pairing X V W) :
    (∀ x y z, bi q (bi p x y) z = bi s x (bi r y z)) ↔
    (∀ x y z, q.e (p.e x y) z = s.e x (r.e y z)) := by
  simpa only [bi, map_comp, map_whiskerLeft, map_whiskerRight, map_associator] using!
    map_triple_eq_iff ((tensorLiftOfPair p) ▷ Z ≫ tensorLiftOfPair q)
      ((α_ X Y Z).hom ≫ X ◁ tensorLiftOfPair r ≫ tensorLiftOfPair s)

lemma bi_post (p : Pairing X Y Z) (f : Z ⟶ W) (x y) :
    bi (p.post (chainHom f)) x y = map f (bi p x y) := by
  rw [bi, bi, ← map_comp]
  congr 1; exact vec_ext2 (by intros; rfl)

lemma bi_product (x : Grassmann X) (y : Grassmann Y) :
    bi (product X Y) x y = pair x y := by
  change map (Y := X ⊗ Y) (tensorLiftOfPair (product X Y)) _ = _
  rw [show tensorLiftOfPair (product X Y) = 𝟙 (X ⊗ Y) from vec_ext2 (by intros; rfl), map_id]

def asPair (f : X ⊗ Y ⟶ Z) : Pairing X Y Z :=
  (product X Y).post (chainHom f)

@[simp] lemma bi_asPair (f : X ⊗ Y ⟶ Z) (x y) :
    bi (asPair f) x y = map f (pair x y) := by rw [asPair,bi_post,bi_product]

@[simp] lemma bi_transform (p : Pairing X Y Z) (x y) :
    bi p.braided y x = bi p x y := by
  rw [bi, bi, ← map_braiding y x, ← map_comp]
  congr 1
  apply CochainMap.eq_of_apply_eq
  intro v
  induction v using Tensor.ind with
  | ha => simp [*]
  | hp y x j i hy hx =>
    have h : chainHom (β_ Y X).hom (tensorVec y x) = koszulSign j i • tensorVec x y :=
      Tensor.symmH_eq Y X hy hx
    change p.braided.e y x = chainHom (tensorLiftOfPair p) (chainHom (β_ Y X).hom (tensorVec y x))
    rw [p.braided_apply hx hy, h, CochainMap.map_smul, koszulSign_comm]; rfl

private def interchangeMap (X Y U V : Cochain) :
    (X ⊗ Y) ⊗ (U ⊗ V) ⟶ (X ⊗ U) ⊗ (Y ⊗ V) :=
  (α_ X Y (U ⊗ V)).hom ≫ (X ◁ ((α_ Y U V).inv ≫ (β_ Y U).hom ▷ V ≫
    (α_ U Y V).hom)) ≫ (α_ X U (Y ⊗ V)).inv

lemma bi_tensor_pair (p : Pairing X U Z) (q : Pairing Y V W) (x y u v) :
    bi (Tensor.pair p q) (pair x y) (pair u v) = pair (bi p x u) (bi q y v) := by
  change bi (((product (X ⊗ Y) (U ⊗ V)).post (chainHom (interchangeMap X Y U V))).post
      (chainHom (tensorLiftOfPair p ⊗ₘ tensorLiftOfPair q))) _ _ = _
  erw [bi_post, bi_post, bi_product]
  simp only [interchangeMap, map_comp, map_associator, map_whiskerLeft, map_associator_inv,
    map_whiskerRight, map_braiding, map_tensorHom]; rfl

lemma paritySign_invariant {x : X} (hx : x ∈ X.G 0) :
    X.parity x = paritySign ∅ • x := matchesParity hx (by simp)

lemma left_unit_iff (p : Pairing X Y Y)
    {x : X} (hx : x ∈ X.G 0) :
    (∀ y, bi p (monomial ∅ x) y = y) ↔ (∀ y, p.e x y = y) := by
  have k {s} {y} (hy : Y.parity y = paritySign s • y) :
      bi p (monomial ∅ x) (monomial s y) = monomial s (p.e x y) := by
    rw [bi_monomial p (paritySign_invariant hx) hy, wedgeSign_empty, one_smul,
      show ∅ ∆ s = s from bot_symmDiff _]
  constructor
  · intro h y
    induction y using Y.cx.toGrading.induction with
    | H i y hy =>
      obtain ⟨s, hs⟩ := exists_support i
      have m : p.e x y ∈ Y.G i := by simpa using p.deg hx hy
      have a := matchesParity hy hs.symm
      rw [← coeff_same (matchesParity m hs.symm), ← k a, h, coeff_same a]
    | A => simp [*]
  · intro h y
    induction y using induction with
    | gen s y hy => rw [k hy,h]
    | add => rw [(evenLinear_bi_right ..).add]; congr 1

lemma right_unit_iff (p : Pairing Y X Y)
    {x : X} (hx : x ∈ X.G 0) :
    (∀ y, bi p y (monomial ∅ x) = y) ↔ (∀ y, p.e y x = y) := by
  have k {s} {y} (hy : Y.parity y = paritySign s • y) :
      bi p (monomial s y) (monomial ∅ x) = monomial s (p.e y x) := by
    rw [bi_monomial p hy (paritySign_invariant hx), wedgeSign_empty_right, one_smul,
      show s ∆ ∅ = s from symmDiff_bot _]
  constructor
  · intro h y
    induction y using Y.cx.toGrading.induction with
    | H i y hy =>
      obtain ⟨s, hs⟩ := exists_support i
      have m : p.e y x ∈ Y.G i := by simpa using p.deg hy hx
      have a := matchesParity hy hs.symm
      rw [← coeff_same (matchesParity m hs.symm), ← k a, h, coeff_same a]
    | A => simp [*]
  · intro h y
    induction y using induction with
    | gen s y hy => rw [k hy,h]
    | add => rw [(evenLinear_bi_left ..).add]; congr 1

end Grassmann

end

end OAI.CategoryTheory.DG
