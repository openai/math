import OAI.CategoryTheory.BigradedDG.SymmetricMonoidal

/-!
The Grassmann envelope uses finite sets of odd generators with the exterior product sign. Its maps
are linear over even monomials.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

namespace Grassmann

/-- Finite set of odd variables. -/
abbrev Support := Finset ℝ

def paritySign (s : Support) : ℂ := (-1) ^ s.card

private def crossings (s t : Support) : ℕ := ∑ i ∈ s, ∑ j ∈ t, if j < i then 1 else 0

def wedgeSign (s t : Support) : ℂ := if Disjoint s t then (-1) ^ crossings s t else 0

@[simp] lemma paritySign_empty : paritySign ∅ = 1 := by simp [paritySign]

@[simp] lemma paritySign_singleton (r : ℝ) : paritySign {r} = -1 := by simp [paritySign]

lemma paritySign_cases (s : Support) : paritySign s = 1 ∨ paritySign s = -1 := by
  unfold paritySign
  rcases Nat.even_or_odd s.card with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

@[simp] lemma paritySign_mul_self (s : Support) : paritySign s * paritySign s = 1 := by
  rcases paritySign_cases s with h | h <;> simp [h]

open Finset in
lemma paritySign_symmDiff (s t : Support) : paritySign (s ∆ t) = paritySign s * paritySign t := by
  have e : (s ∆ t).card + (s ∩ t).card = (s ∪ t).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext
      simp [Finset.mem_symmDiff]
      tauto
    · rw [Finset.disjoint_left]
      simp [Finset.mem_symmDiff]
      tauto
  unfold paritySign
  rw [← pow_add, ← card_union_add_card_inter, ← e,
    add_assoc, pow_add, pow_add]
  change paritySign (s ∆ t) = paritySign (s ∆ t) * (paritySign (s ∩ t) * paritySign (s ∩ t))
  rw [paritySign_mul_self, mul_one]

@[simp] lemma wedgeSign_empty (s : Support) : wedgeSign ∅ s = 1 := by simp [wedgeSign, crossings]

@[simp] lemma wedgeSign_empty_right (s : Support) : wedgeSign s ∅ = 1 := by
  simp [wedgeSign, crossings]

lemma wedgeSign_ne {s t : Support} (h : Disjoint s t) : wedgeSign s t ≠ 0 := by simp [wedgeSign, h]

open Finset in
lemma wedgeSign_assoc (s t u : Support) :
    wedgeSign s t * wedgeSign (s ∆ t) u = wedgeSign t u * wedgeSign s (t ∆ u) := by
  by_cases h : Disjoint s t
  · rw [h.symmDiff_eq_sup, sup_eq_union]
    by_cases k : Disjoint t u
    · rw [k.symmDiff_eq_sup, sup_eq_union]
      by_cases l : Disjoint s u
      · simp only [wedgeSign, disjoint_union_left, disjoint_union_right, h, k, l,
            and_self,↓reduceIte]
        simp only [crossings, sum_union h, sum_union k, sum_add_distrib, pow_add]; ring
      · simp [wedgeSign, h, k, l]
    · simp [wedgeSign, k]
  · by_cases k : Disjoint t u
    · rw [k.symmDiff_eq_sup, sup_eq_union]
      simp [wedgeSign, h]
    · simp [wedgeSign, h, k]

open Finset in
lemma wedgeSign_flip (s t : Support) :
    wedgeSign s t = (-1) ^ (s.card * t.card) * wedgeSign t s := by
  simp only [wedgeSign, ← disjoint_comm (a := s) (b := t)]
  split
  · rename_i h
    have : crossings s t + crossings t s = s.card * t.card := by
      unfold crossings; rw [sum_comm (s := t), ← sum_add_distrib]
      simp only [← sum_add_distrib]
      trans ∑ i ∈ s, ∑ j ∈ t, (1 : ℕ)
      · congr! 2 with i hi j hj
        have ne : i ≠ j := by rintro rfl; exact disjoint_left.mp h hi hj
        split_ifs <;> grind
      · simp
    rw [← this, pow_add, mul_assoc, ← pow_two, ← pow_mul, Nat.mul_comm _ 2, pow_mul]; simp
  · simp

lemma wedgeSign_even {s : Support} (hs : paritySign s = 1) (t : Support) :
    wedgeSign s t = wedgeSign t s := by
  unfold paritySign at hs
  rw [wedgeSign_flip, pow_mul, hs, one_pow, one_mul]

lemma wedgeSign_odd {s : Support} (hs : paritySign s = -1) (t : Support) :
    wedgeSign s t = paritySign t * wedgeSign t s := by
  unfold paritySign at *
  rw [wedgeSign_flip, pow_mul, hs]

end Grassmann

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

namespace Grassmann
variable {X : Cochain}

/-- Parity projection. -/
def parityProj (s : Support) : X →ₗ[ℂ] X :=
  (2 : ℂ)⁻¹ • (LinearMap.id + paritySign s • X.parity)

lemma parityProj_apply (s) (x : X) :
    parityProj s x = (2 : ℂ)⁻¹ • (x + paritySign s • X.parity x) := rfl

lemma parityProj_eq {s} {x : X} (h : X.parity x = paritySign s • x) : parityProj s x = x := by
  rw [parityProj_apply, h, smul_smul (paritySign s), paritySign_mul_self, one_smul]
  module

lemma parityProj_spec (s) (x : X) : X.parity (parityProj s x) = paritySign s • parityProj s x := by
  rw [parityProj_apply, map_smul, map_add, map_smul, X.parity_twice]
  rcases paritySign_cases s with h | h <;> rw [h] <;> module

def fibers (X : Cochain) : Submodule ℂ (Support →₀ X) where
  carrier := {f | ∀ s, X.parity (f s) = paritySign s • f s}
  add_mem' ha hb s := by rw [Finsupp.add_apply,map_add,ha,hb,smul_add]
  zero_mem' := by intro; simp
  smul_mem' c _ ha s := by rw [Finsupp.smul_apply,map_smul,ha,smul_comm]

end Grassmann

def Grassmann (X : Cochain) := ↥(Grassmann.fibers X)

namespace Grassmann
variable {X Y Z : Cochain}

instance addCommGroup : AddCommGroup (Grassmann X) := inferInstanceAs (AddCommGroup ↥(fibers X))

instance module : Module ℂ (Grassmann X) := inferInstanceAs (Module ℂ ↥(fibers X))

def val : Grassmann X →ₗ[ℂ] (Support →₀ X) := (fibers X).subtype

def coeff (s : Support) : Grassmann X →ₗ[ℂ] X := (Finsupp.lapply s).comp val

lemma coeff_spec (s : Support) (x : Grassmann X) :
    X.parity (coeff s x) = paritySign s • coeff s x := x.2 s

@[ext] lemma ext {x y : Grassmann X} (h : ∀ s, coeff s x = coeff s y) : x = y :=
  Subtype.ext (Finsupp.ext h)

def monomial (s : Support) : X →ₗ[ℂ] Grassmann X :=
  ((Finsupp.lsingle s).comp (parityProj s)).codRestrict (fibers X) (by
    intro x t
    by_cases h : s = t
    · subst t; simp [parityProj_spec]
    · simp [h])

lemma val_monomial (s) (x : X) : val (monomial s x) = Finsupp.single s (parityProj s x) := rfl

@[simp] lemma coeff_monomial (s t) (x : X) :
    coeff t (monomial s x) = if s = t then parityProj s x else 0 := Finsupp.single_apply

lemma coeff_same {s} {x : X} (h : X.parity x = paritySign s • x) :
    coeff s (monomial s x) = x := by rw [coeff_monomial,ite_eq_left rfl,parityProj_eq h]

variable {R : Type*} [AddCommMonoid R] [Module ℂ R]

def extend (f : Support → X →ₗ[ℂ] R) : Grassmann X →ₗ[ℂ] R :=
  (Finsupp.lsum ℂ f).comp val

lemma extend_monomial {x : X} {s} (hx : X.parity x = paritySign s • x) (f : Support → X →ₗ[ℂ] R) :
    extend f (monomial s x) = f s x := by
  rw [extend, LinearMap.comp_apply, val_monomial, Finsupp.lsum_single, parityProj_eq hx]

lemma sum_monomial (x : Grassmann X) :
    ∑ s ∈ (val x).support, monomial s (coeff s x) = x := by
  ext t
  rw [map_sum, Finset.sum_eq_single t, coeff_same (coeff_spec _ _)]
  · intros; simp [*]
  · intro h
    rw [coeff_same (coeff_spec _ _)]
    exact Finsupp.notMem_support_iff.mp h

@[elab_as_elim]
lemma induction (x : Grassmann X) {P : Grassmann X → Prop}
    (gen : ∀ s (v : X), X.parity v = paritySign s • v → P (monomial s v))
    (add : ∀ a b, P a → P b → P (a + b)) : P x := by
  have z : P 0 := by simpa using gen ∅ 0 (by simp)
  rw [← sum_monomial x]
  exact Finset.sum_induction _ P add z (fun s _ => gen _ _ (coeff_spec _ _))

lemma eps_cases (i : Degree) : sign ℂ i = 1 ∨ sign ℂ i = -1 := by
  rw [sign, neg_one_zpow_eq_ite]
  split <;> simp

lemma parityProj_graded {x : X} {i : Degree} (hx : x ∈ X.G i) (s : Support) :
    parityProj s x = if sign ℂ i = paritySign s then x else 0 := by
  rw [parityProj_apply, X.parity_G hx]
  rcases eps_cases i with h | h <;> rcases paritySign_cases s with k | k <;>
    rw [h, k] <;> norm_num <;> module

lemma monomial_mismatch {x : X} {i} (hx : x ∈ X.G i) {s} (h : sign ℂ i ≠ paritySign s) :
    monomial s x = 0 := by
  ext
  simp [parityProj_graded hx, h]

@[elab_as_elim]
lemma induction_graded (x : Grassmann X) {P : Grassmann X → Prop}
    (gen : ∀ s i (v : X), v ∈ X.G i → sign ℂ i = paritySign s → P (monomial s v))
    (add : ∀ a b, P a → P b → P (a + b)) : P x := by
  refine induction x (fun s v hy => ?_) add
  clear hy
  have z : P 0 := by simpa using gen ∅ 0 0 (by simp) (by simp)
  induction v using X.cx.toGrading.induction with
  | H i v hv =>
    by_cases h : sign ℂ i = paritySign s
    · exact gen _ _ _ hv h
    · rwa [monomial_mismatch hv h]
  | A a b ia ib => rw [map_add]; exact add _ _ ia ib

lemma matchesParity {x : X} {i} (hx : x ∈ X.G i) {s} (h : sign ℂ i = paritySign s) :
    X.parity x = paritySign s • x := by rw [X.parity_G hx,h]

def wedgeMul (s : Support) : Grassmann X →ₗ[ℂ] Grassmann X :=
  extend (fun t => wedgeSign s t • monomial (s ∆ t))

lemma wedgeMul_monomial {s : Support} (hs : paritySign s = 1) (t) (x : X) :
    wedgeMul s (monomial t x) = wedgeSign s t • monomial (s ∆ t) x := by
  induction x using X.cx.toGrading.induction with
  | A => simp [*,smul_add]
  | H i x hx =>
    by_cases h : sign ℂ i = paritySign t
    · rw [wedgeMul, extend_monomial (matchesParity hx h), LinearMap.smul_apply]
    have g : sign ℂ i ≠ paritySign (s ∆ t) := by rwa [paritySign_symmDiff,hs,one_mul]
    rw [monomial_mismatch hx h, monomial_mismatch hx g, map_zero, smul_zero]

lemma wedgeMul_wedgeMul {s t} (hs : paritySign s = 1) (ht : paritySign t = 1) (x : Grassmann X) :
    wedgeMul s (wedgeMul t x) = wedgeSign s t • wedgeMul (s ∆ t) x := by
  induction x using induction with
  | add => simp [*,smul_add]
  | gen u _ _ =>
    have h : paritySign (s ∆ t) = 1 := by rw [paritySign_symmDiff,hs,ht,one_mul]
    rw [wedgeMul_monomial ht, map_smul, wedgeMul_monomial hs, wedgeMul_monomial h, smul_smul,
        smul_smul, wedgeSign_assoc, symmDiff_assoc]

lemma wedgeMul_comm {s t} (hs : paritySign s = 1) (ht : paritySign t = 1) (x : Grassmann X) :
    wedgeMul s (wedgeMul t x) = wedgeMul t (wedgeMul s x) := by
  rw [wedgeMul_wedgeMul hs ht, wedgeMul_wedgeMul ht hs, wedgeSign_even hs, symmDiff_comm]

end Grassmann

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

variable {X Y Z : Cochain}

/-- Linear over the even Grassmann algebra. -/
@[fun_prop]
structure EvenLinear (f : Grassmann X → Grassmann Y) : Prop where
  add (x y) : f (x + y) = f x + f y
  smul (c : ℂ) (x) : f (c • x) = c • f x
  wedgeMul {s} (h : Grassmann.paritySign s = 1) (x) : f (Grassmann.wedgeMul s x) = Grassmann.wedgeMul s (f x)

namespace EvenLinear

def linear {f : Grassmann X → Grassmann Y} (h : EvenLinear f) : Grassmann X →ₗ[ℂ] Grassmann Y where
  toFun := f
  map_add' := h.add
  map_smul' := h.smul

lemma mkLinear (f : Grassmann X →ₗ[ℂ] Grassmann Y)
    (h : ∀ {s}, Grassmann.paritySign s = 1 → ∀ x, f (Grassmann.wedgeMul s x) =
        Grassmann.wedgeMul s (f x)) :
    EvenLinear f := ⟨map_add f, map_smul f, @h⟩

@[fun_prop] lemma id : EvenLinear (fun x : Grassmann X => x) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

@[fun_prop] lemma comp {f : Grassmann Y → Grassmann Z} {g : Grassmann X → Grassmann Y}
    (hf : EvenLinear f) (hg : EvenLinear g) : EvenLinear (fun x => f (g x)) where
  add x y := by rw [hg.add,hf.add]
  smul c x := by rw [hg.smul,hf.smul]
  wedgeMul h x := by rw [hg.wedgeMul h,hf.wedgeMul h]

variable {f g : Grassmann X → Grassmann Y}

lemma zero (hf : EvenLinear f) : f 0 = 0 := map_zero hf.linear

@[fun_prop] lemma fun_add (hf : EvenLinear f) (hg : EvenLinear g) :
    EvenLinear (fun x => f x + g x) where
  add _ _ := by rw [hf.add,hg.add]; abel
  smul _ _ := by rw [hf.smul,hg.smul,smul_add]
  wedgeMul h _ := by rw [hf.wedgeMul h,hg.wedgeMul h,map_add]

@[fun_prop] lemma fun_smul (c : ℂ) (hf : EvenLinear f) : EvenLinear (fun x => c • f x) where
  add _ _ := by rw [hf.add,smul_add]
  smul _ _ := by rw [hf.smul,smul_comm]
  wedgeMul h _ := by rw [hf.wedgeMul h,map_smul]

lemma fun_wedgeMul {s} (hs : Grassmann.paritySign s = 1) :
    EvenLinear (fun x : Grassmann X => Grassmann.wedgeMul s x) :=
  mkLinear _ (fun ht x => Grassmann.wedgeMul_comm hs ht x)

end EvenLinear

namespace Grassmann

section
variable (f : X →ₗ[ℂ] Y) (hf : ∀ x, f (X.parity x) = Y.parity (f x))

def linearMap (f : X →ₗ[ℂ] Y) (hf : ∀ x, f (X.parity x) = Y.parity (f x)) :
    Grassmann X →ₗ[ℂ] Grassmann Y :=
  ((Finsupp.mapRange.linearMap f).comp val).codRestrict (fibers Y) (by
    intro x s
    change Y.parity (f (coeff s x)) = _ • f (coeff s x)
    rw [← hf, coeff_spec, _root_.map_smul])

@[simp] lemma coeff_linearMap (s) (x) : coeff s (linearMap f hf x) = f (coeff s x) := rfl

@[simp] lemma linearMap_monomial (s) (x : X) :
    linearMap f hf (monomial s x) = monomial s (f x) := by
  ext t
  simp only [coeff_linearMap, coeff_monomial]
  split <;> simp [parityProj_apply, hf]

lemma evenLinear_linearMap : EvenLinear (linearMap f hf) := by
  apply EvenLinear.mkLinear
  intro s h x
  induction x using induction with
  | gen => simp [wedgeMul_monomial h]
  | add => simp [*]

end

abbrev chainHom (f : X ⟶ Y) : Hom X Y := f

/-- Functoriality, on chain maps. -/
def map (f : X ⟶ Y) : Grassmann X → Grassmann Y :=
  linearMap (chainHom f).map (X.hom_parity (chainHom f))

@[fun_prop] lemma evenLinear_map (f : X ⟶ Y) : EvenLinear (map f) := evenLinear_linearMap _ _

@[simp] lemma coeff_map (s) (f : X ⟶ Y) (x : Grassmann X) :
    coeff s (map f x) = chainHom f (coeff s x) := rfl

@[simp] lemma map_monomial (f : X ⟶ Y) (s) (x : X) :
    map f (monomial s x) = monomial s (chainHom f x) := linearMap_monomial ..

@[simp] protected lemma map_add (f : X ⟶ Y) (x y) :
    map f (x + y) = map f x + map f y := (evenLinear_map f).add _ _

@[simp] protected lemma map_smul (f : X ⟶ Y) (c : ℂ) (x) :
    map f (c • x) = c • map f x := (evenLinear_map f).smul _ _

@[simp] lemma map_id (x : Grassmann X) : map (𝟙 X) x = x := ext (fun _ => rfl)

@[simp] lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Grassmann X) :
    map (f ≫ g) x = map g (map f x) := ext (fun _ => rfl)

lemma exists_support (i : Degree) : ∃ s, paritySign s = sign ℂ i := by
  rcases eps_cases i with h | h
  · exact ⟨∅, by rw [h, paritySign_empty]⟩
  · exact ⟨{0}, by rw [h, paritySign_singleton]⟩

lemma faithful {f g : X ⟶ Y} (h : ∀ x, map f x = map g x) : f = g := by
  apply CochainMap.eq_of_apply_eq
  intro x
  induction x using X.cx.toGrading.induction with
  | H i x hx =>
    obtain ⟨s, hs⟩ := exists_support i
    have e := congrArg (coeff s) (h (monomial s x))
    rw [coeff_map, coeff_map, coeff_same (matchesParity hx hs.symm)] at e
    exact e
  | A => rw [CochainMap.map_add,CochainMap.map_add]; congr 1

end Grassmann

end

end OAI.CategoryTheory.DG
