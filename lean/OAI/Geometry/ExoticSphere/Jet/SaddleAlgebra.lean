import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import OAI.Geometry.ExoticSphere.MeridianTrace.CupCap

/-!
Saddle and dot generators present the cohomology algebra of the through strand and the cup-cap, with
a nondegenerate trace pairing.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Jet.ThroughPair.SaddleAlgebra
open Module
open Function hiding extend
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.Algebra.Graded.KoszulDuality MeridianTrace.CupCap MeridianTrace.CupCap.Diagram

variable {a b c d : Diagram}

inductive SaddleBasis : Diagram → Diagram → Type where
  | identityWord {a : Diagram} : SaddleBasis a a
  | dot {a : Diagram} (u : Bool) : SaddleBasis a a
  | top {a : Diagram} : SaddleBasis a a
  | forward : SaddleBasis cupCap through
  | dottedForward : SaddleBasis cupCap through
  | backward : SaddleBasis through cupCap
  | dottedBackward : SaddleBasis through cupCap

namespace SaddleBasis

def comp (x : SaddleBasis a b) (y : SaddleBasis b c) : Coefficients (SaddleBasis a c) :=
 match a, b, c, x, y with
  | _, _, _, identityWord, y => ⌜y⌝
  | _, _, _, x, identityWord => ⌜x⌝
  | _, _, _, dot u, dot v => if u = v then 0 else ⌜top⌝
  | _, _, _, dot _, forward | _, _, _, forward, dot _ => ⌜dottedForward⌝
  | _, _, _, dot _, backward | _, _, _, backward, dot _ => ⌜dottedBackward⌝
  | _, _, _, forward, backward | _, _, _, backward, forward => ⌜dot false⌝ + ⌜dot true⌝
  | _, _, _, dottedForward, backward | _, _, _, backward, dottedForward | _, _, _, forward, dottedBackward | _, _, _, dottedBackward, forward => ⌜top⌝
  | _, _, _, _, _ => 0

def q : SaddleBasis a b → ℤ
  | identityWord => 0
  | dot _ => 2
  | top => 4
  | forward | backward => 1
  | dottedForward | dottedBackward => 3

def reflectedSide (a : Diagram) (u : Bool) : Bool :=
  match a with
  | .through => u
  | .cupCap => !u

def turn : SaddleBasis a b → SaddleBasis b a
  | .identityWord => .identityWord
  | @dot i u => .dot (reflectedSide i u)
  | .top => .top
  | .forward => .backward
  | .backward => .forward
  | .dottedForward => .dottedBackward
  | .dottedBackward => .dottedForward

theorem left (x : SaddleBasis a b) : comp identityWord x = ⌜x⌝ := by cases x <;> rfl

theorem right (x : SaddleBasis a b) : comp x identityWord = ⌜x⌝ := by cases x <;> rfl

theorem turn_q (x : SaddleBasis a b) : q (turn x) = q x := by cases x <;> rfl

theorem turn_turn (x : SaddleBasis a b) : turn (turn x) = x := by
  cases x <;> try rfl
  rename_i u
  cases a <;> cases u <;> rfl

def reversalEquiv (a b) : SaddleBasis a b ≃ SaddleBasis b a where
  toFun := turn
  invFun := turn
  left_inv := turn_turn
  right_inv := turn_turn

theorem turn_identityWord : turn (identityWord (a := a)) = identityWord := rfl

theorem turn_comp (x : SaddleBasis a b) (y : SaddleBasis b c) :
    (⨍ₘ u ← comp x y, ⌜turn u⌝) = comp (turn y) (turn x) := by
  cases x <;> cases y <;> simp [turn, comp, reflectedSide, add_comm]
  rename_i u v
  cases a <;> cases u <;> cases v <;> simp

theorem qcomp (x : SaddleBasis a b) (y : SaddleBasis b c) :
    SupportedOn (comp x y) (fun u => q u = q x + q y) := by
  cases x <;> cases y <;> simp only [comp] <;>
    first | exact SupportedOn.zero | exact SupportedOn.basisVec rfl | exact SupportedOn.add (SupportedOn.basisVec rfl) (SupportedOn.basisVec rfl) |
      split_ifs <;> [exact SupportedOn.zero; exact SupportedOn.basisVec rfl]

class Assoc : Prop where
  eq : ∀ {a b c d} (x : SaddleBasis a b) (y : SaddleBasis b c) (z : SaddleBasis c d),
    extend (comp x y) (fun u => comp u z) = Algebra.Graded.KoszulDuality.extend (comp y z) (comp x)

/-- `PositiveCategory`, with associativity to be supplied via a faithful realization. -/
abbrev gradedAlgebra (h : Assoc) : PositiveCategory Diagram where
  A := SaddleBasis
  q := q
  comp := comp
  one _ := identityWord
  left := left
  right := right
  assoc := h.eq
  qcomp := qcomp
  qone _ := rfl
  nonneg x := by cases x <;> simp [q]
  homologyIso x := by cases x <;> simp [q]
  unique x := by cases x <;> simp [q]

open scoped Classical

def set : (a b : Diagram) → Finset (SaddleBasis a b)
  | through, through | cupCap, cupCap => {identityWord, dot false, dot true, top}
  | through, cupCap => {backward, dottedBackward}
  | cupCap, through => {forward, dottedForward}

instance : Fintype (SaddleBasis a b) := ⟨set a b, by
  cases a <;> cases b <;> intro x <;> cases x <;> simp [set]⟩

theorem set_univ : set a b = Finset.univ := rfl

theorem card_diag (a : Diagram) : Fintype.card (SaddleBasis a a) = 4 := by
  cases a <;> simp [Fintype.card, ← set_univ, set]

theorem card_off {a b} (h : a ≠ b) : Fintype.card (SaddleBasis a b) = 2 := by
  cases a <;> cases b <;> simp_all [Fintype.card, ← set_univ, set]

end SaddleBasis

variable {S : Morita.BundledCategory}

structure BasedPair (x : Diagram → S) where
  basis (a b : Diagram) : Basis (SaddleBasis a b) ℂ (S.cohomology (x b) (x a))
  gr {a b : Diagram} (u : SaddleBasis a b) : Morita.Homogeneous (0, u.q) (basis a b u)
  one (a : Diagram) : basis a a .identityWord = S.one _
  mul {a b c : Diagram} (u : SaddleBasis a b) (v : SaddleBasis b c) :
    basis _ _ u ⋄ basis _ _ v = Algebra.Graded.KoszulDuality.extend (u.comp v) (basis _ _)

namespace BasedPair

variable {x : Diagram → S} (p : BasedPair x)

def basisElement : SaddleBasis a b → S.cohomology (x b) (x a) := p.basis a b

lemma basisElement_ne (u : SaddleBasis a b) : p.basisElement u ≠ 0 := (p.basis a b).ne_zero u

lemma basisElement_gr (u : SaddleBasis a b) :
    Morita.Homogeneous (0, u.q) (p.basisElement u) := p.gr _

lemma basisElement_mul (u : SaddleBasis a b) (v : SaddleBasis b c) :
    p.basisElement u ⋄ p.basisElement v = Algebra.Graded.KoszulDuality.extend (u.comp v) p.basisElement := p.mul ..

lemma basisElement_one (a : Diagram) :
    p.basisElement (SaddleBasis.identityWord (a := a)) = S.one _ := p.one _

lemma turn_mul (u : SaddleBasis a b) (v : SaddleBasis b c) :
    p.basisElement v.turn ⋄ p.basisElement u.turn = extend (u.comp v)
      (fun w => p.basisElement w.turn) := by
  rw [basisElement_mul, ← SaddleBasis.turn_comp, extend_extend]
  simp

lemma repr_eq (v : Coefficients (SaddleBasis a b)) :
    (p.basis a b).repr.symm v = Algebra.Graded.KoszulDuality.extend v p.basisElement := by rw [Basis.repr_symm_apply, extend_eq]; rfl

include p in
lemma assoc : SaddleBasis.Assoc := by
  constructor
  intro i j k l u v w
  apply (p.basis i l).repr.symm.injective
  simp only [repr_eq, extend_extend, ← p.basisElement_mul]
  calc
    _ = extend (u.comp v) p.basisElement ⋄ p.basisElement w :=
      (extend_post _ p.basisElement ((Morita.IndexedCategory.mul _).flip (p.basisElement w))).symm
    _ = p.basisElement u ⋄ extend (v.comp w) p.basisElement := by
      rw [← basisElement_mul, ← basisElement_mul, Morita.cohomComp_assoc]
    _ = _ := extend_post _ p.basisElement (Morita.IndexedCategory.mul _ (p.basisElement u))

def reverseCoordinatesBasis : Basis (SaddleBasis a b) ℂ (S.cohomology (x a) (x b)) :=
  (p.basis b a).reindex (SaddleBasis.reversalEquiv a b).symm

lemma reverseCoordinates_basis (u : SaddleBasis a b) :
    p.reverseCoordinatesBasis u = p.basisElement u.turn := by
  rw [reverseCoordinatesBasis, Basis.reindex_apply]; rfl

end BasedPair

end Jet.ThroughPair.SaddleAlgebra

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Jet.ThroughPair.SaddleAlgebra
open Module
open Function hiding extend
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.Algebra.Graded.KoszulDuality MeridianTrace.CupCap MeridianTrace.CupCap.Diagram

open scoped Classical

theorem bottom_eq {ι : Type} {X : Cochain} (B : Basis ι ℂ (Morita.Cohomology X))
    (w : ι → Algebra.BigradedComplex.Degree) (hw : ∀ i, Morita.Homogeneous (w i) (B i))
    {x : Morita.Cohomology X} {g} (hx : Morita.Homogeneous g x) {i : ι} (hi : w i ≠ g) :
    B.coord i x = 0 := by
  have h : (B.coord i).comp (X.coh.cx.proj g) = 0 := by
    apply B.ext; intro j
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    have e := X.coh.cx.mem_component.mp (hw j)
    by_cases hj : g = w j
    · rw [hj, e, B.coord_apply, B.repr_self_apply, ite_eq_right]
      rintro rfl; exact hi hj.symm
    · rw [← e, X.coh.cx.proj_orthogonal _ _ _ hj, map_zero]
  rw [← X.coh.cx.mem_component.mp hx, ← LinearMap.comp_apply, h]
  rfl

namespace SaddleBasis
variable {a b : Diagram}

def traceDual : SaddleBasis a b → SaddleBasis b a
  | identityWord => top
  | top => identityWord
  | dot i => dot (!i)
  | forward => dottedBackward
  | dottedBackward => forward
  | backward => dottedForward
  | dottedForward => backward

lemma traceDual_traceDual (x : SaddleBasis a b) : (traceDual x).traceDual = x := by
  cases x <;> simp [traceDual]

lemma top_apply (x : SaddleBasis a b) (y : SaddleBasis b a) :
    x.comp y top = if y = traceDual x then 1 else 0 := by
  cases x <;> cases y <;> simp [comp, traceDual]
  rename_i i j
  cases i <;> cases j <;> simp

end SaddleBasis

namespace BasedPair
variable {S : Morita.BundledCategory} {x : Diagram → S} (p : BasedPair x) {a b : Diagram}

def coeff (u : SaddleBasis a b) := (p.basis a b).coord u

lemma coeff_apply (u v : SaddleBasis a b) :
    p.coeff u (p.basisElement v) = if v = u then 1 else 0 := (p.basis a b).repr_self_apply v u

lemma coeff_eq_zero {g} {z : S.cohomology (x b) (x a)} (hz : Morita.Homogeneous g z)
    (u : SaddleBasis a b) (hu : (0, u.q) ≠ g) : p.coeff u z = 0 :=
  bottom_eq _ _ p.gr hz hu

lemma ext_coeff {y z : S.cohomology (x b) (x a)}
    (h : ∀ u : SaddleBasis a b, p.coeff u y = p.coeff u z) : y = z :=
  (p.basis a b).repr.injective (Finsupp.ext h)

include p

lemma scalar {z : S.cohomology (x a) (x a)} (hz : Morita.Homogeneous 0 z) :
    ∃ c : ℂ, z = c • S.one _ := by
  refine ⟨p.coeff (.identityWord (a := a)) z, p.ext_coeff fun u => ?_⟩
  rw [← p.basisElement_one, map_smul, p.coeff_apply]
  split
  · subst u; rw [smul_eq_mul, mul_one]
  · rw [smul_zero]
    apply p.coeff_eq_zero hz
    cases u <;> simp_all [SaddleBasis.q]

lemma dots {z : S.cohomology (x a) (x a)} (hz : Morita.Homogeneous (0, 2) z) :
    ∃ c d : ℂ, z = c • p.basisElement (SaddleBasis.dot (a := a) false) + d • p.basisElement
      (SaddleBasis.dot (a := a) true) := by
  refine ⟨p.coeff (SaddleBasis.dot (a := a) false) z, p.coeff (SaddleBasis.dot (a := a) true) z,
      p.ext_coeff fun u => ?_⟩
  rw [map_add, map_smul, map_smul, p.coeff_apply, p.coeff_apply]
  cases u
  case identityWord | top =>
    simp; apply p.coeff_eq_zero hz; simp [SaddleBasis.q]
  case dot v => cases v <;> simp

def trace (a) := p.coeff (SaddleBasis.top (a := a))

lemma tr_roll (v : Coefficients (SaddleBasis a a)) :
    p.trace a (extend v p.basisElement) = v .top := by
  rw [← p.repr_eq, trace, coeff, Basis.coord_apply, LinearEquiv.apply_symm_apply]

lemma tr_mul (u : SaddleBasis a b) (v : SaddleBasis b a) :
    p.trace a (p.basisElement u ⋄ p.basisElement v) = if v = u.traceDual then 1 else 0 := by
  rw [p.basisElement_mul, p.tr_roll, SaddleBasis.top_apply]

lemma tr_pick₁ (u : SaddleBasis a b) (z : S.cohomology (x b) (x a)) :
    p.trace b (p.basisElement u.traceDual ⋄ z) = p.coeff u z := by
  suffices (p.trace b).comp (S.underlying.mul (p.basisElement u.traceDual)) = p.coeff u from
    DFunLike.congr_fun this z
  apply (p.basis a b).ext; intro v
  change p.trace b (p.basisElement u.traceDual ⋄ p.basisElement v) = p.coeff u (p.basisElement v)
  rw [tr_mul, SaddleBasis.traceDual_traceDual, p.coeff_apply]

lemma tr_pick₂ (u : SaddleBasis a b) (z : S.cohomology (x b) (x a)) :
    p.trace a (z ⋄ p.basisElement u.traceDual) = p.coeff u z := by
  suffices (p.trace a).comp (S.underlying.mul.flip (p.basisElement u.traceDual)) = p.coeff u from
    DFunLike.congr_fun this z
  apply (p.basis a b).ext; intro v
  change p.trace a (p.basisElement v ⋄ p.basisElement u.traceDual) = p.coeff u (p.basisElement v)
  have h : u.traceDual = v.traceDual ↔ v = u := ⟨fun h => by
    rw [← u.traceDual_traceDual, h, v.traceDual_traceDual], by rintro rfl; rfl⟩
  rw [tr_mul, h, p.coeff_apply]

lemma tr_natural (T : S.cohomology (x a) (x a) →ₗ[ℂ] S.cohomology (x b) (x b))
    (gr : ∀ {z g}, Morita.Homogeneous g z → Morita.Homogeneous g (T z))
    (top : T (p.basisElement (SaddleBasis.top (a := a))) = p.basisElement
        (SaddleBasis.top (a := b)))
    (z : S.cohomology (x a) (x a)) : p.trace b (T z) = p.trace a z := by
  suffices (p.trace b).comp T = p.trace a from DFunLike.congr_fun this z
  apply (p.basis a a).ext; intro u
  change p.coeff (SaddleBasis.top (a := b)) (T (p.basisElement u)) =
    p.coeff (SaddleBasis.top (a := a)) (p.basisElement u)
  rw [p.coeff_apply]
  split
  · subst u; rw [top, p.coeff_apply, ite_eq_left rfl]
  · apply p.coeff_eq_zero (gr (p.basisElement_gr _))
    cases u <;> simp_all [SaddleBasis.q]

lemma dim (a b : Diagram) :
    finrank ℂ (S.cohomology (x a) (x b)) = if a = b then 4 else 2 := by
  rw [finrank_eq_card_basis (p.basis b a)]
  split
  · subst b; exact SaddleBasis.card_diag _
  · exact SaddleBasis.card_off (Ne.symm ‹_›)

lemma fd (a b : Diagram) : Module.Finite ℂ (S.cohomology (x a) (x b)) :=
  Module.Finite.of_basis (p.basis b a)

end BasedPair

lemma bijective_of_injective {A B D : Type} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup D] [Module ℂ D] [Module.Finite ℂ D]
    (f : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] D) (hf : Injective f) (hg : Injective g)
    (h : finrank ℂ A = finrank ℂ D) : Bijective f := by
  refine ⟨hf, fun y => ?_⟩
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := g.comp f) h).mp (hg.comp hf) (g y)
  exact ⟨x, hg hx⟩

variable {S : Morita.BundledCategory} (x : Multiplicity → S)

abbrev single := diagramObj x cupCap

abbrev double := x (pairMultiplicity cupCap cupCap)

structure Pairing where
  inLo : S.cohomology (single x) (double x)
  inHi : S.cohomology (single x) (double x)
  outLo : S.cohomology (double x) (single x)
  outHi : S.cohomology (double x) (single x)
  total : inLo ⋄ outLo + inHi ⋄ outHi = S.one _
  lo_gr : Morita.Homogeneous (0, -1) inLo
  hi_gr : Morita.Homogeneous (0, -1) outHi

namespace Pairing
variable {x} (k : SaddleAlgebra.Pairing x)

lemma halves {A B : S} (u : S.cohomology (double x) B) (v : S.cohomology A (double x)) :
    (u ⋄ k.inLo) ⋄ (k.outLo ⋄ v) + (u ⋄ k.inHi) ⋄ (k.outHi ⋄ v) = u ⋄ v := by
  have e := congrArg (fun z => u ⋄ z ⋄ v) k.total
  simpa [Morita.cohomComp_assoc, Morita.BundledCategory.one] using e

variable (p : BasedPair (diagramObj x))

local notation "U" => diagramObj x through

include k p
lemma bijectiveOfInjective_open (a b : Diagram) (f : S.cohomology (diagramObj x b)
      (diagramObj x a) →ₗ[ℂ] S.cohomology U (x (pairMultiplicity a b)))
    (hf : Injective f) : Bijective f := by
  let := p.fd b a
  by_cases h : a = through
  · subst a
    change S.cohomology (diagramObj x b) U →ₗ[ℂ] S.cohomology U (diagramObj x b) at f

    let := p.fd through b
    exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f)
      (by rw [p.dim, p.dim, eq_comm (a:=b)])).mp hf⟩
  by_cases h' : b = through
  · subst b
    change S.cohomology U (diagramObj x a) →ₗ[ℂ] S.cohomology U (diagramObj x a) at f
    exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) rfl).mp hf⟩
  obtain rfl : a = cupCap := by cases a <;> simp_all
  obtain rfl : b = cupCap := by cases b <;> simp_all
  let g :
      S.cohomology U (double x) →ₗ[ℂ] S.cohomology U (diagramObj x cupCap) ×
        S.cohomology U (diagramObj x cupCap) :=
    (S.underlying.mul k.outLo).prod (S.underlying.mul k.outHi)
  let := p.fd through cupCap
  apply bijective_of_injective f g hf
  · intro u v e
    change (k.outLo ⋄ u, k.outHi ⋄ u) = (k.outLo ⋄ v, k.outHi ⋄ v) at e
    rcases Prod.mk.inj e with ⟨e₁, e₂⟩
    rw [← Morita.id_cohomComp u, ← Morita.id_cohomComp v, ← k.halves _ u, ← k.halves _ v, e₁, e₂]
  · rw [finrank_prod, p.dim, p.dim]; simp

lemma bijectiveOfInjective_shut (a b : Diagram) (f : S.cohomology (diagramObj x a)
      (diagramObj x b) →ₗ[ℂ] S.cohomology (x (pairMultiplicity a b)) U)
    (hf : Injective f) : Bijective f := by
  let := p.fd a b
  by_cases h : a = through
  · subst a
    change S.cohomology U (diagramObj x b) →ₗ[ℂ] S.cohomology (diagramObj x b) U at f
    let := p.fd b through
    exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f)
      (by rw [p.dim, p.dim, eq_comm (a:=b)])).mp hf⟩
  by_cases h' : b = through
  · subst b
    change S.cohomology (diagramObj x a) U →ₗ[ℂ] S.cohomology (diagramObj x a) U at f
    exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) rfl).mp hf⟩
  obtain rfl : a = cupCap := by cases a <;> simp_all
  obtain rfl : b = cupCap := by cases b <;> simp_all
  let g :
      S.cohomology (double x) U →ₗ[ℂ] S.cohomology (diagramObj x cupCap) U ×
        S.cohomology (diagramObj x cupCap) U :=
    (S.underlying.mul.flip k.inLo).prod (S.underlying.mul.flip k.inHi)
  let := p.fd cupCap through
  apply bijective_of_injective f g hf
  · intro u v e
    change (u ⋄ k.inLo, u ⋄ k.inHi) = (v ⋄ k.inLo, v ⋄ k.inHi) at e
    rcases Prod.mk.inj e with ⟨e₁, e₂⟩
    rw [← Morita.cohomComp_id u, ← Morita.cohomComp_id v, ← k.halves u _, ← k.halves v _, e₁, e₂]

  · rw [finrank_prod, p.dim, p.dim]; simp

end Pairing

end Jet.ThroughPair.SaddleAlgebra

end

end OAI.Geometry.ExoticSphere

/-! ## Binary extension algebra -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Jet.ThroughPair.SaddleAlgebra
open Module
open Function hiding extend
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.Algebra.Graded.KoszulDuality MeridianTrace.CupCap MeridianTrace.CupCap.Diagram

variable {S : Morita.BundledCategory} {x : Multiplicity → S} (m : TensorLaw x)
variable {a b c d : Diagram}

def west (b : Diagram) :
    S.cohomology (diagramObj x a) (diagramObj x c) →ₗ[ℂ] S.cohomology (x (pairMultiplicity a b))
      (x (pairMultiplicity c b)) :=
  (m.tensor a c b b).flip (S.one _)

def east (a : Diagram) :
    S.cohomology (diagramObj x b) (diagramObj x d) →ₗ[ℂ] S.cohomology (x (pairMultiplicity a b))
      (x (pairMultiplicity a d)) :=
  m.tensor a a b d (S.one _)

lemma join_w (u : S.cohomology (diagramObj x a) (diagramObj x c))
    (v : S.cohomology (diagramObj x b) (diagramObj x d)) :
    west m d u ⋄ east m a v = m.tensor _ _ _ _ u v := by
  simp [west, east, ← m.tensor_comp, Morita.BundledCategory.one]

lemma join_e (u : S.cohomology (diagramObj x a) (diagramObj x c))
    (v : S.cohomology (diagramObj x b) (diagramObj x d)) :
    east m c v ⋄ west m b u = m.tensor _ _ _ _ u v := by
  simp [west, east, ← m.tensor_comp, Morita.BundledCategory.one]

lemma exchange (u : S.cohomology (diagramObj x a) (diagramObj x c))
    (v : S.cohomology (diagramObj x b) (diagramObj x d)) :
    west m d u ⋄ east m a v = east m c v ⋄ west m b u := by rw [join_w, join_e]

lemma west_mul (d) (u : S.cohomology (diagramObj x b) (diagramObj x c))
    (v : S.cohomology (diagramObj x a) (diagramObj x b)) :
    west m d (u ⋄ v) = west m d u ⋄ west m d v := by
  simp [west, ← m.tensor_comp, Morita.BundledCategory.one]

lemma west_unit (u : S.cohomology (diagramObj x a) (diagramObj x b)) : west m through u = u := by
  simpa only [west, LinearMap.flip_apply] using m.right_unit u

lemma west_one (a b) : west m b (S.one (diagramObj x a)) = S.one _ := by
  simpa only [west, LinearMap.flip_apply] using m.tensor_id a b

lemma west_gr (c) {u : S.cohomology (diagramObj x a) (diagramObj x b)} {g}
    (h : Morita.Homogeneous g u) :
    Morita.Homogeneous g (west m c u) := by
  have k := m.graded h (S.underlying.one_degree (diagramObj x c))
  rw [add_zero] at k
  simpa only [west, LinearMap.flip_apply] using k

lemma east_mul (d) (u : S.cohomology (diagramObj x b) (diagramObj x c))
    (v : S.cohomology (diagramObj x a) (diagramObj x b)) :
    east m d (u ⋄ v) = east m d u ⋄ east m d v := by
  simp [east, ← m.tensor_comp, Morita.BundledCategory.one]

lemma east_unit (u : S.cohomology (diagramObj x a) (diagramObj x b)) : east m through u = u :=
  m.left_unit _

lemma east_one (a b) : east m b (S.one (diagramObj x a)) = S.one _ := m.tensor_id b a

lemma east_gr (c) {u : S.cohomology (diagramObj x a) (diagramObj x b)} {g}
    (h : Morita.Homogeneous g u) :
    Morita.Homogeneous g (east m c u) := by
  have k := m.graded (S.underlying.one_degree (diagramObj x c)) h
  rw [zero_add] at k; exact k

variable (p : BasedPair (diagramObj x)) (k : SaddleAlgebra.Pairing x)
local notation "F" => p.basisElement (a:=cupCap) (b:=through) SaddleBasis.forward
local notation "G" => p.basisElement (a:=through) (b:=cupCap) SaddleBasis.backward
local notation "W" => west m cupCap
local notation "E" => east m cupCap
local notation "dI" u:max => p.basisElement (SaddleBasis.dot (a:=through) u)
local notation "dC" u:max => p.basisElement (SaddleBasis.dot (a:=cupCap) u)

lemma fg : F ⋄ G = dC false + dC true := by simp [p.basisElement_mul, SaddleBasis.comp]

lemma gf : G ⋄ F = dI false + dI true := by simp [p.basisElement_mul, SaddleBasis.comp]

lemma left_dotSum (u) : W (dI u) ⋄ F = p.basisElement SaddleBasis.dottedForward := by
  have h := exchange m (dI u) F
  rw [east_unit, west_unit, p.basisElement_mul SaddleBasis.forward
      (SaddleBasis.dot (a := through) u)] at h
  simpa [SaddleBasis.comp] using h

lemma saddle_f : W F ⋄ F = E F ⋄ F := by
  have h := exchange m F F; rwa [west_unit, east_unit] at h

lemma saddle_g : G ⋄ (W G :) = G ⋄ (E G :) := by
  have h := exchange m G G; rw [west_unit, east_unit] at h; exact h.symm

lemma saddle_we : W G ⋄ E F = F ⋄ G := by rw [exchange, west_unit, east_unit]

lemma saddle_ew : E G ⋄ W F = F ⋄ G := by rw [← exchange, west_unit, east_unit]

local notation:70 u:71 " ⬝ " v:70 => ((u :) ⋄ (v :) :)

lemma scale_f :
    ∃ c : ℂ, k.outHi ⬝ W F = c • S.one _ ∧ k.outHi ⬝ E F = c • S.one _ := by
  obtain ⟨c, hc⟩ :=
    p.scalar (a := cupCap) (k.hi_gr.mul (west_gr m cupCap
          (p.basisElement_gr SaddleBasis.forward)) :)
  obtain ⟨d, hd⟩ :=
    p.scalar (a := cupCap) (k.hi_gr.mul (east_gr m cupCap
          (p.basisElement_gr SaddleBasis.forward)) :)
  have e := congrArg (fun u => k.outHi ⬝ u) (saddle_f m p)
  rw [← Morita.cohomComp_assoc, ← Morita.cohomComp_assoc, hc, hd] at e
  have : c • F = d • F := by simpa [Morita.BundledCategory.one] using e
  obtain rfl := (smul_left_inj (p.basisElement_ne SaddleBasis.forward)).mp this
  exact ⟨_, hc, hd⟩

lemma scale_g :
    ∃ c : ℂ, W G ⬝ k.inLo = c • S.one _ ∧ E G ⬝ k.inLo = c • S.one _ := by
  obtain ⟨c, hc⟩ :=
    p.scalar (a := cupCap) ((west_gr m cupCap (p.basisElement_gr SaddleBasis.backward)).mul
        k.lo_gr :)
  obtain ⟨d, hd⟩ :=
    p.scalar (a := cupCap) ((east_gr m cupCap (p.basisElement_gr SaddleBasis.backward)).mul
        k.lo_gr :)
  have e := congrArg (fun u => u ⬝ k.inLo) (saddle_g m p)
  rw [Morita.cohomComp_assoc, Morita.cohomComp_assoc, hc, hd] at e
  have : c • G = d • G := by simpa [Morita.BundledCategory.one] using e
  obtain rfl := (smul_left_inj (p.basisElement_ne SaddleBasis.backward)).mp this
  exact ⟨_, hc, hd⟩

include k in
lemma square_mix : W G ⬝ W F + E G ⬝ E F = F ⬝ G + F ⬝ G := by
  obtain ⟨a, h₁, h₂⟩ := scale_f m p k
  obtain ⟨b, h₃, h₄⟩ := scale_g m p k
  have q₁ := k.halves (W G) (W F)
  have q₂ := k.halves (E G) (E F)
  have q₃ := k.halves (W G) (E F)
  have q₄ := k.halves (E G) (W F)
  rw [h₃, h₁] at q₁; rw [h₄, h₂] at q₂
  rw [h₃, h₂] at q₃; rw [h₄, h₁] at q₄
  rw [← q₁, ← q₂]
  nth_rw 1 [← saddle_we m p]
  rw [← saddle_ew m p, ← q₃, ← q₄]
  abel

lemma fg_square : (F ⬝ G) ⬝ F ⬝ G ≠ 0 := by
  rw [fg]
  simpa [p.basisElement_mul, SaddleBasis.comp, ← two_smul ℂ] using p.basisElement_ne
    (SaddleBasis.top (a := cupCap))

lemma fg_ne : F ⬝ G ≠ 0 := by
  intro h; apply fg_square p; rw [h]; simp

lemma sep_scales {r s : ℂ} (hr : k.outHi ⬝ E F = r • S.one _)
    (hs : W G ⬝ k.inLo = s • S.one _) : r ≠ 0 ∨ s ≠ 0 := by
  by_contra! h
  rw [h.1, zero_smul] at hr
  rw [h.2, zero_smul] at hs
  apply fg_ne p
  rw [← saddle_we m p, ← k.halves, hr, hs]
  simp

include k
lemma same_west : W (dI false) = W (dI true) := by
  obtain ⟨r, h₁, h₂⟩ := scale_f m p k
  obtain ⟨s, h₃, _⟩ := scale_g m p k
  rcases sep_scales m p k h₂ h₃ with h|h
  · have e (u) : W F ⬝ W (dI u) = W (p.basisElement SaddleBasis.dottedForward) := by
      rw [← west_mul, p.basisElement_mul]
      simp [SaddleBasis.comp]
    have e := congrArg (fun z => k.outHi ⬝ z) ((e false).trans (e true).symm)
    rw [← Morita.cohomComp_assoc, ← Morita.cohomComp_assoc, h₁] at e
    apply (smul_right_inj h).mp
    simpa [Morita.BundledCategory.one] using e

  · have e (u) : W (dI u) ⬝ W G = W (p.basisElement SaddleBasis.dottedBackward) := by
      rw [← west_mul, p.basisElement_mul]
      simp [SaddleBasis.comp]
    have e := congrArg (fun z => z ⬝ k.inLo) ((e false).trans (e true).symm)
    rw [Morita.cohomComp_assoc, Morita.cohomComp_assoc, h₃] at e
    apply (smul_right_inj h).mp
    simpa [Morita.BundledCategory.one] using e

lemma west_twice : W G ⬝ W F = (2 : ℂ) • W (dI false) := by
  rw [← west_mul, gf, map_add, same_west m p k, two_smul ℂ]

omit k in lemma west_square : W (dI false) ⬝ W (dI false) = 0 := by
  rw [← west_mul, p.basisElement_mul]
  simp [SaddleBasis.comp]

lemma west_not : W G ⬝ W F ≠ F ⬝ G := by
  intro e
  apply fg_square p
  rw [← e, west_twice m p k]
  simp [west_square]

lemma full_f :
    ∃ c : ℂ, c ≠ 0 ∧ k.outHi ⬝ W F = c • S.one _ ∧ k.outHi ⬝ E F = c • S.one _ := by
  obtain ⟨r, h₁, h₂⟩ := scale_f m p k
  obtain ⟨s, h₃, h₄⟩ := scale_g m p k
  refine ⟨r, ?_, h₁, h₂⟩
  rintro rfl
  rw [zero_smul] at h₁
  apply west_not m p k
  rw [← saddle_ew m p, ← k.halves (W G), ← k.halves (E G) (W F), h₁, h₃, h₄]
  simp

lemma full_g :
    ∃ c : ℂ, c ≠ 0 ∧ W G ⬝ k.inLo = c • S.one _ ∧ E G ⬝ k.inLo = c • S.one _ := by
  obtain ⟨r, h₁, h₂⟩ := scale_f m p k
  obtain ⟨s, h₃, h₄⟩ := scale_g m p k
  refine ⟨s, ?_, h₃, h₄⟩
  rintro rfl
  rw [zero_smul] at h₃
  apply west_not m p k
  rw [← saddle_we m p, ← k.halves (W G) (W F), ← k.halves (W G) (E F), h₃, h₁, h₂]
  simp

lemma same_east : E (dI false) = E (dI true) := by
  obtain ⟨r, h, _, h₂⟩ := full_f m p k
  have e (u) : E F ⬝ E (dI u) = E (p.basisElement SaddleBasis.dottedForward) := by
    rw [← east_mul, p.basisElement_mul]; simp [SaddleBasis.comp]
  have e := congrArg (fun z => k.outHi ⬝ z) ((e false).trans (e true).symm)
  rw [← Morita.cohomComp_assoc, ← Morita.cohomComp_assoc, h₂] at e
  apply (smul_right_inj h).mp
  simpa [Morita.BundledCategory.one] using e

lemma dotSum_sum : W (dI false) + E (dI false) = dC false + dC true := by
  have q : E G ⬝ E F = (2 : ℂ) • E (dI false) := by
    rw [← east_mul, gf, map_add, same_east m p k, two_smul ℂ]
  apply (smul_right_inj (two_ne_zero' ℂ)).mp
  rw [smul_add, ← west_twice m p k, ← q, square_mix m p k, fg, two_smul ℂ]

omit k in lemma west_dot :
    ∃ u : Bool, W (dI false) = dC u := by
  obtain ⟨c, d, h⟩ :=
    p.dots (a := cupCap) (west_gr m cupCap (p.basisElement_gr
          (SaddleBasis.dot (a := through) false)) :)
  have hsum : c + d = 1 := by
    apply (smul_left_inj (p.basisElement_ne SaddleBasis.dottedForward)).mp
    have q := left_dotSum m p false
    rw [h] at q
    change (c • dC false + d • dC true) ⬝ F = p.basisElement SaddleBasis.dottedForward at q
    simpa [add_smul, p.basisElement_mul, SaddleBasis.comp] using q
  have hz : c*d+d*c = 0 := by
    apply (smul_left_inj (p.basisElement_ne (SaddleBasis.top (a := cupCap)))).mp
    have q := west_square m p
    rw [h] at q
    change (c • dC false + d • dC true) ⬝ (c • dC false + d • dC true) = 0 at q
    simpa [add_smul, p.basisElement_mul, SaddleBasis.comp, smul_smul, mul_comm] using q
  rw [mul_comm d c, ← two_mul, mul_eq_zero, mul_eq_zero] at hz
  rcases hz.resolve_left (two_ne_zero' ℂ) with rfl|rfl
  · rw [zero_add] at hsum
    exact ⟨true, by rw [h, hsum, zero_smul, zero_add, one_smul]⟩
  · rw [add_zero] at hsum
    exact ⟨false, by rw [h, hsum, zero_smul, add_zero, one_smul]⟩

lemma paired_dot :
    ∃ u : Bool, W (dI false) = dC u ∧ E (dI false) = dC (!u) := by
  obtain ⟨u, h⟩ := west_dot m p
  refine ⟨u, h, add_left_cancel (a := W (dI false)) ?_⟩
  rw [dotSum_sum m p k, h]
  cases u
  · rfl
  · exact add_comm ..

end Jet.ThroughPair.SaddleAlgebra

end

end OAI.Geometry.ExoticSphere
