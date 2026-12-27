module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FPBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Length on the cokernel completion

Constructed as Euler characteristic of finite projective resolutions.

## Additivity proof

We prove additivity on SES with all three objects admitting projective resolutions
of length `n`, using any resolutions (for a chosen class of projectives, closed
under direct sum, with additive weight). For `n = 0`, the sequence splits and it
is true by definition. For the inductive step, rotate thrice:

Given SES `X → Y → Z` and a cover `P → Z` with kernel `K`, rotating
gives a SES `K → X ⊞ P → Y`. Thus we reduce checking additivity for
resolutions of lengths exactly `(i,j,k+1)` to the case `(k,i,j)`.
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ZeroObject

namespace CategoryTheory.IsSES

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}

def isoOfProjective (s : IsSES i p) [Projective Z] : Y ≅ X ⊞ Z :=
  have : Projective s.sc.X₃ := inferInstanceAs (Projective Z)
  s.shortExact.splittingOfProjective.isoBinaryBiproduct

lemma baseChange (s : IsSES i p) {Y' Z' : C}
    {r : Y' ⟶ Y} {p' : Y' ⟶ Z'} {t : Z' ⟶ Z} (h : IsPullback r p' p t) :
    ∃ i', IsSES i' p' ∧ i' ≫ r = i := by
  have := s.mono
  have := s.epi
  obtain ⟨i', h₁, h₂⟩ := h.exists_lift i 0 (by rw [s.zero, zero_comp])
  have := mono_of_mono_fac h₁
  refine ⟨i', ⟨.of_isKernel h₂ (KernelFork.IsLimit.ofι' _ _ ?_), this,
    epi_of_epi_fac h.isoPullback_inv_snd⟩, h₁⟩
  intro A k hk
  refine ⟨s.lift (k ≫ r) (by rw [Category.assoc, h.w, ← Category.assoc, hk, zero_comp]),
    h.hom_ext ?_ ?_⟩
  · rw [Category.assoc, h₁, s.lift_f]
  · rw [Category.assoc, h₂, comp_zero, hk]

lemma stabilizeRight (s : IsSES i p) (Q : C) :
    IsSES (i ≫ biprod.inl) (biprod.map p (𝟙 Q)) := by
  have := s.mono
  have := s.epi
  refine ⟨.of_isKernel (by simp [s.zero_assoc]) (KernelFork.IsLimit.ofι' _ _ ?_),
    inferInstance, inferInstance⟩
  intro A k hk
  have hk₁ : (k ≫ biprod.fst) ≫ p = 0 := by
    simpa using hk =≫ biprod.fst
  have hk₂ : k ≫ biprod.snd = 0 := by
    simpa using hk =≫ biprod.snd
  refine ⟨s.lift (k ≫ biprod.fst) hk₁, ?_⟩
  ext
  · simp [s.lift_f]
  · simp [hk₂]

end CategoryTheory.IsSES

namespace BSD.SharedCat

/-- Additive weights on some class of projectives. -/
structure ProjectiveWeight (C : Type u) [Category.{v} C] [Abelian C]
    (G : Type*) [AddCommGroup G] where
  val : C → G → Prop
  zero : val 0 0
  projective {X a} : val X a → Projective X
  iso {X Y a} : val X a → (X ≅ Y) → val Y a
  unique {X a b} : val X a → val X b → a = b
  add {X Y a b} : val X a → val Y b → val (X ⊞ Y) (a + b)

namespace ProjectiveWeight

variable {C : Type u} [Category.{v} C] [Abelian C]
  {G : Type*} [AddCommGroup G] (w : ProjectiveWeight C G)

/-- Length by Euler characteristic, via a resolution of given length `n`. -/
inductive Euler : ℕ → C → G → Prop
| basic {X a} (h : w.val X a) : Euler 0 X a
| step {n} {X P K : C} {a b c} {i : K ⟶ P} {p : P ⟶ X}
    (s : IsSES i p) (hP : w.val P b) (hK : Euler n K c) (h : b = c + a) :
    Euler (n+1) X a

namespace Euler

variable {w} {n : ℕ} {X Y Z : C} {a b c : G}

lemma iso (hX : w.Euler n X a) (e : X ≅ Y) : w.Euler n Y a := by
  cases hX with
  | basic h => exact basic (w.iso h e)
  | @step _ _ P K _ _ _ i p s hP hK h =>
    have : IsSES i (p ≫ e.hom) :=
      s.of_iso (.refl K) (.refl P) e (by simp) (by simp)
    exact step this hP hK h

lemma stabilize (hX : w.Euler n X a) (hY : w.val Y b) :
    w.Euler n (X ⊞ Y) (a + b) := by
  cases hX with
  | basic h => exact basic (w.add h hY)
  | step s hP hK h =>
    exact step (s.stabilizeRight Y) (w.add hP hY) hK (by rw [h, add_assoc])

private def Additive (w : ProjectiveWeight C G) (n m k : ℕ) : Prop :=
  ∀ ⦃X Y Z : C⦄ ⦃a b c i p⦄, w.Euler n X a → w.Euler m Y b → w.Euler k Z c →
    IsSES (i : X ⟶ Y) (p : Y ⟶ Z) → b = a + c

private lemma rotate {m k : ℕ} (ih : Additive w k n m) :
    Additive w n m (k+1) := by
  intro X Y Z a b c i p hX hY hZ s
  cases hZ with
  | @step _ _ P K _ d e j q t hP hK h =>
    have := w.projective hP
    obtain ⟨_, s', _⟩ := s.baseChange (.of_hasPullback p q)
    obtain ⟨_, t', _⟩ := t.baseChange (IsPullback.of_hasPullback p q).flip
    have h' := ih hK ((hX.stabilize hP).iso s'.isoOfProjective.symm) hY t'
    rw [h, add_left_comm] at h'
    exact add_left_cancel h'.symm

private lemma additive : Additive w n n n := by
  induction n with
  | zero =>
    rintro X Y Z a b c i p ⟨hX⟩ ⟨hY⟩ ⟨hZ⟩ s
    have := w.projective hZ
    exact w.unique hY (w.iso (w.add hX hZ) s.isoOfProjective.symm)
  | succ _ ih => exact rotate (rotate (rotate ih))

lemma succ (hX : w.Euler n X a) : w.Euler (n+1) X a := by
  induction hX with
  | @basic X _ h =>
    exact step (.kernel (𝟙 X)) h ((basic w.zero).iso (kernel.ofMono _).symm)
      (zero_add _).symm
  | step s hP _ h ih => exact step s hP ih h

lemma mono (hX : w.Euler n X a) {m : ℕ} (h : n ≤ m) : w.Euler m X a := by
  induction h with
  | refl => exact hX
  | step _ ih => exact ih.succ

lemma exact {m k : ℕ} (hX : w.Euler n X a) (hY : w.Euler m Y b)
    (hZ : w.Euler k Z c) {i : X ⟶ Y} {p : Y ⟶ Z} (s : IsSES i p) :
    b = a + c :=
  additive (n := n+m+k) (hX.mono (by omega)) (hY.mono (by omega)) (hZ.mono (by omega)) s

lemma unique {m : ℕ} (h₁ : w.Euler n X a) (h₂ : w.Euler m X b) : a = b := by
  simpa using ((basic w.zero).iso (kernel.ofMono _).symm).exact h₁ h₂ (.kernel (𝟙 X))

end Euler

/-- Euler length under a nonnegativity hypothesis. -/
def len [PartialOrder G] (l : C → G) (hl : ∀ X, ∃ n, w.Euler n X (l X))
    (hl' : ∀ X, 0 ≤ l X) : Len C G where
  toFun := l
  nonneg' := hl'
  zero' h := (hl _).choose_spec.unique ((Euler.basic w.zero).iso ((isZero_zero C).iso h))
  iso' e := ((hl _).choose_spec.iso e).unique (hl _).choose_spec
  exact' h := Euler.exact (hl _).choose_spec (hl _).choose_spec (hl _).choose_spec h.ses

end ProjectiveWeight

namespace FP

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E] [HasFiniteLimits E]
  {G : Type*} [AddCommGroup G] [PartialOrder G]

attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

/-- Criterion for an object length to extend to FP: additivity on direct sums
and a weak rank-nullity inequality `l P - l (kernel f) ≤ l Q`. -/
structure Admissible (l : E → G) : Prop where
  iso {P Q : E} (e : P ≅ Q) : l P = l Q
  add (P Q : E) : l (P ⊞ Q) = l P + l Q
  kernel {P Q : E} (f : P ⟶ Q) : 0 ≤ l Q - (l P - l (Limits.kernel f))

namespace Admissible

variable {l : E → G} (h : Admissible l)


def weight (h : Admissible l) : ProjectiveWeight (FP E) G where
  val X a := ∃ P, Nonempty ((y E).obj P ≅ X) ∧ a = l P
  zero := by
    refine ⟨0, ⟨((y E).map_isZero (isZero_zero E)).iso (isZero_zero _)⟩, ?_⟩
    have hz : IsZero ((0 : E) ⊞ (0 : E)) := by simp [isZero_zero]
    exact add_left_cancel (((add_zero _).trans (h.iso ((isZero_zero E).iso hz))).trans (h.add 0 0))
  projective := by
    rintro _ _ ⟨P, ⟨e⟩, _⟩
    exact Projective.of_iso e inferInstance
  iso := by
    rintro _ _ _ ⟨P, ⟨e⟩, rfl⟩ e'
    exact ⟨P, ⟨e ≪≫ e'⟩, rfl⟩
  unique := by
    rintro _ _ _ ⟨_, ⟨e⟩, rfl⟩ ⟨_, ⟨e'⟩, rfl⟩
    exact h.iso ((y E).preimageIso (e ≪≫ e'.symm))
  add := by
    rintro _ _ _ _ ⟨P, ⟨e⟩, rfl⟩ ⟨Q, ⟨e'⟩, rfl⟩
    have := preservesBinaryBiproducts_of_preservesBinaryProducts (y E)
    exact ⟨P ⊞ Q, ⟨(y E).mapBiprod P Q ≪≫ biprod.mapIso e e'⟩, (h.add P Q).symm⟩

lemma weight_y (P : E) : h.weight.val ((y E).obj P) (l P) :=
  ⟨P, ⟨.refl _⟩, rfl⟩

lemma euler_image {P Q : E} (f : P ⟶ Q) :
    h.weight.Euler 1 (image ((y E).map f)) (l P - l (Limits.kernel f)) := by
  let g := (y E).map f
  refine .step (.kernel (factorThruImage g)) (h.weight_y P) ?_
    (add_sub_cancel _ _).symm
  refine (ProjectiveWeight.Euler.basic (h.weight_y _)).iso (PreservesKernel.iso (y E) f ≪≫ ?_)
  exact eqToIso (by congr; exact (image.fac g).symm) ≪≫ kernelCompMono _ (image.ι g)

lemma euler (X : FP E) :
    h.weight.Euler 2 X (l X.gen - (l X.rel - l (Limits.kernel X.d))) := by
  let g := (y E).map X.d
  have s : IsSES (image.ι g) X.π := by
    refine ⟨(exactPair_epi_comp_iff (factorThruImage g)).mp ?_, inferInstance, inferInstance⟩
    rw [image.fac]
    exact .of_isCokernel _ X.presentation
  exact .step s (h.weight_y X.gen) (h.euler_image X.d) (add_sub_cancel _ _).symm

/-- Extension of the given additive weights to FP. -/
def len (h : Admissible l) : Len (FP E) G :=
  h.weight.len _ (fun X => ⟨_, h.euler X⟩) (fun X => h.kernel X.d)

lemma len_apply (X : FP E) :
    h.len X = l X.gen - (l X.rel - l (Limits.kernel X.d)) :=
  rfl

lemma len_y (P : E) : h.len ((y E).obj P) = l P :=
  (h.euler ((y E).obj P)).unique (.basic (h.weight_y _))

end Admissible
end FP
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
