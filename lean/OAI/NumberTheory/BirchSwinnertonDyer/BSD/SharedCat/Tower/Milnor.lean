module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerDefs
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Functor.OfSequence
import OAI.NumberTheory.BirchSwinnertonDyer.Limits

/-!
# The Milnor sequence for towers

If `1 - shift` is epic on products for a tower X, call it acyclic.
Show exactness taking limits of short exact sequences starting with X, assuming
countable products exact. Then prove a criterion for acyclicity, implying that if C
is replete and X has epic transitions then X is acyclic.
-/

public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableLimits C]
variable (X : ℕᵒᵖ ⥤ C)

/-- The transition map from n+1 to n. -/
abbrev step (n : ℕ) : X.obj (op (n+1)) ⟶ X.obj (op n) :=
  X.map (homOfLE (n.le_add_right 1)).op

/-- Product of the terms. -/
abbrev prod : C := ∏ᶜ fun n : ℕ => X.obj (op n)

/-- Component map. -/
abbrev π (n : ℕ) : prod X ⟶ X.obj (op n) :=
  Pi.π (fun n : ℕ => X.obj (op n)) n

/-- The Milnor difference. -/
def delta : prod X ⟶ prod X :=
  Pi.lift fun n => π X n - π X (n+1) ≫ step X n

/-- Canonical inclusion from the limit to product. -/
def inc : limit X ⟶ prod X := Pi.lift fun n => limit.π X (op n)

/-- Vanishing of the cokernel of the Milnor difference. -/
@[expose] def Acyclic : Prop := Epi (delta X)

@[reassoc (attr := simp)] lemma delta_π (n : ℕ) :
    delta X ≫ π X n = π X n - π X (n+1) ≫ step X n :=
  Pi.lift_comp_π ..

omit [Abelian C] in
@[reassoc (attr := simp)] lemma inc_π (n : ℕ) :
    inc X ≫ π X n = limit.π X (op n) := Pi.lift_comp_π ..

instance : Mono (inc X) where
  right_cancellation g h e := by
    apply limit.hom_ext
    rintro ⟨n⟩
    simpa using e =≫ π X n

@[reassoc (attr := simp)] lemma inc_delta :
    inc X ≫ delta X = 0 := by
  apply Pi.hom_ext
  intro n
  simp [π, step]

open FM

theorem exact_inc_delta :
    (ShortComplex.mk _ _ (inc_delta X)).Exact := by
  let k := kernel.ι (delta X)
  have h (n : ℕ) : k ≫ π X n = (k ≫ π X (n+1)) ≫ step X n := by
    rw [Category.assoc, ← sub_eq_zero, ← Preadditive.comp_sub, ← delta_π]
    rw [← Category.assoc, show k ≫ delta X = 0 from kernel.condition _, zero_comp]
  let s : Cone X := {
    pt := kernel (delta X)
    π := NatTrans.ofOpSequence (fun n => k ≫ π X n)
      fun n => by exact (Category.id_comp _).trans (h n)
  }
  have fac : limit.lift X s ≫ inc X = k := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, inc_π, limit.lift_π]
    rfl
  rw [exact_mk_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := (kernel_iff ..).mp hx
  exact ⟨ap (limit.lift X s) y, by rw [← ap_comp, fac]⟩

variable {X} {Y : ℕᵒᵖ ⥤ C}

private def termsFunctor (C : Type u) [Category.{v} C] : (ℕᵒᵖ ⥤ C) ⥤ Discrete ℕ ⥤ C where
  obj X := Discrete.functor fun n => X.obj (op n)
  map f := Discrete.natTrans fun n => f.app (op n.as)

private abbrev PF (C : Type u) [Category.{v} C] [HasCountableLimits C] :
    (ℕᵒᵖ ⥤ C) ⥤ C := termsFunctor C ⋙ lim

private local instance : PreservesFiniteLimits (termsFunctor C) :=
  preservesFiniteLimits_of_evaluation _ fun n =>
    inferInstanceAs (PreservesFiniteLimits ((evaluation _ C).obj (op n.as)))

private local instance : PreservesFiniteColimits (termsFunctor C) :=
  preservesFiniteColimits_of_evaluation _ fun n =>
    inferInstanceAs (PreservesFiniteColimits ((evaluation _ C).obj (op n.as)))

def prodMap (f : X ⟶ Y) : prod X ⟶ prod Y := (PF C).map f

omit [Abelian C] in
@[reassoc (attr := simp)] lemma prodMap_π (f : X ⟶ Y) (n : ℕ) :
    prodMap f ≫ π Y n = π X n ≫ f.app (op n) :=
  limMap_π ((termsFunctor C).map f) ⟨n⟩

@[reassoc] lemma delta_naturality (f : X ⟶ Y) :
    delta X ≫ prodMap f = prodMap f ≫ delta Y := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, Category.assoc, delta_π, prodMap_π,
    delta_π_assoc, Preadditive.comp_sub, Preadditive.sub_comp, prodMap_π_assoc]
  simp [step]

omit [Abelian C] in
@[reassoc] lemma inc_naturality (f : X ⟶ Y) :
    inc X ≫ prodMap f = limMap f ≫ inc Y := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, Category.assoc, prodMap_π, inc_π_assoc, inc_π]
  exact (limMap_π f _).symm

section
variable [CountableAB4Star C]

private lemma pf_shortExact {S : ShortComplex (ℕᵒᵖ ⥤ C)}
    (h : S.ShortExact) : (S.map (PF C)).ShortExact := h.map_of_exact _

lemma Acyclic.of_epi (h : Acyclic X) (f : X ⟶ Y) [Epi f] : Acyclic Y := by
  have : Epi (delta X) := h
  have : Epi (prodMap f) := inferInstanceAs (Epi ((PF C).map f))
  have : Epi (prodMap f ≫ delta Y) := delta_naturality f ▸ inferInstanceAs (Epi (delta X ≫ prodMap f))
  exact epi_of_epi (prodMap f) _

/-- The lifting criterion for a tower's Milnor difference. -/
lemma shortExact_lim {S : ShortComplex (ℕᵒᵖ ⥤ C)}
    (h : S.ShortExact) (ha : Acyclic S.X₁) :
    (S.map lim).ShortExact := by
  have := h.mono_f
  refine ShortComplex.ShortExact.mk'
    (h.exact.map_of_mono_of_preservesKernel lim h.mono_f inferInstance)
    (inferInstanceAs (Mono (lim.map S.f))) ?_
  have : Epi (delta S.X₁) := ha
  have : Epi (prodMap S.g) := (pf_shortExact h).epi_g
  change Epi (limMap S.g)
  rw [FM.epi_iff_surjective]
  intro c
  obtain ⟨y, hy⟩ := surjective_ap (prodMap S.g) (ap (inc _) c)
  have hy' : ap (prodMap S.g) (ap (delta S.X₂) y) = 0 := by
    rw [← ap_comp, delta_naturality, ap_comp, hy, ← ap_comp, inc_delta, ap_zero]
  obtain ⟨x, hx⟩ : ∃ x, ap (prodMap S.f) x = ap (delta S.X₂) y :=
    (pf_shortExact h).exact.ex_ap _ hy'
  obtain ⟨z, rfl⟩ := surjective_ap (delta S.X₁) x
  have hz : ap (delta S.X₂) (y - ap (prodMap S.f) z) = 0 := by
    rw [map_sub, ← ap_comp, ← delta_naturality, ap_comp, hx, sub_self]
  obtain ⟨b, hb⟩ := (exact_mk_iff ..).mp (exact_inc_delta _) _ hz
  refine ⟨b, injective_ap (inc _) ?_⟩
  rw [← ap_comp, ← inc_naturality, ap_comp, hb, map_sub, hy, ← ap_comp]
  rw [show prodMap S.f ≫ prodMap S.g = 0 from (S.map (PF C)).zero, ap_zero, sub_zero]

lemma acyclic_iff_epi_lim {S : ShortComplex (ℕᵒᵖ ⥤ C)}
    (h : S.ShortExact) (hb : Acyclic S.X₂) :
    Acyclic S.X₁ ↔ Epi (limMap S.g) := by
  refine ⟨fun ha => (shortExact_lim h ha).epi_g, fun hg => ?_⟩
  have : Epi (delta S.X₂) := hb
  have : Mono (prodMap S.f) := (pf_shortExact h).mono_f
  rw [Acyclic, FM.epi_iff_surjective]
  intro x
  obtain ⟨y, hy⟩ := surjective_ap (delta S.X₂) (ap (prodMap S.f) x)
  have hy' : ap (delta S.X₃) (ap (prodMap S.g) y) = 0 := by
    rw [← ap_comp, ← delta_naturality, ap_comp, hy, ← ap_comp,
      show prodMap S.f ≫ prodMap S.g = 0 from (S.map (PF C)).zero, ap_zero]
  obtain ⟨c, hc⟩ := (exact_mk_iff ..).mp (exact_inc_delta _) _ hy'
  obtain ⟨b, rfl⟩ := surjective_ap (limMap S.g) c
  have hb' : ap (prodMap S.g) (y - ap (inc S.X₂) b) = 0 := by
    rw [map_sub, ← ap_comp, inc_naturality, ap_comp, hc, sub_self]
  obtain ⟨a, ha⟩ : ∃ a, ap (prodMap S.f) a = y - ap (inc S.X₂) b :=
    (pf_shortExact h).exact.ex_ap _ hb'
  refine ⟨a, injective_ap (prodMap S.f) ?_⟩
  rw [← ap_comp, delta_naturality, ap_comp, ha, map_sub, hy,
    ← ap_comp, inc_delta, ap_zero, sub_zero]

lemma acyclic_extension {S : ShortComplex (ℕᵒᵖ ⥤ C)}
    (h : S.ShortExact) (ha : Acyclic S.X₁) (hc : Acyclic S.X₃) :
    Acyclic S.X₂ := by
  have : Epi (delta S.X₁) := ha
  have : Epi (delta S.X₃) := hc
  have : Epi (prodMap S.g) := (pf_shortExact h).epi_g
  rw [Acyclic, FM.epi_iff_surjective]
  intro y
  obtain ⟨c, hc⟩ := surjective_ap (delta S.X₃) (ap (prodMap S.g) y)
  obtain ⟨b, rfl⟩ := surjective_ap (prodMap S.g) c
  have hb : ap (prodMap S.g) (y - ap (delta S.X₂) b) = 0 := by
    rw [map_sub, ← ap_comp, delta_naturality, ap_comp, hc, sub_self]
  obtain ⟨x, hx⟩ : ∃ x, ap (prodMap S.f) x = y - ap (delta S.X₂) b :=
    (pf_shortExact h).exact.ex_ap _ hb
  obtain ⟨a, rfl⟩ := surjective_ap (delta S.X₁) x
  refine ⟨ap (prodMap S.f) a + b, ?_⟩
  rw [map_add, ← ap_comp, ← delta_naturality, ap_comp, hx, sub_add_cancel]

end

/-! ## Acyclicity criterion

We impose lifting in a tower with fixed base B: fibers are modeled on X but
transition maps are twisted by a morphism from B to X(n). -/

variable (X) {B : C} (f : ∀ n : ℕ, B ⟶ X.obj (op n))

/-- Affine transition. -/
@[expose] def affineStep (n : ℕ) : (B ⊞ X.obj (op (n+1))) ⟶ (B ⊞ X.obj (op n)) :=
  biprod.lift biprod.fst (biprod.fst ≫ f n + biprod.snd ≫ step X n)

/-- Affine tower over B. -/
@[expose] def affine : ℕᵒᵖ ⥤ C :=
  Functor.ofOpSequence (X := fun n => B ⊞ X.obj (op n)) (affineStep X f)

omit [HasCountableLimits C] in
lemma step_affine (n : ℕ) :
    step (affine X f) n = affineStep X f n :=
  Functor.ofOpSequence_map_homOfLE_succ _ _

/-- Typed projection from the limit. -/
abbrev affineπ (n : ℕ) : limit (affine X f) ⟶ (B ⊞ X.obj (op n)) :=
  limit.π _ (op n)

lemma affineπ_step (n : ℕ) :
    affineπ X f (n+1) ≫ affineStep X f n = affineπ X f n := by
  rw [← step_affine]
  exact limit.w _ _

def affineBase : limit (affine X f) ⟶ B := affineπ X f 0 ≫ biprod.fst

lemma affineπ_fst (n : ℕ) : affineπ X f n ≫ biprod.fst = affineBase X f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← ih, ← affineπ_step _ _ n, Category.assoc, affineStep, biprod.lift_fst]

lemma acyclic_of_affine (h : Epi (affineBase X (π X))) : Acyclic X := by
  let sol : limit (affine X (π X)) ⟶ prod X :=
    Pi.lift fun n => affineπ X (π X) n ≫ biprod.snd
  have eqn : sol ≫ delta X = affineBase X (π X) := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, delta_π, Preadditive.comp_sub, sub_eq_iff_eq_add]
    dsimp only [sol]
    rw [Pi.lift_comp_π, Pi.lift_comp_π_assoc, ← affineπ_fst X _ (n+1),
      ← affineπ_step X _ n, affineStep, Category.assoc, biprod.lift_snd,
      Preadditive.comp_add, Category.assoc, Category.assoc]
  have : Epi (sol ≫ delta X) := eqn.symm ▸ h
  exact epi_of_epi sol _

omit [HasCountableLimits C] in
lemma epi_affineStep (n : ℕ) (h : Epi (step X n)) : Epi (affineStep X f n) := by
  rw [FM.epi_iff_surjective]
  intro z
  obtain ⟨b, y, rfl⟩ := biPair_surjective z
  obtain ⟨x, hx⟩ := surjective_ap (step X n) (y - ap (f n) b)
  refine ⟨biPair b x, ?_⟩
  simp [affineStep, hx]

lemma epi_affineBase [Replete C] (h : ∀ n, Epi (step X n)) :
    Epi (affineBase X f) := by
  have ha (n : ℕ) : Epi (step (affine X f) n) := by
    rw [step_affine]
    exact epi_affineStep _ _ n (h n)
  have : Epi (affineπ X f 0) := Replete.epi_π ha (op 0)
  unfold affineBase
  infer_instance

lemma acyclic_of_epi [Replete C] {X : ℕᵒᵖ ⥤ C}
    (h : ∀ n, Epi (step X n)) : Acyclic X :=
  acyclic_of_affine X (epi_affineBase X _ h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower
