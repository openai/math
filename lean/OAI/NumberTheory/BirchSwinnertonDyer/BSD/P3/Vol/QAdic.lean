module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QForm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Form.CompletionExact

/-!
# Adic realization functors on the rational category
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat

variable {P : Probe.{u}} (p : Nat.Primes)


namespace Form

/-- p-adic completion, before inverting p. -/
abbrev completion (L : Form P) := Adic.Hat p L.src

/-- Exact completion functor. -/
@[instance_reducible]
def completionFunctor (P : Probe.{u}) (p : Nat.Primes) : Form P ⥤ P.RAb :=
  { srcFunctor P ⋙ Adic.Hat.functor p with
    obj := completion p
    map := fun f => Adic.Hat.map p (srcMap f) }

instance : (completionFunctor P p).Additive :=
  inferInstanceAs ((srcFunctor P ⋙ Adic.Hat.functor p).Additive)

variable {L M : Form P}

@[simp] lemma completionFunctor_obj : (completionFunctor P p).obj L = L.completion p := rfl

@[simp] lemma completionFunctor_map (f : L ⟶ M) :
    (completionFunctor P p).map f = Adic.Hat.map p (srcMap f) := rfl

variable [P.Saturated]

theorem completion_exact :
    PreservesFiniteLimits (completionFunctor P p) ∧
    PreservesFiniteColimits (completionFunctor P p) := by
  exact completion_exact_impl p

instance : PreservesFiniteLimits (completionFunctor P p) := (completion_exact p).1
instance : PreservesFiniteColimits (completionFunctor P p) := (completion_exact p).2

theorem frac_completion_zero (h : IsZero L.tgt) :
    IsZero (Frac.obj (some p.val) (L.completion p)) := by
  exact frac_completion_zero_impl p h

end Form

namespace QForm

abbrev completion (X : QForm P) := X.model.completion p

/-- The adic realization, inverting p. -/
abbrev adic (X : QForm P) := Frac.obj (some p.val) (X.completion p)

variable [P.Saturated] {X Y Z : QForm P}

lemma adic_zero (h : IsZero X.arch) : IsZero (X.adic p) :=
  Form.frac_completion_zero p h

lemma inverts_adic :
    (Form.null P).isoModSerre.IsInvertedBy (Form.completionFunctor P p ⋙ Frac.functor (some p.val)) :=
  Serre.inverts_of_kills _ _ (fun L h =>
    Form.frac_completion_zero p (L.isZero_tgt_of_null h))

variable (P) in
@[instance_reducible]
def adicFunctor : QForm P ⥤ P.RAb :=
  { lift _ (inverts_adic (P := P) p) with obj := adic p }

instance : PreservesFiniteLimits (adicFunctor P p) :=
  inferInstanceAs (PreservesFiniteLimits (lift _ (inverts_adic (P := P) p)))

instance : PreservesFiniteColimits (adicFunctor P p) :=
  inferInstanceAs (PreservesFiniteColimits (lift _ (inverts_adic (P := P) p)))

instance : (adicFunctor P p).Additive :=
  Functor.additive_of_preserves_binary_products _

@[instance_reducible]
def adicMap (f : X ⟶ Y) : (X.adic p) ⟶ (Y.adic p) := (adicFunctor P p).map f

@[simp] theorem adicFunctor_obj : (adicFunctor P p).obj X = (X.adic p) := rfl

@[simp] theorem adicFunctor_map (f : X ⟶ Y) : (adicFunctor P p).map f = adicMap p f := rfl

@[simp] theorem adicMap_id :
    adicMap p (𝟙 X) = 𝟙 (X.adic p) :=
  (adicFunctor P p).map_id ..

@[simp] theorem adicMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    adicMap p (f ≫ g) = adicMap p f ≫ adicMap p g :=
  (adicFunctor P p).map_comp ..

@[simp] theorem adicMap_zero :
    adicMap p (0 : X ⟶ Y) = 0 :=
  (adicFunctor P p).map_zero ..

@[simp] theorem adicMap_add (f g : X ⟶ Y) :
    adicMap p (f + g) = adicMap p f + adicMap p g :=
  (adicFunctor P p).map_add ..

@[simp] theorem adicMap_neg (f : X ⟶ Y) :
    adicMap p (-f) = -adicMap p f :=
  (adicFunctor P p).map_neg ..

@[simp] theorem adicMap_sub (f g : X ⟶ Y) :
    adicMap p (f - g) = adicMap p f - adicMap p g :=
  (adicFunctor P p).map_sub ..

@[simp] theorem adicMap_nsmul (f : X ⟶ Y) (n : ℕ) :
    adicMap p (n • f) = n • adicMap p f :=
  (adicFunctor P p).map_nsmul ..

@[simp] theorem adicMap_zsmul (f : X ⟶ Y) (n : ℤ) :
    adicMap p (n • f) = n • adicMap p f :=
  (adicFunctor P p).map_zsmul ..

@[simp] theorem adicMap_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    adicMap p (∑ i ∈ s, f i) = ∑ i ∈ s, adicMap p (f i) :=
  (adicFunctor P p).map_sum ..

instance (f : X ⟶ Y) [Mono f] : Mono (adicMap p f) :=
  inferInstanceAs (Mono ((adicFunctor P p).map f))

instance (f : X ⟶ Y) [Epi f] : Epi (adicMap p f) :=
  inferInstanceAs (Epi ((adicFunctor P p).map f))

instance (f : X ⟶ Y) [IsIso f] : IsIso (adicMap p f) :=
  inferInstanceAs (IsIso ((adicFunctor P p).map f))

@[simp] theorem adicMap_inv (f : X ⟶ Y) [IsIso f] :
    adicMap p (inv f) = inv (adicMap p f) :=
  (adicFunctor P p).map_inv ..

def adicIso (e : X ≅ Y) : (X.adic p) ≅ (Y.adic p) :=
  (adicFunctor P p).mapIso e

@[simp] theorem adicIso_hom (e : X ≅ Y) :
    (adicIso p e).hom = adicMap p e.hom := rfl

@[simp] theorem adicIso_inv (e : X ≅ Y) :
    (adicIso p e).inv = adicMap p e.inv := rfl


@[simp] lemma adicMap_homQ {L M : Form P} (f : L ⟶ M) :
    adicMap p (Form.homQ f) = (Frac.functor _).map (Adic.Hat.map p (Form.srcMap f)) :=
  lift_map _ (inverts_adic p) f

lemma local_adic (X : QForm P) : Frac.IsLocal none (X.adic p) := by
  rw [Frac.isLocal_none_iff]
  intro n hn
  rw [← adicMap_id, ← adicMap_nsmul]
  have := isIso_nsmul_id n (Nat.ne_of_gt hn) X
  infer_instance

def toAdic (X : QForm P) : X.generic ⟶ X.adic p :=
  Frac.desc (X.local_adic p) (Adic.ι p.val _ ≫ Frac.ι _ _)

@[reassoc] lemma ι_toAdic (X : QForm P) :
    Frac.ι none _ ≫ X.toAdic p = Adic.ι p.val _ ≫ Frac.ι _ _ :=
  Frac.ι_desc ..

@[reassoc] lemma toAdic_naturality (f : X ⟶ Y) :
    genericMap f ≫ Y.toAdic p = X.toAdic p ≫ adicMap p f := by
  apply naturality (genericFunctor P) (adicFunctor P p) (toAdic p) _ f
  intro L M g
  simp only [genericFunctor_map, adicFunctor_map, genericMap_homQ, adicMap_homQ]
  apply Frac.hom_ext (M.toQ.local_adic p)
  erw [Frac.ι_map_assoc, ι_toAdic, ι_toAdic_assoc, Frac.ι_map, Adic.Hat.ι_map_assoc]

lemma adicMap_injective [Mono (Y.toAdic p)] {f g : X ⟶ Y}
    (h : adicMap p f = adicMap p g) : f = g := by
  apply genericMap_injective
  rw [← cancel_mono (Y.toAdic p), toAdic_naturality, toAdic_naturality, h]

end QForm

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
