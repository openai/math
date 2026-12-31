module

public import OAI.NumberTheory.Langlands.AG.Net.Elem
public import OAI.NumberTheory.Langlands.AG.BComplex.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Modules of maps of complexes up to homotopy

For complexes on varying rings we construct the module over the
target ring via a linear subquotient of all semilinear maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid BComplex

namespace Net.K
variable {k : Type} [CommRing k] {A B C D : CommAlgCat.{0} k}
  {P : BComplex A} {Q : BComplex B} {R : BComplex C}
  {φ : A ⟶ B} {ψ : B ⟶ C}

abbrev Linear (φ : A ⟶ B) (P : BComplex A) (Q : BComplex B) :=
  P.M →ₛₗ[ring φ] Q.M

/-- `cycle` for chain maps; `witness` for homotopies. -/
inductive Kind
| cycle
| witness

open Kind

def target (Q : BComplex B) (j : Kind) : Option ℤ → (Q.M →ₗ[B] Q.M)
  | some i => Q.p i
  | none => match j with | cycle => Q.d | witness => 0

def source (P : BComplex A) : Kind → Option ℤ → (P.M →ₗ[A] P.M)
  | cycle, i => target P cycle i
  | witness, some i => P.p (i+1)
  | witness, none => 0

def tests (φ : A ⟶ B) (P : BComplex A) (Q : BComplex B) (j : Kind) :
    Submodule B (Linear φ P Q) where
  carrier := {f | ∀ i x, target Q j i (f x) = f (source P j i x)}
  zero_mem' := fun _ _ => map_zero _
  add_mem' hf hg i x := (map_add _ _ _).trans (congrArg₂ (· + ·) (hf i x) (hg i x))
  smul_mem' b _ hf i x := (map_smul _ _ _).trans (congrArg (b • ·) (hf i x))

abbrev Chain (φ : A ⟶ B) (P : BComplex A) (Q : BComplex B) :=
  tests φ P Q cycle

abbrev Htp (φ : A ⟶ B) (P : BComplex A) (Q : BComplex B) :=
  tests φ P Q witness

lemma htp_iff (h : Linear φ P Q) :
    h ∈ Htp φ P Q ↔ ∀ i x, Q.p i (h x) = h (P.p (i+1) x) := by
  refine ⟨fun t i => t (some i), fun t => ?_⟩
  rintro (_|i) x
  · exact (map_zero h).symm
  · exact t i x

def chain (φ : A ⟶ B) (f : Map (ring φ) P Q) : Chain φ P Q :=
  ⟨f.m, by rintro (_|i); exact f.d_m; exact f.p_m i⟩

def unchain (f : Chain φ P Q) : Map (ring φ) P Q :=
  ⟨f.val, fun i => f.property (some i), f.property none⟩

def bound (φ : A ⟶ B) (P : BComplex A) (Q : BComplex B) :
    Htp φ P Q →ₗ[B] Chain φ P Q where
  toFun h := chain φ {
    m := Q.d.comp h.val + h.val.comp P.d
    p_m := by
      intro i x
      have t := (htp_iff _).mp h.property
      change Q.p i (Q.d (h.val x) + h.val (P.d x)) =
        Q.d (h.val (P.p i x)) + h.val (P.d (P.p i x))
      simp [t]
    d_m := by
      intro x
      change Q.d (Q.d (h.val x) + h.val (P.d x)) =
        Q.d (h.val (P.d x)) + h.val (P.d (P.d x))
      simp }
  map_add' h g := by
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    change Q.d (h.val x + g.val x) + (h.val (P.d x) + g.val (P.d x)) =
      (Q.d (h.val x) + h.val (P.d x)) + (Q.d (g.val x) + g.val (P.d x))
    rw [map_add, add_add_add_comm]
  map_smul' b h := by
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    change Q.d (b • h.val x) + b • h.val (P.d x) = b • (Q.d (h.val x) + h.val (P.d x))
    rw [map_smul, smul_add]

def maps (φ : A ⟶ B) (P : BComplex A) (Q : BComplex B) : ModuleCat.{0} B :=
  ModuleCat.of B (Chain φ P Q ⧸ (bound φ P Q).range)

def proj (φ : A ⟶ B) (P : BComplex A) (Q : BComplex B) :
    Chain φ P Q →ₗ[B] maps φ P Q := (bound φ P Q).range.mkQ

lemma proj_surj : Function.Surjective (proj φ P Q) :=
  Submodule.mkQ_surjective _

lemma exact_proj : Function.Exact (bound φ P Q) (proj φ P Q) :=
  fun _ => Submodule.Quotient.mk_eq_zero _

def send (φ : A ⟶ B) (f : Map (ring φ) P Q) : maps φ P Q :=
  proj φ P Q (chain φ f)

lemma send_surj : Function.Surjective (send (P := P) (Q := Q) φ) := by
  intro v
  obtain ⟨f, rfl⟩ := proj_surj v
  exact ⟨unchain f, rfl⟩

lemma send_eq_iff (φ : A ⟶ B) {f g : Map (ring φ) P Q} :
    send φ f = send φ g ↔ f ≈ₕ g := by
  rw [send, send, ← sub_eq_zero, ← map_sub, exact_proj]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨h.val, (htp_iff _).mp h.property, fun x =>
      congrArg (fun t : Chain φ P Q => t.val x) e.symm⟩
  · rintro ⟨h, p, d⟩
    exact ⟨⟨h, (htp_iff _).mpr p⟩, Subtype.ext (LinearMap.ext fun x => (d x).symm)⟩

lemma send_add (φ : A ⟶ B) {f g h : Map (ring φ) P Q}
    (e : ∀ x, h.m x = f.m x + g.m x) :
    send φ h = send φ f + send φ g := by
  unfold send
  rw [← map_add]
  exact congrArg _ (Subtype.ext (LinearMap.ext e))

lemma send_smul (φ : A ⟶ B) {f g : Map (ring φ) P Q} {b : B}
    (e : ∀ x, g.m x = b • f.m x) :
    send φ g = b • send φ f := by
  unfold send
  rw [← map_smul]
  exact congrArg _ (Subtype.ext (LinearMap.ext e))

lemma send_zero (φ : A ⟶ B) (P : BComplex A) (Q : BComplex B) :
    send φ (0 : Map _ P Q) = 0 := map_zero (proj φ P Q)

lemma add_of_send {T : Type} [Add T] {F : maps φ P Q → T}
    (step : ∀ f g h : Map (ring φ) P Q, (∀ x, h.m x = f.m x + g.m x) →
      F (send φ h) = F (send φ f) + F (send φ g)) (u v) :
    F (u + v) = F u + F v := by
  obtain ⟨f, rfl⟩ := proj_surj u
  obtain ⟨g, rfl⟩ := proj_surj v
  rw [← map_add]
  exact step (unchain f) (unchain g) (unchain (f+g)) fun _ => rfl

lemma smul_of_send {T : Type} {F : maps φ P Q → T} {G : T → T} {b : B}
    (step : ∀ f g : Map (ring φ) P Q, (∀ x, g.m x = b • f.m x) →
      F (send φ g) = G (F (send φ f))) (v) :
    F (b • v) = G (F v) := by
  obtain ⟨f, rfl⟩ := proj_surj v
  rw [← map_smul]
  exact step (unchain f) (unchain (b • f)) fun _ => rfl

end Net.K
end OAI.NumberTheory.Langlands.AG
