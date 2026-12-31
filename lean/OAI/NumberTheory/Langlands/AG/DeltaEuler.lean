module

public import OAI.NumberTheory.Langlands.AG.AltSum
public import OAI.NumberTheory.Langlands.AG.DeltaDef
import OAI.NumberTheory.Langlands.AG.ExactPair.Abelian

/-!
# Euler additivity from long exact sequences

For a function additive on short exact sequences in a class of objects
closed under subobjects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

variable {D : Type*} [Category* D] [Abelian D]

section
open CategoryTheory.Category

variable {X Y Z W : D} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma ExactPair.of_comp_mono (m : Z ⟶ W) [Mono m]
    (e : ExactPair f (g ≫ m)) : ExactPair f g := by
  refine of_kernel_condition (by rw [← cancel_mono m, assoc, e.zero, zero_comp]) ?_
  have he := (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero e.sc).mp e.exact
  change kernel.ι (g ≫ m) ≫ cokernel.π f = 0 at he
  rw [← kernel.lift_ι (g ≫ m) (kernel.ι g) (by simp), assoc, he, comp_zero]

lemma ExactPair.sePair_kernel (e : ExactPair f g) :
    SEPair (kernel.ι f) (kernel.lift g f e.zero) := by
  refine ⟨of_comp_mono (kernel.ι g) ?_, inferInstance, e.exact.epi_kernelLift⟩
  rw [kernel.lift_ι]
  exact .kernel _

end

variable {C : Type*} [Category* C] [Preadditive C]
  {A : Type*} [AddCommGroup A] {H : ℕ → C ⥤ D}

lemma LES.add_altSum (h : LES H)
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (s : SEPair f g)
    (P : D → Prop) (w : D → A)
    (sub : ∀ {U V : D} (m : U ⟶ V) [Mono m], P V → P U)
    (zero : ∀ {U : D}, IsZero U → w U = 0)
    (ses : ∀ {U V W : D} {i : U ⟶ V} {p : V ⟶ W},
      SEPair i p → P U → P V → P W → w V = w U + w W)
    (x : ∀ i, P ((H i).obj X)) (y : ∀ i, P ((H i).obj Y)) (z : ∀ i, P ((H i).obj Z))
    {n : ℕ} (hx : ∀ i ≥ n, IsZero ((H i).obj X)) (hy : ∀ i ≥ n, IsZero ((H i).obj Y))
    (hz : ∀ i ≥ n, IsZero ((H i).obj Z)) :
    altSum (fun i => w ((H i).obj Y)) =
      altSum (fun i => w ((H i).obj X)) + altSum (fun i => w ((H i).obj Z)) := by
  have mono (i) (hm : Mono ((H i).map f)) : w (kernel ((H i).map f)) = 0 :=
    zero ((isZero_zero D).of_iso (kernel.ofMono _))
  refine altSum_exact (fun i hi => zero (hx i hi)) (fun i hi => zero (hy i hi))
    (fun i hi => zero (hz i hi)) (fun i => w (kernel ((H i).map f)))
    (mono _ (h.data.mono s)) (mono _ ?_) ?_
  · exact ⟨fun _ _ _ => (hx n le_rfl).eq_of_tgt _ _⟩
  intro i
  have decomp {U V W : D} {a : U ⟶ V} {b : V ⟶ W}
      (e : ExactPair a b) (u : P U) (v : P V) :
      w U = w (kernel a) + w (kernel b) :=
    ses e.sePair_kernel (sub (kernel.ι _) u) u (sub (kernel.ι _) v)
  rw [decomp (h.data.exact₂ s i) (x _) (y _), decomp (h.data.exact₃ s i) (y _) (z _),
    decomp (h.data.exact₁ s i) (z _) (x _)]
  abel

end OAI.NumberTheory.Langlands.AG
