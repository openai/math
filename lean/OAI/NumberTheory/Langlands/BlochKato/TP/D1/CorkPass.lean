module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Pass
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Cork

/-!
# Catalyst after transfer
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function Filter
open scoped ENNReal

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
 {κ : I → Cardinal.{0}} (T : Point.Transfer src u s κ)

open Studio

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
 {F G : ∀ i, Fabric (src i).R D} {J K : Set D} {a b d e d' e' : D}

variable (p : ∀ i, Cork (F i) J a b d e)

@[no_expose] def cork :
    Case T F J d 0 ≃ₗ[T.target.R] Case T F J e 1 :=
  .ofBijective (twice T (fun i => (p i).iso.toLinearMap))
    (twice_bij T (fun i => (p i).iso.bijective))

lemma cork_run (q : ∀ i, Cork (G i) J a b d' e')
    {r} (f : ∀ i, (F i).Op (G i) J r)
    (h : d+r ≤ d') (k : e+r ≤ e') (x) :
    cork T q (run T f h 0 x) = run T f k 1 (cork T p x) := by
  rw [cork,cork]
  simp only [LinearEquiv.ofBijective_apply]
  apply twice_sq
  exact fun i => (p i).op (q i) (f i) h k

lemma cork_grow (q : ∀ i, Cork (F i) J a b d' e')
    (h : d ≤ d') (k : e ≤ e') (x) :
    cork T q (grow T F J h 0 x) = grow T F J k 1 (cork T p x) := by
  rw [cork,cork]
  simp only [LinearEquiv.ofBijective_apply]
  apply twice_sq
  exact fun i => (p i).grow (q i) h k

lemma cork_inlay (q : ∀ i, Cork (F i) K a b d e) (h : J ⊆ K) (x) :
    cork T q (inlay T F h d 0 x) = inlay T F h e 1 (cork T p x) := by
  rw [cork,cork]
  simp only [LinearEquiv.ofBijective_apply]
  apply twice_sq
  exact fun i => (p i).inlay (q i) h

variable (g : ∀ i, Pierce (F i) J a d e)

def spike :
    Case T F (insert a J) d 0 →ₗ[T.target.R] Case T F J e 1 :=
  twice T (fun i => (g i).δ)

lemma spike_run (q : ∀ i, Pierce (G i) J a d' e')
    {r} (f : ∀ i, (F i).Op (G i) J r)
    (h : d+r ≤ d') (k : e+r ≤ e') (x) :
    spike T q (run T (fun i => (f i).cut (Set.subset_insert a J)) h 0 x) =
      run T f k 1 (spike T g x) := by
  apply twice_sq
  exact fun i => (g i).op (q i) (f i) h k

lemma spike_pass (q : ∀ i, Pierce (F i) K b d' e')
    (u : ∀ i, (F i).To J e K e') (v : ∀ i, (F i).To J d K d')
    (w : ∀ i, (F i).To (insert a J) d (insert b K) d') (x) :
    spike T q (pass T w 0 x) = pass T u 1 (spike T g x) := by
  apply twice_sq
  exact fun i => (g i).move (q i) (u i) (v i) (w i)

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
