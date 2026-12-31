module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Chart.Indexing

/-! Full refinement of a step by rank-one steps. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step
open scoped Matrix

variable {E : Type}

/-- A rank-one step. -/
abbrev thin (n : ℕ) [NeZero n] (σ : E) (d : Bool) : Step n E :=
  ⟨σ, d, 1, Nat.one_pos, Nat.pos_of_ne_zero (NeZero.ne n)⟩

variable {n : ℕ} [NeZero n] {R : Type} [CommRing R]

/-- Indexing the basis in a rank-one step. -/
def thinIdx (σ : E) (d : Bool) : Fin n ≃ Idxs [thin n σ d] :=
  singlePick.trans (Idxs.singleton (thin n σ d))

lemma rho_thin (σ : E) (d : Bool) (g : D n E R) (i j) :
    rho [thin n σ d] g (thinIdx σ d i) (thinIdx σ d j) = leg d (g σ) i j := by
  rw [thinIdx, Equiv.trans_apply, Equiv.trans_apply, rho_single]
  exact compound_single _ i j

lemma dual_thinIdx (σ : E) (d : Bool) (i : Fin n) :
    Idxs.dual _ (thinIdx σ d i) = thinIdx σ (!d) i := by
  rfl

variable (s : Step n E)

/-- Refining word of rank-one steps. -/
def finer : Word n E :=
  List.replicate s.rank (thin n s.factor s.down)

/-- Chart on the refining word. -/
def finerChart : Chart (finer s) (Fin s.rank) (Fin n) :=
  Chart.ofFn (fun _ => thin n s.factor s.down) (fun _ => singlePick) (List.ofFn_const _ _)

lemma rho_finer (g : D n E R) (x y) :
    rho (finer s) g ((finerChart s).index x) ((finerChart s).index y) =
      copies s.rank (leg s.down (g s.factor)) x y := by
  rw [Chart.rho_index]
  exact Finset.prod_congr rfl fun _ _ => compound_single _ _ _

/-- Refinement inclusion of the exterior power. -/
def refineStep : Mat [s] (finer s) R :=
  Matrix.reindex (finerChart s).index (Idxs.singleton s) (antisym n s.rank)

lemma refineStep_apply (x I) :
    refineStep (R := R) s ((finerChart s).index x) (Idxs.singleton s I) =
      antisym n s.rank x I := by
  simp [refineStep, Matrix.reindex]

lemma intertwines_refineStep : Intertwines (refineStep (R := R) s) := by
  intro g
  ext i j
  obtain ⟨x, rfl⟩ := (finerChart s).index.surjective i
  obtain ⟨I, rfl⟩ := (Idxs.singleton s).surjective j
  rw [Matrix.mul_apply, ← (finerChart s).index.sum_comp,
      Matrix.mul_apply, ← (Idxs.singleton s).sum_comp]
  simp only [rho_finer, rho_single, refineStep_apply]
  exact Matrix.ext_iff.mpr (copies_mul_antisym _) x I

lemma refineStep_split :
    ∃ f : Mat (finer s) [s] R, f * refineStep (R := R) s = 1 := by
  let r (i : Idxs [s]) := (finerChart s).index (inc ((Idxs.singleton s).symm i))
  refine ⟨Matrix.of (fun i j => if j = r i then 1 else 0), ?_⟩
  ext i j
  obtain ⟨I, rfl⟩ := (Idxs.singleton s).surjective i
  obtain ⟨J, rfl⟩ := (Idxs.singleton s).surjective j
  simp [Matrix.mul_apply, Matrix.one_apply, r, refineStep_apply, antisym_inc]

lemma map_refineStep {S : Type} [CommRing S] {F : Type*}
    [FunLike F R S] [RingHomClass F R S] (φ : F) :
    (refineStep s).map φ = refineStep s := by
  unfold refineStep
  rw [← map_antisym φ]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
