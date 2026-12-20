module

public import OAI.NumberTheory.BSD.AG.VB.Prod
public import OAI.NumberTheory.BSD.AG.VB.Pi
public import OAI.NumberTheory.BSD.C12.Amp.Cube

/-!
# Growth functions and cubical amplification

`InjGrowth` means monotone for injections and direct sum additive;
`SurjGrowth` similarly for surjections. A corresponding inequality
holds as soon as there is a finite covering family of maps (for every
point, some member is injective/surjective on the fiber). See also
`Rank` for detection by field points.

Use the family as entries in an amplified map via the pattern
in `Cube`, then pass inequalities to the limit on dividing by the
cube volume.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.VB
open Function

variable {X : Space} {V W : VB X} {v : VB X → ℝ}

structure InjGrowth (v : VB X → ℝ) : Prop where
  prod (V W : VB X) : v (V.prod W) = v V + v W
  mono {V W : VB X} {f : V ⟶ᵥ W} : f.Inj → v V ≤ v W

structure SurjGrowth (v : VB X → ℝ) : Prop where
  prod (V W : VB X) : v (V.prod W) = v V + v W
  mono {V W : VB X} {f : V ⟶ᵥ W} : f.Surj → v W ≤ v V

theorem InjGrowth.iso (h : InjGrowth v) (e : V ≃ᵥ W) : v V = v W :=
  le_antisymm (h.mono e.bij.inj) (h.mono e.symm.bij.inj)

theorem SurjGrowth.iso (h : SurjGrowth v) (e : V ≃ᵥ W) : v V = v W :=
  le_antisymm (h.mono e.symm.bij.surj) (h.mono e.bij.surj)

theorem InjGrowth.nonneg (h : InjGrowth v) (V : VB X) : 0 ≤ v V := by
  simpa [h.prod] using h.mono (inj_inl V V)

theorem SurjGrowth.nonneg (h : SurjGrowth v) (V : VB X) : 0 ≤ v V := by
  simpa [h.prod] using h.mono (surj_fst V V)

section

variable (hprod : ∀ V W, v (prod V W) = v V + v W)
  (hiso : ∀ {V W}, (V ≃ᵥ W) → v V = v W)

private def copiesStep (V : VB X) (n : ℕ) :
    pi (fun _ : Fin (n+1) => V) ≃ᵥ V.prod (pi (fun _ : Fin n => V)) where
  hom := (proj _ 0).prod (Hom.pi (fun i => proj _ i.succ))
  inv := Hom.pi (Fin.cases (fst ..) (fun i => (proj _ i).comp (snd ..)))
  inv_hom := pi_ext fun i => by
    rw [← Hom.assoc, proj_pi, Hom.comp_id]
    cases i using Fin.cases with
    | zero => rw [Fin.cases_zero, fst_prod]
    | succ => rw [Fin.cases_succ, Hom.assoc, snd_prod, proj_pi]
  hom_inv := by
    apply prod_ext
    · rw [← Hom.assoc, fst_prod, proj_pi, Fin.cases_zero, Hom.comp_id]
    · rw [← Hom.assoc, snd_prod, Hom.comp_id]
      exact pi_ext fun i => by rw [← Hom.assoc, proj_pi, proj_pi, Fin.cases_succ]

include hprod hiso

theorem growth_zero (hz : V.IsZero) : v V = 0 := by
  let e : V.prod V ≃ᵥ V :=
    { hom := fst ..
      inv := inl ..
      inv_hom := prod_ext rfl ((hz.from_ _).trans (hz.from_ _).symm)
      hom_inv := rfl }
  simpa [hprod] using hiso e

theorem growth_copies (I : Type) [Fintype I] [DecidableEq I] (V : VB X) :
    v (pi (fun _ : I => V)) = Fintype.card I * v V := by
  have hf (n : ℕ) : v (pi (fun _ : Fin n => V)) = n * v V := by
    induction n with
    | zero =>
      rw [growth_zero hprod hiso _, Nat.cast_zero, zero_mul]
      apply isZero_iff.mpr
      apply pi_ext
      intro i
      exact Fin.elim0 i
    | succ n ih =>
      rw [hiso (copiesStep ..), hprod, ih, Nat.cast_succ, add_mul, one_mul, add_comm]
  rw [← hf]
  let e := Fintype.equivFin I
  exact hiso {
    hom := Hom.pi (fun i => proj _ (e.symm i))
    inv := Hom.pi (fun i => proj _ (e i))
    inv_hom := pi_ext fun i => by rw [← Hom.assoc, proj_pi, proj_pi, e.symm_apply_apply]; rfl
    hom_inv := pi_ext fun i => by rw [← Hom.assoc, proj_pi, proj_pi, e.apply_symm_apply]; rfl }

end

variable {I : Type} [Fintype I] [DecidableEq I]

theorem InjGrowth.copies (h : InjGrowth v) (V : VB X) :
    v (pi (fun _ : I => V)) = Fintype.card I * v V :=
  growth_copies h.prod h.iso I V

theorem SurjGrowth.copies (h : SurjGrowth v) (V : VB X) :
    v (pi (fun _ : I => V)) = Fintype.card I * v V :=
  growth_copies h.prod h.iso I V

namespace Amplify

open Cuboid

private theorem res (V : VB X) (x : Point X)
    (z : (pi (fun _ : I => V)).Fiber x) :
    ∑ i, (single _ i).fiber x ((proj _ i).fiber x z) = z := by
  have h := congrArg (fun f => (Hom.fiber f x) z)
    (sum_single_comp_proj (fun _ : I => V))
  rw [Hom.sum_fiber, LinearMap.sum_apply] at h
  exact h

private theorem matrix {J : Type} [Fintype J] [DecidableEq J]
    (g : J → I → (V ⟶ᵥ W)) (x : Point X) (i : I) (j : J) :
    ((proj _ j).fiber x).comp
      (((Hom.pi fun k => Hom.copi (g k)).fiber x).comp ((single _ i).fiber x)) =
      (g j i).fiber x :=
  congrArg (fun f => Hom.fiber f x) ((Hom.copi_single (g j) i))

variable (f : I → (V ⟶ᵥ W)) (n : ℕ)

def forward :
    pi (fun _ : Box I n => V) ⟶ᵥ pi (fun _ : Box I (n+1) => W) :=
  Hom.pi fun q => Hom.copi fun p => cell f p q

def backward :
    pi (fun _ : Box I (n+1) => V) ⟶ᵥ pi (fun _ : Box I n => W) :=
  Hom.pi fun p => Hom.copi fun q => cell f p q

theorem injective (x : Point X) (h : ∃ i, Injective ((f i).fiber x)) :
    Injective ((forward f n).fiber x) := by
  refine Cuboid.injective (fun i => (f i).fiber x) _
    (fun p => (single (fun _ : Box I n => V) p).fiber x) (fun q => (proj _ q).fiber x)
    (fun p => (proj _ p).fiber x) (res _ _) ?_ h
  intro p q
  exact (matrix (fun q' p' => cell f p' q') x p q).trans
    (map_cell f (fun g => g.fiber x) rfl p q)

theorem surjective (x : Point X) (h : ∃ i, Surjective ((f i).fiber x)) :
    Surjective ((backward f n).fiber x) := by
  refine Cuboid.surjective (fun i => (f i).fiber x) _
    (fun q => (single (fun _ : Box I (n+1) => V) q).fiber x) (fun p => (proj _ p).fiber x)
    (fun p => (single (fun _ : Box I n => W) p).fiber x) (res _ _) ?_ h
  intro p q
  exact (matrix (cell f) x q p).trans (map_cell f (fun g => g.fiber x) rfl p q)

end Amplify

theorem InjGrowth.cover (h : InjGrowth v) {J : Type} [Finite J]
    (f : J → (V ⟶ᵥ W)) (hf : ∀ x : Point X, ∃ i, Injective ((f i).fiber x)) :
    v V ≤ v W := by
  classical
  cases nonempty_fintype J
  refine Cuboid.le_of_card_mul_le J fun n => ?_
  rw [← h.copies, ← h.copies]
  exact h.mono (f := Amplify.forward f n) (fun x => Amplify.injective f n x (hf x))

theorem SurjGrowth.cover (h : SurjGrowth v) {J : Type} [Finite J]
    (f : J → (V ⟶ᵥ W)) (hf : ∀ x : Point X, ∃ i, Surjective ((f i).fiber x)) :
    v W ≤ v V := by
  classical
  cases nonempty_fintype J
  refine Cuboid.le_of_card_mul_le J fun n => ?_
  rw [← h.copies, ← h.copies]
  exact h.mono (f := Amplify.backward f n) (fun x => Amplify.surjective f n x (hf x))

end OAI.NumberTheory.BSD.AG.VB
