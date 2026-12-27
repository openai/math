module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MatChain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Fiber

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open BSD.Bound

universe v u₀

namespace BSD.Depth.MPath

/-! ## Family grading on paths in matrices -/

variable {C : Type u₀}

section
variable {n : ℕ} {X : Fin (n+1) → DSeq C} {x : (X fstV).ι} {y : (X lastV).ι}

def radius (p : MPath X x y) : ℕ :=
  Finset.univ.sup fun i => ((X i).d (p i)).natAbs

theorem radius_le_iff (p : MPath X x y) (r : ℕ) :
    p.radius ≤ r ↔ ∀ i, ((X i).d (p i)).natAbs ≤ r := by
  simp [radius]

theorem depth_le_radius (p : MPath X x y) (i) :
    ((X i).d (p i)).natAbs ≤ p.radius :=
  (p.radius_le_iff _).mp le_rfl i

theorem abs_depth_le_radius (p : MPath X x y) (i) :
    |((X i).d (p i) : ℝ)| ≤ p.radius := by
  simpa using (Nat.cast_le (α := ℝ)).mpr (p.depth_le_radius i)

theorem exists_radius_eq (p : MPath X x y) :
    ∃ i, p.radius = ((X i).d (p i)).natAbs := by
  simpa [radius] using Finset.exists_mem_eq_sup _
    (Finset.univ_nonempty (α := Fin (n+1))) (fun i => ((X i).d (p i)).natAbs)

def ballEmb (r : ℕ) :
    {p : MPath X x y // p.radius ≤ r} ↪ (∀ i, (X i).Ball r) where
  toFun p i := ⟨p.1 i, (radius_le_iff _ _).mp p.2 i⟩
  inj' _ _ h := Subtype.ext (MPath.ext (funext fun i =>
    congrArg Subtype.val (congrFun h i)))

instance (r : ℕ) : Finite {p : MPath X x y // p.radius ≤ r} :=
  Finite.of_injective _ (ballEmb r).injective

instance : Countable (MPath X x y) :=
  Function.Injective.countable (f := coord) fun _ _ => MPath.ext

end

variable {I : Type*} {u : I → ℝ} {n : I → ℕ}
    {X : ∀ i, Fin (n i + 1) → DSeq C}

/-- Grade paths by maximum absolute depth visited.
Finite moderate balls, uniformly because vertices have uniform format and
path lengths are polynomial. -/
abbrev grading
    (hn : Poly u fun i => n i)
    (hX : Format (fun p : Σ i, Fin (n i + 1) => u p.1)
      (fun p => (X p.1 p.2).toShape))
    (x : ∀ i, (X i fstV).ι) (y : ∀ i, (X i lastV).ι) :
    Grading u (fun i => MPath (X i) (x i) (y i)) where
  deg _ p := p.radius
  finite _ _ := inferInstance
  moderate := by
    apply Moderate.of_le' (f := fun j : I × ℕ => Nat.card (∀ k, (X j.1 k).Ball j.2))
    · apply Moderate.fiberCardPi
      · unfold Format at hX
        exact (hX.comp (fun j : Σ p : I × ℕ, Fin (n p.1 + 1) => (⟨j.1.1,j.2⟩,j.1.2)) :)
      · simp only [Nat.card_fin, Nat.cast_add, Nat.cast_one]
        apply Poly.add _ (Poly.const _ _)
        apply (hn.comp Prod.fst).mono
        apply (Poly.refl _).of_le'
        exact fun _ => le_add_of_nonneg_right (ell_nonneg _)
    intro j
    rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_le]
    exact Nat.card_le_card_of_injective _ (ballEmb _).injective

end BSD.Depth.MPath

end OAI.NumberTheory.BirchSwinnertonDyer
