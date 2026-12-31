module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Clad
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Merit

/-!
# Transfer of merit with extra width
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio

section
variable {R : Type} [Ring R] {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
  {A : Fabric R (Twist P S)} {t : Bed P S B} {l : Roads S} {b : B}

lemma bump_loom (h : A.Loom t l) (x) (n : 0 ≤ b) : A.Loom (t.bump x b) l where
  ok := h.ok.bump x n
  pos := h.pos
  covered := h.covered
  lower I c := h.lower I (c.of_bump n)
  upper I c := h.upper I (c.of_bump n)
  passes := h.passes
  reg := h.reg

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
lemma bump_boost (h : A.Boost t l) (x) (n : 0 ≤ b) : A.Boost (t.bump x b) l where
  lower p _ I i c := h.lower p I i (c.of_bump n)
  upper p _ I i c := h.upper p I i (c.of_bump n)

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point}

lemma Floor.bump (q : Floor K) (x a) :
    (q.P.bed q.b).bump x a = q.bed (hem x a) := by
  unfold Bed.bump Floor.bed
  congr 1
  funext i
  change 0 + _ = _
  simp [hem,Pi.single_apply]

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]

lemma apron {q : Floor K} {W : Warp E.R (Paint K)} {p : ℕ} {x : ℕ} {a b : ℝ}
    (h : W.Merit p ((q.P.bed q.b).bump x a)) (w : ∀ m, (W.F m).Weft)
    (f : ∀ m, (W.F m).Polished) (le : a ≤ b) : Clad p q (hem x b) W where
  flat := h.flat
  woven m := by
    constructor <;>
      rw [← q.bump, show b = a + (b-a) by abel, Bed.bump_add]
    · exact bump_loom (h.loom m) x (sub_nonneg.mpr le)
    · exact bump_boost (h.boost m) x (sub_nonneg.mpr le)
  weft := w
  polished := f

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
