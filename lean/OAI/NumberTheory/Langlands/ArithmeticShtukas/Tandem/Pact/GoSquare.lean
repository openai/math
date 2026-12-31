module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tandem.Pact.GoEdge
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour.There

/-!
# The horizontal movement square
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {W' : Type} {q : Fuel}
variable {H : Gov g W L} {d : District g W I}
    {H' : Gov g W' L} {e : District g W' J}

namespace Tandem

variable {R : (I → g.clock.Color) → (J → g.clock.Color) → Prop}
    {n : ℕ} {x y z : Tandem g U V}
    {i k : H.Pad U} {j l : H'.Pad V} {t : Tempo U} {t' : Tempo V}

variable [Serre.Available.{0}] {D : Depot L} {b : U.Branch V}
    {s : Shift (H.years I) b (H'.years J)} {r : Face → ℝ}

open _root_.CategoryTheory

namespace Pact

variable (p : Pact D q d e n R s r) (u : t.roll b ≤ t')
    (a : Leg d e n R t t' x i j) (c : Leg d e n R t t' y k l)

variable [Theme.GrowLaw]
include p

lemma leg_exists (hx : x.Mated d e n R) (ht : t.Valid) (ht' : t'.Valid) :
    ∃ (i : H.Pad U) (j : H'.Pad V), Leg d e n R t t' x i j := by
  obtain ⟨i, hi⟩ := p.src.here_exists hx.src ht
  obtain ⟨j, hj⟩ := p.tgt.here_exists hx.tgt ht'
  exact ⟨_, _, hi, hj, hx.weld⟩

include a c

private lemma back (sq : Square D d e n s x y i j k l) :
    Square D d e n s y x k l i j := by
  unfold Square at *
  have := p.src.journey_iso a.left c.left
  apply (cancel_epi (H.through D d n x.src y.src i k)).mp
  rw [← Category.assoc, ← Category.assoc, sq,
    p.src.journey_cancel a.left c.left, Category.assoc, p.tgt.journey_cancel a.right c.right,
    Category.comp_id, Category.id_comp]

private lemma glue {i' : H.Pad U} {j' : H'.Pad V} (c' : Leg d e n R t t' z i' j')
    (s₁ : Square D d e n s x y i j k l) (s₂ : Square D d e n s y z k l i' j') :
    Square D d e n s x z i j i' j' := by
  unfold Square at *
  rw [← p.src.journey_comp a.left c.left c'.left, Category.assoc, s₂, ← Category.assoc,
    s₁, Category.assoc, p.tgt.journey_comp a.right c.right c'.right]

variable [CableKit]
include u

private lemma apart (dc : Disjoint x.shape y.shape) : Square D d e n s x y i j k l := by
  obtain ⟨_, _, w⟩ := p.leg_exists (a.mated.patch c.mated) a.left.valid a.right.valid
  exact p.glue a w c (p.edge u a w le_patch.1 le_patch.2)
    (p.back c w (p.edge u c w (le_patch_right dc).1 (le_patch_right dc).2))

lemma square : Square D d e n s x y i j k l := by
  obtain ⟨_, mz, xz, yz⟩ := a.mated.fresh y
  obtain ⟨_, _, w⟩ := p.leg_exists mz a.left.valid a.right.valid
  exact p.glue a w c (p.apart u a w xz) (p.apart u w c yz.symm)

end Pact
end Tandem
end OAI.NumberTheory.Langlands.ArithmeticShtukas
