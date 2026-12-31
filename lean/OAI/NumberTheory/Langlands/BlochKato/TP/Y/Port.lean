module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Booth
public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot
public import OAI.NumberTheory.Langlands.BlochKato.TP.YPrism

/-!
# Slots built from a prism and wall branches

We use Booths with the following kernel for the branch:
vanishing in the first of the prism's slots, plus the same for the second,
plus vanishing at the branch's wall. The first two together are called the
base (`Booth.L`). Here is the pulse version.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Filter

theorem sup_group {A X : Type} [Ring A] [AddCommGroup X] [Module A X] (p q : Submodule A X) :
    (p ⊔ q).toAddSubgroup = p.toAddSubgroup ⊔ q.toAddSubgroup := by
  ext x
  rw [AddSubgroup.mem_sup]
  exact Submodule.mem_sup


variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U]

/-- Knobs for a slot with wall branches. -/
structure Port (B : Budget R U) (ι : Type) extends Prism B where
  wall : ι → Shape B ℝ

variable {B : Budget R U} {ι : Type} (P : Port B ι)
variable [Module ℝ U]
variable (E : Point) [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]

namespace Port

def booth (G : Type) [AddCommGroup G] (d : U) (s h : ℝ) :
    Booth E (Pulse B G) ι :=
  let S := P.first.slot E G d s ⊔ P.second.slot E G d s
  ⟨B.slot E G d, S, fun i => S ⊔ (P.wall i).slot E G d h⟩

/-- Wall depth one, slot depth s, widening along one ray. -/
def row (G : Type) [AddCommGroup G] (d a : U) (s t : ℝ) :=
  P.booth E G (d+t • a) s 1

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

structure Sound : Prop where
  first : P.first.Sound E
  second : P.second.Sound E
  score : P.score.Regular
  wall (i) : (P.wall i).Sound E
  combined (s) : 0 ≤ s → ∀ i, (P.combined s (P.wall i)).Regular

variable {P E} {G : Type} [AddCommGroup G] {d d' a : U} {s s' h h' : ℝ}

namespace Sound
variable (g : P.Sound E)
include g

omit [B.toSpectrum.Resonates E] [B.FiniteLength E] in
theorem regular : P.toPrism.Regular :=
  ⟨g.first.toRegular,g.second.toRegular,g.score⟩

theorem base_mono (hd : d ≤ d') (le : s' ≤ s) :
    (P.booth E G d s h).L ≤ (P.booth E G d' s' h').L :=
  sup_le_sup (g.first.slot_mono hd le) (g.second.slot_mono hd le)

theorem kernel_mono (hd : d ≤ d') (le : s' ≤ s) (lh : h' ≤ h) :
    (P.booth E G d s h).K ≤ (P.booth E G d' s' h').K :=
  fun i => sup_le_sup (g.base_mono (h := h) (h' := h') hd le) ((g.wall i).slot_mono hd lh)

theorem row_mono (ha : 0 ≤ a) :
    Monotone (fun t => (P.row E G d a s t).K) :=
  fun _ _ ht => g.kernel_mono (by gcongr) le_rfl le_rfl

theorem base_group :
    (P.booth E G d s h).L.toAddSubgroup = P.slot G d s := by
  rw [Prism.slot,← g.first.slot_add,← g.second.slot_add]
  exact sup_group _ _

theorem wall_group (i) :
    ((P.booth E G d s h).K i).toAddSubgroup =
      P.slot G d s ⊔ (P.wall i).pulse G d h := by
  rw [← (g.wall i).slot_add,← g.base_group (h:=h)]
  exact sup_group _ _

theorem base_score :
    (P.booth E G d s h).L.toAddSubgroup ≤ P.score.pulse G d s := by
  rw [g.base_group]
  exact g.regular.slot _ _

theorem wall_score (hs : 0 ≤ s) (i) :
    ((P.booth E G d s 1).K i).toAddSubgroup ≤
      (P.combined s (P.wall i)).pulse G d 1 := by
  rw [g.wall_group]
  exact g.regular.slot_wall hs (g.wall i).toRegular _

theorem answer_shallow {v : ι → Pulse B G} {y : Pulse B G}
    (h : Answers (P.row E G d a s) v y) (le : s' ≤ s) :
    Answers (P.row E G d a s') v y :=
  h.mono (Eventually.of_forall fun _ => g.kernel_mono le_rfl le le_rfl)

end Sound
end Port

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
