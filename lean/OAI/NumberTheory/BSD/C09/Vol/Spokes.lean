module

public import OAI.NumberTheory.BSD.C09.Star.Defs
public import OAI.NumberTheory.BSD.C09.Vol.SectionAPI
public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
import OAI.NumberTheory.BSD.C09.Vol.Pair
import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.C09.Rect

/-!
# Spokes on an arena

The slots are the arm constraints in the star comparison.
So sections on the arena plus one vertex are precisely the web side
of the star comparison with spectator cut the original section;
the section with slots is the opposite side.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C09.Arena
open ShaFiniteness Stage Obj Sum

variable {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G}
  {ι : Type} [Finite ι] (a : Arena T ι)

/-- Slots recalled as an arm constraint. -/
def spokes : Spokes T a.X ι where arm := a.K

theorem spokes_arm : a.spokes.arm = a.K := rfl

theorem clear_spokes [ArenaAPI] [SectionAPI] [A.Ambient] [T.Sound] :
    a.spokes.Clear := by
  intro i
  obtain ⟨b,e,_,he⟩ := a.exists_split i
  refine ⟨_,_,e,⊥,⟨b.neutral, b.X.deg_bot⟩, fun p => ?_⟩
  rw [Cut.cross_bot]
  exact (he _).symm

theorem web_eq (Q : A.Bundle) (x : ℝ) (p : ι → Profile G) (M) :
    a.web Q x p M = (a.spokes.whisker Q).sec x p M := rfl

theorem target_tr_eq (Q : A.Bundle) (p : ι → Profile G) (z) (M) :
    a.target Q (fun i => (p i).tr z) M = (a.spokes.whisker Q).opp z p M :=
  congrArg (M ⊓ ·) ((a.X.fiber.rect Q.fiber).left_iInf (fun i => a.K i ((p i).tr z)))

theorem target_eq (Q : A.Bundle) (p : ι → Profile G) (M) :
    a.target Q p M = (a.spokes.whisker Q).opp 1 p M := by
  simpa using a.target_tr_eq Q p 1 M

theorem spokes_diag (x) (i : ι) (p) :
    a.spokes.diag x i p = (a.snoc x).diag (inr ()) (inl i) p := by
  unfold Spokes.diag diag
  refine iInf_congr fun F => iInf_congr fun H => iInf_congr fun _ => ?_
  rw [Cut.cross, sup_comm]
  rfl

theorem spokes_opp (z) (p : ι → Profile G) (M) :
    a.spokes.opp z p M = M ⊓ a.slots (fun i => (p i).tr z) := rfl

theorem spokes_opp_sec (z) (p : ι → Profile G) (P) :
    a.spokes.opp z p (a.sec P) = a.opp P (fun i => (p i).tr z) := rfl

variable [ArenaAPI] [T.Sound]

theorem spokes_sec (x) (p : ι → Profile G) (P) :
    a.spokes.sec x p (a.sec P) =
    (a.snoc x).sec (P.aug fun i => star (p i)) := by
  rw [sec_aug, Spokes.sec]
  simp only [diag_star, spokes_diag]

theorem spokes_sec_inf (x) (p : ι → Profile G) (P) (U) :
    a.spokes.sec x p (U ⊓ a.sec P) =
    (U ⊗ₛ ⊤) ⊓ (a.snoc x).sec (P.aug fun i => star (p i)) := by
  rw [← spokes_sec, Spokes.sec, Spokes.sec, Cut.inf_tens, inf_assoc]

theorem opp_as_spokes_sec (x) (p : ι → Profile G) (P) (f g) :
    (a.snoc x).opp (P.aug fun i => star (p i)) (Sum.elim f (fun _ => g)) =
    a.spokes.sec x p (a.opp P f) ⊓ (⊤ ⊗ₛ T.K x g) := by
  rw [opp, opp, inf_comm (a.sec P), spokes_sec_inf]
  change _ ⊓ (a.pair (single T x)).slots _ = _
  rw [slots_elim, single_slots, Cut.tens_eq_inf]
  rw [← inf_assoc, inf_comm _ (a.slots f ⊗ₛ ⊤)]

theorem spokes_sec_opp (x) (p : ι → Profile G) (P) (f) :
    a.spokes.sec x p (a.opp P f) =
    (a.snoc x).opp (P.aug fun i => star (p i)) (Sum.elim f (fun _ => 0)) := by
  rw [opp_as_spokes_sec, T.K_zero, Cut.top_tens_top, inf_top_eq]

end OAI.NumberTheory.BSD.C09.Arena
