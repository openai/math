module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Generate
import OAI.NumberTheory.Langlands.BlochKato.Square.BouquetLimit
import Mathlib.Tactic.Linarith

/-!
# Generated germ

Decreasing limit of generated subfamilies over seed regions containing a width.
This gives the exact boundary-spanning condition for S3.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

/-- Open-next regions around `w`, ordered by reverse inclusion. -/
def Around (w : Width) := {u : Set Width // Room u ∧ w ∈ u}

def Around.seed {w} (u : Around w) := u.val

theorem Around.room {w} (u : Around w) : Room u.seed := u.property.1
theorem Around.mem {w} (u : Around w) : w ∈ u.seed := u.property.2

instance (w) : Nonempty (Around w) := by
  obtain ⟨t,ht⟩ := exists_gt (w false)
  exact ⟨⟨_, room_below false t, ht⟩⟩

instance (w) : Preorder (Around w) :=
  Preorder.lift (OrderDual.toDual ∘ Around.seed)

instance (w) : IsDirectedOrder (Around w) :=
  ⟨fun u v => ⟨⟨_, u.room.inter v.room, u.mem, v.mem⟩,
    Set.inter_subset_left, Set.inter_subset_right⟩⟩

namespace Palette

variable {C : Canopy} {D : DivSys} (A : Palette C D) {R : Reader C} (w : Width)

def germ (x : C.Crown) : C.Crown := ⨅ u : Around w, A.gen u.seed x

theorem germ_le_gen (x) (u : Around w) : A.germ w x ≤ A.gen u.seed x :=
  iInf_le (fun v : Around w => A.gen v.seed x) u

theorem germ_le {x} (hx : R.Natural x) : A.germ w x ≤ x :=
  (A.germ_le_gen w x (Classical.ofNonempty)).trans (A.gen_le _ hx)

theorem germ_full (x : C.Crown) : x w ≤ A.germ w x w := by
  rw [germ, iInf_apply]
  exact le_iInf fun u => A.gen_full u.mem x

theorem germ_span {x} (hx : R.Natural x) (hA : A.Rich R)
    {i : Bool} {a : ℝ} (ha : 0 < a) {p q}
    (split : ∀ {e}, 0 ≤ e → 2*a < e i → R.Splits p q (wp i a 0) e)
    (v : Width) (hv : w i + 2*a < v i) :
    A.germ w x v ≤ (C.shift p (A.germ w x) ⊔ C.shift q (A.germ w x)) v := by
  have anti r : Antitone fun u : Around w => C.shift r (A.gen u.seed x) :=
    fun _ _ h => C.mono _ (A.gen_mono h x)
  conv_rhs =>
    rw [germ, C.shift_iInf, C.shift_iInf, sup_decreasing (anti p) (anti q), iInf_apply]
  refine le_iInf fun u => ?_
  let t : Around w := ⟨_, u.room.inter (room_below i (v i - 2*a)),
    u.mem, show w i < _ by linarith⟩
  have hut : u ≤ t := Set.inter_subset_left
  have ht z (hz : z ∈ t.seed) : z i + 2*a < v i := by
    linarith [show z i < v i - 2*a from hz.2]
  exact (A.germ_le_gen w x t v).trans
    ((A.gen_span (A.natural_gen hA t.room hx) ha split v ht).trans
      (sup_le_sup (anti p hut) (anti q hut) v))

end Palette

end OAI.NumberTheory.Langlands.BlochKato.Square
