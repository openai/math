module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Sail
import OAI.NumberTheory.Langlands.BlochKato.World.HighFlat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb.CutNomEmb
import OAI.NumberTheory.Langlands.CutCylinderMap

/-!
# Billing a model by square evaluations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "A" => W.stage.slots
local notation "J" => Chart G Early

open Square Model

structure Bill (b : W.Booth T) (i : Bool) (P Q : J)
    (M : b.F.Model) (X : Cut W.mega.space) : Prop where
  ne : P.wire ≠ Q.wire
  low : M.val ≤ b.F.scalar 0
  witness (R : Post G Early) : R.get i = P → R.get (!i) = Q →
    Apart R M.val ∧ W.high (b.viewer.eval R M.val) = X

namespace Bill

variable {b : W.Booth T} {i : Bool} {P Q : Chart (C.G k) Early} {M N : b.F.Model}
  {X Y : Cut W.mega.space}

theorem inf (x : b.Bill i P Q M X) (y : b.Bill i P Q N Y) :
    b.Bill i P Q (M ⊓ N) (X ⊔ Y) where
  ne := x.ne
  low := by rw [val_inf]; exact inf_le_left.trans x.low
  witness R p q := by
    obtain ⟨a,s⟩ := x.witness R p q
    obtain ⟨c,t⟩ := y.witness R p q
    rw [val_inf, b.viewer.eval_inf a c, W.high_sup, s, t]
    exact ⟨(a.prod c).map (fun p => p.1 ⊓ p.2) fun s =>
      ((b.F.ren s).iso.map_inf _ _).symm, rfl⟩

theorem turn (x : b.Bill i P Q M X) : b.Bill (!i) Q P M X where
  ne := x.ne.symm
  low := x.low
  witness R p q := x.witness R (by simpa using q) p

private theorem find_post (x : b.Bill i P Q M X) :
    ∃ R : Post G Early, R.get i = P ∧ R.get (!i) = Q := by
  cases i
  · exact ⟨.pair P Q x.ne,rfl,rfl⟩
  · exact ⟨.pair Q P x.ne.symm,rfl,rfl⟩

omit [HaveMarker] in
private theorem zone (R : Post G Early) (i : Bool) :
    (A).box (R.get i).dawn (R.get (!i)).dawn =
      (R.box W.slots).map W.fresh.emb.toHom := by
  rw [R.box_eq _ i, Ivl.map_tensor, W.high_obj, W.high_obj]
  rfl

variable (x : b.Bill i P Q M X)
include x

theorem has : ((A).box P.dawn Q.dawn).Has X := by
  obtain ⟨R,rfl,rfl⟩ := x.find_post
  rw [zone, ← (x.witness R rfl rfl).2]
  exact (b.viewer.has ..).map _

theorem flat : (W.stage.gauge 0).Flat X := by
  obtain ⟨R,rfl,rfl⟩ := x.find_post
  rw [← (x.witness R rfl rfl).2]
  exact W.high_flat _

theorem cost : b.F.coSlot (wp i P.width Q.width) M.val =
    ((A).box P.dawn Q.dawn).size X := by
  obtain ⟨R,rfl,rfl⟩ := x.find_post
  obtain ⟨d,h⟩ := x.witness R rfl rfl
  have e : R.w = wp i (R.get i).width (R.get (!i)).width := by
    funext j
    cases i <;> cases j <;> rfl
  rw [zone, ← h, ← e, b.viewer.coSlot_eval d x.low]
  exact (W.fresh.emb.size_map ..).symm

end Bill

variable {b : W.Booth T} {i : Bool} {P Q : Chart (C.G k) Early}

theorem Keel.bill (H : b.Keel i) (p : Sky H.u H.d P) (q : Sky H.u 0 Q)
    (ne : P.wire ≠ Q.wire) :
    b.Bill i P Q H.model (((A).obj P.dawn).cyl ((A).obj Q.dawn) (H.high P)) where
  ne := ne
  low := by rw [← val_free]; exact H.path.glass.upper
  witness R e f := by
    subst P Q
    have h := H.path.eval p q
    refine ⟨h.apart, ?_⟩
    rw [h.eval, Post.cyl, World.high, Cut.map_cyl, W.high_obj, W.high_obj]

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
