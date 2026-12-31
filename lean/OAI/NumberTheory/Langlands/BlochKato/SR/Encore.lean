module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Tour
public import OAI.NumberTheory.Langlands.BlochKato.SR.EditTap
public import OAI.NumberTheory.Langlands.BlochKato.SR.Sky
import OAI.NumberTheory.Langlands.BlochKato.SR.Reliable

/-!
# Arena consequences of a broadcast

Any guaranteed price of a meter-free edit is a reserve.
Mixed fee values pass exactly with many copies.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Render

lemma reserve {r : Render a} (ha : r.A.Good) (hv : r.q.Valid) {χ i} (hp : χ ≤ r.price i) :
    (r.score i).HasReserve χ := by
  intro a b ga gb x
  exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans
    (((ha.sound r.o i).energy.ordinary _
      ((ha.reliable r.q hv r.o r.N r.extra).valid i)).reserve ga gb x)

end Render

namespace Arena

variable {A : Arena T} (g : A.toVenue.Good) (h : A.Broadcast) (o : Bool)

section
include g h

lemma Broadcast.editedReserve {q : Edit T a} [IsEmpty q.Id] (hv : q.Valid)
    {χ} (hp : A.Guarantees o q χ) :
    (A.edited o q).HasReserve χ := by
  obtain ⟨_,s⟩ := h.songs a
  obtain ⟨_,_,e⟩ := s.encore o h hv
  exact e.toRecoversPair.hasReserve (χ := fun _ => χ)
    (by simp) (.of_forall fun p => Render.reserve g hv (hp _ _ _))

lemma Broadcast.reserve (a) : (A.g.d a).HasReserve 0 := by
  have z := h.editedReserve g false Edit.valid_zero (h.zero false a)
  rw [h.quiet] at z
  exact z

end


variable (q : Edit T a) (send : A.Clips a)

/-- Fee on full readings. Use the rough clip for center. -/
def ticket (χ α β : ℝ) (x y) (p) :=
  fee (A.kitScore o q p) χ α β
    (A.kitRep o q (A.rough a) x p) (A.kitRep o q send y p)

variable {h o q send}

lemma Encore.ticket {D ch cv} (e : Encore h o q send D ch cv)
    {α β} (ha : 0 < α) (hb : 0 < β) {y} (hy : y ∈ D.dom) (χ x) :
    Tendsto (Arena.ticket o q send χ α β x y) (LayerFilter T).f (𝓝 (fee D χ α β x y)) := by
  have hx := (h.total o q).ur.realizes_rep x
  have hy := (e.lifts hy).mix ha hb
  have he := e.toRecoversPair
  refine Tendsto.congr (fun p => ?_)
    (((((he.mix ha hb).M x zero_lt_one).sub hy.tendsto).add
      ((((h.total o q).distances hx hy.realizes).pow 2).div_const 2)).add
        ((he.tendsto_surplus ha hb hx).sub_const (α*β*χ)))
  simp only [Tracks.scale, Tracks.rep, UltraRealization.value, Arena.ticket, fee]
  ring

lemma Encore.mem {D ch cv} (e : Encore h o q send D ch cv) {x} (hx : x ∈ D.dom) :
    ∀ᶠ p in (LayerFilter T).f, A.kitRep o q send x p ∈ (A.kitScore o q p).dom :=
  ((e.lifts hx).h.mem.and (e.lifts hx).v.mem)

end Arena
end OAI.NumberTheory.Langlands.BlochKato.SR
