module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Purity.Match
public import OAI.NumberTheory.Langlands.BlochKato.Square.Book
import OAI.NumberTheory.Langlands.BlochKato.Square.Purity.Compare
import OAI.NumberTheory.Langlands.BlochKato.Square.Shadow

/-!
# Matching via padding

At widths p of Q and d of P with d ≥ p, the padded promotion
of y by d − p is tested on the seam. Compare there by moving the
test on P from the magnification trim to a slightly larger shortening;
we can then use ordinary reader movement. In this way we can generate
the matching needed in the correction step.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Square.Purity

open Langlands

open _root_.Filter
open Section Langlands.ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

private theorem shorten {F : MP G ι} {δ : ℝ} (h : 0 < δ) (k : δ ≤ F.mass) :
    ∃ U V, U + V = F ∧ V.mass = δ ∧ ∀ᶠ j in thinU.f, U ≤ trim F j := by
  have hf := h.trans_le k
  have hx := div_nonneg h.le hf.le
  have hy := sub_nonneg.mpr ((div_le_one hf).mpr k)
  refine ⟨(1 - δ / F.mass).toNNReal • F, (δ / F.mass).toNNReal • F, ?_, ?_, ?_⟩
  · rw [← add_smul, ← Real.toNNReal_add hy hx, sub_add_cancel,
      Real.toNNReal_one, one_smul]
  · rw [MP.mass_smul, Real.coe_toNNReal _ hx, div_mul_cancel₀ _ hf.ne']
  · filter_upwards [tendsto_zMass.eventually (ge_mem_nhds h)] with j hj
    obtain ⟨a,e⟩ := exists_add_of_le (Real.toNNReal_le_toNNReal
      (sub_le_sub_left (div_le_div_of_nonneg_right hj hf.le) 1))
    rw [trim, e, add_smul]
    exact le_self_add

variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S}
variable [DivisorTheory] [GeometryTheory]
variable [Setup A]
variable [Zoom] [ZoomGeometry] [SeamTheory] [Amplification]

variable {P Q : Post G ι} {F : Packets G ι}
  (B : Book A) (p : Couple P Q) (f : weight F = Q.w) {x y : Fronds A}

/-- Promoting along a shortened slot and reading the remainder,
we get containment for the product with the shortened-slot vanishing,
thus also for the one with the trimming vanishing (tab). -/
private theorem peek (U : Packets G ι) (u : ∀ᶠ j in thinU.f, U ≤ snip F j)
    (e : Width) (hw : e + weight U = P.w) :
    p.sew (B.canopy.shift (B.tag U) (B.action.first.raw e y)) ≤
      flap A P Q (zTab A P F).lo (std (ev y p.right)) := by
  have dance : p.Dance (B.canopy.shift (B.tag U) ⊤) y
      (B.canopy.shift (B.tag U) (B.action.first.raw e y)) := by
    exact (B.action.move (B.tag U)).mpr
      (B.action.comm.mp (B.action.pass_out Q.w e y ⊤))
      (by rw [B.wt_tag, hw]) rfl p
  apply (p.dance_flap.mp dance).trans
  rw [B.shift_tag, shear_top, ev_shadow, Post.compound_tickets dataOk]
  refine inf_le_inf le_rfl (Ivl.corect_mono _ _ ?_ le_rfl)
  exact (Cut.ZRep.std ..).le (zRep_zTab ..).lo (u.mono fun _ h => P.kernel_mono bs h)

include f

/-- On the seam compare with the padded promotion. -/
theorem flap_pad :
    p.sew (B.canopy.shift (B.tag F) (B.action.first.pad (P.w - Q.w) y)) ≤
      flap A P Q (zTab A P F).lo (std (ev y p.right)) := by
  -- Collect *all* family upper bounds for this flap on the seam.
  let s : Set (Fronds A) :=
    {z | p.sew z ≤ flap A P Q (zTab A P F).lo (std (ev y p.right))}
  suffices (⨅ z : s, z.val) ≤
      B.canopy.shift (B.tag F) (B.action.first.pad (P.w - Q.w) y) by
    exact ((p.sew_le ..).mpr (this _)).trans (p.sew_iInf_le
      (has_flap tab_lo_has ((ev_has ..).map _)).1 (fun z => z.property))
  -- In particular, we have each shortened promotion as upper bound.
  refine compare _ _ _ _ _ (by rw [B.wt_tag, f]; exact p.pr) ?_
  rw [B.wt_tag]
  intro δ h k
  choose U V e v u using fun i => shorten (h i) (k i)
  have sum : U + V = F := funext e
  refine ⟨B.tag U, B.tag V, by rw [← map_add, sum], by rw [B.wt_tag]; exact funext v, ?_⟩
  refine iInf_le (fun z : s => z.val) ⟨_, peek B p U (eventually_all.mpr u) _ ?_⟩
  rw [B.wt_tag, add_right_comm, add_assoc, ← weight_add, sum, f, sub_add_cancel]

private theorem sew_tag :
    p.sew (B.canopy.shift (B.tag F) x) =
      flap A P Q (std (ev x p.left)) (zTab A Q F).lo := by
  obtain ⟨_,_,g⟩ := p.guide (A := A) f
  rw [g.gutter_eq (ev_has ..) (p.apart_ev _), g.sew_eq,
    B.shift_tag, g.ev_shear _ g.inner x g.src.left p.left]

/-- If the padded promotion of y is inside x, then y in the column
matches x in the row. (For short rows no hypothesis needed.) -/
theorem matches_pad (h : Q.w ≤ P.w → B.action.first.pad (P.w - Q.w) y ≤ x) :
    Matches A P Q F (ev x p.left) (ev y p.right) := by
  by_cases w : Q.w ≤ P.w
  · apply matches_of bs p.laws f (ev_has ..) (ev_has ..)
    rw [preimage_pitch bs ((ev_has ..).ampSub _), amp_corect (ev_has ..),
      preimage_pitch bs ((ev_has ..).ampSub _), amp_corect (ev_has ..)]
    change flap A P Q (std _) _ ≤ flap A Q P (std _) _
    rw [← sew_tag B p f, flap_comm]
    exact ((p.sew_le ..).mpr (B.canopy.mono _ (h w) _)).trans (flap_pad B p f)
  · exact matches_short bs p.laws f p.pr w (ev_has ..) (ev_has ..)

end OAI.NumberTheory.Langlands.BlochKato.Square.Purity
