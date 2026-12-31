module

public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Ledger
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-!
# Paying the inside bill

The price argument at one location. Input geometry as follows (at
each thin strip):

* some larger seam π lies within the bookkeeping triangle;
* in another interval (with small size passive amplification)
  the projection of π ∧ product-constraint nearly covers the
  desired merged constraint;
* the projection of π ∧ original denominator there is tiny.

Gives bids on thin strips from any reset for that merged constraint.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Convolution

open ArithmeticIntersections.Packet TimeGroup Set Filter _root_.MeasureTheory
open scoped Pointwise Topology NNReal ENNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] {S : Space}

/-- Asymptotic inclusion of cuts on strips tending thin to k
(error o(strip mass)). -/
def Near (k : TimeGroup G) (X Y : Strip G → Cut S) : Prop :=
  Tendsto (fun s => (X s).gap (Y s) / s.mass) (thin k) (𝓝 0)

namespace Ledger

variable (L : Ledger G S) (M : Mix G S)

/-- Pointwise part of a coverage argument.
π is a larger seam, I the target interval, X the constraint there. -/
structure Parcel (k : TimeGroup G) (s : Strip G) (π : Cut S) (I : Ivl S) (X : Cut S) :
    Prop where
  tri : π ≤ L.tri s.profile
  hi : π ≤ I.hi
  size : I.size X = s.mass * M.size k
  neutral : Neutral M π
  proj : Neutral M (L.O ⊔ π)
  overlap : Neutral M (L.O ⊓ π ⊓ I.lo)
  bottom : Neutral M I.lo
  top : Neutral M I.hi

variable {L M} {k : TimeGroup G}

section
variable {s : Strip G} {π : Cut S} {I : Ivl S} {X : Cut S}

private theorem dist_eq (E X : Cut S) :
    dist E X = 2 * X.gap E + E.rk - X.rk := by
  have h : dist E X = (E ⊔ X).rk - (E ⊓ X).rk := rdist_eq E X
  rw [h, Cut.gap_def, Cut.rk_sup, inf_comm]
  ring

private theorem Ready.forward (h : L.Ready M)
    (p : L.Parcel M k s π I X)
    (n : ℝ≥0) (hr : 0 ≤ M.rate n) (b : ℝ)
    (lower : ∀ E, I.Has E → ((s.mass * b - M.rate n * dist E X : ℝ) : EReal) ≤ M.p E) :
    L.offer M n s.profile
      (s.mass * (M.rate n * M.size k + b) -
        M.rate n * (2 * X.gap (L.W ⊓ π ⊔ I.lo)) -
        M.rate n * (L.O ⊓ π).gap I.lo) := by
  have hb : Price.Bid M.p (M.rate n) I.lo (L.W ⊓ π ⊔ I.lo)
      (s.mass * (M.rate n * M.size k + b) - M.rate n * (2 * X.gap (L.W ⊓ π ⊔ I.lo))) := by
    refine h.price.bid_test p.top.zero (p.top.bid n) (sup_le (inf_le_right.trans p.hi) I.le) ?_
    intro E he he'
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (lower E ⟨le_sup_right.trans he, he'⟩)
    rw [dist_eq]
    have hz := p.size
    change X.rk - I.lo.rk = _ at hz
    linear_combination -M.rate n * hz + (M.rate n * 2) * (Cut.gap_anti_right he X)
  have hd := h.price.bid_project (O := L.O ⊓ π) p.bottom.zero
    ((p.overlap.bid n).mono (inf_le_inf (inf_le_inf h.pair le_rfl) le_rfl)) hb
  have e : L.O ≤ L.W ⊓ L.tri s.profile := le_inf h.pair (h.tri _)
  refine (h.price.bid_grade p.neutral.zero ?_ ((p.proj.bid n).mono (sup_le_sup e le_rfl))).down
    (le_of_eq (add_zero _).symm)
  rw [inf_assoc, inf_eq_right.mpr p.tri]
  exact hd

private theorem Parcel.floor (p : L.Parcel M k s π I X) (hc : 0 ≤ M.C)
    (E) (he : I.Has E) :
    ((s.mass * (-(M.C * M.size k)) - M.C * dist E X : ℝ) : EReal) ≤ M.p E := by
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (p.bottom.bid 0 he.1)
  simp only [Mix.rate, NNReal.coe_zero, zero_add, dist_eq]
  have hz := p.size
  change X.rk - I.lo.rk = _ at hz
  linear_combination M.C * hz + (M.C * 2) * (Cut.gap_nonneg X E)

end

section
variable {π : Strip G → Cut S} {I : Strip G → Ivl S} {X : Strip G → Cut S}

private theorem Ready.here (h : L.Ready M) (hc : 0 ≤ M.C)
    (p : ∀ᶠ s in thin k, L.Parcel M k s (π s) (I s) (X s))
    (ker : Near k (fun s => L.O ⊓ π s) (fun s => (I s).lo))
    (cover : Near k X (fun s => L.W ⊓ π s ⊔ (I s).lo))
    (n : ℝ≥0) {a b K : ℝ} (ha : a < b + M.C * M.size k) (hn : K ≤ M.rate n)
    (lower : ∀ᶠ s in thin k, ∀ E, (I s).Has E →
      ((s.mass * b - K * dist E (X s) : ℝ) : EReal) ≤ M.p E) :
    L.LocalBid M k n a := by
  unfold Near at ker cover
  have fee := (((cover.const_mul 2).add ker).const_mul (M.rate n))
  rw [mul_zero, add_zero, mul_zero] at fee
  filter_upwards [p, lower, fee.eventually (ge_mem_nhds (sub_pos.mpr ha))] with s ps hs he
  have hr : 0 ≤ M.rate n := add_nonneg n.coe_nonneg hc
  refine Price.Bid.down (h.forward ps n hr b (fun E hE => le_trans ?_ (hs E hE))) ?_
  · exact EReal.coe_le_coe_iff.mpr (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hn dist_nonneg))
  · rw [← mul_div_assoc, ← add_div, ← mul_div_assoc, div_le_iff₀ s.mass_pos] at he
    unfold Mix.rate at *
    linear_combination he

/-- Coverage and reset suffice for the inside bill. Reset is needed
only in its consequence here: prices stable from below at X in the
target intervals I (size amplified by strip mass). -/
theorem Ready.inside (h : L.Ready M) (hc : 0 ≤ M.C)
    (p : ∀ᶠ s in thin k, L.Parcel M k s (π s) (I s) (X s))
    (ker : Near k (fun s => L.O ⊓ π s) (fun s => (I s).lo))
    (cover : Near k X (fun s => L.W ⊓ π s ⊔ (I s).lo))
    (v : ℝ)
    (reset : ∀ b < v, ∃ K : ℝ, ∀ᶠ s in thin k, ∀ E, (I s).Has E →
      ((s.mass * b - K * dist E (X s) : ℝ) : EReal) ≤ M.p E) :
    L.Inside M k v where
  weak n a ha := h.here hc p ker cover n (by simpa using ha)
    (le_add_of_nonneg_left n.coe_nonneg) (p.mono (fun _ ps => ps.floor hc))
  strong a ha := by
    obtain ⟨b, ha', hb⟩ := exists_between (sub_lt_iff_lt_add.mpr ha)
    obtain ⟨K, hK⟩ := reset b hb
    filter_upwards [eventually_ge_atTop K.toNNReal] with n hn
    have hn' : K ≤ n := le_trans (le_max_left K 0) (NNReal.coe_le_coe.mpr hn)
    exact h.here hc p ker cover n (sub_lt_iff_lt_add.mp ha') (hn'.trans (le_add_of_nonneg_right hc)) hK

end

end Ledger

variable {k : TimeGroup G} {X Y Z U V : Strip G → Cut S}

namespace Near

theorem of_eventually (h : ∀ᶠ s in thin k, X s ≤ Y s) : Near k X Y :=
  tendsto_const_nhds.congr' (h.mono fun _ h => by simp only [Cut.gap_of_le h, zero_div])

theorem of_le (h : ∀ s, X s ≤ Y s) : Near k X Y := of_eventually (.of_forall h)

theorem refl (X : Strip G → Cut S) : Near k X X := of_le (fun _ => le_rfl)

theorem squeeze (f : Strip G → ℝ) (hf : Tendsto f (thin k) (𝓝 0))
    (h : ∀ᶠ s in thin k, (X s).gap (Y s) / s.mass ≤ f s) : Near k X Y :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (.of_forall fun s => div_nonneg (Cut.gap_nonneg ..) s.mass_pos.le) h

theorem mono (h : Near k X Y)
    (hf : ∀ᶠ s in thin k, (U s).gap (V s) ≤ (X s).gap (Y s)) : Near k U V :=
  squeeze _ h (hf.mono fun s hi => div_le_div_of_nonneg_right hi s.mass_pos.le)

theorem combine (h : Near k X Y) (g : Near k U V) {A B : Strip G → Cut S}
    (hf : ∀ s, (A s).gap (B s) ≤ (X s).gap (Y s) + (U s).gap (V s)) : Near k A B := by
  have hg := Tendsto.add h g
  rw [add_zero] at hg
  exact squeeze _ hg (.of_forall fun s => by
    rw [← add_div]; exact div_le_div_of_nonneg_right (hf s) s.mass_pos.le)

theorem trans (h : Near k X Y) (g : Near k Y Z) : Near k X Z :=
  h.combine g (fun _ => Cut.gap_triangle ..)

theorem trans_le (h : Near k X Y) (g : ∀ s, Y s ≤ Z s) : Near k X Z := h.trans (of_le g)
theorem of_le_of (g : ∀ s, X s ≤ Y s) (h : Near k Y Z) : Near k X Z := (of_le g).trans h

theorem inf (h : Near k X Y) (g : Near k U V) :
    Near k (fun s => X s ⊓ U s) (fun s => Y s ⊓ V s) :=
  h.combine g (fun _ => Cut.gap_inf ..)

theorem sup (h : Near k X Y) (g : Near k U V) :
    Near k (fun s => X s ⊔ U s) (fun s => Y s ⊔ V s) :=
  h.combine g (fun _ => Cut.gap_sup ..)

theorem sup_left (h : Near k X Z) (g : Near k Y Z) :
    Near k (fun s => X s ⊔ Y s) Z := (h.sup g).trans_le fun _ => sup_le le_rfl le_rfl

theorem inf_right (h : Near k X Y) (g : Near k X Z) :
    Near k X (fun s => Y s ⊓ Z s) := of_le_of (fun _ => le_inf le_rfl le_rfl) (h.inf g)

theorem image (R : Strip G → Cut S) (h : Near k X Y) :
    Near k (fun s => (R s).image (X s)) (fun s => (R s).image (Y s)) :=
  h.mono (.of_forall fun _ => Cut.gap_image_right ..)

theorem approx (h : ∀ ε : ℝ, 0 < ε → ∃ A, Near k A Y ∧
    ∀ᶠ s in thin k, (X s).gap (A s) ≤ ε * s.mass) : Near k X Y := by
  refine tendsto_order.2 ⟨fun _ h => .of_forall fun s =>
    h.trans_le (div_nonneg (Cut.gap_nonneg ..) s.mass_pos.le), ?_⟩
  intro ε hε
  obtain ⟨A, ha, ha'⟩ := h _ (half_pos hε)
  filter_upwards [ha', Tendsto.eventually ha (gt_mem_nhds (half_pos hε))] with s hs hs'
  rw [div_lt_iff₀ s.mass_pos] at hs' ⊢
  exact (Cut.gap_triangle _ (A s) _).trans_lt (by linarith)

/-- Near coverage can equivalently be checked by taking preimage. -/
theorem cover_iff {B π : Strip G → Cut S}
    (hker : Near k (fun s => B s ⊓ π s) X)
    (htop : Near k Y (fun s => B s ⊔ π s))
    (hby : ∀ᶠ s in thin k, B s ≤ Y s) :
    Near k Y (fun s => X s ⊓ π s ⊔ B s) ↔
      Near k (fun s => Y s ⊓ π s) X := by
  constructor
  · intro h
    refine (h.inf (refl π)).trans (of_le_of ?_
      ((of_le fun s => show X s ⊓ π s ≤ X s from inf_le_left).sup_left hker))
    intro s
    rw [← sup_inf_assoc_of_le _ inf_le_right]
  · intro h
    refine (htop.inf_right (refl Y)).trans ((of_eventually ?_).trans
      ((h.inf_right (of_le fun _ => inf_le_right)).sup (refl B)))
    filter_upwards [hby] with s hs
    rw [inf_comm (Y s), sup_comm _ (B s), ← sup_inf_assoc_of_le _ hs]

end Near

end OAI.NumberTheory.Langlands.BlochKato.Convolution
