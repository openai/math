module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Glow.Plate.Invoice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.GlowWire
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Shelf

/-!
# Trim the master by small horizontal widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion ArithmeticIntersections FundamentalCurve ArithmeticGeometry.Langlands.Script Filter
open scoped Ac _root_.Topology

attribute [local instance] scriptScalar tensorScalar stageSea openSea

variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {χ : Chime T.K d}

namespace Glow

variable {D : Desire T} (g : Glow D.q χ (Pole.width D.M))

def trim (D : Desire T) (α : ℝ) := D.M - α • Pole.pin T.K Pin.H

section
omit [Division] [B.Valid] [T.Valid]

lemma valid_trim {α} (h : α ≤ 1) : Pole.Valid D.q (trim D α) :=
  D.fits.diff (Pole.valid_pin_H.fits.smul α)
    ((smul_le_smul_of_nonneg_right h (Pole.valid_pin_H (q:=D.q)).nonneg).trans
      (by rw [one_smul]; exact D.large))

lemma width_trim (α) : Pole.width (trim D α) = Pole.width D.M - α := by
  simp [trim]

end

def rawSb (p : BigPole T.K) : Sb g.master.space := (D.raw g.master).w p

def strip (t : ℝ) : Sb g.master.space := g.master.prior (trim D t)

def line (a : Shelf T.K) := g.strip (a.t (Pole.width D.M))

lemma master_pos : 0 < g.master.w := by rw [g.width]; exact D.width_pos

variable [SecondCountableTopology T.K] [PriorAPI]

lemma strip_le {t α} (h : t ≤ α) (ha : α ≤ 1) : g.strip t ≤ g.strip α :=
  g.master.prior_anti g.master_pos.le (valid_trim ha) (valid_trim (h.trans ha)) <|
    sub_le_sub le_rfl (smul_le_smul_of_nonneg_right h (Pole.valid_pin_H (q:=D.q)).nonneg)

lemma strip_rk {t} (ht : 0 ≤ t) (h : t ≤ 1) : rk (g.strip t) = t :=
  (g.master.prior_rk g.master_pos.le (valid_trim h)).trans (by
    rw [g.width, width_trim, sub_sub_cancel, max_eq_left ht])

lemma rawSb_rk {p} (hp : D.Takes p) : rk (g.rawSb p) = max (Poles.width p) 0 :=
  D.raw_rk g.width hp

lemma rawSb_bot {p} (hp : D.Takes p) (h : Poles.width p ≤ 0) :
    g.rawSb p = ⊥ := by
  exact g.master.prior_bot g.master_pos.le hp.valid
    (by rw [g.width, D.width_reserve]; linarith)

open Plate
variable {L : Filter (Shelf T.K)} {x y : BigPole T.K} {R : Rates T.K} {ε : ℝ}

lemma melts (book : TicketBook R) (hx : D.Takes x) (hy : D.Takes y) (hz : D.Takes (x+y))
    (h : Thins D.q (Pole.width D.M) L) (he : 0 < ε) :
    ∀ᶠ a in L, Fuse a.f (g.line a) (g.rawSb x) (g.rawSb y) (g.rawSb (x+y)) ε := by
  by_cases pos : 0 < Poles.width x ∧ 0 < Poles.width y
  swap
  · have z : (g.rawSb x).tensor (g.rawSb y) = ⊥ := by
      rcases not_and_or.mp pos with hp|hp
      · rw [g.rawSb_bot hx (le_of_not_gt hp), Sb.bot_tensor]
      · rw [g.rawSb_bot hy (le_of_not_gt hp), Sb.tensor_bot]
    refine .of_forall fun a => ?_
    unfold Fuse
    rw [z,bot_sup_eq,gap,Sb.rk_tensor,mul_comm _ (rk (g.rawSb (x+y)))]
    exact (sub_le_self _ ((Sb.rk_bot _).ge.trans (rk_mono bot_le))).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he.le) ((Sb.rk_bot _).ge.trans (rk_mono bot_le)))
  obtain ⟨U,hU,pay⟩ := book.move g.master g.master D.fits zero_lt_one
    (by rw [one_smul]; exact D.large) g.width g.width hx.fits hy.fits hx.le hy.le
    (by rw [← map_add]; exact hz.le)
    (by rw [D.width_trunc]; exact pos.1) (by rw [D.width_trunc]; exact pos.2) (half_pos he)

  let m := rk (g.rawSb (x+y))
  have cm : Pole.width (D.trunc x + D.trunc y) = m := by
    rw [← map_add, D.width_trunc]; unfold m
    rw [g.rawSb_rk hz,max_eq_left]
    rw [map_add]; exact add_nonneg pos.1.le pos.2.le
  let ok := fun f : Profile T.K => ∀ t ≤ f.mass,
    gap ((g.rawSb x).tensor (g.rawSb y) ⊔ (g.strip t).tensor (g.rawSb (x+y)))
      (g.seam f (origin g)) ≤ f.mass * (m + ε/2)
  have ho := h.from_flash hU ok fun b hb _ hs => (pay b hb hs).mono fun c hc t ht => by
    have hh := hc t ht
    rw [cm,← map_add] at hh
    exact hh
  have ht := ((h.ratio D.width_pos).mul_const (m + ε/2)).eventually
    (gt_mem_nhds (show 1 * _ < m + ε by linarith))
  filter_upwards [ho, h.tiny D.width_pos, h.t.eventually (gt_mem_nhds zero_lt_one), ht] with a p s r k
  unfold Fuse line
  rw [g.strip_rk s.1.le (le_of_lt r)]
  apply (p _ s.2.le).trans
  exact (div_le_iff₀ s.1).mp (by rw [mul_div_right_comm]; exact (le_of_lt k))

variable [TorsionData] [TorsionLaws] [PencilExtension.{0}]
  [PennantAPI] [SetupPricesAPI] [Jet.SetupAPI]
variable [Stabilizers T.K] [HasContact T.K] [HaveEdgeGeometry]
  [ParadeAPI] [FocusSlopeAPI] [HaveTapeSource] [Arith.DeviationAPI] [Division.Laws]

lemma washes [R.Valid] (book : TicketBook R) (hc : χ.Sound) (hx : D.Takes x)
    (v : Vect d) (h : Thins D.q (Pole.width D.M) L) (he : 0 < ε) :
    ∀ᶠ a in L, Wash a.f (g.line a) (g.rawSb x) v ε := by
  by_cases pos : 0 < Poles.width x
  swap
  · refine .of_forall fun _ p _ => ?_
    rw [g.rawSb_bot hx (le_of_not_gt pos),Sb.tensor_bot,Sb.rk_bot,zero_add, rate,rep_bot,
      Mor.push_bot,gap,bot_inf_eq,sub_self]
    exact mul_nonneg he.le ((Sb.rk_bot _).ge.trans (rk_mono bot_le))
  obtain ⟨α,ha,hm⟩ := exists_between (lt_min one_pos he)
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min ha pos)
  have ha₁ := (lt_of_lt_of_le hm (min_le_left ..)).le
  have fee := h.affordable R D.width_pos hc g.impl.sound g.lesser (cx (-v))
    (lt_of_lt_of_le hm (min_le_right ..)) (Poles.width x)
  filter_upwards [h.rated R hu,h.narrow,h.tiny D.width_pos,h.t.eventually (gt_mem_nhds ha),
    fee] with a hf hn s ht paid

  intro p hp
  have one : a.t _ ≤ 1 := (le_of_lt ht).trans ha₁
  have hi : u + Pole.width (trim D α) < g.master.w := by
    rw [g.width,width_trim]
    linarith [(lt_min_iff.mp hu').1]
  have hj : u + Pole.width (D.reserve x) < g.master.w := by
    rw [g.width,D.width_reserve]
    linarith [(lt_min_iff.mp hu').2]
  have bid := g.bound book hf hn (valid_trim ha₁) hx.valid hi hj
    (g.step g.root (-v)) (g.step g.root v) hp col_mem
  unfold line
  rw [g.rawSb_rk hx,max_eq_left pos.le,g.strip_rk s.1.le one]
  apply (rate_mono _ (Sb.tensor_mono (g.strip_le (le_of_lt ht) ha₁) le_rfl) _).trans
  refine (rate_anti _ _ inf_le_right).trans (bid.trans ?_)
  have en : cx v = -cx (-v) := by simp
  unfold Deck.free
  rw [width_trim,D.width_reserve]
  simp only [g.width,sub_sub_cancel]
  rw [en]
  exact paid

lemma invoice [R.Valid] (book : TicketBook R) (hc : χ.Sound) (hx : D.Takes x)
    (hy : D.Takes y) (hz : D.Takes (y+x)) (m : ℕ)
    (h : Thins D.q (Pole.width D.M) L) (he : 0 < ε) :
    ∀ᶠ a in L, Invoice a.f (g.line a) (g.rawSb x) (g.rawSb y) (g.rawSb (y+x)) m ε := by
  rw [add_comm y x] at hz ⊢
  exact ((g.melts book hx hy hz h he).and (eventually_all.mpr fun i : d =>
    g.washes book hc hz (Eval.step m i) h he)).mono fun _ k => ⟨k.1,k.2⟩

end Glow
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
