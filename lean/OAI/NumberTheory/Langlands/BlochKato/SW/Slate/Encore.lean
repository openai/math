module

public import OAI.NumberTheory.Langlands.BlochKato.SW.RowBid
public import OAI.NumberTheory.Langlands.BlochKato.SW.Bid

/-!
# Wager payout identity

The algebra connecting the assay bill and the ticket amounts. Criteria:
* Row system.
* Pull compressions on hit rows, probe blocks and relay.
* Heard matrix factorization for shifted ray responses on hit rows and relay.

Rows U normalized to hear the actual σ and have Gram 1/u, where u is
the squared weight. The relay row is simply U_a − U_c. On pulled ordinary
responses its cut scales linearly in the oriented radius up through the
stop; it suffices to check the two vertices.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.Matrix
open scoped Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius RealInnerProductSpace

namespace Slate

open Probability.Langlands

variable {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m]
  {P : Type} (s : Slate ι P) (U : P → Matrix ι m ℂ)

def u (p : P) := (s.stat p).u

structure Rows : Prop where
  gram (p) : U p * (U p)ᴴ = (s.u p)⁻¹ • 1
  apart {p q} : p ≠ q → U p * (U q)ᴴ = 0

def tandem := U s.a - U s.c
def joint := fuse (s.u s.a) (s.u s.c)

structure Paid (L : Bool → Herm m) : Prop where
  player (p) :
    cut (U p) (L (s.hit p)).val (U p) =
      (s.stat p).h • (((s.stat p).τ / s.u p) • 1 -
        (s.stat p).proj * (s.stat p).d * (s.stat p).proj)
  separate :
    cut (U s.probe.j) (L (s.hit s.probe.j)).val (U s.probe.i) = 0
  linear :
    s.f.s⁻¹ • cut (s.tandem U) (L false).val (s.tandem U) =
    s.f.y⁻¹ • cut (s.tandem U) (L true).val (s.tandem U)

omit [DecidableEq ι] in
/-- Factorization of (hit depth * I - ray response). -/
structure Sounded [DecidableEq m] (R : Bool → Herm m)
    (σ : P → Matrix ι m ℂ) (δ : Matrix ι m ℂ) : Prop where
  hits (p q) : s.hit q = s.hit p →
    cut (U p) (s.f.D (s.hit p) • 1 - (R (s.hit p)).val) (U q)
      = σ p * (σ q)ᴴ
  relay :
    cut (s.tandem U) (s.f.D false • 1 - (R false).val) (s.tandem U)
      = δ * δᴴ

def twice [Fintype P] :=
  (Fintype.card ι : ℝ) * (∑ p, s.bump p ^ 2 / s.z p) +
    (Fintype.card ι : ℝ) * (s.f.δ ^ 2 * (1 / s.f.s - 1 / s.f.y))

def bet (h : s.Valid) : Wager s.toHammer (Herm m) where
  main p := RowBid.main (U p) (s.u p) (s.bump p)
  duo := RowBid.main (s.tandem U) s.joint s.f.δ
  probe := RowBid.probe (U s.probe.i) (U s.probe.j) s.probe.Q s.probe.R h.herm
  atProbe := s.hit s.probe.j

variable {s U}

namespace Rows
variable (g : s.Rows U)
include g

omit [Fintype ι] in
lemma relay_gram :
    s.tandem U * (s.tandem U)ᴴ = s.joint⁻¹ • 1 := by
  simp [tandem, Matrix.sub_mul, Matrix.mul_sub, g.apart s.ne, g.apart s.ne.symm,
    g.gram, joint, fuse, add_smul]

omit [Fintype ι] in
lemma apart_relay {p} (e : s.hit p ≠ true) :
    U p * (s.tandem U)ᴴ = 0 := by
  have ha : p ≠ s.a := by rintro rfl; exact e s.astop
  have hc : p ≠ s.c := by rintro rfl; exact e s.cstop
  simp [tandem, Matrix.mul_sub, g.apart ha, g.apart hc]

lemma valid (h : s.Valid) : (s.bet U h).Valid := by
  unfold bet
  constructor
  · intro p q ne
    exact RowBid.orth _ _ _ _ _ _ (g.apart ne)
  · intro p
    apply RowBid.separated _ _ _ _ h.herm
    · by_cases s.probe.j = p
      · subst p; exact .inl (g.apart h.distinct)
      · exact .inr (g.apart ‹_›)
    · by_cases s.probe.j = p
      · subst p; exact .inr h.separates
      · exact .inl (g.apart ‹_›)
  · intro p
    refine or_iff_not_imp_left.mpr fun e => ?_
    rw [real_inner_comm]
    exact RowBid.orth _ _ _ _ _ _ (g.apart_relay e)
  · refine or_iff_not_imp_left.mpr fun e => ?_
    rw [real_inner_comm]
    exact RowBid.separated _ _ _ _ h.herm _ _ _ (.inr (g.apart_relay e)) (.inl (g.apart_relay e))

end Rows

variable [DecidableEq m]
  {L R : Bool → Herm m} {σ : P → Matrix ι m ℂ} {δ : Matrix ι m ℂ}
  (h : s.Valid) (g : s.Rows U) (l : s.Paid U L) (r : s.Sounded U R σ δ)

include g l r

private lemma flow (p) :
    cut (U p) ((R-L) (s.hit p)).val (U p) =
      ((s.bump p / s.u p) • 1 +
        (s.stat p).h • ((s.stat p).proj * (s.stat p).d * (s.stat p).proj)) -
        σ p * (σ p)ᴴ := by
  rw [← r.hits p p rfl, cut_sub_mid, cut_smul_mid, cut_one_mid, g.gram,
    Pi.sub_apply, Herm.val_sub, cut_sub_mid, l.player]
  simp only [bump, Stat.bump, D, div_eq_mul_inv]
  module

include h

private lemma cross :
    cut (U s.probe.j) ((R-L) (s.hit s.probe.j)).val (U s.probe.i) =
      -(σ s.probe.j * (σ s.probe.i)ᴴ) := by
  simp [l.separate, ← r.hits _ _ h.pair, g.apart h.distinct.symm]

private lemma main_eq (p) :
    s.f.fee (s.hit p) ((s.bet U h).main p) (R-L) =
      s.main σ p + Fintype.card ι * (s.bump p ^ 2 / s.z p) / 2 := by
  simp only [Fork.fee, bet]
  rw [RowBid.cost _ (s.u p) _ ((h.u_pos p).ne') (g.gram p), RowBid.main_pair, flow g l r]
  simp only [tr_sub, tr_add, tr_smul, (h.isProj p).tr, tr_one, tr_right_adj]
  change (_ - _) / s.z p =
    s.bump p * s.u p / s.z p * ((s.stat p).h * tr ((s.stat p).proj * (s.stat p).d) - ‖σ p‖^2) + _
  have hp : s.u p ≠ 0 := (h.u_pos _).ne'
  have hz : 0 < s.z p := s.f.z_pos _
  field_simp; ring

private lemma probe_eq :
    s.f.fee (s.hit s.probe.j) (s.bet U h).probe (R-L) = s.probed σ := by
  simp only [Fork.fee, bet]
  rw [RowBid.probe_cost _ _ _ _ h.herm _ _ (g.gram _) (g.gram _) (g.apart h.distinct),
    RowBid.probe_pair, cross h g l r, flow g l r, h.whole]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_neg, tr_sub, tr_add, tr_smul, tr_neg, tr_inner_mul]
  have : s.bump s.probe.j / s.u s.probe.j * tr s.probe.R = 0 := by
    rcases h.separates with e|e <;> simp [e]
  rw [this, zero_add, mul_neg, sub_neg_eq_add]
  rfl

omit h g l [Fintype ι] [DecidableEq ι] in
private lemma stop :
    cut (s.tandem U) (s.f.D true • 1 - (R true).val) (s.tandem U) =
      (σ s.a - σ s.c) * (σ s.a - σ s.c)ᴴ := by
  have e : s.hit s.a = s.hit s.c := by rw [s.astop, s.cstop]
  rw [tandem, cut_sub_right, cut_sub_left, cut_sub_left,
    conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
    ← r.hits _ _ rfl, ← r.hits s.c s.a e, ← r.hits s.a s.c e.symm, ← r.hits _ _ rfl,
    s.astop, s.cstop]

private lemma dual_eq :
    s.f.dual (s.bet U h).duo (R-L) = s.relay σ δ +
      Fintype.card ι * (s.f.δ ^ 2 * (1 / s.f.s - 1 / s.f.y)) / 2 := by
  have pos : 0 < s.joint := fuse_pos (h.u_pos _) (h.u_pos _)
  have e (i) (x : Matrix ι m ℂ)
      (hx : cut (s.tandem U) (s.f.D i • 1 - (R i).val) (s.tandem U) = x * xᴴ) :
      ⟪(s.bet U h).duo, (R-L) i⟫ =
        s.f.δ * (s.f.D i * Fintype.card ι -
          s.joint * (‖x‖^2 + tr (cut (s.tandem U) (L i).val (s.tandem U)))) := by
    simp only [bet, RowBid.main_pair, Pi.sub_apply, Herm.val_sub]
    rw [cut_sub_mid, tr_sub, ← tr_right_adj, ← hx, cut_sub_mid, cut_smul_mid,
      cut_one_mid, g.relay_gram, tr_sub, tr_smul, tr_smul, tr_one]
    field_simp; ring
  have j : s.f.D false / s.f.s - s.f.D true / s.f.y =
      s.f.δ * (1 / s.f.s - 1 / s.f.y) := by
    simp [Fork.D, Fork.δ]
    have := s.f.spos; have := s.f.ypos
    have := sub_pos.mpr s.f.ylarger
    field_simp
  have lk := congrArg tr l.linear
  rw [tr_smul, tr_smul] at lk
  rw [Fork.dual, Fork.fee, Fork.fee, e _ _ r.relay, e _ _ (stop r)]
  simp only [bet, RowBid.cost _ _ _ pos.ne' g.relay_gram, Fork.z,
    Bool.false_eq_true, ↓reduceIte, relay, Fork.relay]
  rw [show fuse (s.stat s.a).u (s.stat s.c).u = s.joint from rfl]
  linear_combination s.f.δ * (Fintype.card ι : ℝ) * j - s.f.δ * s.joint * lk

lemma payout [Fintype P] :
    (s.bet U h).pay (R-L) - s.twice / 2 = s.amount σ δ := by
  rw [Wager.pay]
  change (∑ p, s.f.fee (s.hit p) ((s.bet U h).main p) (R-L)) +
    s.f.dual (s.bet U h).duo (R-L) +
    s.f.fee (s.hit s.probe.j) (s.bet U h).probe (R-L) - _ = _
  simp_rw [main_eq h g l r, dual_eq h g l r, probe_eq h g l r]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, amount, twice]
  ring

end Slate

end OAI.NumberTheory.Langlands.BlochKato.SW
