module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket.Polling

/-! Many voters in separate matrix slots. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Delta Log P4 P4.Invariant P3 P3.Vol

attribute [-simp] End.one_def End.mul_def

variable {B : Basin} {p : Nat.Primes}
variable {X Y : SWallet B}
variable {I J κ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open Channels
attribute [local instance] purse

variable {K : Type} [Field K] [NumberField K]

namespace Crowd

open Voter
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {i j : ι}

variable {r : K × ℚ →ₐ[ℚ] Mat I ℚ_[p]}
variable (a : ι → Voter B r)

abbrev Room (i : ι) := shape (a i).X
abbrev Hall := ticket B (Box (Room a))

abbrev Neighborhood := Pairwise (fun i j => Disjoint (a i).U (a j).U)

variable (ha : Neighborhood a)

abbrev send (i) : Tag (Rest (Room a) i) (a i).X (Hall a) := punch (slot (Room a) i)

abbrev sendTwo (h : i ≠ j) :
    Tag (RestTwo (Room a) i j) (double (ha h)) (Hall a) :=
  punch (couple (Room a) h).symm.toEmbedding

lemma send_pair (h : i ≠ j) (x y) :
    (sendTwo a ha h).spread (booth1 (ha h) x * booth2 (ha h) y) =
    (send a i).spread ((a i).f x) * (send a j).spread ((a j).f y) := by
  rw [booths]
  apply End.coeHom_injective
  apply bid_inj
  rw [End.coeHom_mul,bid_comp,punch_bid,punch_bid,punch_bid,ballot_bid]
  exact couple_amp (S := Room a) h _ _

include ha in
lemma send_commute (h : i ≠ j) (x y) :
    Commute ((send a i).spread ((a i).f x)) ((send a j).spread ((a j).f y)) := by
  show _ * _ = _ * _
  apply End.coeHom_injective
  apply bid_inj
  simp only [End.coeHom_mul,bid_comp,punch_bid]
  exact commute_amp (S := Room a) h (m := (a i).mark x) (n := (a j).mark y)
    (fun _ _ _ _ => B.R.paletteAQ.live.commute (ha h) _ ((a i).tight ..) _ ((a j).tight ..))

variable (d : Datum B)

abbrev play (i : ι) (x : Split K) : Pane d (Hall a) :=
  ((send a i).map (turns d)).spread (split (view d (a i).f) x)

lemma play_base (i) (x : K) (q : ℚ) :
    play a d i (fun e => e x, q) = raise d ((send a i).spread ((a i).f (x,q))) := by
  unfold play
  rw [split_rat]
  exact ((send a i).map_spread (turns d) _).symm

lemma commute_play (i) (z : Pane d (Hall a))
    (hc : ∀ x, Commute (raise d ((send a i).spread ((a i).f x))) z)
    (x) : Commute (play a d i x) z := by
  unfold play
  induction x using split_induction with
  | zero => rw [map_zero, Tag.spread_zero]; exact .zero_left _
  | add _ _ hx hy => rw [map_add, Tag.spread_add]; exact hx.add_left hy
  | gen x q =>
    rw [map_smul, Tag.spread_smul]
    refine Commute.smul_left ?_ _
    change Commute (play a d i _) z
    rw [play_base]
    exact hc _

lemma play_pair (h : i ≠ j) (x y) :
    ((sendTwo a ha h).map (turns d)).spread
        (split (view d (booth1 (ha h))) x * split (view d (booth2 (ha h))) y) =
      play a d i x * play a d j y := by
  unfold play
  induction x using split_induction with
  | zero => simp only [map_zero, zero_mul, Tag.spread_zero]
  | add _ _ hx hy => simp only [map_add, add_mul, Tag.spread_add, hx, hy]
  | gen m q =>
    induction y using split_induction with
    | zero => simp only [map_zero, mul_zero, Tag.spread_zero]
    | add _ _ hx hy => simp only [map_add, mul_add, Tag.spread_add, hx, hy]
    | gen n r =>
      simp only [map_smul, Tag.spread_smul, smul_mul_assoc, mul_smul_comm]
      congr 2
      change _ = play a d i _ * play a d j _
      rw [play_base, play_base, ← map_mul, ← send_pair a ha h,
        split_rat, split_rat]
      change _ = (turns d).mapEndRingHom _ _
      rw [Tag.map_spread,map_mul]
      rfl

abbrev hit (i : ι) (e : E K) := play a d i (projector e)

lemma orthogonal (i) : OrthogonalIdempotents (hit a d i) := by
  have hh := ringlets (view d (a i).f)
  change OrthogonalIdempotents (fun e =>
    ((send a i).map (turns d)).spread (ringlet (view d (a i).f) e))
  constructor
  · intro e; unfold IsIdempotentElem
    rw [← Tag.spread_mul, (hh.idem e).eq]
  · intro e e' ne
    rw [← Tag.spread_mul, hh.ortho ne, Tag.spread_zero]

include ha in
lemma commute (i j) (e f) : Commute (hit a d i e) (hit a d j f) := by
  obtain rfl | h := eq_or_ne i j
  · obtain rfl | h := eq_or_ne e f
    · exact .refl _
    · exact ((orthogonal a d i).ortho h).trans ((orthogonal a d i).ortho h.symm).symm
  refine commute_play a d i _ (fun x => (commute_play a d j _ (fun y => ?_) _).symm) _
  exact (send_commute a ha h.symm y x).map _

lemma score (i) (e) :
    shade (hit a d i e) =
      Fintype.card (Rest (Room a) i) * shade ((a i).vote d e) :=
  Tag.shade_spread ..

variable [Algebra ℚ_[p] ℂ] {m : ℝ} (hm : Uniform r m)
include hm

lemma single (i) :
    ∑ e, glaze (hit a d i e) =
      Fintype.card (Rest (Room a) i) * (2 * (Fintype.card (E K) * m)) := by
  simp_rw [hit, play, Tag.glaze_spread, ← Finset.mul_sum]
  rw [← agreement_solo d (a i).linked hm]

include ha in
lemma doubled (h : i ≠ j) :
    ∑ e, glaze (hit a d i e * hit a d j e) =
      Fintype.card (RestTwo (Room a) i j) * (2 * (Fintype.card (E K) * (m*m))) := by
  simp_rw [hit, ← play_pair a ha d h, Tag.glaze_spread, ← Finset.mul_sum]
  rw [← pair (ha h) d hm]

end Crowd

variable [Algebra ℚ_[p] ℂ] {r : K × ℚ →ₐ[ℚ] Mat I ℚ_[p]}
variable {m : ℝ} (hm : Uniform r m) (d : Datum B)

namespace Crowd

open Distribution

variable {ι : Type} [Fintype ι] [DecidableEq ι]

include hm in
lemma many (a : ι → Voter B r) [Nonempty (Box (Room a))] (ha : Neighborhood a)
    (n : ℕ) (e : E K) (l v : ℝ)
    (size : ∀ i, Fintype.card (Room a i) = n) (hl : m = n*l)
    (hv : ∀ i, shade ((a i).vote d e) = 2*n*v) :
    (N ι * (v - d.degree*l))^2 ≤ d.degree * (N ι * N (E K) * (l-l*l)) := by
  let M := 2 * N (Box (Room a))
  have hp : 0 < M := mul_pos (by norm_num) (by exact_mod_cast Fintype.card_pos)
  have vol (i : ι) : M = 2 * n * N (Rest (Room a) i) := by
    unfold M N; rw [card_box i, size, Nat.cast_mul, mul_assoc]
  have vol2 {i j} (h : i ≠ j) :
      M = 2 * n*n * N (RestTwo (Room a) i j) := by
    unfold M N
    rw [Fintype.card_congr (couple _ h), Fintype.card_prod, Fintype.card_prod,
      size, size, Nat.cast_mul, Nat.cast_mul]
    ring
  have hf := turns_finite d (Hall a)
  have h := ticket_mass (I := Box (Room a)) d
  refine concentration ((weight_glaze hf).div hp.le) ((weight_shade hf).div hp.le)
    (fun z _ => div_le_div_of_nonneg_right (shade_le hf z) hp.le) ?_ ?_
    (hit a d) (orthogonal a d) (commute a ha d) ?_ ?_ e ?_
  · exact (div_eq_one_iff_eq hp.ne').mpr h.1
  · exact (div_eq_iff hp.ne').mpr (h.2.trans (mul_comm ..))
  · intro i
    rw [← Finset.sum_div, div_eq_iff hp.ne', single a d hm, vol i, hl]
    unfold N; ring
  · intro i j ne
    rw [← Finset.sum_div, div_eq_iff hp.ne', doubled a ha d hm ne, vol2 ne, hl]
    unfold N; ring
  · intro i
    rw [div_eq_iff hp.ne', score, vol i, hv]
    unfold N; ring

end Crowd

include hm in
private lemma void (a : Voter B r) (e : E K) (size : Fintype.card (shape a.X) = 0) :
    shade (a.vote d e) = 2*d.degree*m := by
  have : IsEmpty (shape a.X) := Fintype.card_eq_zero_iff.mp size
  have t : (1 : Pane d a.X) = 0 := by
    rw [← map_one (raise d), ← map_zero (raise d)]
    congr 1
    exact End.coeHom_injective (bid_inj (Matrix.ext fun i => isEmptyElim i))
  have z (x : Pane d a.X) : x = 0 := by rw [← one_mul x, t, zero_mul]
  have hf := turns_finite d a.X
  have h : 0 = 2 * (Fintype.card (E K) * m) := by
    rw [← agreement_solo d a.linked hm]
    exact (Finset.sum_eq_zero fun _ _ => (congrArg glaze (z _)).trans (weight_glaze hf).zero).symm
  have : Nonempty (E K) := ⟨e⟩
  have c : (Fintype.card (E K) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [z (a.vote d e), (weight_shade hf).zero,
    (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left two_ne_zero)).resolve_left c, mul_zero]

private lemma pigeon {S : Type*} [Uncountable S] (f : S → ℕ) :
    ∃ n, ∃ g : ℕ ↪ S, ∀ i, f (g i) = n := by
  have : ∃ n, {s | f s = n}.Infinite := by
    by_contra! h
    refine Set.not_countable_univ ((Set.countable_iUnion (fun n => (h n).countable)).mono
      ?_)
    intro s _
    exact Set.mem_iUnion.mpr ⟨f s,rfl⟩
  obtain ⟨n,h⟩ := this
  have := h.to_subtype
  let g := Infinite.natEmbedding {s | f s = n}
  exact ⟨n,⟨_,Subtype.val_injective.comp g.injective⟩,fun i => (g i).prop⟩

open Distribution Crowd

include hm

/-- Scaling by variance on repeated pins. -/
theorem transfer_via_pairs {S : Type*} [Uncountable S]
    (a : S → Voter B r) (ha : Pairwise (fun i j => Disjoint (a i).U (a j).U))
    (e : E K) {y : ℝ} (hy : ∀ i, shade ((a i).vote d e) = y) :
    y = 2*d.degree*m := by
  obtain ⟨n,g,hg⟩ := pigeon (fun i => Fintype.card (shape (a i).X))
  obtain hn | hn := Nat.eq_zero_or_pos n
  · rw [← hy (g 0)]
    exact void hm d _ _ ((hg _).trans hn)
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let v := y / (2*n)
  let l := m / n
  have vy : y = 2*n*v := (mul_div_cancel₀ _ (mul_ne_zero two_ne_zero nz)).symm
  have lm : m = n*l := (mul_div_cancel₀ _ nz).symm
  suffices v - d.degree*l = 0 by rw [vy, sub_eq_zero.mp this, lm]; ring
  refine Distribution.squeeze (k := d.degree * N (E K) * (l-l*l)) fun k => ?_
  let b (i : Fin k) := a (g i)
  have : Nonempty (Box (Room b)) :=
    ⟨fun i => Classical.choice (Fintype.card_pos_iff.mp ((hg i).symm ▸ hn))⟩
  have h := many hm d b (fun _ _ ne => ha (g.injective.ne (Fin.val_injective.ne ne)))
    n e l v (fun i => hg i) lm (fun i => (hy _).trans vy)
  rw [N, Fintype.card_fin] at h
  exact h.trans_eq (by ring)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket
