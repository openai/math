module

public import OAI.NumberTheory.BSD.C14.Many.Board
import OAI.NumberTheory.HeckeWeil.AR.GapSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C14.Many
open HeckeWeil.AR HeckeWeil.JM ShaFiniteness C07
open scoped BigOperators

variable {σ G H : Type*} {B : Bank σ} {d : ℕ}
  [Fintype G] [AddCommGroup G] [AddCommGroup H]

local notation "K" => Fin d → G
local notation "Y" => Fin d → H

namespace Board
variable {s : Schedule G d} {t : Tags G H} {m : Move B (Fin d → G)} (w : Board s t m)


variable {J : Band}

section Triangle
variable [Infinite H]

/-- Rectangle after a vertical depth drop lies in high scores. -/
private lemma marked (hJ : J ≤ s.Ω.band) (i) (c : s.b.Ticket) (D)
    (j : DropIdx (s.b.up c.2) D) :
    w.age J i ⊓ w.vert (t.idx c.1) j.z ≤ w.tile.mark (w.age J i) c.1
      (Set.Ici (w.tile.z c + s.P * (D - d * s.b.mesh))) := by
  have h := j.bound
  rw [Finset.sum_sub_distrib, le_sub_iff_add_le'] at h
  obtain ⟨k, hk, hz⟩ := s.b.improve s.P_pos.le c.2 j.z
    (fun a => ⟨j.nonneg a, (j.le a).trans (s.b.up_bounds _ _).2⟩) D h
  rw [inf_comm]
  refine (inf_le_inf_right _ (w.vert_mono _ hk)).trans
    (s.b.rect_le t w.p w.width w.comm (w.age_stable hJ i) c.1 k ?_)
  exact fun l hl => w.tile.le_mark (c.1,l) (hz.trans (s.b.anti_score s.P_pos.le hl))

/-- General triangle: span at a given through-depth on a vertical bin
and age prefix goes to the cone modulo bins of sufficiently high score.
There is a tradeoff between through-depth and score gain. -/
private lemma triangle (hJ : J ≤ s.Ω.band) (i : Fin s.n) (c)
    {D u} (hp : 0 < D) (h : s.l * s.endAt i + u + s.l * D < s.e) :
    w.tile.bins.block c ⊓ w.age J i.succ ⊓ w.span (t.idx c.1) u ≤
      w.V ⊔ w.tile.mark (w.age J i.succ) c.1
        (Set.Ici (w.tile.z c + s.P * (D - d * s.b.mesh))) := by
  let age := w.age J i.succ
  let mark := w.tile.mark age c.1 (Set.Ici (w.tile.z c + s.P * (D - d * s.b.mesh)))
  let y := t.idx c.1
  let a := s.b.up c.2
  have here := w.age_here J i.succ
  have vert := w.vert_here y a
  rw [inf_comm (w.tile.bins.block c)]
  refine (inf_le_inf_right _ (inf_le_inf_left _ (w.bin_le c))).trans
    (w.span_le (here.inf vert) (fun g j => ?_))
  have hj : s.l * (s.drum J i).h + (∑ k, j.d k) + (s.drum J i).band.upper * D < s.e :=
    lt_of_le_of_lt (add_le_add (add_le_add le_rfl j.bound)
      (mul_le_mul_of_nonneg_right ((Band.upper_mono hJ).trans s.slope) hp.le)) h
  have drop : age ⊓ w.vert y a ⊓ w.horiz (y + t.idx g) j.d ≤ w.C g ⊔ mark := by
    have hh := (w.rules g).drop (s.drum J i) y a j.d D (s.drum_le hJ i)
      (fun k => (s.b.up_bounds _ _).1) j.hd
      (fun k => (s.b.up_bounds _ _).2.trans s.few) hp hj
    rw [w.rectangle, ← w.age_succ, ← inf_assoc] at hh
    exact hh.trans (sup_le_sup le_rfl (iSup_le (fun k => w.marked hJ i.succ c D k)))
  have hm : B.Here w.S mark := w.tile.mark_here here
  refine (inf_le_inf_right _ drop).trans ?_
  rw [(apart w.apart_echo).distr (w.cone_here g)
    (hm.mono Finset.subset_union_left) (m.echo_here g)]
  exact sup_le_sup (w.le_V g) inf_le_left

/-- Triangular inclusion for the lower through-depth span,
with strict score gain. -/
lemma triangle_span (hJ : J ≤ s.Ω.band) (i : Fin s.n) (c) :
    w.tile.bins.block c ⊓ w.age J i.succ ⊓ w.span (t.idx c.1) (s.low i) ≤
      w.V ⊔ w.tile.mark (w.age J i.succ) c.1 (Set.Ioi (w.tile.z c)) := by
  refine (w.triangle hJ i c s.small_pos (s.fits_small i)).trans
    (sup_le_sup le_rfl (w.tile.mark_mono (Set.Ici_subset_Ioi.mpr ?_)))
  exact lt_add_of_pos_right _ (mul_pos s.P_pos (sub_pos.mpr s.fine))

/-- Triangular inclusion for the test, with large score gain. -/
lemma triangle_test (hJ : J ≤ s.Ω.band) (i : Fin s.n) (c) {z : ℝ} (hz : z ≤ s.gain) :
    w.tile.bins.block c ⊓ w.age J i.succ ⊓ m.test c.1 ≤
      w.V ⊔ w.tile.mark (w.age J i.succ) c.1 (Set.Ici (w.tile.z c + z)) := by
  refine ((inf_le_inf_left _ (w.test_le _)).trans
    (w.triangle hJ i c s.big_pos (s.fits_big i))).trans ?_
  exact sup_le_sup le_rfl
    (w.tile.mark_mono (Set.Ici_subset_Ici.mpr (add_le_add le_rfl hz)))

end Triangle

/-- Auxiliary label grid. -/
structure Grid (s : Schedule G d) (H : Type*) (J : Band) where
  S : Finset H
  x : ℝ
  pos : 0 < x
  le : x ≤ s.b.W
  size : (S.card : ℝ) * x = s.need
  fine : J.upper * x ≤ harm (J.lower * s.b.W) s.A / 4
  mesh : (d : ℝ) * (J.upper * x) ≤ s.τ

open Filter Topology

omit [AddCommGroup G] [AddCommGroup H] in
private lemma grid [Infinite H] : Nonempty (Grid s H J) := by
  let x (n : ℕ) := s.need / n
  have hx : Tendsto x atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hx' : Tendsto (fun n => J.upper * x n) atTop (𝓝 0) := by
    simpa using hx.const_mul J.upper
  have hx'' : Tendsto (fun n => (d : ℝ) * (J.upper * x n)) atTop (𝓝 0) := by
    simpa using hx'.const_mul (d : ℝ)
  have hh : 0 < harm (J.lower * s.b.W) s.A / 4 :=
    div_pos (harm_pos (mul_pos J.lower_pos s.b.positive) s.A_pos) (by norm_num)
  obtain ⟨n, hn, hle, hf, hm⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((hx.eventually (ge_mem_nhds s.b.positive)).and
      ((hx'.eventually (ge_mem_nhds hh)).and (hx''.eventually (ge_mem_nhds s.τ_pos))))).exists
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq H n
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨⟨S, x n, div_pos s.need_pos hn', hle, ?_, hf, hm⟩⟩
  rw [hS]
  exact mul_div_cancel₀ _ hn'.ne'

variable (r : Grid s H J)

private def pile (y : Y) :=
  ⨆ i : Fin s.n, w.age J i.succ ⊓ w.vert y (fun _ => r.x) ⊓ w.span y (s.high i)

private lemma boundary (hJ : J ≤ s.Ω.band) (g)
    (j : ConeGridIdx (s.full J) (fun _ : Fin d => r.S) (fun _ => r.x) s.l s.e) :
    w.slot j.b ⊓ (w.vert j.g (fun _ => r.x) ⊓ w.horiz (j.g + t.idx g) j.k) ⊓ m.echo g ≤
      w.pile r j.g := by
  obtain ⟨i, hi, hi'⟩ := s.roundup j.b.pos j.sub.2
  have age : w.slot j.b ≤ w.age J i.succ := by
    rw [age_succ]
    exact w.mono ⟨j.sub.1, hi⟩ (s.drum_le hJ i)
  have h : s.l * j.b.h + ∑ a, (j.k a - J.upper * r.x) ≤ s.e :=
    (add_le_add le_rfl (Finset.sum_le_sum (fun a _ => le_max_left _ _))).trans j.bound
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have bound : ∑ a, j.k a ≤ s.high i := by
    rw [s.high_eq]
    linarith only [h, hi', r.mesh]
  rw [← inf_assoc (w.slot _), inf_assoc]
  exact le_iSup_of_le i (inf_le_inf (inf_le_inf age le_rfl) (w.le_span _ j.hk bound g))

private lemma pile_cover (hJ : J ≤ s.Ω.band) :
    w.R J ⊓ w.V ≤ ⨆ y : Fin d → ↥r.S, w.pile r (fun a => y a) := by
  have size : s.b.W + s.A / J.lower ≤ (r.S.card : ℝ) * r.x := by
    rw [r.size]
    exact add_le_add le_rfl
      (div_le_div_of_nonneg_left s.A_pos.le s.Ω.band.lower_pos (Band.lower_anti hJ))
  refine (w.split J hJ).trans (iSup_le (fun g => ?_))
  have h := (w.rules g).grid (s.full J) (fun _ => r.S) (fun _ => r.x)
    (s.full_le hJ) (fun _ => r.pos) (fun _ => r.fine) (fun _ => size)
  simp only [w.rectangle] at h
  refine (inf_le_inf_right _ h).trans ?_
  rw [inf_comm]
  apply (apart w.apart_echo.symm).iSup_le (m.echo_here g)
  · intro j
    exact ((w.slot_here _).mono Finset.subset_union_left).inf
      (((w.vert_here _ _).mono Finset.subset_union_left).inf
        ((w.horiz_here _ _).mono Finset.subset_union_right))
  · intro j
    rw [inf_comm]
    exact le_iSup_of_le (fun a => ⟨j.g a, j.mem a⟩) (w.boundary r hJ g j)

private lemma staircase {L : Type*} [RankLat L] {n : ℕ}
    (x : Fin (n+1) → L) (y : Fin n → L) (hx : Monotone x) (hy : Antitone y) (h0 : x 0 = ⊥) :
    len (⨆ i : Fin n, x i.succ ⊓ y i) ≤
      ∑ i : Fin n, (len (x i.succ ⊓ y i) - len (x i.castSucc ⊓ y i)) := by
  let z (j : Fin (n+1)) := ⨆ i : Fin n, ⨆ _h : i.val < j.val, x i.succ ⊓ y i
  have add (j) (i : Fin n) (h : i.val < j.val) : x i.succ ⊓ y i ≤ z j :=
    le_iSup_of_le i (le_iSup_of_le h le_rfl)
  have step (i : Fin n) :
      len (z i.succ) - len (z i.castSucc) ≤ len (x i.succ ⊓ y i) - len (x i.castSucc ⊓ y i) := by
    have h : z i.succ ≤ z i.castSucc ⊔ x i.succ ⊓ y i := by
      refine iSup_le (fun k => iSup_le (fun hk => ?_))
      rcases lt_or_eq_of_le (show k ≤ i from Nat.le_of_lt_succ hk) with lt | rfl
      · exact (add i.castSucc k lt).trans le_sup_left
      · exact le_sup_right
    have a : x i.castSucc ⊓ y i ≤ z i.castSucc := by
      rcases Nat.eq_zero_or_pos i.val with zero | pos
      · rw [show i.castSucc = 0 from Fin.ext zero, h0, bot_inf_eq]
        exact bot_le
      · let k : Fin n := ⟨_, (Nat.sub_lt pos Nat.one_pos).trans i.isLt⟩
        have lt : k < i := Nat.sub_lt pos Nat.one_pos
        have eq : k.succ = i.castSucc := Fin.ext (Nat.sub_add_cancel pos)
        exact (inf_le_inf (hx eq.ge) (hy lt.le)).trans (add i.castSucc k lt)
    have b := len_mono (le_inf a (inf_le_inf_right _ (hx (Fin.castSucc_lt_succ (i := i)).le)))
    linarith only [len_mono h, b, len_val (z i.castSucc) (x i.succ ⊓ y i)]
  have zero : z 0 = ⊥ := by simp [z]
  have last : (⨆ i : Fin n, x i.succ ⊓ y i) ≤ z (Fin.last n) := iSup_le (fun i => add _ i i.isLt)
  refine (len_mono last).trans (le_trans ?_ (Finset.sum_le_sum (fun i _ => step i)))
  rw [Finset.sum_sub_distrib]
  have h := Fin.sum_univ_succ (fun i => len (z i))
  rw [Fin.sum_univ_castSucc, zero, len_bot] at h
  linarith only [h]

variable [Infinite H]

private lemma len_pile (hJ : J ≤ s.Ω.band) (y) :
    len (w.pile r y) ≤ len (w.R J) * (r.x / s.b.W)^d * (𝔼 i, w.κ (s.high i)) := by
  let a := w.vert y (fun _ => r.x)
  refine (staircase (fun i => w.age J i ⊓ a) (fun i => w.span y (s.high i))
    (fun _ _ h => inf_le_inf_right _ (w.age_mono hJ h))
    (fun _ _ h => w.span_mono y (s.high_anti h))
    (by rw [w.age_zero, bot_inf_eq])).trans_eq ?_
  rw [Finset.mul_expect, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have eq (j) : len (w.age J j ⊓ a ⊓ w.span y (s.high i)) =
      (len (w.R J) * (j.val : ℝ) / s.n) * (r.x / s.b.W)^d * w.κ (s.high i) := by
    rw [((w.age_here J j).inf (w.vert_here _ _)).len_inf (w.span_here _ _) w.apart_work,
      w.len_age_vert hJ _ _ r.pos.le r.le, w.len_age hJ, w.len_span]
  rw [eq, eq, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

private lemma len_grid (hJ : J ≤ s.Ω.band) :
    len (w.R J ⊓ w.V) ≤ len (w.R J) * (s.factor * (𝔼 i, w.κ (s.high i))) := by
  obtain ⟨r⟩ := grid (s := s) (H := H) (J := J)
  let f (y : Fin d → ↥r.S) := w.pile r (fun a => y a)
  have h : w.R J ⊓ w.V ≤ Finset.univ.sup f := by
    refine (w.pile_cover r hJ).trans (iSup_le (fun y => ?_))
    exact Finset.le_sup (f := f) (Finset.mem_univ y)
  refine ((len_mono h).trans (len_sum _ _)).trans
    ((Finset.sum_le_sum (fun y _ => w.len_pile r hJ (fun a => y a))).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    nsmul_eq_mul, Nat.cast_pow, Schedule.factor, ← r.size, mul_div_assoc, mul_pow]
  ring

/-- Precise upper bound on the fraction in the cone, relative to the
lower spans. -/
lemma len_upper (hJ : J ≤ s.Ω.band) :
    len (w.R J ⊓ w.V) ≤ len (w.R J) * ((𝔼 i, w.κ (s.low i)) + s.η) :=
  (w.len_grid hJ).trans
    (mul_le_mul_of_nonneg_left (s.shift w.κ w.κ_bounds) (len_nonneg _))

/-! ## Sheet conditions and charge bound -/

variable {δ : ℝ}

def sheet (hJ : J ≤ s.Ω.band) (hκ : w.κ s.e ≤ len m.X + δ) {amp}
    (hz : 2 * amp ≤ s.gain) :
    Sheet m w.tile w.V (w.R J) amp δ s.η where
  n := s.n
  pos := s.n_pos
  age := w.age J
  age_here := w.age_here J
  mono := w.age_mono hJ
  start := w.age_zero J
  stop := w.age_last J
  len_age := w.len_age hJ
  len_bin := w.len_bin hJ
  k i := w.κ (s.low i)
  width i := (w.κ_mono (s.low_le i)).trans hκ
  span i r := w.span (t.idx r) (s.low i)
  span_here _ _ := w.span_here _ _
  len_span _ _ := w.len_span _ _
  contains i r := (w.test_le r).trans (w.span_mono _ (s.low_lb i))
  tri_span := w.triangle_span hJ
  tri_test i c := w.triangle_test hJ i c hz
  len_upper := w.len_upper hJ

/-- The comparison charge bound and length lower bound, on each
individual subband of the active box. -/
lemma charge (hJ : J ≤ s.Ω.band) (hκ : w.κ s.e ≤ len m.X + δ)
    (tst : Trial m w.tile w.V) (hz : 2 * tst.amp ≤ s.gain)
    (edge_zero : ∀ D ≤ s.Ω, value (w.slot D) tst.Λ = 0) :
    len (w.R J) * len m.X ≤ len (w.R J ⊓ w.V) ∧
    value (w.R J ⊓ w.V) tst.Λ - value (w.R J ⊓ w.V) tst.J ≤
      len (w.R J) * (3 * tst.amp * δ + tst.movement + 2 * (tst.c + tst.b) * s.η) :=
  tst.verify (w.sheet hJ hκ hz) (w.edge hJ edge_zero)

end Board

end OAI.NumberTheory.BSD.C14.Many
