module

public import OAI.NumberTheory.BSD.C14.Many.Move
public import OAI.NumberTheory.BSD.C14.Many.Sum
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsAdd

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C14.Many
open HeckeWeil.AR HeckeWeil.JM ShaFiniteness
open scoped BigOperators

variable {σ K I : Type*} {B : Bank σ}

/-- Slot-wide vertical decomposition. Bins (key, index), with scores. -/
structure Tile (B : Bank σ) (K I : Type*) [Fintype K] [Fintype I] where
  S : Finset (Addr σ)
  bins : Blocks B.L (K × I)
  here (i) : B.Here S (bins.block i)
  z : K × I → ℝ
  center : (𝔼 i, z i) = 0

variable [Fintype K] [Fintype I]

/-- On an age prefix `Y`, the sum of all bins at key `r` with a chosen set of scores. -/
def Tile.mark (t : Tile B K I) (Y : B.L) (r : K) (scores : Set ℝ) : B.L :=
  ⨆ j : {j : I // t.z (r,j) ∈ scores}, t.bins.block (r,j.val) ⊓ Y

/-- Cone geometry within a band `R`. At age index `l`, horizontal spans
at each key contain the test, with a small excess ≤δ. We compare with
`V` on each vertical bin: a rectangle from the span is in `V` modulo
higher-score bins; for a test rectangle we can gain score ≥2A.
Overall length of `V` is very accurately estimated relative to these lower
bounds (excess ≤η, typically much smaller than δ). -/
structure Sheet [Neg K] (m : Move B K) (t : Tile B K I) (V R : B.L)
    (A δ η : ℝ) where
  n : ℕ
  pos : 0 < n
  age : Fin (n+1) → B.L
  age_here (l) : B.Here t.S (age l)
  mono : Monotone age
  start : age 0 = ⊥
  stop : age (Fin.last n) = R
  len_age (l) : len (age l) = len R * (l.val : ℝ) / n
  len_bin (l i) : len (t.bins.block i ⊓ age l) = len (age l) / Fintype.card (K × I)
  k : Fin n → ℝ
  width (l) : k l ≤ len m.X + δ
  span : Fin n → K → B.L
  span_here (l r) : B.Here m.work (span l r)
  len_span (l r) : len (span l r) = k l
  contains (l r) : m.test r ≤ span l r
  tri_span (l : Fin n) (i) : t.bins.block i ⊓ age l.succ ⊓ span l i.1 ≤
    V ⊔ t.mark (age l.succ) i.1 (Set.Ioi (t.z i))
  tri_test (l : Fin n) (i) : t.bins.block i ⊓ age l.succ ⊓ m.test i.1 ≤
    V ⊔ t.mark (age l.succ) i.1 (Set.Ici (t.z i + 2 * A))
  len_upper : len (R ⊓ V) ≤ len R * ((𝔼 l, k l) + η)

/-- A comparison with one active word, and a spare spectator, with
a cone cut `V` (geometry will be assumed in `Sheet`).

Here input scores are already multiplied up. Active cap `a`, penalty
`b`, spare cap `g`, `c` covers active+spare+vertical scores. -/
structure Trial (m : Move B K) (t : Tile B K I) (V : B.L) where
  spare : Finset (Addr σ)
  slot_work : Disjoint t.S m.work
  slot_spare : Disjoint t.S spare
  spare_work : Disjoint spare m.work
  supp_V : B.Here (t.S ∪ m.work) V
  (a b g c : ℝ)
  ha : 0 ≤ a
  hb : 0 < b
  hc : 0 ≤ c
  slack (i) : a + g ≤ t.z i + c
  (active G : K → B.X)
  on_active (r) : B.On (bits m.x) (active r)
  on_G (r) : B.On spare (G r)
  cap_active (r) : InCap (-a) a (active r)
  cap_G (r) : InCap (-g) g (G r)
  mean_active (r) : len (active r) = 0
  mean_G (r) : len (G r) = 0
  (Λ base paint : B.X)
  cap : Λ ≤ anchor c
  cap_paint : InCap (-c) c paint
  to_base : Λ ≤ shift base a
  of_base : base ≤ shift Λ a
  supp : B.On (t.S ∪ (bits m.x ∪ spare)) Λ
  supp_base : B.On (t.S ∪ spare) base
  invariant (k) : B.act (m.g k) Λ = Λ
  paint_rect (i) (u) : t.bins.block i ⊓ cut (cadd (active i.1) (G i.1)) u ≤
    cut paint (t.z i + u)

namespace Tile

variable (t : Tile B K I) {Y U : B.L} {r : K} {scores : Set ℝ}

lemma le_mark (i : K × I) (hi : t.z i ∈ scores) :
    t.bins.block i ⊓ Y ≤ t.mark Y i.1 scores :=
  le_iSup (fun j : {j : I // t.z (i.1,j) ∈ scores} => t.bins.block (i.1,j.val) ⊓ Y) ⟨i.2, hi⟩

lemma mark_le (h : ∀ j, t.z (r,j) ∈ scores → t.bins.block (r,j) ⊓ Y ≤ U) :
    t.mark Y r scores ≤ U :=
  iSup_le (fun j => h j.val j.property)

lemma mark_here (hy : B.Here t.S Y) : B.Here t.S (t.mark Y r scores) :=
  B.here_iSup (fun _ => (t.here _).inf hy)

lemma mark_mono {more : Set ℝ} (h : scores ⊆ more) :
    t.mark Y r scores ≤ t.mark Y r more :=
  t.mark_le (fun j hj => t.le_mark (r,j) (h hj))

lemma mark_inf_le {S W} (hy : B.Here t.S Y) (hd : Disjoint t.S S) (hw : B.Here S W)
    (h : ∀ j, t.z (r,j) ∈ scores → t.bins.block (r,j) ⊓ Y ⊓ W ≤ U) :
    t.mark Y r scores ⊓ W ≤ U := by
  rw [inf_comm]
  refine (apart hd.symm).iSup_le hw (fun _ => (t.here _).inf hy) (fun j => ?_)
  rw [inf_comm]
  exact h j.val j.property

end Tile

namespace Trial
variable {m : Move B K} {t : Tile B K I} {V : B.L} (w : Trial m t V)

def amp := w.a + w.b

lemma amp_pos : 0 < w.amp := add_pos_of_nonneg_of_pos w.ha w.hb

def J := m.turnF (paid m.X w.b w.paint)

private def H (r) := m.turnF (paid m.X w.b (w.active r))

private lemma cap_H (r) : InCap (-w.amp) w.amp (w.H r) :=
  m.cap_turn (cap_paid _ w.hb.le (w.cap_active r))

private lemma on_H (r) : B.On m.work (w.H r) :=
  m.turn_on (on_paid m.here _ ((w.on_active r).mono m.left))

private lemma desk_other : Disjoint (t.S ∪ w.spare) m.work :=
  Finset.disjoint_union_left.mpr ⟨w.slot_work, w.spare_work⟩

private lemma words_slot : Disjoint t.S (m.work ∪ w.spare) :=
  Finset.disjoint_union_right.mpr ⟨w.slot_work, w.slot_spare⟩

private def bench : Bench B.X where
  slot := B.sub t.S
  active := B.sub m.work
  spare := B.sub w.spare
  words := B.sub (m.work ∪ w.spare : Finset (Addr σ))
  rest := B.sub (t.S ∪ w.spare : Finset (Addr σ))
  play := B.sub (t.S ∪ m.work : Finset (Addr σ))
  slot_words := apart w.words_slot
  rest_active := apart w.desk_other
  spare_play := apart (Finset.disjoint_union_right.mpr ⟨w.slot_spare.symm, w.spare_work⟩)
  active_words := B.sub_mono (Finset.coe_subset.mpr Finset.subset_union_left)
  spare_words := B.sub_mono (Finset.coe_subset.mpr Finset.subset_union_right)
  slot_rest := B.sub_mono (Finset.coe_subset.mpr Finset.subset_union_left)
  slot_play := B.sub_mono (Finset.coe_subset.mpr Finset.subset_union_left)
  active_play := B.sub_mono (Finset.coe_subset.mpr Finset.subset_union_right)
  V := V
  Λ := w.Λ
  base := w.base
  J := w.J
  a := w.amp
  g := w.g
  h := w.c + w.b
  a_nonneg := w.amp_pos.le
  h_nonneg := add_nonneg w.hc w.hb.le
  play_V := w.supp_V
  cap := w.cap.trans (anchor_mono (le_add_of_nonneg_right w.hb.le))
  cap_J := (m.cap_turn (cap_paid _ w.hb.le w.cap_paint)).1
  rest_base := w.supp_base
  to_base := w.to_base.trans (monotone_shift _ (le_add_of_nonneg_right w.hb.le))
  of_base := w.of_base.trans (monotone_shift _ (le_add_of_nonneg_right w.hb.le))

private lemma rect_plain (i : K × I) (u v : ℝ) :
    t.bins.block i ⊓ cut (paid m.X w.b (w.active i.1)) u ⊓ cut (w.G i.1) v ≤
      cut (paid m.X w.b w.paint) (t.z i + u + v) := by
  let probe : B.X := dil w.b (indic m.X)
  have sp : Simple probe := (simple_ind _).dil _
  have on : B.On m.desk probe := (Bank.on_indic.mpr m.here).dil _
  obtain ⟨lev, hlev⟩ := sp.levels
  rw [inf_right_comm, paid, cut_shift, paid, cut_shift,
    cadd_comm _ probe, hlev.cut_cadd]
  have here := ((t.here i).mono (Finset.subset_union_left (s₂ := w.spare))).inf
    ((w.on_G i.1 v).mono Finset.subset_union_right)
  refine (apart (w.desk_other.mono_right m.in_work)).iSup_le here
    (fun _ => (on _).inf (((w.on_active _) _).mono m.left)) (fun j => ?_)
  let r := (u - -w.b) - lev j
  have h : t.bins.block i ⊓ (cut (w.active i.1) r ⊓ cut (w.G i.1) v) ≤ cut w.paint (t.z i + (r + v)) :=
    le_trans (inf_le_inf_left _ (inf_le_cut_cadd ..)) (w.paint_rect i (r+v))
  rw [show t.z i + u + v - -w.b = (t.z i + (r + v)) + lev j by unfold r; ring]
  refine le_trans (le_inf (le_trans ?_ h) ?_) (inf_le_cut_cadd ..)
  · exact le_inf (inf_le_left.trans inf_le_left)
      (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right))
  · exact inf_le_right.trans inf_le_left

private lemma rect_one {Y : B.L} (i : K × I) {z : ℝ} (hz : z ≤ t.z i) (u v : ℝ) :
    (t.bins.block i ⊓ Y) ⊓ (cut (w.H i.1) u ⊓ cut (w.G i.1) v) ≤
      cut w.J (z + u + v) := by
  refine le_trans (inf_le_inf_right _ inf_le_left) (le_trans ?_
    (antitone_cut w.J (add_le_add_left (add_le_add_left hz u) v)))
  rw [H, J, m.cut_turn, m.cut_turn]
  have h := m.turn_mono (w.rect_plain i u v)
  rw [m.turn_inf, m.turn_inf, inf_assoc, m.turn_fixed (t.here i) w.slot_work,
    m.turn_fixed (w.on_G _ v) w.spare_work] at h
  exact h

private lemma word_rect (r) (u v : ℝ) :
    B.Here (m.work ∪ w.spare) (cut (w.H r) u ⊓ cut (w.G r) v) :=
  ((w.on_H r u).mono Finset.subset_union_left).inf ((w.on_G r v).mono Finset.subset_union_right)

private lemma rect_mark {Y} (hy : B.Here t.S Y) (r : K) {scores : Set ℝ} {z : ℝ}
    (hz : scores ⊆ Set.Ici z) (u v : ℝ) :
    t.mark Y r scores ⊓ (cut (w.H r) u ⊓ cut (w.G r) v) ≤ cut w.J (z + u + v) :=
  t.mark_inf_le hy w.words_slot (w.word_rect r u v) (fun j hj => w.rect_one (r,j) (hz hj) u v)

variable [Neg K]

def movement :=
  𝔼 r, d1 (B.act (m.g (-r)) (paid m.X w.b (w.active r))) (paid m.X w.b (w.active r))

private lemma lower [Nonempty I] :
    -w.movement ≤ 𝔼 i : K × I, value (m.test i.1) (w.H i.1) := by
  rw [movement, ← Finset.expect_neg_distrib, ← Finset.univ_product_univ, Finset.expect_product]
  apply Finset.expect_le_expect
  intro r _
  dsimp only
  rw [Fintype.expect_const]
  exact m.lower w.hb.le (w.on_active r) (w.mean_active r) r

private lemma sample {d c} (hd : B.Here t.S d) (hc : B.Here t.S c) (r) (u) :
    len (c ⊓ (d ⊔ cut w.Λ u) ⊓ m.test r) = len (c ⊓ (d ⊔ cut w.Λ u)) * len (m.test r) := by
  let supp := ((hd.mono Finset.subset_union_left).sup (w.supp u))
  apply m.sample ((hc.mono Finset.subset_union_left).inf supp)
  · exact Finset.disjoint_union_left.mpr ⟨w.slot_work.mono_right m.rest,
      Finset.disjoint_union_left.mpr ⟨m.clean.mono_left m.left, w.spare_work.mono_right m.rest⟩⟩
  · have sub := m.right.trans m.in_work
    exact Finset.disjoint_union_left.mpr ⟨w.slot_work.mono_right sub,
      Finset.disjoint_union_left.mpr ⟨disjoint_bits.mpr m.xu, w.spare_work.mono_right sub⟩⟩
  · intro k
    rw [map_inf, map_sup, m.gate_fixed hc w.slot_work k,
      m.gate_fixed hd w.slot_work k, ← B.cut_act, w.invariant]

variable {R : B.L} {δ η : ℝ} (s : Sheet m t V R w.amp δ η)

private def row (l : Fin s.n) (r : K) : TestRow w.bench where
  B := s.span l r
  I := m.test r
  test_span := s.contains l r
  active_B := s.span_here l r
  active_I := m.test_here r
  H := w.H r
  G := w.G r
  active_H := w.on_H r
  cap_H := w.cap_H r
  spare_G := w.on_G r
  cap_G := w.cap_G r
  mean_G := w.mean_G r
  sample hd hc := w.sample hd hc r

private lemma cells (l : Fin s.n) (i : K × I) {d} (hd : B.Here t.S d)
    (hi : ∀ j, t.z i < t.z j → t.bins.block j ⊓ s.age l.succ ≤ d) :
    Nonempty (Cell (w.row s l i.1) (t.z i) d (d ⊔ t.bins.block i ⊓ s.age l.succ)) := by
  let bin := t.bins.block i ⊓ s.age l.succ
  let prior := t.mark (s.age l.succ) i.1 (Set.Ioi (t.z i))
  let high := t.mark (s.age l.succ) i.1 (Set.Ici (t.z i + 2 * w.amp))
  let Q := bin ⊔ prior
  have prior_le : prior ≤ d := t.mark_le (fun j hj => hi _ hj)
  have high_le : high ≤ d := le_trans (t.mark_mono (Set.Ici_subset_Ioi.mpr
    (by linarith only [w.amp_pos]))) prior_le
  have here_bin : B.Here t.S bin := (t.here i).inf (s.age_here _)
  have here_prior : B.Here t.S prior := t.mark_here (s.age_here _)
  refine ⟨⟨Q, high, ?_, high_le, hd, here_bin.sup here_prior, t.mark_here (s.age_here _),
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · change d ⊔ bin = d ⊔ (bin ⊔ prior)
    rw [sup_comm bin, ← sup_assoc, sup_eq_left.mpr prior_le]
  · change (bin ⊔ prior) ⊓ s.span l i.1 ≤ V ⊔ d ⊓ Q
    rw [(apart w.slot_work).distr here_bin here_prior (s.span_here _ _)]
    have h : prior ≤ d ⊓ Q := le_inf prior_le le_sup_right
    exact sup_le ((s.tri_span l i).trans (sup_le_sup le_rfl h))
      ((inf_le_left.trans h).trans le_sup_right)
  · change (bin ⊔ prior) ⊓ m.test i.1 ≤ V ⊔ high
    rw [(apart w.slot_work).distr here_bin here_prior (m.test_here _)]
    refine sup_le (s.tri_test l i) (t.mark_inf_le (s.age_here _) w.slot_work (m.test_here _)
      (fun j hj => ?_))
    exact (s.tri_test l (i.1,j)).trans (sup_le_sup le_rfl
      (t.mark_mono (Set.Ici_subset_Ici.mpr (add_le_add_left (le_of_lt hj) _))))
  · change (w.a + w.b) + w.g ≤ t.z i + (w.c + w.b)
    linarith only [w.slack i]
  · intro u v
    change (bin ⊔ prior) ⊓ cut (w.H i.1) u ⊓ cut (w.G i.1) v ≤ _
    rw [inf_assoc, (apart w.words_slot).distr here_bin here_prior (w.word_rect _ _ _)]
    exact sup_le (w.rect_one i le_rfl u v) (w.rect_mark (s.age_here _) _ Set.Ioi_subset_Ici_self u v)
  · intro v
    have h := w.rect_mark (s.age_here l.succ) i.1 (z := t.z i + 2 * w.amp) le_rfl (-w.amp) v
    rw [(w.cap_H _).cut_top le_rfl, top_inf_eq,
      show t.z i + 2 * w.amp + -w.amp = t.z i + w.amp by ring] at h
    exact h

variable [Nonempty I] (edge : ∀ l, value (s.age l) w.Λ = 0)

include edge in
private def page : Page w.bench (K × I) s.k (len m.X) w.movement R where
  bins := t.bins
  slot_bins := t.here
  z := t.z
  z_center := t.center
  age := s.age
  mono := s.mono
  start := s.start
  stop := s.stop
  len_age := s.len_age
  slot_age := s.age_here
  len_bin := s.len_bin
  edge := edge
  row l i := w.row s l i.1
  size _ _ := s.len_span _ _
  test _ _ := m.len_test _
  test_lower _ := w.lower
  cells := w.cells s

include edge in
/-- Pointwise length and charge estimates. -/
theorem verify [Nonempty K] :
    len R * len m.X ≤ len (R ⊓ V) ∧
    value (R ⊓ V) w.Λ - value (R ⊓ V) w.J ≤
      len R * (3 * w.amp * δ + w.movement + 2 * (w.c + w.b) * η) := by
  let p := w.page s edge
  have : NeZero s.n := ⟨s.pos.ne'⟩
  refine ⟨p.floor_rank, (p.bound s.width).trans ?_⟩
  have h : len (R ⊓ V) - len R * (𝔼 l, s.k l) ≤ len R * η := by
    linarith only [s.len_upper]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h
    (mul_nonneg (by norm_num) w.bench.h_nonneg))).trans_eq ?_
  change len R * (3 * w.amp * δ + w.movement) + 2 * (w.c + w.b) * (len R * η) = _
  ring

end Trial

end OAI.NumberTheory.BSD.C14.Many
