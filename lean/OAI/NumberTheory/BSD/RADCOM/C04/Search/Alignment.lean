module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Slit
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Discrete
import OAI.NumberTheory.HeckeWeil.Money

/-!
Placing the demanded steps of a book on a single partition, with tracking and
score properties.

Use the tree of windows; probes (and markers at the root) go in the foyer at their
node, before all descendant intervals. Within a node the probes go in position
order. This proves alignment, hence also a single common tracking partition as
required. The ranks and solid/dark conditions follow by local window geometry.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search.Layout
open OAI.NumberTheory.HeckeWeil.AR

variable {g n k : ℕ} {L : Type 1} [RankLat L]
  (p : Layout g n k L) (r : Frame g n k) {i : Axis g}

lemma marker_before {b c} (lt : b < c) :
    (p.marker r b).roof ≤ (p.marker r c).base :=
  (p.marker_roof r b (Finset.Iio_subset_Iio lt.le) (Finset.mem_Iio.mpr lt)).trans
    (p.marker_floor r c)

lemma marker_apart {b c} (ne : b ≠ c) :
    (p.marker r b).step.Apart (p.marker r c).step :=
  Or.imp (p.marker_before r) (p.marker_before r) (lt_or_gt_of_ne ne)

lemma marker_foyer (b) :
    (p.marker r b).step.Inside (p.foyer r 0 (.start g)) := by
  constructor
  · refine le_trans ?_ (p.marker_floor r b)
    exact le_sup_of_le_right (Window.le_view ..)
  · refine (p.marker_roof r b (Finset.subset_univ _) (Finset.mem_univ b)).trans ?_
    exact sup_le_sup le_rfl (Window.view_mono _ (p.pad_dock ..))

variable {p r} {D : Demand g n k}

lemma probe_before (p : Layout g n k L) (fit : D.Fits r)
    {q q' : Pos n k i} {a a'}
    (d : D i q a) (d' : D i q' a')
    (lt : q < q') (eq : q.hist = q'.hist) (y y') :
    (p.probe r i q a y).roof ≤ (p.probe r i q' a' y').base := by
  rw [fit.first d d' lt]
  refine (p.probe_extra_roof _ _ _ _ (Pos.before_subset lt eq) (Pos.token_before lt eq)).trans ?_
  rw [eq]
  exact p.probe_base ..

namespace Setup

variable (h : p.Setup r) (fit : D.Fits r)

section Fit
include h fit
variable {q : Pos n k i} {a}

lemma probe_front (d : D i q a) (y) :
    (p.probe r i q a y).roof ≤
      p.baseline r i q.hist ⊔ (p.win r q.hist).view (p.hub r i) := by
  have sub := Frame.keep_before (fit.le d)
  rcases fit.role d with rfl|rfl
  · exact le_sup_of_le_left (p.probe_extra_roof _ _ _ _ sub (Frame.keep_token (fit.le d)))
  · rw [probe, Atlas.onLabel_lab]
    exact (p.slit_roof _ _ _ _ _ bot_le (h.patch_hub ..) _).trans
      (sup_le_sup (p.pile_mono _ _ _ sub) le_rfl)

lemma probe_foyer (d : D i q a) (y) :
    (p.probe r i q a y).step.Inside (p.foyer r i q.hist) :=
  ⟨(p.base_pile ..).trans (p.probe_base ..),
   (h.probe_front fit d y).trans (sup_le_sup le_rfl
    (Window.view_mono _ (p.hub_dock ..)))⟩

lemma probe_marker (d : D i q a) (y b) :
    (p.probe r i q a y).step.Apart (p.marker r b).step := by
  by_cases z : i = 0
  · subst i
    left
    refine (h.probe_front fit d y).trans ?_
    rw [← Hist.start_eq q.hist]
    exact le_trans (sup_le_sup le_rfl (Window.view_mono _ (p.hub_pad ..))) (p.marker_floor ..)
  · exact ((h.cross z _ _).left (h.probe_foyer fit d y)).right (p.marker_foyer ..)

lemma probe_pair (d : D i q a) {i' q' a'} (d' : D i' q' a')
    (ne : (⟨i,q⟩ : Addrs g n k) ≠ ⟨i',q'⟩) (y y') :
    (p.probe r i q a y).step.Apart (p.probe r i' q' a' y').step := by
  have f := h.probe_foyer fit d y
  have f' := h.probe_foyer fit d' y'
  by_cases eq : i = i'
  · subst i'
    by_cases e : q.hist = q'.hist
    · rcases lt_or_gt_of_ne (show q ≠ q' from ne ∘ congrArg _) with lt|gt
      · exact .inl (p.probe_before fit d d' lt e ..)
      · exact .inr (p.probe_before fit d' d gt e.symm ..)
    · exact ((h.apart_foyer i e).left f).right f'
  · exact ((h.cross eq _ _).left f).right f'

lemma align : p.book.Align r D (p.peak r) where
  central x := ⟨Window.valid _, h.roof_peak le_rfl x (Nat.zero_lt_succ _)⟩
  marker b := ⟨Window.valid _, (p.marker_foyer r b).2.trans (h.foyer_peak ..)⟩
  probe d y := ⟨Window.valid _, (h.probe_foyer fit d y).2.trans (h.foyer_peak ..)⟩
  cc ne := h.apart_win le_rfl ne
  mm ne := p.marker_apart r ne
  mc b x := (h.cross_full _ _ x).left (p.marker_foyer r b)
  pc d y x := (h.cross_full _ _ x).left (h.probe_foyer fit d y)
  pm d := h.probe_marker fit d
  pp d d' ne y y' _ := h.probe_pair fit d d' ne y y'
  within _ _ _ ne := p.probe_apart _ _ _ _ ne

lemma probe_rank (d : D i q a) (y) :
    (p.probe r i q a y).step.rank =
      p.margin i * (p.patch i q.hist q.token).amount := by
  rcases fit.role d with rfl|rfl
  · exact (h.probe_no ..).rank
  · exact (h.probe_yes ..).rank

lemma power (d : D i q a) :
    beta n k p.j ^ 2 * (p.sensor r i q a).energy = 2 * p.intel i q := by
  change _ * (∑ y : Tail k i, faceCredit i q.hist y ^ 2 * (p.probe r i q a y).step.rank) = _
  simp_rw [h.probe_rank fit d]
  rw [← Finset.sum_mul, mul_left_comm, ← mul_assoc (beta .. ^ 2), h.beta_margin]
  unfold intel tailSum
  ring

end Fit

include h

lemma central_rank (x : Cells g k) :
    (p.book.central r x).rank = p.ρ (g+1) :=
  (h.pane le_rfl x).rank

lemma signal (b) :
    (1/2)^2 * (p.marker r b).step.rank ∈ Set.Icc (T g n ^ (-0.3:ℝ)) 1 := by
  constructor
  · rw [(h.visit_marker b).rank]
    exact h.marker_lower b
  · have le : (p.marker r b).step.rank ≤ 1 :=
      (sub_le_self _ (len_nonneg _)).trans ((len_le_total _).trans_eq h.one)
    linarith only [le]

open OAI.NumberTheory.ShaFiniteness
variable [FlagTheory.{1}] {f : Target g n L} (law : ShapeLaw p.A p.j f)
include law

lemma yes (i q m) : (p.sensor r i q (r.lab i)).Solid (f r.lab r.bin m) :=
  fun y => (h.probe_yes i q y).solid law m (fun _ ht low =>
    h.score_core (h.patch_core ..) ht.1 low m)

lemma no (i q m) : (p.sensor r i q (r.extra i q)).Dark (f r.lab r.bin m) :=
  fun y => h.dark_pile (i := i) (x := q.hist) law Finset.univ
    _ (Window.valid _) ((p.base_pile ..).trans (p.probe_base ..))
    (p.probe_extra_roof _ _ _ y (Finset.subset_univ _) (Finset.mem_univ _)) m

lemma lit (b) (on : r.bin ≤ b) (m) :
    (p.marker r b).step.Solid (f r.lab r.bin m) (1/2) :=
  (h.visit_marker b).solid law m (fun _ ht low => h.score_marker b on ht.1 low m)

lemma dim (b) (off : ¬ r.bin ≤ b) (m) :
    (p.marker r b).step.Dark (f r.lab r.bin m) :=
  (h.visit_marker b).dark h law m (fun _ mem band =>
    off ((h.mark_band mem.1.2 r.bin m).mp band))

include fit

lemma run : ∃ t, p.book.Run p.j f r D t := by
  have align := h.align fit
  have guard := h.seal_peak law
  obtain ⟨t,tracks,cells,marks,probes⟩ := align.pack fit guard
  exact ⟨t, {
    tracks := tracks
    central := cells
    inj := align.inj (fun x => by rw [h.central_rank]; exact h.ρ_pos _)
    solid := h.solid law
    probes := fun d =>
      ⟨fun _ => face_credit_mem .., probes d, fun ne _ => align.within d ne⟩
    apart := fun d d' => align.pp d d'
    power := fun d => h.power fit d
    yes := fun _ eq => eq.symm ▸ h.yes law _ _
    same := fun d _ m m' => align.same guard d (Set.mem_range_self m) (Set.mem_range_self m')
    no := fun _ eq => eq.symm ▸ h.no law _ _
    markers := marks
    separate := fun d => align.pm d
    signal := h.signal
    lit := h.lit law
    dim := h.dim law }⟩

end Setup
end OAI.NumberTheory.BSD.RADCOM.Find.Search.Layout

/-! ### Credit moments

We use power 2 for probe information, and power 1 (later on) for the tax. -/

namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

variable {g k : ℕ}
open scoped BigOperators

namespace Fine

variable (h : Fine g k)
include h

lemma credit_moment (ι : Type*) [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : 0 < r) :
    (r.factorial : ℝ) / (Fintype.card ι + r).factorial -
        r * Fintype.card ι / k - 2 * (g+1:ℝ) * η k * r ≤
      𝔼 x : ι → Fin k, credit g x ^ r := by
  have : NeZero k := ⟨h.kpos.ne'⟩
  refine le_trans (sub_le_sub_right (discrete_lower ι r k hr h.kpos) _) ?_
  rw [sub_le_comm, ← Finset.expect_sub_distrib]
  refine le_trans ?_ (Fintype.expect_const (ι := ι → Fin k) _).le
  apply Finset.expect_le_expect; intro x _
  -- as in Seek.Discrete.pow_bound
  refine (le_abs_self _).trans ((abs_pow_sub_pow_le ..).trans ?_)
  refine (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) ?_)).trans ?_
  · refine max_le ?_ ?_
    · rw [abs_of_nonneg (le_max_right _ 0)]
      exact max_le (sub_le_self _ (by positivity)) zero_le_one
    · rw [abs_of_nonneg (credit_mem g x).1]
      exact (credit_mem g x).2
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [credit]
    refine (abs_max_sub_max_le_abs ..).trans ?_
    rw [sub_sub_sub_cancel_right, sub_sub_cancel, abs_of_nonneg (by have := h.ηpos; positivity)]

lemma credit_scaled (ι : Type*) [Fintype ι] [DecidableEq ι] {r : ℕ}
    (hr : 0 < r) (hr' : r ≤ 2) (dim : Fintype.card ι + r = g + 2) :
    r.factorial * (1 - δ k 0.95) ≤
      ((g+2).factorial : ℝ) * (𝔼 x : ι → Fin k, credit g x ^ r) := by
  have m := h.credit_moment ι hr
  rw [dim] at m
  refine le_trans ?_ (mul_le_mul_of_nonneg_left m (by positivity))
  rw [sub_sub, mul_sub, mul_one, mul_sub, mul_div_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero _)]
  apply sub_le_sub_left
  money only [h.big, h.fact, h.axes, dim, hr', Nat.factorial_pos r]

lemma credit_full :
    1 - δ k 0.95 ≤ (g+2).factorial * (𝔼 x : Cells g k, credit g x) := by
  have c := h.credit_scaled (Axis g) (show 0 < 1 from Nat.zero_lt_one) (by decide)
    (by unfold Axis; rw [Fintype.card_fin])
  simpa using c

lemma credit_face (i : Axis g) :
    1 - δ k 0.95 ≤
      ((g+2).factorial / (2 : ℝ)) * ∑ x : Hist k i.val, Layout.tailSum i x := by
  have c := h.credit_scaled (Face i) (show 0 < 2 by decide) le_rfl (by rw [Face.card])
  have eq : (𝔼 z : Face i → Fin k, credit g z ^ 2) =
      ∑ x : Hist k i.val, Layout.tailSum i x := by
    unfold Layout.tailSum
    let e : (Hist k i.val × Tail k i) ≃ (Face i → Fin k) :=
      (Equiv.sumArrowEquivProdArrow ..).symm
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ,
      Fintype.card_fun, Face.card, Fintype.card_fin, Nat.cast_pow,
      ← e.sum_comp, Fintype.sum_prod_type, div_eq_inv_mul, ← Finset.mul_sum,
      η, one_div, inv_pow]
    rfl
  rw [eq, show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial]] at c
  linarith only [c]

lemma credit_slack :
    1 - δ k 0.9 ≤ (1-η k)^2 * (1 - δ k 0.95) * (1 - 2*η k) := by
  have dpos : 0 ≤ δ k 0.95 := by money only [h.big]
  have square : 1 - 2*η k ≤ (1-η k)^2 := by nlinarith only [sq_nonneg (η k)]
  have e₁ : 0 ≤ 1 - δ k 0.95 := by money only [h.big]
  have e₂ : 0 ≤ 1 - 2*η k := by money only [h.big]
  calc
    _ ≤ 1 - 4*η k - δ k 0.95 := by money only [h.big]
    _ ≤ (1 - 4*η k) * (1 - δ k 0.95) := by
      linarith only [mul_nonneg h.ηpos.le dpos]
    _ ≤ _ := by
      rw [mul_right_comm ((1 - η k)^2)]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_right square e₂)) e₁
      linarith only [sq_nonneg (η k)]

end Fine

variable {n : ℕ} {L : Type 1}

lemma sum_desk {i : Axis g} (f : Pos n k i → ℝ) (b : Fin k) :
    ∑ d, f (.atDesk b d) = ∑ x, ∑ s, f (.mk i b x s) := by
  let e : (Hist k i.val × Serial n) ≃ Desk n k i :=
    (Equiv.prodCongr toLex (.refl _)).trans toLex
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

namespace Layout.Valid
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable [RankLat L] {p : Layout g n k L} (h : p.Valid)
include h

lemma intel_lower (i b) :
    (1 - δ k 0.9) * η k * K n p.j i ≤ ∑ d, p.intel i (.atDesk b d) := by
  have kp := (K_pos h.pos p.j i).le
  have pos : 0 ≤ 1 - 2 * η k := by money only [h.big]
  calc
    _ ≤ ((1-η k)^2 * (1 - δ k 0.95) * (1 - 2*η k)) * η k * K n p.j i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.credit_slack h.ηpos.le) kp
    _ ≤ ((1-η k)^2 * (((g+2).factorial / (2:ℝ)) * ∑ x : Hist k i.val, tailSum i x) *
        (1 - 2*η k)) * η k * K n p.j i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (h.credit_face i) (sq_nonneg _)) pos) h.ηpos.le) kp
    _ = ∑ x : Hist k i.val, p.coeff i * tailSum i x * ((1-2*η k) * η k) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, coeff]
        ring
    _ ≤ _ := by
        rw [sum_desk]
        apply Finset.sum_le_sum; intro x _
        change _ ≤ ∑ s, p.coeff i * tailSum i x * (p.patch i x (b,s)).amount
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h.serial_lo ..)
          (mul_nonneg (h.coeff_nn i) (h.tailSum_nn ..))

theorem book_ok [FlagTheory.{1}] {f : Target g n L}
    (law : ShapeLaw p.A p.j f) : p.book.Ok p.j f where
  toLocal := p.book_local
  upper := h.intel_upper
  lower := h.intel_lower
  runs v fit := (h.setup v).run fit law

end Layout.Valid
end OAI.NumberTheory.BSD.RADCOM.Find.Search
