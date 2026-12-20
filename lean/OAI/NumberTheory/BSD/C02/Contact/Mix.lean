module
public import OAI.NumberTheory.BSD.C02.Contact.Issue
public import OAI.NumberTheory.BSD.C02.Contact.Mesh
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Switch comparison, padding, and sums

Two costs for a switch: the ordinary benchmark uses a center tag only,
while `blend` tags at all sites. In the latter case the volume is larger,
but not by much (the difference is bounded by a constant times the
radius).

Padding can be compared by collapsing to one site. As long as the pad
lies low enough this gives a particularly strong bound for appending it.

Row sums by proportions: the ordinary volume is at most the weighted
sum plus an error controlled by radius times binary entropy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Contact

open HeckeWeil Prism T
open scoped Classical

open Real

variable {A B D : Slot} {x y z : Card A D} {R : Room}

section Switch

private lemma lamps_roll {t : Spot} [DecidableEq Site] {a : Site} :
    a ∈ (roll t x).lamps (roll t y) (insert 0 {cloud 1 t}) ↔
      a = cloud 1 0 ∨ a = cloud 1 t := by
  rw [Feature.lamps, Set.mem_union, Set.mem_union, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton, ← cloud_zero]
  exact or_iff_right_of_imp (fun h => h.elim roll_support roll_support)

private lemma mux_rel {t : Spot} {a : Site} {i j : (x.C ⊕ y.C) × D} :
    let f := Equiv.sumProdDistrib x.C y.C D
    (((roll t x).mux (roll t y) {cloud 1 t}).v.rel a (f i) (f j)) ↔
      (roll t (x.switch y)).v.rel a i j ∧ (a = cloud 1 t → Sum.isRight i.1 = Sum.isRight j.1) := by
  let : DecidableEq Site := fun _ _ => Classical.propDecidable _
  rcases i with ⟨i|i,d⟩ <;> rcases j with ⟨j|j,d'⟩
  case inl.inl =>
    exact Feature.left_panel.trans
      ((and_congr (imp_congr_right fun _ => Sum.inl.injEq _ _ |>.to_iff.symm) Iff.rfl).trans
        (and_iff_left (fun _ => rfl)).symm)
  case inr.inr =>
    exact Feature.right_panel.trans
      ((and_congr (imp_congr_right fun _ => Sum.inr.injEq _ _ |>.to_iff.symm) Iff.rfl).trans
        (and_iff_left (fun _ => rfl)).symm)
  all_goals
    constructor
    · intro h
      exact ⟨⟨fun e => (h (lamps_roll.mpr (.inl e))).elim, fun e => (h (lamps_roll.mpr (.inr e))).elim⟩,
        fun e => (h (lamps_roll.mpr (.inr e))).elim⟩
    · rintro ⟨⟨h,_⟩,k⟩ ha
      rcases lamps_roll.mp ha with e|e
      · cases h e
      · cases k e

lemma switch_book (R : Room) (hx : Regular x) (hy : Regular y) :
    vol R (x.switch y) ≤ (issue R x hx).blend (issue R y hy) ∧
    (issue R x hx).blend (issue R y hy) ≤ vol R (x.switch y) + 11 * R.h := by
  have e := lot R hx
  have f := lot R hy
  have ht : ∀ a ∈ ({cloud 1 R.t} : Finset Site), ‖a‖ ≤ R.h := by simp [cloud_norm, Room.h]
  obtain ⟨le,ge⟩ := Feature.blend_mux (P := R.p) R.nn e f .fair ht
  have g := (e.mux f R.nn ht).toStock
  have sr := hx.mono (Card.le_switch_left x y)
  have s := (lot R sr).toStock
  rw [← issue_vol R sr]
  simp only [issue, Ticket.vol_of, Ticket.blend_of]
  constructor
  · refine (Feature.book_mono s g .fair ?_).trans le
    exact Bell.select (Equiv.sumProdDistrib x.C y.C D) (fun _ _ _ h => (mux_rel.mp h).1)
      (fun _ _ _ => (Equiv.surjective ..))
      (by rintro ⟨i|i,d⟩ <;> rfl)
      (by rintro ⟨i|i,d⟩ _ <;> exact le_rfl)
  · have h := relay (F := roll R.t (x.switch y))
      (G := (roll R.t x).mux (roll R.t y) {cloud 1 R.t}) (P := R.p)
      (cloud 1 0) (cloud 1 R.t) (Equiv.sumProdDistrib x.C y.C D)
      (fun i => Sum.isRight i.1)
      (fun _ _ h => congrArg _ (h.1 rfl))
      (fun _ _ _ h k => mux_rel.mpr ⟨h,k⟩)
      (by rintro ⟨i|i,d⟩ <;> rfl)
      (by rintro ⟨i|i,d⟩ <;> rfl)
    rw [cloud_zero, dist_zero_left, cloud_norm, ← show R.h = ‖R.t‖ by rfl,
      Fintype.card_bool, Nat.cast_ofNat, ← Bell.bell_shift] at h
    have k := Feature.book_mono g (s.shift _) .fair h
    rw [Feature.book_shift s .fair] at k
    cash only [ge, k, R.nn, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end Switch

section Padding

lemma roll_move (p : Price Site cold) (x : Card A D) (a b : Spot) :
    bell p (roll b x) ≤ bell p (roll a x) *
      Bell.cash (dist (cloud 1 a) (cloud 1 b) * log (size D)) :=
  relay _ _ (Equiv.refl _) Prod.snd (fun _ _ h => h.2 rfl)
    (fun _ _ _ h k => ⟨h.1,k⟩) (fun _ => rfl) (fun _ => rfl)

lemma issue_low (R : Room) (hx : Regular x) (hy : Regular y)
    (low : ∀ i j, x.score i ≤ y.score j) :
    issue R x hx ≤ (issue R y hy).shift (2 * R.h * log (size D)) := by
  have mid : bell R.p (roll 0 x) ≤ bell R.p (roll 0 y) :=
    atom_le (cloud 1 0) hy (fun _ _ h => Prod.ext (h.1 rfl) (h.2 rfl))
      (fun _ _ _ h => ⟨fun e => congrArg Prod.fst (h e), fun e => congrArg Prod.snd (h e)⟩)
      (fun _ _ => low _ _)
  have h := (roll_move R.p x 0 R.t).trans (mul_le_mul' (mid.trans (roll_move R.p y R.t 0)) le_rfl)
  rw [cloud_zero, dist_zero_left, dist_zero_right, cloud_norm, mul_assoc, ← Bell.cash_add] at h
  rw [two_mul, add_mul]
  exact h

lemma le_by_column
    (h : ∀ i, ∃ v : y.C → ℚ,
      (∀ k, ∑ j, y.coef k j * v j = x.coef k i) ∧
      (∀ j, v j ≠ 0 → x.score i ≤ y.score j)) : x ≤ y := by
  choose v hv hs using h
  exact ⟨Matrix.of fun j i => v i j, Matrix.ext fun k i => hv i k, fun a b => hs b a⟩

lemma le_padded {s : ℝ}
    (h : ∀ i, -s < x.score i → ∃ j, (∀ k, y.coef k j = x.coef k i) ∧ x.score i ≤ y.score j) :
    x ≤ y.switch ((Card.origin A D).shift (-s)) := by
  let z := (Card.origin A D).shift (-s)
  change x ≤ y.switch z
  refine le_by_column (fun i => ?_)
  rcases le_or_gt (x.score i) (-s) with e | e
  · obtain ⟨M,m⟩ := (Card.full_origin A D).shift (-s) x.C x.coef
    refine ⟨Sum.elim 0 (fun j => M j i), ?_, ?_⟩
    · intro k
      change ∑ j : y.C ⊕ z.C, _ = _
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      exact congrFun (congrFun m k) i
    · rintro (j|j) hj
      · exact (hj rfl).elim
      · exact e.trans_eq (zero_add _).symm
  · obtain ⟨j,hj,sj⟩ := h i e
    let l : (y.switch z).C := Sum.inl j
    exact ⟨fun a => bit _ a l, fun k => by simp [bit]; exact hj k,
      fun a ha => by rw [show a = l by simpa [bit] using ha]; exact sj⟩

def padCost (h s : ℝ) (D : Slot) : ℝ :=
  36 * h * exp (-(s - 2 * h * log (size D)) / (12 * h))

lemma vol_le_pad (hr : 0 < R.h)
    (hx : Regular x) (hz : Regular z) (nn : ∀ i, 0 ≤ z.score i) (h : z ≤ y)
    (s : ℝ)
    (hit : ∀ i, -s < x.score i → ∃ j, (∀ k, y.coef k j = x.coef k i) ∧ x.score i ≤ y.score j) :
    vol R x ≤ vol R y + padCost R.h s D := by
  have hy := hz.mono h
  have ho := Regular.of_full (Card.full_origin A D)
  have hos : Regular ((Card.origin A D).shift (-s)) := ho
  have lo := issue_low R ho hz (fun _ j => nn j)
  refine (vol_mono R hx (le_padded hit)).trans ((switch_book R hy hos).1.trans ?_)
  rw [← issue_vol R hy, issue_shift R ho, padCost]
  refine le_trans (Ticket.blend_mono le_rfl ?_) (Ticket.blend_pad _ hr _)
  refine (Ticket.shift_mono lo le_rfl).trans ?_
  rw [Ticket.shift_shift]
  exact Ticket.shift_mono (issue_mono R h) (by ring_nf; exact le_rfl)

end Padding

/-- Volume on comparison tensors with the room parameters. -/
def price (R : Room) (x : CT A D) : ℝ := vol R x.toCard

lemma pass_price (R : Room) (x : CT A D) : (pass R x).vol = price R x :=
  pass_vol ..

lemma price_mono (R : Room) {x y : CT A D} (h : x ≤ y) : price R x ≤ price R y :=
  vol_mono_ct R h

lemma price_reix (R : Room) (x : CT A D) {E : Slot} (a : A ≃ B) (d : D ≃ E) :
    price R (x.reix a d) = price R x :=
  vol_reix ..

lemma price_prod (R : Room) (x : CT A D) {E : Slot} (y : CT B E) :
    price R (x.prod y) = price R x + price R y :=
  vol_prod ..

lemma price_reps (R : Room) (x : CT A D) (B : Slot) : price R (x.reps B) = price R x :=
  vol_reps ..

lemma price_book (R : Room) (x : CT A D) :
    price R x = (roll R.t x.toCard).book R.p (fair A) := by
  rw [← pass_price, pass, issue, Ticket.vol_of]

section Sum

open Filter Topology

/-- The asymptotic expression at row distance J, with row scores. -/
def charge (R : Room) (x : CT A D) (J : ℝ) (w : A → ℝ) : ℝ :=
  (roll R.t x.toCard).fee R.p J w - J * log (size A)

lemma charge_lim (R : Room) (x : CT A D) (w : A → ℝ) :
    Tendsto (fun J => charge R x J w) atTop (𝓝 (price R x + (∑ i, w i) / size A)) := by
  have s := (lot R (.of_full x.full)).toStock
  have avg : (∑ i, w i) / size A = ∑ᶠ i : A, fair A i * w i := by
    rw [finsum_eq_sum_of_fintype]
    simp [fair, size, Nat.card_eq_fintype_card, ← Finset.mul_sum, div_eq_inv_mul]
  rw [price_book, avg]
  refine (Feature.book_score s .fair w).congr fun J => ?_
  rw [charge, sub_eq_add_neg, ← Feature.fee_const s]
  simp [fair, Nat.card_eq_fintype_card, size, add_comm]

lemma charge_const (R : Room) (x : CT A D) (r : ℝ) :
    Tendsto (fun J => charge R x J (fun _ => r)) atTop (𝓝 (price R x + r)) := by
  simpa [size, show (Fintype.card A : ℝ) ≠ 0 from (size_pos A).ne'] using
    charge_lim R x (fun _ => r)

structure Ratio (A B : Slot) (q : ℝ) : Prop where
  right : size B = q * size (A+B)

variable {q : ℝ}

lemma Ratio.left (r : Ratio A B q) : size A = (1-q) * size (A+B) := by
  rw [sub_mul, ← r.right, one_mul, size_sum, add_sub_cancel_right]

lemma Ratio.pos (r : Ratio A B q) : 0 < q :=
  pos_of_mul_pos_left (r.right ▸ size_pos B) (size_pos (A+B)).le

lemma Ratio.complement (r : Ratio A B q) : 0 < 1-q :=
  pos_of_mul_pos_left (r.left ▸ size_pos A) (size_pos (A+B)).le

private lemma charge_branch {x : CT A D} {J c p : ℝ} {w : A → ℝ}
    (B : Slot) (pos : 0 < p) (eqn : size A = p * size B)
    (h : charge R x J w ≤ c + 10 * R.h * log p) :
    sale R.p (post (roll R.t x.toCard) (hub J) w)
      ≤ (c + J * log (size B) + (J + 10 * R.h) * log p : ℝ) := by
  rw [sale_post (lot R (.of_full x.full)).toStock, EReal.coe_le_coe_iff]
  rw [charge, eqn, log_mul pos.ne' (size_pos _).ne'] at h
  cash only [h]

lemma charge_sum {x : CT A D} {y : CT B D} {w : A → ℝ} {u : B → ℝ}
    (r : Ratio A B q) {J c : ℝ} (hj : 0 ≤ J)
    (a : charge R x J w ≤ c + 10 * R.h * log (1-q))
    (b : charge R y J u ≤ c + 10 * R.h * log q) :
    charge R (x.sum y) J (Sum.elim w u) ≤ c := by
  have s := lot R (.of_full (x.sum y).full)
  have hw : ‖hub J‖ + 10 * R.h ≤ J + 10 * R.h := by
    simp [hub, abs_of_nonneg hj]
  rw [charge, sub_le_iff_le_add, ← EReal.coe_le_coe_iff, ← sale_post s.toStock]
  refine post_le R.nn s.short hw r.complement r.pos (sub_add_cancel ..)
    (fun i => Sum.isRight i.1) ?_ ?_
  · refine Eq.trans_le ?_ (charge_branch _ r.complement r.left a)
    refine sale_part_eq (fun i => (Sum.inl i.1, Sum.inl i.2.1, i.2.2)) (fun _ => rfl) ?_ ?_
      (fun _ => rfl) (fun _ => rfl)
    · rintro ⟨k|k,j|j,d⟩ e h
      · exact ⟨⟨k,j,d⟩,rfl⟩
      · exact (h rfl).elim
      · contradiction
      · contradiction
    · exact fun _ _ _ => and_congr (imp_congr_right fun _ => (Sum.inl.injEq _ _).to_iff)
        (and_congr (imp_congr_right fun _ => (Sum.inl.injEq _ _).to_iff) Iff.rfl)
  · refine Eq.trans_le ?_ (charge_branch _ r.pos r.right b)
    refine sale_part_eq (fun i => (Sum.inr i.1, Sum.inr i.2.1, i.2.2)) (fun _ => rfl) ?_ ?_
      (fun _ => rfl) (fun _ => rfl)
    · rintro ⟨k|k,j|j,d⟩ e h
      · contradiction
      · contradiction
      · exact (h rfl).elim
      · exact ⟨⟨k,j,d⟩,rfl⟩
    · exact fun _ _ _ => and_congr (imp_congr_right fun _ => (Sum.inr.injEq _ _).to_iff)
        (and_congr (imp_congr_right fun _ => (Sum.inr.injEq _ _).to_iff) Iff.rfl)

lemma price_sum (R : Room) (x : CT A D) (y : CT B D) (r : Ratio A B q) :
    price R (x.sum y) ≤ (1-q) * price R x + q * price R y + 10 * R.h * q * (1 - log q) := by
  let a := 10 * R.h * log (1-q) - price R x
  let b := 10 * R.h * log q - price R y
  let w := Sum.elim (fun _ : A => a) (fun _ : B => b)
  have avg : (∑ i : A ⊕ B, w i) / size (A+B) = (1-q) * a + q * b := by
    rw [div_eq_iff (size_pos _).ne', Fintype.sum_sum_type]
    simp only [w, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change size A * a + size B * b = _
    rw [r.left,r.right]
    ring
  have h : price R (x.sum y) + ((1-q) * a + q * b) ≤ 0 := by
    rw [← avg]
    refine le_of_forall_gt_imp_ge_of_dense fun c hc =>
      le_of_tendsto (charge_lim R (x.sum y) w) ?_
    have ha : price R x + a < c + 10 * R.h * log (1-q) := by unfold a; cash only [hc]
    have hb : price R y + b < c + 10 * R.h * log q := by unfold b; cash only [hc]
    filter_upwards [eventually_ge_atTop 0, (charge_const R x a).eventually (ge_mem_nhds ha),
      (charge_const R y b).eventually (ge_mem_nhds hb)] with _ hj x y
    exact charge_sum r hj x y
  unfold a b at h
  cash only [h, one_sub_inv_le_log_of_pos r.complement, r.complement, R.nn]

end Sum

end OAI.NumberTheory.BSD.C02.Contact

namespace OAI.NumberTheory.BSD.C02.Contact

open HeckeWeil Prism T
open Real

variable {A D : Slot} {R : Room}

/-- Reset column scores. -/
def stamp (x : CT A D) (s : x.C → ℝ) : CT A D :=
  ⟨⟨_,x.coef,s⟩, x.full⟩

private lemma stampMoves (x : CT A D) (s : ℝ → x.C → ℝ)
    (h : ∀ i, Traces (fun u => s u i)) (t : Spot) :
    Moves (fun u => roll t (stamp x (s u)).toCard) := by
  have e : Moves (fun u => Feature.atom (cloud 1 0) (s u) id) :=
    Moves.atom (cloud 1 0, cloud 1 0) (by simp [Stops.run, cloud_zero]) h _
  let G := Feature.atom (cloud 1 t) (fun _ : D => 0) id
  convert e.both (Moves.const G) (fun i d => col x.toCard (i,d)) using 1
  funext u
  unfold roll Feature.both
  congr 1
  exact funext fun _ => (add_zero _).symm

lemma stamp_chord (R : Room) (x : CT A D) (s u v : x.C → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b = 1)
    (h : ∀ i, s i = a * u i + b * v i) :
    price R (stamp x s) ≤ a * price R (stamp x u) + b * price R (stamp x v) := by
  obtain rfl : a = 1-b := eq_sub_of_add_eq sum
  let f (r : ℝ) (i : x.C) := (1-r)*u i + r*v i
  have m := stampMoves x f (fun i _ _ _ => by unfold f; ring) R.t
  have k (r) := (lot R (.of_full (stamp x (f r)).full)).toStock
  have c := Feature.book_chord (P := R.p) m ⟨hb, sub_nonneg.mp ha⟩ (k 0) (k 1) (k b) .fair
  rw [show f b = s from (funext h).symm, show f 0 = u by ext; simp [f],
    show f 1 = v by ext; simp [f]] at c
  rwa [price_book, price_book, price_book]

lemma stamp_average (R : Room) (x : CT A D) (s u : x.C → ℝ)
    (a : A ≃ A) (d : D ≃ D) (c : x.C ≃ x.C)
    (coef : ∀ k j i, x.coef (a k, d j) (c i) = x.coef (k,j) i)
    (score : ∀ i, 2 * s i = u i + u (c i)) :
    price R (stamp x s) ≤ price R (stamp x u) := by
  have mono : stamp x (u ∘ c) ≤ (stamp x u).reix a.symm d.symm :=
    CT.le_of_match c (fun _ _ => coef ..) (fun _ => le_rfl)
  have h := price_mono R mono
  rw [price_reix] at h
  have le := stamp_chord R x s u (u ∘ c) (a := 1/2) (b := 1/2) (by norm_num) (by norm_num)
    (by norm_num) (fun i => by simp only [Function.comp_apply]; cash only [score i])
  cash only [le,h]

/-- A comparison tensor with signed slopes at its columns. -/
structure Bar (A D : Slot) where
  x : CT A D
  v : x.C → ℝ

namespace Bar

def lower (p : Bar A D) (q : ℝ) : CT A D :=
  stamp p.x (fun i => p.x.score i - q * p.v i)

lemma lower_zero (p : Bar A D) : p.lower 0 = p.x :=
  CT.ext (Card.ext_mk rfl (funext fun _ => by rw [zero_mul, sub_zero]))

lemma convex (R : Room) (p : Bar A D) : ConvexOn ℝ Set.univ (fun q => price R (p.lower q)) :=
  ⟨convex_univ, fun {_} _ {_} _ {_ _} ha hb sum =>
    stamp_chord R p.x _ _ _ ha hb sum (fun _ => by rw [smul_eq_mul, smul_eq_mul]; cash only [sum])⟩

def double (p : Bar A D) : Bar (A*A) (D*D) where
  x := p.x.prod p.x
  v i := p.v i.1 + p.v i.2

def cube (p : Bar A D) : (n : ℕ) → Bar (A.cube n) (D.cube n)
  | 0 => p
  | n+1 => (p.cube n).double

lemma lower_double (p : Bar A D) (q : ℝ) :
    p.double.lower q = (p.lower q).prod (p.lower q) :=
  CT.ext (Card.ext_mk rfl (funext fun i => by
    change p.x.score i.1 + p.x.score i.2 - q * (p.v i.1 + p.v i.2)
      = (p.x.score i.1 - q * p.v i.1) + (p.x.score i.2 - q * p.v i.2)
    ring))

lemma lower_cube (p : Bar A D) (q : ℝ) (n : ℕ) :
    (p.cube n).lower q = (p.lower q).cube n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := (p.cube n).lower_double q
    rw [ih] at e
    exact e

def Reversible (p : Bar A D) : Prop :=
  ∃ (a : A ≃ A) (d : D ≃ D) (c : p.x.C ≃ p.x.C),
    (∀ k j i, p.x.coef (a k, d j) (c i) = p.x.coef (k,j) i) ∧
    (∀ i, p.x.score (c i) = p.x.score i) ∧
    (∀ i, p.v (c i) = -p.v i)

lemma Reversible.double {p : Bar A D} (h : p.Reversible) : p.double.Reversible := by
  obtain ⟨a,d,c,coef,s,v⟩ := h
  refine ⟨Equiv.prodCongr a a, Equiv.prodCongr d d, Equiv.prodCongr c c,
    fun _ _ _ => congrArg₂ (·*·) (coef ..) (coef ..),
    fun _ => congrArg₂ (·+·) (s _) (s _), ?_⟩
  intro i
  exact (congrArg₂ (·+·) (v i.1) (v i.2)).trans (neg_add _ _).symm

lemma Reversible.cube {p : Bar A D} (h : p.Reversible) (n : ℕ) : (p.cube n).Reversible := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.double

/-- Quadratic penalty in place of the linear one. -/
def penalize (p : Bar A D) (k : ℝ) : CT A D :=
  stamp p.x (fun i => p.x.score i - k * p.v i ^ 2)

lemma cost_double (R : Room) {p : Bar A D} (h : p.Reversible) (k : ℝ) :
    2 * price R (p.penalize k) ≤ price R (p.double.penalize k) := by
  obtain ⟨a,d,c,coef,s,v⟩ := h
  rw [two_mul, ← price_prod]
  refine stamp_average R p.double.x
    ((p.penalize k).prod (p.penalize k)).score (p.double.penalize k).score
    (Equiv.prodCongr a (Equiv.refl _)) (Equiv.prodCongr d (Equiv.refl _))
    (Equiv.prodCongr c (Equiv.refl _))
    (fun _ _ _ => congrArg₂ (·*·) (coef ..) rfl) ?_
  rintro ⟨i,j⟩
  change 2 * ((p.x.score i - k * p.v i ^ 2) + (p.x.score j - k * p.v j ^ 2)) =
    (p.x.score i + p.x.score j - k * (p.v i + p.v j)^2) +
    (p.x.score (c i) + p.x.score j - k * (p.v (c i) + p.v j)^2)
  rw [s,v]
  ring

lemma cost_cube (R : Room) {p : Bar A D} (h : p.Reversible) (k : ℝ) (n : ℕ) :
    2^n * price R (p.penalize k) ≤ price R ((p.cube n).penalize k) := by
  induction n with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (cost_double R (h.cube n) k)

/-- Pair with opposite slopes around a midpoint. -/
def pair (p : Bar A D) (z : ℝ) : Bar (A*A) (D*D) where
  x := (p.lower z).prod (p.lower z)
  v i := p.v i.1 - p.v i.2

lemma reversible_pair (p : Bar A D) (z : ℝ) : (p.pair z).Reversible :=
  ⟨Equiv.prodComm .., Equiv.prodComm .., Equiv.prodComm ..,
    fun _ _ _ => mul_comm .., fun _ => add_comm ..,
    fun i => (neg_sub (p.v i.1) (p.v i.2)).symm⟩

lemma lower_pair (p : Bar A D) (z t : ℝ) :
    (p.pair z).lower t = (p.lower (z+t)).prod (p.lower (z-t)) :=
  CT.ext (Card.ext_mk rfl (funext fun i => by
    change (p.x.score i.1 - z * p.v i.1) + (p.x.score i.2 - z * p.v i.2)
        - t * (p.v i.1 - p.v i.2) =
      (p.x.score i.1 - (z+t) * p.v i.1) + (p.x.score i.2 - (z-t) * p.v i.2)
    ring))

lemma cost_pair (R : Room) (p : Bar A D) (v : ∀ i, p.v i ∈ Set.Icc (0:ℝ) 1)
    (z : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    2 * price R (p.lower (z+k)) ≤ price R ((p.pair z).penalize k) := by
  rw [two_mul, ← price_prod]
  refine price_mono R (CT.le_of_match id (fun _ _ => rfl) ?_)
  rintro ⟨i,j⟩
  change (p.x.score i - (z+k) * p.v i) + (p.x.score j - (z+k) * p.v j) ≤
    (p.x.score i - z * p.v i) + (p.x.score j - z * p.v j) - k * (p.v i - p.v j)^2
  have h : (p.v i - p.v j)^2 ≤ p.v i + p.v j := by
    cash only [(v i).1,(v i).2,(v j).1,(v j).2]
  cash only [mul_le_mul_of_nonneg_left h hk]

lemma penalty_le (p : Bar A D) {k b t : ℝ} (pos : 0 < b) (ht : t^2 = 4*b*k) :
    (p.penalize k).shift (-b) ≤ p.lower t := by
  refine CT.le_of_match id (fun _ _ => rfl) ?_
  intro i
  change p.x.score i - k * p.v i ^ 2 + -b ≤ p.x.score i - t * p.v i
  cash only [pos, ht, sq_nonneg (2*b - t*p.v i)]

private lemma zipped {x y : CT A D} (e : A ≃ A) (n : ℕ)
    {w : CT ((A*A).cube n) ((D*D).cube n)} {b : ℝ}
    (hx : w.shift (-b) ≤ (x.prod y).cube n)
    (hy : w.shift (-b) ≤ (y.prod x).cube n) :
    |(pass R x).turn e n - (pass R y).turn e n| ≤
      2 * (2^n * (price R x + price R y) - (price R w + -b)) + 40 * R.h := by
  obtain ⟨f,hf⟩ := Ticket.cube_tensor_exists R A A n
  have u := Ticket.reix_mono f (pass_mono R hx)
  have v := Ticket.reix_mono f (pass_mono R hy)
  rw [pass_cube, pass_prod, hf] at u v
  have t := Ticket.turn_bound e n u v
  rwa [Ticket.vol_reix, pass_shift, Ticket.vol_shift, pass_price, pass_price, pass_price] at t

lemma step (p : Bar A D) (v : ∀ i, p.v i ∈ Set.Icc (0:ℝ) 1)
    {b : ℝ} (pos : 0 < b) (rh : R.h ≤ b)
    (e : A ≃ A) (n : ℕ) (x y : ℝ) :
    |(pass R (p.lower x)).turn e n - (pass R (p.lower y)).turn e n| ≤
      2 * 2^n * (price R (p.lower x) + price R (p.lower y)
        - 2 * price R (p.lower (tilted x y b))) + 42*b := by
  let z := (x+y)/2
  let k := (x-y)^2 / (16*b)
  let u := (p.pair z).cube n
  have h (t : ℝ) (ht : t^2 = 4*b*k) := u.penalty_le pos ht
  have hx := h ((x-y)/2) (by unfold k; field_simp; ring)
  have hy := h ((y-x)/2) (by unfold k; field_simp; ring)
  rw [lower_cube, lower_pair, show z + (x-y)/2 = x by unfold z; ring,
    show z - (x-y)/2 = y by unfold z; ring] at hx
  rw [lower_cube, lower_pair, show z + (y-x)/2 = y by unfold z; ring,
    show z - (y-x)/2 = x by unfold z; ring] at hy
  have cost : 2^n * (2 * price R (p.lower (tilted x y b))) ≤ price R (u.penalize k) :=
    (mul_le_mul_of_nonneg_left (cost_pair R p v z (by positivity))
      (by positivity)).trans (cost_cube R (p.reversible_pair z) k n)
  apply (zipped e n hx hy).trans
  cash -zeta only [cost, rh]

private lemma switch_lb (R : Room) (x y : CT A D) :
    (pass R x).blend (pass R y) ≤ price R (x.switch y) + 11 * R.h :=
  (switch_book R (.of_full x.full) (.of_full y.full)).2

lemma transfer (p : Bar A D) (v : ∀ i, p.v i ∈ Set.Icc (0:ℝ) 1)
    {b : ℝ} (pos : 0 < b) (small : b ≤ 1) (rh : R.h ≤ b)
    (tail : ∀ q : ℝ, -1 ≤ q → price R (p.lower q) ≤ b^2 / (q+2)^4)
    {U : Ticket R A} (zero : U.vol = 0) (le : ∀ q, U ≤ pass R (p.lower q))
    (e : A ≃ A) (n : ℕ) :
    U.turn e n - 141*b*√((2:ℝ)^n) ≤
      price R ((p.x.cube n).switch ((p.x.reix e (.refl D)).cube n)) - 2^n * price R p.x := by
  have many : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have t : Tram (fun q => price R (p.lower q)) (fun q => (pass R (p.lower q)).turn e n)
      (2^n) (U.turn e n) b := by
    refine ⟨many,pos,small,convex R p, ?_,tail,?_, step p v pos rh e n⟩
    · intro q
      rw [← pass_price, ← zero]
      exact Ticket.vol_mono (le q)
    · intro q
      simpa only [zero,mul_zero,add_zero,pass_price] using Ticket.turn_of_le (le q) e n
  have gain := t.arrive
  conv_rhs at gain => rw [lower_zero, Ticket.turn, Ticket.vol_cube, pass_price]
  have lb := switch_lb R (p.x.cube n) ((p.x.reix e (.refl D)).cube n)
  rw [pass_cube, pass_cube, pass_reix] at lb
  cash only [many,gain,lb,rh,pos]

end Bar

end OAI.NumberTheory.BSD.C02.Contact
