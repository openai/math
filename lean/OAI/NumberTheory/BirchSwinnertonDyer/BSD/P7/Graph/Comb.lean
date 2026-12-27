module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Geom


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph

open P2 Real

open Set

lemma Slot.dur_pos (z : Slot) : 0 < z.dur := sub_pos.mpr z.lt

/-! ## Grids -/

/-- To cut a slot of width w to mesh comparable to 1/F. -/
structure Grid where
  w : ℝ
  F : ℝ
  wpos : 0 < w
  fpos : 0 < F
  wide : 1 ≤ w * F

namespace Grid

variable (g : Grid)

/-- Number of cells and cell width. -/
def n := ⌈g.w * g.F⌉₊

def d := g.w / g.n

lemma n_lower : g.w * g.F ≤ g.n := Nat.le_ceil _

lemma n_upper : g.n ≤ 2 * g.w * g.F := by
  unfold n
  linarith only [g.wide, Nat.ceil_lt_add_one (mul_pos g.wpos g.fpos).le]

lemma npos : (0:ℝ) < g.n := (mul_pos g.wpos g.fpos).trans_le g.n_lower

lemma dpos : 0 < g.d := div_pos g.wpos g.npos

lemma n_mul : (g.n : ℝ) * g.d = g.w := mul_div_cancel₀ _ g.npos.ne'

lemma d_upper : g.d ≤ 1/g.F :=
  (div_le_div_iff₀ g.npos g.fpos).mpr (by rw [one_mul]; exact g.n_lower)

lemma d_lower : 1/(2*g.F) ≤ g.d := by
  rw [d, div_le_div_iff₀ (mul_pos (by norm_num) g.fpos) g.npos]
  linarith only [g.n_upper]

variable (a : ℝ)

/-- Time cell in a slot beginning at a. -/
def slot (i : Fin g.n) : Slot where
  a := a + i.val * g.d
  b := a + (i.val + 1:ℝ) * g.d
  lt := by gcongr; exact g.dpos; exact lt_add_one _

lemma dur (i) : (g.slot a i).dur = g.d := by simp [slot, Slot.dur, add_mul]

lemma box (i) : (g.slot a i).box ⊆ Icc a (a + g.w) := by
  apply Icc_subset_Icc
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) g.dpos.le)
  · rw [← g.n_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) g.dpos.le)

lemma edge {i j} (h : i < j) : (g.slot a i).b ≤ (g.slot a j).a :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show i.val+1 ≤ j.val from h)) g.dpos.le)

lemma apart {i j} (h : i ≠ j) : Disjoint (g.slot a i).core (g.slot a j).core := by
  refine Set.disjoint_left.mpr fun t hi hj => ?_
  rcases lt_or_gt_of_ne h with h|h
  · exact (g.edge a h).not_gt (hj.1.trans hi.2)
  · exact (g.edge a h).not_gt (hi.1.trans hj.2)

lemma cover {t} (ht : t ∈ Ico a (a + g.w)) : ∃ i, t ∈ (g.slot a i).box := by
  let x := (t-a)/g.d
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr ht.1) g.dpos.le
  have hx' : x < g.n := by
    rw [show x = (t-a)/g.d from rfl, div_lt_iff₀ g.dpos, g.n_mul]
    linarith only [ht.2]
  refine ⟨⟨⌊x⌋₊, (Nat.floor_lt hx).mpr hx'⟩, ?_, ?_⟩
  · change a + _ ≤ t
    rw [← le_sub_iff_add_le', ← le_div_iff₀ g.dpos]
    exact Nat.floor_le hx
  · change t ≤ a + _
    rw [← sub_le_iff_le_add', ← div_le_iff₀ g.dpos]
    exact (Nat.lt_floor_add_one x).le

open scoped Classical

/-- Cells lost for a given cutpoint. -/
def lost (t : ℝ) := Finset.univ.filter fun i => t ∈ (g.slot a i).box

lemma lost_card (t) : (g.lost a t).card ≤ 2 := by
  let f (i) := decide ((g.slot a i).a = t)
  have sep {i j} (hi : i ∈ g.lost a t) (hj : j ∈ g.lost a t) (h : i < j) : f i ≠ f j := by
    have hi' := (Finset.mem_filter.mp hi).2.2
    have hj' := (Finset.mem_filter.mp hj).2.1
    have h1 : (g.slot a j).a = t := hj'.antisymm (hi'.trans (g.edge a h))
    have h2 : (g.slot a i).a < t := (g.slot a i).lt.trans_le ((g.edge a h).trans hj')
    simp [f,h1,h2.ne]
  change _ ≤ (Finset.univ (α := Bool)).card
  refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
  intro i hi j hj he
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact sep hi hj h he
  · exact sep hj hi h he.symm

variable (B : Finset ℝ)

def keep := (B.biUnion (g.lost a))ᶜ

lemma keeps (i : g.keep a B) {t} (ht : t ∈ B) : t ∉ (g.slot a i).box :=
  fun h => Finset.mem_compl.mp i.prop (Finset.mem_biUnion.mpr
    ⟨_,ht,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)

lemma loss : g.w - (g.keep a B).card * g.d ≤ B.card * 2 * (1/g.F) := by
  have h : g.n ≤ B.card * 2 + (g.keep a B).card := by
    have he := (B.biUnion (g.lost a)).card_add_card_compl
    rw [Fintype.card_fin] at he
    exact he.ge.trans (Nat.add_le_add_right
      (Finset.card_biUnion_le_card_mul _ _ 2 (fun t _ => g.lost_card a t)) _)
  rw [← g.n_mul, ← sub_mul]
  exact mul_le_mul (sub_le_iff_le_add.mpr (by exact_mod_cast h)) g.d_upper g.dpos.le
    (by positivity)

end Grid

/-! ## Discarding source cells -/

variable {Z : Type} [Fintype Z]

def cuts (s : Z → Slot) (U : ℝ) : Finset ℝ :=
  (Finset.univ ×ˢ primes U).biUnion fun x =>
    {(s x.1).a - log (size x.2), (s x.1).b - log (size x.2)}

lemma cuts_card (s : Z → Slot) {U} (hu : 0 ≤ U) :
    (cuts s U).card ≤ (Fintype.card Z : ℝ) * U * 2 := by
  have h : (cuts s U).card ≤ (Finset.univ (α:=Z) ×ˢ primes U).card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun x _ =>
      (Finset.card_insert_le ..).trans (by simp))
  rw [Finset.card_product, Finset.card_univ] at h
  exact le_trans (by exact_mod_cast h) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (card_primes hu) (by positivity)) (by positivity))

lemma avoids_cuts {s : Z → Slot} {y : Slot} {z U q}
    (h : ∀ t ∈ cuts s U, t ∉ y.box)
    (hq : size q ≤ U)
    (ht : y.Touch (s z) (log (size q))) :
    y.Hit (s z) (log (size q)) := by
  have hz : (z,q) ∈ Finset.univ ×ˢ primes U :=
    Finset.mem_product.mpr ⟨Finset.mem_univ z, mem_primes.mpr hq⟩
  have ha : (s z).a - log (size q) ∉ y.box :=
    h _ (Finset.mem_biUnion.mpr ⟨(z,q),hz, Finset.mem_insert_self ..⟩)
  have hb : (s z).b - log (size q) ∉ y.box :=
    h _ (Finset.mem_biUnion.mpr ⟨(z,q),hz, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
  obtain ⟨u,hu,hz⟩ := ht
  intro t ht
  constructor
  · by_contra! hn
    exact ha ⟨ht.1.trans (le_sub_iff_add_le.mpr hn),
      (sub_le_iff_le_add.mpr hz.1).trans hu.2⟩
  · by_contra! hn
    exact hb ⟨hu.1.trans (le_sub_iff_add_le.mpr hz.2),
      (sub_le_iff_le_add.mpr hn).trans ht.2⟩

/-! ## Assembly with colors -/

/-- Time data for a family of sides. -/
structure Comb (I : Type) where
  T : Type
  [fin : Fintype T]
  slot : I × T → Slot
  wide : ∀ i, 0 < ∑ t, (slot (i,t)).dur
  apart : ∀ i t t', t ≠ t' → Disjoint (slot (i,t)).core (slot (i,t')).core
  d : I × T → ℝ
  lower : ∀ x, 1 ≤ d x

attribute [instance] Comb.fin

namespace Comb

variable {I J : Type} {F : Level} {c C : ℝ}
variable (P : Comb I) (col : Colors F I c)

def share := (Nat.card col.idx : ℝ) / F.degree

lemma enough : 1 ≤ c * share col := by
  rw [share, ← mul_div_assoc, one_le_div (by exact_mod_cast F.degree_pos), ← F.card_G]
  exact col.dense

lemma share_pos : 0 < share col :=
  lt_of_le_of_ne (by unfold share; positivity)
    (Ne.symm (right_ne_zero_of_mul (zero_lt_one.trans_le (enough col)).ne'))

lemma share_le [Nonempty I] : share col ≤ 1 := by
  rw [share, div_le_one (by exact_mod_cast F.degree_pos), ← F.card_G]
  exact_mod_cast Nat.card_le_card_of_injective _ (col.inj (Classical.ofNonempty : I))

def width (i) := ∑ t, (P.slot (i,t)).dur

def norming (i) := share col * ∑ t, P.d (i,t) * (P.slot (i,t)).dur

def moment (i) := ∑ t, P.d (i,t)^2 * (P.slot (i,t)).dur

lemma dpos (x) : 0 < P.d x := zero_lt_one.trans_le (P.lower x)

lemma norming_ge (i) : share col * P.width i ≤ P.norming col i :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ =>
    le_mul_of_one_le_left (Slot.dur_pos _).le (P.lower _))) (share_pos col).le

lemma norming_pos (i) : 0 < P.norming col i :=
  (mul_pos (share_pos col) (P.wide i)).trans_le (P.norming_ge col i)

lemma norming_one {i} (h : c ≤ P.width i) : 1 ≤ P.norming col i := by
  refine (enough col).trans (le_trans ?_ (P.norming_ge col i))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h (share_pos col).le

lemma moment_pos (i) : 0 ≤ P.moment i :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (Slot.dur_pos _).le)

lemma norming_le (i) : P.norming col i ≤ P.moment i := by
  have : Nonempty I := ⟨i⟩
  refine le_trans ?_ (mul_le_of_le_one_left (P.moment_pos i) (share_le col))
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _ =>
    mul_le_mul_of_nonneg_right (le_self_pow₀ (P.lower _) (by decide)) (Slot.dur_pos _).le))
    (share_pos col).le

abbrev Index := I × P.T
abbrev Vert := P.T × col.idx

def strip (y : I × P.Vert col) : P.Index := (y.1, y.2.1)

def vertex (y : I × P.Vert col) : Cell F :=
  ⟨P.slot (P.strip col y), col.color y.1 y.2.2⟩

lemma sum_weight (i) (d : P.Index → ℝ) :
    (∑ y, d (P.strip col (i,y)) * (P.vertex col (i,y)).vol) =
      share col * ∑ t, d (i,t) * (P.slot (i,t)).dur := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  change (∑ _ : col.idx, d (i,t) * ((P.slot (i,t)).dur / F.degree)) = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, share, Nat.card_eq_fintype_card]
  ring

def sides : Sides F I (P.Vert col) where
  cell := P.vertex col
  apart i y y' hn he := P.apart _ _ _ (fun h => hn (Prod.ext h (col.inj i he)))
  ρ y := P.d (P.strip col y) / P.norming col y.1
  pos _ := div_pos (P.dpos _) (P.norming_pos _ _)
  total i := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, sum_weight]
    exact div_self (P.norming_pos _ _).ne'

lemma tiled (i) : (P.sides col).Tiled i := by
  intro y y'
  by_cases h : y.1 = y'.1
  · left
    exact congrArg (fun t => P.slot (i,t)) h
  exact .inr (P.apart _ _ _ h)

lemma colored : (P.sides col).Colored col := fun y => ⟨y.2.2, rfl⟩

lemma vol (i) : ∑ y, ((P.sides col).cell (i,y)).vol ≤ P.width i := by
  have : Nonempty I := ⟨i⟩
  refine le_trans ?_ (mul_le_of_le_one_left (P.wide i).le (share_le col))
  simpa only [one_mul] using! (P.sum_weight col i (fun _ => 1)).le

lemma rho (y) (h : c ≤ P.width y.1) :
    (P.sides col).ρ y ≤ P.d (P.strip col y) :=
  div_le_self (P.dpos _).le (P.norming_one _ h)

lemma rho_sq {i} (h : c ≤ P.width i) :
    ∑ y, (P.sides col).ρ (i,y)^2 * ((P.sides col).cell (i,y)).vol ≤ P.moment i := by
  have : Nonempty I := ⟨i⟩
  refine le_trans ?_ (mul_le_of_le_one_left (P.moment_pos i) (share_le col))
  exact le_trans (Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ((P.sides col).pos _).le (P.rho col (i,y) h) _)
    (Cell.vol_pos _).le)) (P.sum_weight col i (fun x => P.d x ^ 2)).le

lemma recover (y) (h : P.moment y.1 ≤ C) :
    P.d (P.strip col y) ≤ (P.sides col).ρ y * C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((P.norming_le col _).trans h)
    ((P.sides col).pos y).le)
  exact (div_mul_cancel₀ _ (P.norming_pos _ _).ne').ge

structure SourceOk (P : Comb I) (R X C : ℝ) : Prop where
  range : ∀ x, ∀ t ∈ (P.slot x).box, exp (-t) ∈ Icc (1-1/R) (1+1/R)
  fine : ∀ x, (P.slot x).dur ∈ Icc (1/X^C) (1/X^6)
  wide : ∀ i, 1/R ≤ P.width i
  trivial : ∀ x, P.d x = 1

structure SinkOk (P : Comb I) (c R L X C : ℝ) : Prop where
  range : ∀ x, ∀ t ∈ (P.slot x).box, exp t ∈ Icc (2*(L/C)) (C*L/2)
  fine : ∀ x, (P.slot x).dur ∈ Icc (1/X^C) (1/X^6)
  wide : ∀ i, c ≤ P.width i
  width : ∀ i, P.width i ≤ C
  sep : ∀ x y : P.Index, x.1 ≠ y.1 → Disjoint (P.slot x).core (P.slot y).core
  sup : ∀ x, P.d x ≤ C * √R
  moment : ∀ i, P.moment i ≤ C

lemma geom [Fintype J] {R L X : ℝ} {P : Comb I} {Q : Comb J}
    (s : Colors F I c) (t : Colors F J c)
    (b : Band R L X C) (hc : c ≤ C)
    (hp : P.SourceOk R X C) (hq : Q.SinkOk c R L X C)
    (avoid : ∀ x, ∀ a ∈ cuts Q.slot (C*X), a ∉ (P.slot x).box) :
    Geom (P.sides s) (Q.sides t) R L X C where
  band := b
  src _ := hp.range _
  snk _ := hq.range _
  fine_src _ := hp.fine _
  fine_snk _ := hq.fine _
  sep := by
    rintro ⟨j,y⟩ ⟨j',y'⟩ hn
    by_cases h : j = j'
    · subst j'
      exact (Q.sides t).apart _ _ _ (fun he => hn (by rw [he]))
    · exact fun _ => hq.sep _ _ h
  rho_src y := by
    change P.d _ / P.norming s y.1 ≤ _
    rw [hp.trivial, div_le_iff₀ (P.norming_pos _ _)]
    have he := (mul_le_mul_of_nonneg_left (hp.wide y.1)
      (share_pos s).le).trans (P.norming_ge s _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (mul_nonneg b.c0.le b.r0.le))
    rw [mul_comm (share s), ← mul_assoc, mul_assoc C, mul_one_div_cancel b.r0.ne', mul_one]
    exact (enough s).trans (mul_le_mul_of_nonneg_right hc (share_pos s).le)
  rho_snk z := (Q.rho t z (hq.wide _)).trans (hq.sup _)
  rho_sq j := (Q.rho_sq t (hq.wide j)).trans (hq.moment j)
  vol j := (Q.vol t j).trans (hq.width j)
  align y z q ht := by
    refine avoids_cuts (s:=Q.slot) (z:=Q.strip t z) (avoid (P.strip s y)) ?_ ht
    obtain ⟨_,ht,hz⟩ := ht
    have hi := (b.radius (hp.range _ _ ht) (hq.range _ _ hz)).2
    rw [exp_log (size_pos q)] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left b.upper b.c0.le)

end Comb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph
