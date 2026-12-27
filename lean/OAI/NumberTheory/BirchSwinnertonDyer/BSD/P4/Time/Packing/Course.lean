module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mesh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Packing.Amplify
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Packing.Sink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic

/-!
# Gap strips
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Time.Packing
open P2 BSD.Bound Real

/-! ### Which walls? -/

variable (g : Ticks) (r : ℝ) {L : ℝ}

def walls (L : ℝ) : Finset ℤ :=
  Finset.Icc (g.bin (-L)) (g.bin L + 1)

lemma near_wall {x} (hx : |x| ≤ L) (e : ¬g.Safe r x) :
    ∃ n ∈ walls g L, |x - g.atBin n| ≤ g.d r := by
  have lo := g.bin_mono (abs_le.mp hx).1
  have hi := g.bin_mono (abs_le.mp hx).2
  obtain e|e : x < g.round x + g.d r ∨ g.round x + g.h < x + g.d r :=
    (not_and_or.mp e).imp lt_of_not_ge lt_of_not_ge
  · refine ⟨_, Finset.mem_Icc.mpr ⟨lo, by omega⟩, ?_⟩
    change |x - g.round x| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr (g.round_le x))]
    linarith
  · refine ⟨g.bin x + 1, Finset.mem_Icc.mpr (by omega), ?_⟩
    rw [Ticks.atBin_add_one]
    change |x - (g.round x + g.h)| ≤ _
    rw [abs_of_neg (sub_neg.mpr (g.lt_round_add x))]
    linarith

lemma count (hL : 0 ≤ L) :
    (walls g L).card * g.d r ≤ (1 + L) * exp (-|r|) := by
  have h : g.bin (-L) ≤ g.bin L := g.bin_mono (by linarith)
  have c : ((walls g L).card : ℝ) = (g.bin L : ℝ) - g.bin (-L) + 2 := by
    rw [walls, Int.card_Icc]
    exact_mod_cast (show (↑(g.bin L + 1 + 1 - g.bin (-L)).toNat : ℤ) = _ by omega)
  have e : ((g.bin L : ℝ) - g.bin (-L) - 1) * g.h < 2 * L := by
    have lo := g.lt_round_add (-L)
    have hi := g.round_le L
    unfold Ticks.round Ticks.atBin at lo hi
    linarith
  have em : ((g.bin L : ℝ) - g.bin (-L) - 1) * min g.h 1 ≤ 2 * L := by
    rcases le_total 0 ((g.bin L : ℝ) - g.bin (-L) - 1) with n|n
    · exact (mul_le_mul_of_nonneg_left (min_le_left ..) n).trans e.le
    exact (mul_nonpos_of_nonpos_of_nonneg n (le_min g.pos.le zero_le_one)).trans (by positivity)
  suffices m : (walls g L).card * min g.h 1 / 10000 ≤ 1 + L from
    le_trans (le_of_eq (by rw [Ticks.d]; ring))
      (mul_le_mul_of_nonneg_right m (exp_nonneg _))
  rw [c]
  linarith [min_le_right g.h 1]

/-! ### One bump -/

def hat (x d : ℝ) : ℝ → ℝ :=
  trPlateau (x - 2 * d) (x - d) (x + d) (x + 2 * d)

def bump (p : Seam) (x d : ℝ) : Seam :=
  p.win (hat x d) (P1.decay_trPlateau ..).1

variable {p : Seam} {x d : ℝ}

lemma bump_nonneg (hp : 0 ≤ p) : 0 ≤ bump p x d :=
  fun _ => mul_nonneg (trPlateau.nonneg ..) (hp _)

lemma bump_le (hp : 0 ≤ p) : bump p x d ≤ p :=
  fun _ => mul_le_of_le_one_left (hp _) (trPlateau.le_one ..)

lemma bump_level {F} (h : p.AtLevel F) : (bump p x d).AtLevel F :=
  Seam.atLevel_win h ..

lemma bump_support {z} (h : bump p x d z ≠ 0) :
    z.t ∈ Set.Ioo (x - 2 * d) (x + 2 * d) :=
  trPlateau.support_subset (left_ne_zero_of_mul h)

lemma bump_full (hd : 0 < d) {z : TimeAxis} (e : |z.t - x| ≤ d) :
    bump p x d z = p z := by
  have := abs_le.mp e
  rw [bump, Seam.win_apply, hat, trPlateau.one (by linarith) (by linarith)
    (show z.t ∈ Set.Icc (x - d) (x + d) from ⟨by linarith, by linarith⟩), one_mul]

/-! ### Assemble walls -/

def strip (p : Seam) (n : ℤ) : Seam := bump p (g.atBin n) (g.d r)
def strips (p : Seam) (s : Finset ℤ) : Seam := ∑ n ∈ s, strip g r p n

lemma strips_nonneg (hp : 0 ≤ p) (s) : 0 ≤ strips g r p s :=
  Finset.sum_nonneg (fun _ _ => bump_nonneg hp)

lemma strips_level {F} (h : p.AtLevel F) (s) : (strips g r p s).AtLevel F := by
  rw [strips, Seam.toProfile_sum]
  exact Profile.AtLevel.sum fun _ _ => bump_level h

lemma strip_unique {n z} (m : strip g r p n z ≠ 0) : g.bin (z.t + g.h / 2) = n := by
  obtain ⟨lo, hi⟩ := bump_support m
  have := g.d_le_h r
  have := g.pos
  exact g.bin_eq.mpr ⟨by linarith, by linarith⟩

lemma strip_apart {n s} (h : n ∉ s) :
    apart (strip g r p n) (strips g r p s) := by
  intro z
  by_cases e : strip g r p n z = 0
  · exact Or.inl e
  right
  rw [strips, Seam.toProfile_sum, Profile.sum_apply]
  refine Finset.sum_eq_zero fun j m => ?_
  by_contra u
  exact h (((strip_unique g r u).symm.trans (strip_unique g r e)) ▸ m)

lemma strips_le (hp : 0 ≤ p) (s) : strips g r p s ≤ p := by
  induction s using Finset.induction_on with
  | empty => simpa [strips]
  | @insert n s h ih =>
    rw [strips, Finset.sum_insert h]
    intro z
    change strip g r p n z + strips g r p s z ≤ p z
    rcases strip_apart (p := p) g r h z with e|e
    · rw [e, zero_add]
      exact ih z
    · rw [e, add_zero]
      exact bump_le hp z

lemma strips_ok (hp : 0 ≤ p) (b : p.Radius L) :
    GapOK g r p (strips g r p (walls g L)) := by
  refine ⟨b.compact hp, strips_nonneg _ _ hp _, strips_le _ _ hp _, ?_,
    fun h => strips_level _ _ h _⟩
  intro t m
  by_contra e
  obtain ⟨n, hn, k⟩ := near_wall g r (b (Seam.times_sub (strips_nonneg _ _ hp _) m)) e
  have h : strip g r p n ≤ strips g r p (walls g L) :=
    Finset.single_le_sum (f := strip g r p) (fun _ _ => bump_nonneg hp) hn
  obtain ⟨c, pos⟩ := m
  exact pos.not_ge (sub_nonpos.mpr
    (((bump_full (g.d_pos r) k).symm).le.trans (h ⟨t, c⟩)))

/-- Gap formula: at most one wall, namely the nearest one. -/
def IsGap (g : Ticks) (r : ℝ) (p v : Seam) : Prop :=
  ∀ z : TimeAxis, v z = strip g r p (g.bin (z.t + g.h / 2)) z

lemma nearest_wall {t} (h : |t| ≤ L) :
    g.bin (t + g.h / 2) ∈ walls g L := by
  obtain ⟨a, b⟩ := abs_le.mp h
  refine Finset.mem_Icc.mpr ⟨g.bin_mono (by linarith [g.pos]), ?_⟩
  rw [← Int.lt_add_one_iff, ← not_le, Ticks.le_bin, Ticks.atBin_add_one, Ticks.atBin_add_one]
  change ¬ g.round L + g.h + g.h ≤ _
  linarith [g.lt_round_add L, g.pos]

lemma strips_gap (hp : 0 ≤ p) (b : p.Radius L) :
    IsGap g r p (strips g r p (walls g L)) := by
  intro z
  simp only [strips, Seam.toProfile_sum, Profile.sum_apply]
  apply Finset.sum_eq_single
  · exact fun _ _ ne => not_ne_iff.mp (fun h => ne (strip_unique g r h).symm)
  intro h
  refine le_antisymm ((bump_le hp z).trans (not_lt.mp (fun hz => ?_))) (bump_nonneg hp z)
  exact h (nearest_wall g (b ⟨_, hz⟩))

def copies (r : ℝ) : ℕ := ⌈10000 * exp |r|⌉₊

lemma le_copies : exp |r| ≤ copies r :=
  (le_mul_of_one_le_left (exp_nonneg _) (by norm_num : (1 : ℝ) ≤ 10000)).trans (Nat.le_ceil _)

lemma wall_cost (hL : 0 ≤ L) :
    copies r * ((walls g L).card * g.d r) ≤ 10001 * (1 + L) := by
  have hm : (copies r : ℝ) ≤ 10001 * exp |r| := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10000 * exp |r|)).le.trans ?_
    linarith [one_le_exp (abs_nonneg r)]
  refine le_trans (mul_le_mul hm (count g r hL) ?_ (by positivity)) ?_
  · exact mul_nonneg (by positivity) (g.d_pos r).le
  rw [mul_mul_mul_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]

variable {ι : Type} {u : ι → ℝ}

/-- Geometry in a family backed by a budget u. -/
structure Fleet (u : ι → ℝ) where
  p : ι → Seam
  g : ι → Ticks
  r : ι → ℝ
  L : ι → ℝ
  costp : Controlled u p
  loss : ExpLin u (fun i => (g i).loss)
  costr : ExpLin u r
  costL : Lin u L
  hp : ∀ i, 0 ≤ p i
  hL : ∀ i, 0 ≤ L i
  rad : ∀ i, (p i).Radius (L i)

namespace Fleet
variable (f : Fleet u)

def gap (i : ι) : Seam := strips (f.g i) (f.r i) (f.p i) (walls (f.g i) (f.L i))

lemma exact_gap (i) : IsGap (f.g i) (f.r i) (f.p i) (f.gap i) :=
  strips_gap _ _ (f.hp i) (f.rad i)

lemma ok (i) : GapOK (f.g i) (f.r i) (f.p i) (f.gap i) :=
  strips_ok _ _ (f.hp i) (f.rad i)

lemma short : Seam.Short u f.p :=
  ⟨f.L, f.costL, fun i _ h => (f.rad i).bound (f.hp i) h⟩

lemma projects (i) {t} (ht : t ∈ (f.gap i).times) :
    ∃ a ∈ walls (f.g i) (f.L i),
      |t - (f.g i).atBin a| < 2 * (f.g i).d (f.r i) := by
  obtain ⟨c, h⟩ := ht
  refine ⟨_, nearest_wall _ (f.rad i ⟨c, h.trans_le ((f.ok i).le _)⟩), ?_⟩
  rw [f.exact_gap i] at h
  obtain ⟨lo, hi⟩ := bump_support h.ne'
  dsimp at lo hi
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Fleet
end BSD.P4.Time.Packing

/-!
# Pins, markers and projections
-/

namespace BSD.P4.Time.Packing
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open SharedCat
open scoped Cut

variable {ι : Type} {u : ι → ℝ}

private def two : Place ℚ := .finite (ratPlace ⟨2, Nat.prime_two⟩)

private lemma weaken {s t : Seam} {p q : Pole} (h : costPin s p q) (l : t ≤ s) :
    costPin t p q := by
  rw [Seam.costPin_pole] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.weaken ⟨l, le_rfl, le_rfl⟩ le_rfl⟩

open RefinesPole
private abbrev pins (w : Cut (Ctrl u ℝ)) (i : ι) :=
  pinCut Pole two ⟨w.val i, w.2 i⟩

private lemma wd_pins (w : Cut (Ctrl u ℝ)) (i) :
    wd (pins w i) = w.val i := mass_pinCut Pole two ⟨_, w.2 i⟩

private lemma away_pins (w : Cut (Ctrl u ℝ)) (i) : Away (pins w i) := by
  have a : Pole.H = (pinCut Pole (.infinite ratInf) ⟨1, zero_le_one⟩).val := by
    simp [coe_pinCut, Pole.H]
  rw [Away, a]
  exact apart_pinCut _ (by simp [two]) _ _

private lemma pin_apart {p : Pole} (h : p.IsAnchor)
    (w : Cut (Ctrl u ℝ)) (i) : apart (pins w i).val p := by
  rintro (_|_)
  · exact .inr (h _)
  · left; simp [pins, coe_pinCut]

private lemma pins_for {p s : ι → Seam} (hp : Controlled u p) (hs : Seam.Short u p)
    (pos : ∀ i, 0 ≤ p i) (le : ∀ i, s i ≤ p i) {c} (hc : ExpLin u c) :
    ∃ w z : Cut (Ctrl u ℝ), (∀ i, c i ≤ wd (pins w i)) ∧
      ∀ i, costPin (s i) (pins w i).val (pins z i).val := by
  let w : Cut (Ctrl u ℝ) := ⟨⟨_, hc.abs⟩, fun _ => abs_nonneg _⟩
  obtain ⟨z, h⟩ := exists_costPin_ctrl Pole ⟨⟨_, hp⟩, pos⟩ (.of_edge hs)
    (fun _ => two) (.const ..) w
  exact ⟨w, z, fun i => by rw [wd_pins]; exact le_abs_self _, fun i => weaken (h i) (le i)⟩

variable (f : Fleet u)
lemma Fleet.rudder {s : ι → Seam} {M h : ι → ℝ} (hm : ExpLin u M)
    (hh : ExpLin u h) (save : ∀ i, Saved (s i) (h i) (f.gap i)) :
    ∃ L, ExpLin u L ∧ ∀ i, Nonempty (Rudder (f.gap i) (s i) (M i) (L i)) := by
  obtain ⟨w, z, h₁, h₂⟩ := pins_for f.costp.rev f.short.rev
    (fun i => rev_nonneg.mpr (f.hp i))
    (fun i => rev_le_rev.mpr (f.ok i).le) (hm.add hh)
  refine ⟨_, (hm.add hh).add z.val.expLin, fun i =>
    ⟨⟨?_, _, save i, _, _, h₂ i, h₁ i, ?_⟩⟩⟩

  · exact Seam.subcompact (f.ok i).compact (f.ok i).nonneg (f.ok i).le
  · rw [← wd_pins]; exact le_rfl

private def piece (U : Zone) (I : Cut Pole) : Cut Pole :=
  ⟨_, U.cut_nonneg I.2⟩

private lemma piece_val (U I) : (piece U I).val = U.cut I.val := rfl

private def cell (d : ℝ) (i : ℕ) := Zone.interval (i * d) (i * d + d)

open Zone
private lemma iv {a b t} : t ∈ interval a b ↔ t ∈ Set.Ico a b := Iff.rfl

private lemma cascade {d : ℝ} (hd : 0 < d) (I : Cut Pole) (n : ℕ) :
    batch (fun i => piece (cell d i) I) n = piece (interval 0 (n * d)) I := by
  induction n with
  | zero =>
    simp only [batch, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
    apply Subtype.ext
    rw [piece_val]
    change 0 = _
    ext (_|_) <;> simp [cut_inr, iv]
  | succ n ih =>
    rw [batch_succ, ih, Nat.cast_succ, add_mul, one_mul]
    refine Subtype.ext ?_
    change (interval 0 _).cut I.val + (cell d n).cut I.val = (interval 0 _).cut I.val
    ext (_|_)
    · simp
    · simp [cell, cut_inr, iv, Set.mem_Ico]
      have : 0 ≤ n * d := by positivity
      grind

private lemma parcel {d : ℝ} (hd : 0 < d) (I : Cut Pole) (ha : I.val.IsAnchor)
    (ht : I.val.times ⊆ Set.Ico 0 1) :
    batch (fun i => piece (cell d i) I) ⌈1 / d⌉₊ = I := by
  classical
  rw [cascade hd]
  apply Subtype.ext
  rw [piece_val]
  ext (w|z)
  · rw [cut_inl, ha w]
  · rw [cut_inr]
    rcases (I.2 (.inr z)).eq_or_lt with e|p
    · exact ite_eq_right_iff.mpr (fun _ => e.symm) |>.trans e
    obtain ⟨lo, hi⟩ := ht ⟨_, p⟩
    exact ite_eq_left (iv.mpr ⟨lo, hi.trans_le ((div_le_iff₀ hd).mp (Nat.le_ceil _))⟩)

private lemma zone_union {J : Cut Pole} {B} (hb : 0 ≤ B) (bound : ∀ z, J.val z ≤ B)
    (a : ℤ → ℝ) {w : ℝ} (hw : 0 ≤ w) (l : Finset ℤ) :
    ∃ U : Zone, (∀ k ∈ l, ∀ t ∈ Set.Ico (a k) (a k + w), t ∈ U) ∧
      wd (piece U J) ≤ B * (l.card * w) := by
  classical
  induction l using Finset.induction_on with
  | empty =>
    refine ⟨⊥, by simp, ?_⟩
    change mass (Zone.cut ⊥ J.val) ≤ _
    simp
  | @insert k l hk ih =>
    obtain ⟨U, kU, c⟩ := ih
    let V := interval (a k) (a k + w)
    refine ⟨V ∪ U, ?_, ?_⟩
    · intro i hi t ht
      obtain rfl|hi := Finset.mem_insert.mp hi
      · exact .inl ht
      exact .inr (kU i hi t ht)
    suffices h : (V ∪ U).cut J.val ≤ U.cut J.val + B • Pole.band (a k) (a k + w) by
      refine (OrderHomClass.mono mass h).trans ?_
      rw [map_add, Finset.card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, mul_add]
      exact add_le_add c (by simp [hw])
    rintro (_|z)
    · simp
    by_cases hz : z.t ∈ V
    · rw [cut_inr, ite_eq_left (show z.t ∈ V ∪ U from .inl hz)]
      simp [Pole.band_inr, iv.mp hz]
      exact (bound _).trans (le_add_of_nonneg_left (U.cut_nonneg J.2 _))
    · rw [cut_inr, Pole.add_apply, cut_inr]
      apply le_add_of_le_of_nonneg _ (mul_nonneg hb (Pole.band_nonneg _ _ _))
      split
      next h => rw [ite_eq_left ((Zone.mem_union _ _).mp h |>.resolve_left hz)]
      next => exact ite_nonneg (J.2 _) le_rfl

private def fuel (L B : ℝ) := B * (10001 * (1 + L) * 5)

private lemma shadow (i : ι) (I J : Cut Pole)
    (t : (f.gap i).Side I.val J.val)
    {B} (hb : 0 ≤ B) (bound : ∀ z, J.val z ≤ B)
    (n : ℕ) :
    ∃ K : Cut Pole,
      (f.gap i).Side (piece (cell ((f.g i).d (f.r i)) n) I).val K.val ∧
      (∀ z, K.val z ≠ 0 → K.val z = J.val z) ∧
      copies (f.r i) • wd K ≤ fuel (f.L i) B := by
  let d := (f.g i).d (f.r i)
  have hd : 0 < d := Ticks.d_pos ..
  let a k := n * d - (f.g i).atBin k - 2 * d
  obtain ⟨U, hu, c⟩ := zone_union hb bound a (by positivity : 0 ≤ d * 5)
    (walls (f.g i) (f.L i))
  refine ⟨piece U J, ?_, ?_, ?_⟩
  · rw [piece_val, piece_val]
    have eq : Uᶜᶜ = U := by ext; simp
    rw [← eq]
    apply miss _ _ t
    intro x hx y hy h
    obtain ⟨k, hk, lt⟩ := f.projects i h
    change x ∈ cell d n at hx
    obtain ⟨lo, hi⟩ := iv.mp hx
    obtain ⟨p, q⟩ := abs_lt.mp lt
    exact hy (hu k hk y ⟨by unfold a; linarith, by unfold a; linarith⟩)
  · rw [piece_val]
    rintro (_|z)
    · simp
    · rw [cut_inr]; split <;> simp
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left c (by positivity)).trans ?_
    rw [mul_left_comm, ← mul_assoc _ d, ← mul_assoc _ _ 5, fuel]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (wall_cost _ _ (f.hL i)) (by norm_num)) hb

private lemma awayAnchor (I : Cut Pole) (h : I.val.IsAnchor) : Away I := by
  rintro (_|_)
  · exact .inl (h _)
  · right; simp [Pole.H]

lemma Fleet.regatta {L} (hl : ExpLin u L) :
    ∃ fee, ExpLin u fee ∧
      ∀ i, Nonempty (Regatta (f.gap i) (L i) (fee i) (copies (f.r i))) := by
  obtain ⟨w, z, detect, test⟩ := pins_for f.costp f.short f.hp (fun i => (f.ok i).le) hl
  obtain ⟨A, depth, cells⟩ := Marker.deep (hl.add w.val.expLin)
  obtain ⟨B, transfer⟩ := A.transfer f.costp f.short
  obtain ⟨T, ht, height⟩ := B.ctrl.pole_bound
  have hf : ExpLin u (fun i => fuel (f.L i) (T i)) :=
    ht.mul (((ExpLin.const ..).mul ((ExpLin.const ..).add f.costL.expLin)).mul (.const ..))
  refine ⟨_, (mass A.pole).expLin.max hf, fun i => ?_⟩
  let d := (f.g i).d (f.r i)
  let I : Cut Pole := ⟨_, A.nonneg i⟩
  let J : Cut Pole := ⟨_, B.nonneg i⟩
  have eq := parcel (d := d) (Ticks.d_pos ..) I (A.anchor i) (cells i)
  have t : (f.gap i).Side I.val J.val :=
    (transfer i).mono (f.ok i).le le_rfl le_rfl (A.anchor i) (B.anchor i)
  choose K small slice cost using shadow f i I J t (height i).nonneg
    (fun z => le_of_abs_le ((height i).depth z))
  exact ⟨{
    n := ⌈1 / d⌉₊
    F := pins w i
    G := pins z i
    I := fun n => piece (cell d n) I
    J := J
    K := K
    detect := detect i
    guard := test i
    mark := by rw [eq, wd_pins]; exact depth i
    costI := by rw [eq]; exact le_max_left ..
    costK := fun n _ => le_max_of_le_right (cost n)
    transfer := by rw [eq]; exact t
    awayI := by rw [eq]; exact awayAnchor I (A.anchor i)
    awayJ := awayAnchor J (B.anchor i)
    awayF := away_pins _ _
    awayG := away_pins _ _
    split := pin_apart (B.anchor i) _ _
    small := fun n _ => small n
    slice := fun n _ => slice n }⟩

end BSD.P4.Time.Packing

end OAI.NumberTheory.BirchSwinnertonDyer
