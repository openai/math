module

public import OAI.NumberTheory.BSD.C04.G.B.Scale
import OAI.NumberTheory.BSD.C04.Down.Flag
import OAI.NumberTheory.BSD.C04.G.S.Match

/-!
# Geometry of shape tests

* Boxes complemented in a Game.
* Tiles and stripe: small moments, covariance, common flat.
* Band-halving and price.
* Splitting in a pair of labels on one y axis. Via the criterion in
  `Split`, cuts are complemented.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.G.Shapes

open ShaFiniteness HeckeWeil.AR RankCircuits RankCircuits.EC Tiles

variable {E : Geo} {b : GRW} {C : ℝ} (g : Game E b C)
variable {B B' : Box} {c c' : Selector} {P : Fin b.g → Pt}
variable {s : Fin b.g → ℝ}

lemma apart (hm : B.m ≤ b.W) (hm' : B'.m ≤ b.W)
    (hc : c.Ok g.K) (hc' : c'.Ok g.K)
    (hP : g.PointsOK P) (d : B.Apart B')
    (hsum : B.m / (b.W * c.deg) + B'.m / (b.W * c'.deg) ≤ 1) :
    Disjoint ((g.probes.rep B c P).cut ⊤) ((g.probes.rep B' c' P).cut ⊤) := by
  exact (g.law.rep_indep
    (fun i : Bool => bif i then B else B')
    (fun i : Bool => bif i then c else c')
    (fun _ => P) (by rintro (_|_); exact hm'; exact hm)
    (by rintro (_|_); exact hc'; exact hc)
    (fun _ => hP)
    (by rintro (_|_) (_|_) h
        · exact (h rfl).elim
        · exact .inl d.symm
        · exact .inl d
        · exact (h rfl).elim)
    (by rw [Fintype.sum_bool]; exact hsum)).pairwiseDisjoint (by decide : true ≠ false)

lemma mass_le_one (hm : B.m ≤ b.W) (hc : c.Ok g.K) (hP : g.PointsOK P) :
    B.m / (b.W * c.deg) ≤ 1 := by
  rw [← g.law.rep_len hm hc hP, ← g.law.rank]
  exact (len_mono le_top).trans len_top.le

lemma complemented (hm : B.m ≤ b.W) (hc : c.Ok g.K) (hP : g.PointsOK P) :
    IsComplemented ((g.probes.rep B c P).cut ⊤) := by
  rcases (mass_le_one g hm hc hP).eq_or_lt with e|l
  · have : (g.probes.rep B c P).cut ⊤ = ⊤ := by
      apply eq_of_len_eq le_top
      rw [g.law.rep_len hm hc hP, e, len_top, g.law.rank]
    rw [this]
    exact isComplemented_top
  let m := B.m / (b.W * c.deg)
  have hw : (0 : ℝ) < b.W := by exact_mod_cast b.W_pos
  let I := B.band.shift B.band.ell
  let D : Box := ⟨I, (1-m) * b.W / I.ell,
    div_pos (mul_pos (sub_pos.mpr l) hw) I.ell_pos⟩
  have ha : B.Apart D := by
    left
    change _ ≤ B.band.lo + B.band.ell
    simp [Band.ell]
  have e : D.m = (1-m) * b.W := div_mul_cancel₀ _ I.ell_pos.ne'
  have hd : D.m ≤ b.W := by
    have : 0 ≤ m := by unfold m; rw [← g.law.rep_len hm hc hP]; exact len_nonneg _
    rw [e]
    exact mul_le_of_le_one_left hw.le (sub_le_self _ this)
  have s : m + D.m / (b.W * Selector.all.deg) = 1 := by
    rw [e, Selector.deg, Nat.cast_one, mul_one, mul_div_cancel_right₀ _ hw.ne',
        add_sub_cancel]
  have hc' : Selector.all.Ok g.K := trivial
  have d := apart g hm hd hc hc' hP ha s.le
  refine ⟨_, d, codisjoint_iff.mpr (eq_of_len_eq le_top ?_)⟩
  rw [len_top, g.law.rank, ← zero_add (len _), ← len_bot (L := g.A.L), ← d.eq_bot, len_val,
      g.law.rep_len hm hc hP, g.law.rep_len hd hc' hP]
  exact s

lemma cap (B c P) (hs : ∀ i, 0 ≤ s i) : InCap 0 1 (g.probes.shape B c P s) :=
  DownRep.flag_cap _ (shapeScore_antitone B.pos.le hs) zero_le_one
    (fun _ hx => (shapeScore_mem hs hx).2)

lemma cut_shape (B c P) (hs : ∀ i, 0 ≤ s i) {t : ℝ} (ht : 0 < t) :
    cut (g.probes.shape B c P s) t =
      (g.probes.rep B c P).cut (Age.atLeast (shapeScore B.h s) t) :=
  DownRep.cut_flag_pos _ (shapeScore_antitone B.pos.le hs) ht

def tile (B : Box) (c : Selector) (P : Fin b.g → Pt) (hs : ∀ i, 0 ≤ s i) : Tile g.A.L where
  box := (g.probes.rep B c P).cut ⊤
  f := g.probes.shape B c P s
  nonneg := by simpa only [anchor_zero] using (cap g B c P hs).1
  cut_le ht := by
    rw [cut_shape _ _ _ _ hs ht]
    exact DownRep.cut_mono _ le_top

lemma tile_le (l : B' ≤ B) (e : B'.h = B.h)
    (hm : B.m ≤ b.W) (hc : c.Ok g.K) (hP : g.PointsOK P) (hs : ∀ i, 0 ≤ s i) :
    (tile g B' c P hs).box ≤ (tile g B c P hs).box ∧
    (tile g B' c P hs).f ≤ (tile g B c P hs).f := by
  have h := g.law.rep_mono l hm hc hc (fun _ h => h) hP
  refine ⟨h ⊤, le_iff_cut.mpr fun t => ?_⟩
  rcases le_or_gt t 0 with ht|ht
  · rw [Tile.top _ ht, Tile.top _ ht]
  · simp only [tile, cut_shape _ _ _ _ hs ht]
    rw [show shapeScore B'.h s = shapeScore B.h s by rw [e]]
    exact h _

open MeasureTheory

lemma tile_len (hm : B.m ≤ b.W) (hc : c.Ok g.K) (hP : g.PointsOK P) (hs : ∀ i, 0 ≤ s i) :
    len (tile g B c P hs).f = B.m / (b.W * c.deg) *
      ∫ x, shapeScore B.h s x ∂ageMeasure B.h (fun _ => b.R) := by
  rw [← g.law.rep_len hm hc hP]
  exact DownRep.len_flag _ (shapeScore_antitone B.pos.le hs) (fun _ => le_max_right ..)

structure Halves (D F B : Box) : Prop where
  lo : D.band.lo = B.band.lo
  hi : F.band.hi = B.band.hi
  mid : D.band.hi = F.band.lo
  left_h : D.h = B.h
  right_h : F.h = B.h

namespace Halves
variable {D F : Box}

lemma left (h : Halves D F B) : D ≤ B :=
  ⟨⟨h.lo.ge, h.mid.le.trans (F.band.lt.le.trans h.hi.le)⟩, h.left_h.le⟩

lemma right (h : Halves D F B) : F ≤ B :=
  ⟨⟨h.lo.ge.trans (D.band.lt.le.trans h.mid.le), h.hi.le⟩, h.right_h.le⟩

lemma mass (h : Halves D F B) : D.m + F.m = B.m := by
  unfold Box.m Band.ell
  rw [h.lo, h.mid, h.hi, h.left_h, h.right_h]
  ring

lemma tiles (h : Halves D F B)
    (hm : B.m ≤ b.W) (hc : c.Ok g.K) (hP : g.PointsOK P) (hs : ∀ i, 0 ≤ s i) :
    Tile.Split (tile g D c P hs) (tile g F c P hs) (tile g B c P hs) := by
  obtain ⟨lb, lf⟩ := tile_le g h.left h.left_h hm hc hP hs
  obtain ⟨rb, rf⟩ := tile_le g h.right h.right_h hm hc hP hs
  have lm := (Box.m_mono h.left).trans hm
  have rm := (Box.m_mono h.right).trans hm
  refine Tile.Split.of_len lb rb ?_ lf rf ?_
  · exact apart g lm rm hc hc hP (.inl h.mid.le)
      (by rw [← add_div, h.mass]; exact mass_le_one g hm hc hP)
  · rw [tile_len g hm hc hP, tile_len g lm hc hP, tile_len g rm hc hP,
        h.left_h, h.right_h, ← add_mul, ← add_div, h.mass]

end Halves

section

open scoped Round

variable (j : g.r.J)

lemma slope (i) : 0 ≤ g.r.smallSlope j i := (g.r.smallSlope_pos j i).le

lemma small_len (lo : ℝ) (hP : g.PointsOK P) :
    len (g.small j lo P) = g.r.m j := by
  refine (tile_len g (g.r.smallBox_m_le j lo) g.sel_ok hP (slope g j)).trans ?_
  rw [g.sel_deg]
  refine (Scale.small g.r j _ rfl continuous_id rfl).trans ?_
  rw [Round.smallBox_ell, div_self (g.r.ell_pos j).ne', one_mul, Round.m, g.mu_eq]
  rfl

lemma small_size_sq (hm : B.m ≤ b.W) (e : B.h = g.r.ell j) (hP : g.PointsOK P) :
    size (g.probes.shape B g.sel P (g.r.smallSlope j)) ^ 2 =
      B.band.ell / g.r.ell j * g.r.sigma j ^ 2 := by
  rw [Probes.shape, DownRep.size_sq_flag _ (shapeScore_antitone B.pos.le (slope g j))
    (fun _ => le_max_right ..), g.law.rep_len hm g.sel_ok hP, g.sel_deg,
    Round.sigma_sq, g.nu_eq]
  exact Scale.small g.r j B e (f := fun x => x^2) (continuous_id.pow _) (by norm_num)

lemma small_size (lo : ℝ) (hP : g.PointsOK P) :
    size (g.small j lo P) = g.r.sigma j := by
  rw [← sq_eq_sq₀ (size_nonneg _) (g.r.sigma_pos j).le, Game.small,
      small_size_sq g j (g.r.smallBox_m_le j lo) rfl hP, Round.smallBox_ell,
      div_self (g.r.ell_pos j).ne', one_mul]

def interval {x y : ℝ} (h : Valid (g.r.ell j) x y) : Box :=
  ⟨⟨x, y, h.1, (sub_le_iff_le_add'.mpr h.2).trans
    (by simpa only [Round.smallBox_ell] using (g.r.smallBox j x).band.ell_le)⟩,
   _, g.r.ell_pos j⟩

lemma interval_le {x y : ℝ} (h : Valid (g.r.ell j) x y) :
    interval g j h ≤ g.r.smallBox j x := ⟨⟨le_rfl, h.2⟩, le_rfl⟩

lemma interval_m {x y : ℝ} (h : Valid (g.r.ell j) x y) :
    (interval g j h).m ≤ b.W :=
  (Box.m_mono (interval_le g j h)).trans (g.r.smallBox_m_le j x)

lemma interval_half {x y : ℝ} (h : Valid (g.r.ell j) x y) :
    (interval g j h).m / (b.W * g.sel.deg) ≤ 1/2 := by
  rw [g.sel_deg]
  refine (div_le_div_of_nonneg_right (Box.m_mono (interval_le g j h)) (by positivity)).trans ?_
  rw [Round.smallBox_m]
  money

def stripe (hP : g.PointsOK P) : Stripe g.A.L (g.r.ell j) (g.r.sigma j ^ 2) where
  pos := g.r.ell_pos j
  tile h := tile g (interval g j h) g.sel P (slope g j)
  size_sq h := small_size_sq g j (interval_m g j h) rfl hP
  split h _ _ := Halves.tiles g (by exact ⟨rfl,rfl,rfl,rfl,rfl⟩)
    (interval_m g j h) g.sel_ok hP (slope g j)
  disjoint h k l := apart g (interval_m g j h) (interval_m g j k) g.sel_ok g.sel_ok hP
    (.inl l) ((add_le_add (interval_half g j h) (interval_half g j k)).trans (by norm_num))

end

lemma call (hm : B.m ≤ b.W) (hc : c.Ok g.K) (hP : g.PointsOK P) (hs : ∀ i, 0 ≤ s i)
    {t : ℝ} (ht : 0 ≤ t) :
    gap (g.probes.shape B c P s) (anchor t) = B.m / (b.W * c.deg) *
      ∫ x, max (shapeScore B.h s x - t) 0 ∂ageMeasure B.h (fun _ => b.R) := by
  have hf := shapeScore_antitone B.pos.le hs
  have ha : Antitone (fun x => shapeScore B.h s x + -t) :=
    fun _ _ h => add_le_add (hf h) le_rfl
  rw [← gap_shift _ _ (-t), shift_anchor, add_neg_cancel, anchor_zero,
    gap_eq_sup, len_zero, sub_zero, Probes.shape, DownRep.shift_flag _ hf (neg_nonpos.mpr ht),
    ← DownRep.flag_posPart _ ha, ← g.law.rep_len hm hc hP]
  exact DownRep.len_flag _ (fun _ _ h => max_le_max (ha h) le_rfl)
    (fun _ => le_max_right ..)

lemma halve (B : Box) :
    ∃ D F, Halves D F B ∧ D.band.ell ≤ B.band.ell/2 ∧ F.band.ell ≤ B.band.ell/2 := by
  let a := B.band.lo
  let b := B.band.hi
  have lt : a < b := B.band.lt
  have h : b - a ≤ 0.54 := B.band.short
  refine ⟨⟨⟨a, (a+b)/2, by linarith, by linarith⟩, _, B.pos⟩,
    ⟨⟨(a+b)/2, b, by linarith, by linarith⟩, _, B.pos⟩, ⟨rfl,rfl,rfl,rfl,rfl⟩, ?_, ?_⟩ <;>
    dsimp only [Band.ell, a, b] <;> exact le_of_eq (by ring)

lemma points {c : Tint} (hc : c.F ≤ g.K) (hP : ∀ i, P i ∈ Defined E c.F.field) :
    g.PointsOK P := fun i => Defined.mono (C02.NF.le_def.mp hc) (hP i)

open Scale

lemma finer (t : ℝ) (x : ProbeGen E b) (hx : 0 < loss x) :
    ∃ y u : ProbeGen E b,
      loss y ≤ loss x / 2 ∧ loss u ≤ loss x / 2 ∧
      price t x = price t y + price t u ∧
      ∃ K, ∀ {C : ℝ} (g : Game E b C), K ≤ g.K →
        g.probes.eval x = cadd (g.probes.eval y) (g.probes.eval u) := by
  cases x with
  | digit => exact (lt_irrefl (0 : ℝ) hx).elim
  | shape B c P s hm hP hs =>
    obtain ⟨D,F,h,l,r⟩ := halve B
    refine ⟨.shape D c P s ((Box.m_mono h.left).trans hm) hP hs,
      .shape F c P s ((Box.m_mono h.right).trans hm) hP hs, l, r, ?_,
      c.F, fun g hc => ?_⟩
    · rw [price, price, price, h.left_h, h.right_h, ← add_mul, ← add_div, h.mass]
    · exact (h.tiles g hm (c := .tint c) hc (points g hc hP) hs).sum.symm

/-- Extend from generated sublattice to arbitrary cuts. -/
private lemma cover {ι : Type} [Fintype ι] {h : ℝ} {a : ι → ℝ}
    {L : Type*} [RankLat L] (D : DownRep h a L) {S : Set L}
    (hb : ⊥ ∈ S)
    (hu : ∀ t ∈ Set.Icc 0 h, D.cut (Age.uPrefix t) ∈ S)
    (hy : ∀ i, ∀ t ∈ Set.Icc 0 (a i), D.cut (Age.yPrefix i t) ∈ S)
    (hc : Built.Complemented S)
    (s : LowerSet (Age ι)) : IsComplemented (D.cut s) := by
  classical
  have e : D.cut (⨆ n, ⨆ z ∈ Age.corners h a s n, z.rect) = D.cut s :=
    D.cut_eq_ae ((Age.corners_ae_eq h a s).mono fun _ hx => Iff.of_eq hx)
  simp_rw [DownRep.cut_iSup, ← Finset.sup_eq_iSup] at e
  have hm : Monotone fun i => (Age.corners h a s i).sup (fun z => D.cut (Age.rect z)) :=
    fun _ _ l => Finset.sup_mono (Age.corners_mono l)
  rw [← e]
  refine complemented_tendsto hm (tendsto_atTop_iSup hm) fun n =>
    hc _ (Finset.sup_induction (.gen hb) (fun _ x _ => x.sup) fun z hz => ?_)
  obtain ⟨hz, _⟩ := Age.corners_spec hz
  obtain ⟨hu', hy'⟩ := mem_ageBox.mp hz
  rw [D.cut_rect, ← Finset.inf_univ_eq_iInf]
  generalize (Finset.univ : Finset ι) = t
  induction t using Finset.induction with
  | empty =>
    rw [Finset.inf_empty, inf_top_eq]
    exact .gen (hu _ ⟨hu'.1.le, hu'.2.le⟩)
  | @insert i _ _ ih =>
    rw [Finset.inf_insert, inf_left_comm]
    exact Built.inf (.gen (hy i _ ⟨(hy' i).1.le, (hy' i).2.le⟩)) ih

open Age

local notation "D" => g.probes.rep B c

private lemma Rpos (b : GRW) : (0 : ℝ) < b.R := by exact_mod_cast b.R_pos

private lemma u_all : (D P).cut (uPrefix B.h) = (D P).cut ⊤ :=
  (D P).cut_eq fun _ hx => iff_of_true (mem_uPrefix.mpr (mem_ageBox.mp hx).1.2) trivial

private lemma u_bot : (D P).cut (uPrefix 0) = ⊥ := by
  rw [← len_eq_zero, (D P).len_cut, real_uPrefix (fun _ => Rpos b),
      min_eq_left B.pos.le, max_self, zero_div, mul_zero]

private lemma u_complemented (hm : B.m ≤ b.W) (hc : c.Ok g.K) (hP : g.PointsOK P)
    {t : ℝ} (ht : t ∈ Set.Icc 0 B.h) : IsComplemented ((D P).cut (uPrefix t)) := by
  rcases ht.1.eq_or_lt with e|h
  · rw [← e, u_bot]
    exact isComplemented_bot
  let A : Box := ⟨B.band, t, h⟩
  have ha : A ≤ B := ⟨le_rfl, ht.2⟩
  have hm' := (Box.m_mono ha).trans hm
  have e : (g.probes.rep A c P).cut ⊤ = (D P).cut (uPrefix t) := by
    apply eq_of_len_eq
    · rw [← u_all]
      exact g.law.rep_mono ha hm hc hc (fun _ h => h) hP _
    · rw [(D P).len_cut, real_uPrefix (fun _ => Rpos b), g.law.rep_len hm hc hP,
          g.law.rep_len hm' hc hP, min_eq_left ht.2, max_eq_left ht.1]
      dsimp only [Box.m, A]
      rw [div_mul_eq_mul_div, mul_right_comm B.h, mul_div_cancel₀ t B.pos.ne']
  rw [← e]
  exact complemented g hm' hc hP

section

variable {Q : Fin b.g → Pt} {i : Fin b.g}

private def Independent (i : Fin b.g) (s : LowerSet (Age (Fin b.g))) : Prop :=
  ∀ x y : Age (Fin b.g), x.1 = y.1 → (∀ j ≠ i, x.2 j = y.2 j) → x ∈ s → y ∈ s

private lemma y_congr (hm : B.m ≤ b.W) (hc : c.Ok g.K)
    (hP : g.PointsOK P) (hQ : g.PointsOK Q) (e : P i = Q i) (t : ℝ) :
    (D P).cut (yPrefix i t) = (D Q).cut (yPrefix i t) :=
  g.law.rep_congr hm hc hP hQ _ <| by
    intro u y y' h
    rw [mem_yPrefix, mem_yPrefix]
    change y i < t → y' i < t
    rw [h i e]
    exact id

private lemma y_cmp (t u : ℝ) :
    (D P).cut (yPrefix i t) ≤ (D P).cut (yPrefix i u) ∨
      (D P).cut (yPrefix i u) ≤ (D P).cut (yPrefix i t) := by
  have mono : Monotone fun t => (D P).cut (yPrefix i t) := fun _ _ h =>
    (D P).cut_mono fun _ hx => mem_yPrefix.mpr ((mem_yPrefix.mp hx).trans_le h)
  exact (le_total t u).imp (fun h => mono h) (fun h => mono h)

private lemma y_len (hm : B.m ≤ b.W) (hc : c.Ok g.K)
    (hP : g.PointsOK P) (hQ : g.PointsOK Q) {s} (hs : Independent i s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (b.R : ℝ)) :
    len ((D P).cut s ⊓ (D Q).cut (yPrefix i t)) = t / b.R * len ((D P).cut s) := by
  let R j := if j = i then Q j else P j
  have hR : g.PointsOK R := by
    intro j
    dsimp [R]
    split
    · exact hQ j
    · exact hP j
  have e : (D P).cut s = (D R).cut s :=
    g.law.rep_congr hm hc hP hR _ fun _ _ _ h =>
      hs _ _ rfl (fun j hj => h j (ite_eq_right hj).symm)
  rw [e, y_congr g hm hc hQ hR (ite_eq_left rfl).symm]
  exact Search.len_yPrefix (D R) (fun _ => Rpos b) i s hs ht

private lemma y_split (hm : B.m ≤ b.W) (hc : c.Ok g.K)
    (hP : g.PointsOK P) (hQ : g.PointsOK Q)
    (hne : P i ≠ Q i)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : t + u = b.R) :
    YSplit g B c P Q i ((D P).cut (yPrefix i t)) ((D Q).cut (yPrefix i u)) := by
  let p := (D P).cut (yPrefix i t)
  let q := (D Q).cut (yPrefix i u)
  have d : Disjoint p q :=
    (g.law.prefix_indep hm hc (fun j : Bool => bif j then P else Q)
      (fun j => bif j then t else u) i
      (by rintro (_|_); exact hQ; exact hP)
      (by rintro (_|_); exact hu; exact ht)
      (by rw [Fintype.sum_bool]; exact hs.le)
      (by rintro (_|_) (_|_) e
          · rfl
          · exact (hne e.symm).elim
          · exact (hne e).elim
          · rfl)).pairwiseDisjoint (by decide : true ≠ false)
  have split {R s} (hR : g.PointsOK R) (h : Independent i s) :
      SplitAlong p q ((D R).cut s) := by
    apply SplitAlong.of_rank d
    dsimp only [p, q]
    rw [y_len g hm hc hR hP h ⟨ht, by rw [← hs]; exact le_add_of_nonneg_right hu⟩,
      y_len g hm hc hR hQ h ⟨hu, by rw [← hs]; exact le_add_of_nonneg_left ht⟩,
      ← add_mul, ← add_div, hs, div_self (Rpos b).ne', one_mul]
  have sup {R} (hR : g.PointsOK R) : p ⊔ q = (D R).cut ⊤ := by
    have e {A} (hA : g.PointsOK A) : (D R).cut ⊤ = (D A).cut ⊤ :=
      g.law.rep_congr hm hc hR hA ⊤ (fun _ _ _ _ _ => trivial)
    have lp : p ≤ (D R).cut ⊤ := by rw [e hP]; exact (D P).cut_mono le_top
    have lq : q ≤ (D R).cut ⊤ := by rw [e hQ]; exact (D Q).cut_mono le_top
    simpa only [SplitAlong, inf_eq_right.mpr lp, inf_eq_right.mpr lq]
      using split (s := ⊤) hR (fun _ _ _ _ _ => trivial)
  refine ⟨d, sup, fun hR _ => split hR ?_, ?_⟩
  · intro x y e _
    rw [mem_uPrefix, mem_uPrefix, e]
    exact id
  intro R hR j h a
  by_cases e : i = j
  · subst j
    have l : (D R).cut (yPrefix i a) ≤ p ⊔ q := by
      rw [sup hR]; exact (D R).cut_mono le_top
    rcases h rfl with h|h
    · rw [y_congr g hm hc hR hP h] at l ⊢
      rcases y_cmp g (B := B) (c := c) (P := P) (i := i) a t with e|e
      · exact .of_le_left e
      · exact .of_ge_left e l
    · rw [y_congr g hm hc hR hQ h] at l ⊢
      rcases y_cmp g (B := B) (c := c) (P := Q) (i := i) a u with e|e
      · exact .of_le_right e
      · exact .of_ge_right e l
  · apply split hR
    intro x y _ h
    rw [mem_yPrefix, mem_yPrefix, h j (Ne.symm e)]
    exact id

private lemma other (P : Fin b.g → Pt) (i) : ∃ Q, g.PointsOK Q ∧ P i ≠ Q i := by
  by_cases e : P i = g.fallback
  · refine ⟨fun _ => 0, fun _ => (Defined E g.K.field).zero_mem, fun h => ?_⟩
    exact g.fallback_not_grid (by rw [← e, h]; exact (grid _).zero_mem)
  · exact ⟨fun _ => g.fallback, fun _ => g.fallback_ok, e⟩

private lemma cut_complemented (hm : B.m ≤ b.W) (hc : c.Ok g.K) (hP : g.PointsOK P)
    (s) : IsComplemented ((D P).cut s) := by
  let S := (fun t => (D P).cut (uPrefix t)) '' Set.Icc 0 B.h
  let T := {p | ∃ i, ∃ t ∈ Set.Icc 0 (b.R : ℝ), (D P).cut (yPrefix i t) = p}
  have hb : ⊥ ∈ S := ⟨_, ⟨le_rfl, B.pos.le⟩, u_bot g⟩
  have hS : Built.Complemented S := by
    apply Built.Complemented.chain
    · rintro _ ⟨t, ht, rfl⟩
      exact u_complemented g hm hc hP ht
    · have mono : Monotone fun t => (D P).cut (uPrefix t) := fun _ _ h =>
        (D P).cut_mono fun _ hx => mem_uPrefix.mpr ((mem_uPrefix.mp hx).trans_le h)
      rintro _ ⟨t, _, rfl⟩ _ ⟨u, _, rfl⟩
      exact (le_total t u).imp (fun h => mono h) (fun h => mono h)
  refine cover (D P) (S := S ∪ T) (.inl hb) (fun t h => .inl ⟨t,h,rfl⟩)
    (fun i t h => .inr ⟨i,t,h,rfl⟩) (hS.union hb ?_) s
  rintro _ ⟨i,t,ht,rfl⟩
  obtain ⟨Q,hQ,hne⟩ := other g P i
  have y := y_split g hm hc hP hQ hne ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel ..)
  refine ⟨_, ?_, y.disjoint, ?_⟩
  · rw [y.sup hP]
    exact ⟨_, ⟨B.pos.le, le_rfl⟩, u_all g⟩
  · rintro _ (⟨u, _, rfl⟩|⟨j,u,_,rfl⟩)
    · exact y.uPrefix hP u
    · exact y.yPrefix hP j (fun _ => .inl rfl) u

lemma geometry : g.Geometry where
  ySplit hm hc _ _ hP hQ _ hne _ _ ht hu hs := y_split g hm hc hP hQ hne ht hu hs
  shape_cap B c P _ hs := cap g B c P hs
  cut_shape B c P _ hs := cut_shape g B c P hs
  split_shape {B} _ _ _ hm hc hP hs t := by
    rw [Probes.shape, DownRep.cut_flag _ (shapeScore_antitone B.pos.le hs)]
    split
    · exact isComplemented_top
    · exact cut_complemented g hm hc hP _
  small_cap j x P := cap g _ _ P (slope g j)
  small_len j x _ hP := small_len g j x hP
  small_size j x _ hP := small_size g j x hP
  small_pair j x y _ hP := (stripe g j hP).pair_eq x y
  small_flat j x _ hP := (stripe g j hP).flat x

end

end OAI.NumberTheory.BSD.C04.G.Shapes

namespace OAI.NumberTheory.BSD.C04.G

theorem geometryGap : GeometryGap where
  geom := Shapes.geometry

end OAI.NumberTheory.BSD.C04.G
