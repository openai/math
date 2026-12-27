module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Plane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Move

/-!
# Contraction rates of planes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat Filter Topology Mat
open scoped Classical ENNReal

variable {J K : Type} [Field K] {A B C D : Shape J} {m : Hub J K}

/- e points towards the partner. -/

namespace Hub
variable (m)

theorem pair_edge (e : Axis) {d} (hd : 0 < d)
    (F : Col m A) (G : Col m B) :
    m.Edge 0 (pos e d) F.deck (G.deck.atPos (pos e d)) d :=
  edge (by simp [hd.le]) F.near (G.near.atPos _)

end Hub

open Plane

theorem exists_rate (e : Axis) (n : J → ℕ) (d : ℝ) :
    ∃ r : Plane m A → Plane m A → ℝ≥0∞,
      0 < d → ∀ {B C} (F : Col m B) (G : Col m C) (x : Mat A B K) (y : Mat A C K),
        r (span F x) (span G y) =
        m.w d (tariff n d) F.deck (G.deck.atPos (pos e d)) (x.tr ◆ y) := by
  by_cases hd : 0 < d
  · rw [show (0:ℝ) < d ↔ True from iff_true_intro hd]
    simp only [true_implies]
    have h := exists_lift₂ (A:=A) (C:=A)
      (m:=m) (fun F x G y => m.w d (tariff n d) F.deck (G.deck.atPos (pos e d)) (x.tr ◆ y)) ?_
    · obtain ⟨r,hr⟩ := h; exact ⟨r,fun _ _ _ _ => hr ..⟩
    intro B B' C C' F F' G G' x x' y y' hx hy
    obtain ⟨f,hf,rfl⟩ := span_le.mp hx
    obtain ⟨g,hg,rfl⟩ := span_le.mp hy

    rw [tr_mm,mm_assoc,← mm_assoc x'.tr]
    exact (hf.tr.raw.left hd _ _).trans ((hg.place _).right hd _ _)
  · exact ⟨fun _ _ => 0,fun h => (hd h).elim⟩

/-- Q in wire units n. -/
def rate (e : Axis) (n : J → ℕ) (d : ℝ) : Plane m A → Plane m A → ℝ≥0∞ :=
  (exists_rate e n d).choose

variable {e : Axis} {n : J → ℕ} {d : ℝ}

theorem rate_span (hd : 0 < d) (F : Col m B) (G : Col m C)
    (x : Mat A B K) (y : Mat A C K) :
    rate e n d (span F x) (span G y) =
      m.w d (tariff n d) F.deck (G.deck.atPos (pos e d)) (x.tr ◆ y) :=
  (exists_rate e n d).choose_spec hd ..

theorem rate_rev (hd : 0 < d) (p q : Plane m A) :
    rate (rev e) n d q p = rate e n d p q := by
  induction p; induction q
  rw [rate_span hd,rate_span hd,pos_rev,← m.w_atPos (pos e d),Deck.atPos_atPos,neg_add_cancel,
      Deck.atPos_zero,← m.w_tr,tr_mm,tr_tr]


section
variable (hd : 0 < d)
include hd

theorem rate_act (p : Plane m A) (q : Plane m B) (a : Mat B A K) :
    rate e n d (act a p) q = rate e n d p (act a.tr q) := by
  induction p; induction q; simp [rate_span hd]

theorem rate_shift (v) (p q : Plane m A) :
    rate e n d (shift v p) q = fire d (↑v) * rate e n d p q := by
  induction p; induction q; simp [rate_span hd,m.w_cash]

theorem rate_shift' (v) (p q : Plane m A) :
    rate e n d p (shift v q) = fire d (↑v) * rate e n d p q := by
  rw [← rate_rev hd, rate_shift hd, rate_rev hd]

theorem rate_mono {p p' q q' : Plane m A}
    (hp : p ≤ p') (hq : q ≤ q') :
    rate e n d p q ≤ rate e n d p' q' := by
  induction p; induction p'; induction q; induction q'
  rename_i x _ F' x' _ G y _ G' y'
  obtain ⟨f,hf,rfl⟩ := span_le.mp hp
  obtain ⟨g,hg,rfl⟩ := span_le.mp hq
  rw [rate_span hd,rate_span hd,tr_mm,mm_assoc,← mm_assoc x'.tr]
  exact (hf.tr.raw.left hd _ _).trans ((hg.place _).right hd _ _)

theorem rate_bot (p : Plane m A) :
    rate e n d ⊥ p = 0 := by
  induction p; rw [← span_zero (m.here 0), rate_span hd]; simp

theorem rate_bot' (p : Plane m A) :
    rate e n d p ⊥ = 0 := by rw [← rate_rev hd,rate_bot hd]


theorem rate_sum (p q : Plane m A) (p' q' : Plane m B) :
    rate e n d (p.sum p') (q.sum q') = rate e n d p q + rate e n d p' q' := by
  induction p; induction q; induction p'; induction q'
  rw [sum_span,sum_span,rate_span hd,rate_span hd,rate_span hd,tr_bidi,bidi_mm]
  exact (m.pair_edge e hd _ _).bidi hd (Col.stack _ _).raw ((Col.stack _ _).place _) ..

theorem rate_sup (p p' q : Plane m A) :
    rate e n d (p ⊔ p') q ≤ rate e n d p q + rate e n d p' q := by
  induction p; induction p'; induction q
  rename_i F x _ G y _ H z
  rw [sup_span,rate_span hd,rate_span hd,rate_span hd,cols_eq,tr_add,
    tr_mm,tr_mm,tr_fst,tr_snd,add_mm,mm_assoc,mm_assoc]
  refine ((m.pair_edge e hd _ _).band.add_le hd ..).trans (add_le_add ?_ ?_)
  · exact (F.free_inl G).raw.left hd ..
  · exact (F.free_inr G).raw.left hd ..

theorem rate_sup' (p q q' : Plane m A) :
    rate e n d p (q ⊔ q') ≤ rate e n d p q + rate e n d p q' := by
  rw [← rate_rev hd]
  refine (rate_sup hd ..).trans_eq ?_
  rw [rate_rev hd,rate_rev hd]

theorem rate_ten {l : J → ℕ} (hn : ∀ j, 0 < n j) (hl : ∀ j, 0 < l j)
    {p q : Plane m A} {p' q' : Plane m B}
    (h : rate e n d p q ≠ ∞) (h' : rate e l d p' q' ≠ ∞) :
    rate e (n*l) d (p.ten p') (q.ten q') = rate e n d p q * rate e l d p' q' := by
  induction p; induction q; induction p'; induction q'
  rw [rate_span hd] at h h'
  rw [ten_span,ten_span,rate_span hd,rate_span hd,rate_span hd,tr_kron,kron_mm,
    tariff_mul hn hl,Col.deck_prod, Col.deck_prod,Deck.atPos_prod]
  exact Market.w_kron h h'

theorem rate_sq {p q : Plane m A}
    (hp : rate e n (d/2) p (base m A) ≠ ∞)
    (hq : rate e n (d/2) (base m A) q ≠ ∞) :
    rate e n d p q ^ 2 ≤ rate e n (d/2) p (base m A) * rate e n (d/2) (base m A) q := by
  have h := half_pos hd
  induction p; induction q
  rename_i F x _ G y
  rw [base, rate_span h,mm_one] at hp
  rw [base, rate_span h,tr_one,one_mm,← m.w_atPos (pos e (d/2)),Deck.atPos_atPos,
    ← pos_add,add_halves] at hq
  have k := Market.w_mm h hp hq
  rw [← tariff_add,add_halves] at k
  rw [rate_span hd, base,rate_span h,rate_span h,mm_one,tr_one,one_mm,
    ← m.w_atPos (pos e (d/2)) y,Deck.atPos_atPos, ← pos_add,add_halves]
  rw [← m.w_rpow _ _ hd h] at k
  rw [show d / (d/2) = 2 by field_simp, ENNReal.rpow_two] at k
  exact k


theorem rate_act' (p : Plane m A) (q : Plane m B) (a : Mat A B K) :
    rate e n d p (act a q) = rate e n d (act a.tr p) q :=
  (rate_act hd p q a.tr).symm

/-- Triangular lower bound. -/
theorem rate_triangle {i : Mat A B K} {j : Mat A C K}
    {p q : Plane m A} {u : Plane m B} {v : Plane m C}
    (h : act i u ≤ p) (g : act j v ≤ q) (zero : i.tr ◆ j = 0) :
    rate e n d u (act i.tr q) + rate e n d (act j.tr p) v ≤ rate e n d p q := by
  suffices rate e n d p (act j v) + rate e n d (act i u) q ≤
      rate e n d (p ⊔ act i u) (act j v ⊔ q) by
    rw [sup_eq_right.mpr g,sup_eq_left.mpr h,rate_act hd,add_comm,rate_act' hd p] at this
    exact this
  clear h g
  induction p; induction q; induction u; induction v
  rename_i F x _ G y _ H z _ I w
  rw [act_span,act_span,sup_span,sup_span,rate_span hd,rate_span hd,rate_span hd,
    tr_cols,rows_mm,mm_cols,mm_cols]
  rw [show (i ◆ z).tr ◆ j ◆ w = 0 by
    rw [tr_mm,mm_assoc,← mm_assoc i.tr,zero,zero_mm,mm_zero]]
  exact (m.pair_edge e hd _ _).block hd (F.stack H).raw ((I.stack G).place _) ..


theorem rate_increasing {p q p' q' : Plane m A} (h : p' ≤ p) (g : q' ≤ q) :
    rate e n d p' q + rate e n d p q' ≤ rate e n d p q + rate e n d p' q' := by
  let a : Mat (A+A) A K := rows 1 1
  let b : Mat (A+A) A K := rows 1 (-1)
  have hp : act a p' ≤ p.sum p' := by simpa [le_sum,a]
  have hq : act b q' ≤ q.sum q' := by simpa [le_sum,b]
  have ht := rate_triangle (e:=e) (n:=n) hd hp hq (by simp [a,b])
  rw [rate_sum hd] at ht
  simpa [a,b,Plane.sum,h,g] using ht

theorem rate_cross (p q u v : Plane m A) :
    rate e n d u q + rate e n d p v ≤
      rate e n d (p ⊔ u) (q ⊔ v) + rate e n d u v :=
  (add_le_add (rate_mono hd le_rfl le_sup_left) (rate_mono hd le_sup_left le_rfl)).trans
    (rate_increasing hd le_sup_right le_sup_right)

end


/-- Lot size: shapes are measured as multiples of it. -/
def Lot (J : Type) := {n : J → ℕ // ∀ j, 0 < n j}

namespace Lot

instance : One (Lot J) := ⟨⟨1,fun _ => Nat.one_pos⟩⟩

instance : Mul (Lot J) :=
  ⟨fun g h => ⟨g.val * h.val, fun j => Nat.mul_pos (g.property j) (h.property j)⟩⟩

/-- Finite mass in the given normalization; the limit can be zero. We work
with row counts uniformly bounded by a multiple of the lot size. -/
def Fits (g : Lot J) (A : Shape J) : Prop :=
  ∃ n, ∀ j, A.card j ≤ n * g.val j

/-- An exact positive lot count. -/
def Whole (g : Lot J) (A : Shape J) : Prop :=
  ∃ n, 0 < n ∧ ∀ j, A.card j = n * g.val j

variable {g l : Lot J}

theorem fits {c} (h : ∀ j, A.card j = c * g.val j) : g.Fits A :=
  ⟨c, fun j => (h j).le⟩

theorem Whole.fits (h : g.Whole A) : g.Fits A := h.elim fun _ h => Lot.fits h.2

theorem fits_zero (g : Lot J) : g.Fits 0 := fits (c:=0) (by simp [Shape.card])

theorem fits_one : (1 : Lot J).Fits 1 := fits (c:=1) (fun _ => by
  simp only [Shape.card,Fintype.card_unique,one_mul]; rfl)

theorem Fits.add (ha : g.Fits A) (hb : g.Fits B) : g.Fits (A+B) := by
  obtain ⟨n, ha⟩ := ha
  obtain ⟨r, hb⟩ := hb
  exact ⟨n+r, fun j => by rw [Shape.card_add, add_mul]; exact add_le_add (ha j) (hb j)⟩

theorem Fits.mul (ha : g.Fits A) (hb : l.Fits B) : (g*l).Fits (A*B) := by
  obtain ⟨n, ha⟩ := ha
  obtain ⟨r, hb⟩ := hb
  refine ⟨n*r, fun j => ?_⟩
  rw [Shape.card_mul]
  exact (Nat.mul_le_mul (ha j) (hb j)).trans_eq (mul_mul_mul_comm ..)

theorem Fits.of_le (hb : g.Fits B) (h : A.card ≤ B.card) : g.Fits A :=
  hb.elim fun n hb => ⟨n, fun j => (h j).trans (hb j)⟩

theorem Fits.left (h : g.Fits (A+B)) : g.Fits A :=
  h.of_le fun _ => by rw [Shape.card_add]; exact Nat.le_add_right ..

theorem Fits.right (h : g.Fits (A+B)) : g.Fits B :=
  h.of_le fun _ => by rw [Shape.card_add]; exact Nat.le_add_left ..

theorem Fits.pad (ha : g.Fits A) : ∃ B, g.Whole (A+B) := by
  obtain ⟨n, ha⟩ := ha
  refine ⟨grid (fun j => (n+1) * g.val j - A.card j), n+1, Nat.succ_pos _, fun j => ?_⟩
  rw [Shape.card_add, card_grid]
  exact Nat.add_sub_cancel' ((ha j).trans (Nat.mul_le_mul_right _ (Nat.le_succ n)))

/-- Mass normalized by lot size. -/
def size (g : Lot J) (m : Hub J K) (A : Shape J) : ℝ :=
  limUnder m.u (fun j => A.card j / (g.val j : ℝ))

theorem Fits.tendsto (ha : g.Fits A) :
    Tendsto (fun j => A.card j / (g.val j : ℝ)) m.u (𝓝 (g.size m A)) := by
  obtain ⟨n,ha⟩ := ha
  let f j := A.card j / (g.val j : ℝ)
  have h : Set.Icc (0 : ℝ) n ∈ m.u.map f := by
    change ∀ᶠ j in m.u, f j ∈ Set.Icc (0 : ℝ) n
    exact Eventually.of_forall fun j =>
      ⟨by unfold f; positivity, (div_le_iff₀ (by exact_mod_cast g.property j)).mpr
        (by exact_mod_cast ha j)⟩
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
  exact le_nhds_lim ⟨x,hx⟩

theorem Fits.nonneg (ha : g.Fits A) : 0 ≤ g.size m A :=
  ge_of_tendsto' ha.tendsto fun _ => by positivity

theorem size_eq {c} (h : ∀ j, A.card j = c * g.val j) : g.size m A = c :=
  tendsto_nhds_unique (fits h).tendsto (tendsto_const_nhds.congr fun j => by
    rw [h, Nat.cast_mul, mul_div_cancel_right₀ _ (by exact_mod_cast (g.property j).ne')])

theorem Whole.pos (h : g.Whole A) : 0 < g.size m A := by
  obtain ⟨n,hn,h⟩ := h
  rw [size_eq h]
  positivity

@[simp] theorem size_zero (g : Lot J) : g.size m 0 = 0 := by
  rw [size_eq (c:=0) (by simp [Shape.card]), Nat.cast_zero]

@[simp] theorem size_one : (1 : Lot J).size m 1 = 1 := by
  rw [size_eq (c:=1), Nat.cast_one]
  intro j; simp only [Shape.card,Fintype.card_unique,one_mul]; rfl

theorem size_add (ha : g.Fits A) (hb : g.Fits B) :
    g.size m (A+B) = g.size m A + g.size m B :=
  tendsto_nhds_unique (ha.add hb).tendsto ((ha.tendsto.add hb.tendsto).congr fun _ => by
    rw [Shape.card_add, Nat.cast_add, add_div])

theorem size_mul (ha : g.Fits A) (hb : l.Fits B) :
    (g*l).size m (A*B) = g.size m A * l.size m B :=
  tendsto_nhds_unique (ha.mul hb).tendsto ((ha.tendsto.mul hb.tendsto).congr fun _ => by
    rw [Shape.card_mul, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    rfl)

end Lot


theorem Mat.zero_rows (h : A.card = 0) (x : Mat A B K) : x = 0 := by
  ext j a b
  exact ((Fintype.card_pos_iff.mpr ⟨a⟩).ne' (congrFun h j)).elim

theorem Plane.null (h : A.card = 0) (p : Plane m A) : p = ⊥ := by
  induction p; rename_i x; rw [zero_rows h x,span_zero]

variable {g : Lot J}

private def wire (m : Hub J K) (e : Axis) (A : Shape J) (d : ℝ) : J → WithBot ℝ :=
  (Deck.leg 0 A).cost (.leg (pos e d) A) m.p 1

private theorem wire_tariff (hd : 0 < d) {j} (h : 0 < A.card j) :
    wire m e A d j = ↑(tariff A.card d j) := by
  simpa [wire, abs_of_pos hd] using m.cost_wire 0 (pos e d) j h

private theorem cost_void (F : Deck Base B) (G : Deck Base C)
    (x : Mat B A K) (y : Mat A C K)
    {j} (h : A.card j = 0) :
    F.cost G m.p (x ◆ y) j = ⊥ := by
  have := Fintype.card_eq_zero_iff.mp h
  have hx : x j = 0 := by ext b a; exact isEmptyElim a
  simp [hx]

private theorem wire_mass (e) (hd : 0 < d) (ha : g.Fits A) :
    weight m.u d (tariff g.val d) (wire m e A d) = ENNReal.ofReal (g.size m A) := by
  refine tendsto_nhds_unique (weight_lim ..)
    ((ENNReal.tendsto_ofReal ha.tendsto).congr fun j => ?_)
  rcases Nat.eq_zero_or_pos (A.card j) with h|h
  · have z : wire m e A d j = ⊥ := by
      rw [wire, ← one_mm 1]; exact cost_void _ _ _ _ h
    simp [z,h]
  · have hx : (0:ℝ) < A.card j := by exact_mod_cast h
    have hy : (0:ℝ) < g.val j := by exact_mod_cast g.property j
    rw [wire_tariff hd h, ← WithBot.coe_add, fire_coe, tariff, tariff, ← sub_eq_add_neg,
      ← mul_sub, mul_div_cancel_left₀ _ hd.ne', Real.exp_sub, Real.exp_log hx, Real.exp_log hy]

theorem rate_mass (hd : 0 < d) (ha : g.Fits A) :
    rate e g.val d (base m A) (base m A) = ENNReal.ofReal (g.size m A) := by
  rw [base, rate_span hd, tr_one, one_mm,
    ← m.w_inlay _ _ (m.here_inlay A) _ _ (m.here_place_inlay A _)]
  simpa [Market.w, wire] using wire_mass (m:=m) e hd ha

theorem rate_size (hd : 0 < d) (ha : g.Fits A) (h : 0 < g.size m A) (p q : Plane m A) :
    rate e g.val d p q = ENNReal.ofReal (g.size m A) * rate e A.card d p q := by
  induction p; induction q
  rename_i F x _ G y
  rw [rate_span hd, rate_span hd, Market.w, Market.w, ← wire_mass e hd ha,
    ← weight_add_pos, ← weight_add_real (s:=tariff g.val d) (tariff A.card d),
    add_comm (tariff A.card d)]
  · congr 1
    funext j; rw [Pi.add_apply]
    rcases Nat.eq_zero_or_pos (A.card j) with hc|hc
    · rw [cost_void _ _ _ _ hc]; simp
    · rw [wire_tariff hd hc]
  · rw [wire_mass e hd ha]; positivity
  · rw [wire_mass e hd ha]; exact ENNReal.ofReal_ne_top

theorem rate_move {s t} (hs : 0 < s) (hst : s < t)
    {p q : Plane m A} (ha : g.Fits A) (h : rate e g.val s p q ≠ ∞) :
    rate e g.val t p q ≤
      rate e g.val s p q ^ (s/t) * ENNReal.ofReal (g.size m A) ^ (1-s/t) := by
  have ht := hs.trans hst
  have hd := sub_pos.mpr hst
  induction p; induction q
  rename_i F x _ G y
  rw [rate_span hs, Market.w] at h
  rw [rate_span ht, rate_span hs, Market.w, Market.w, ← wire_mass e hd ha,
    show 1-s/t = (t-s)/t by field_simp, weight_rpow hs ht, weight_rpow hd ht,
    ← weight_add_finite, ← tariff_add, add_sub_cancel]
  · refine weight_mono ht.le fun j => ?_
    rw [Pi.add_apply]
    rcases Nat.eq_zero_or_pos (A.card j) with hc|hc
    · rw [cost_void _ _ _ _ hc]; exact bot_le
    rw [wire_tariff hd hc]
    have k := m.cost_move F.deck (G.deck.atPos (pos e s)) (pos e (t-s)) x.tr y j
    rw [Deck.atPos_atPos, ← pos_add, add_sub_cancel, norm_pos_vec, abs_of_pos hd] at k
    exact k
  · rw [← weight_rpow hs ht]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) h
  · rw [← weight_rpow hd ht, wire_mass e hd ha]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
