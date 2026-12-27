module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Arc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.CostsBasic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Hermite.HermiteAPI

/-!
# Interpolation estimates

We produce literal arcs:

* ordinary (coarse) for any interpolation palette;
* tighter for Taylor (also the saving estimate);
* sharp for a single-center rewrite on a frequency band.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Jets

open BSD.P2 Marker Ori Hermite
open Pole
open Canvas (rows)
open Real (exp log)
open Filter Classical

variable {α : Type}

namespace Table

def nil : Table Empty := ⟨Empty.elim, Empty.elim⟩

def one (u : Ori) (c : Qbar) (d : ℝ) : Table Unit :=
  ⟨fun _ => u.point c, fun _ => d⟩

def edges (u : Ori) (l r : ℝ) : Table Bool where
  point
    | false => u.point 0
    | true => u.flip.point 0
  depth
    | false => l
    | true => r

def band (u : Ori) (I : NonemptyInterval ℝ) : Table Bool :=
  edges u I.fst (u.aperture-I.snd)

def panel (u : Ori) (I : NonemptyInterval ℝ) (b : α → Qbar) (e : α → ℝ) : Table (Bool ⊕ α) where
  point := Sum.elim (band u I).point (fun i => u.point (b i))
  depth := Sum.elim (band u I).depth e

end Table

namespace Arc

variable {u : Ori} {m n : ℕ} {A : Mat m} {c : Qbar} {v : AbsPlace} {q B : Pole}

lemma slack (v : AbsPlace) : Slack v.abs (H (.inl v)) := by
  rw [H_inl]; split
  · exact ⟨zero_le_one, Or.inl le_rfl⟩
  · exact ⟨le_rfl, Or.inr (AbsPlace.nonarch ‹_›)⟩

lemma mul_bound {z : Vec m} {r : ℝ} (hr : 0 ≤ r) (hz : ∀ i, v.abs (z i) ≤ r) (j)
    (ha : ∀ i, A j i ≠ 0 → z i ≠ 0 →
      v.abs (A j i) ≤ exp ((n.factorial : ℝ)*q (.inl v) + B (.inl v))) :
    v.abs (A.mulVec z j) ≤ r * charge n m q B v := by
  have h (i) : v.abs (A j i * z i) ≤ r * exp ((n.factorial : ℝ)*q (.inl v) + B (.inl v)) := by
    by_cases h : A j i * z i = 0
    · rw [h,map_zero]; positivity
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
    rw [mul_comm, map_mul]
    exact mul_le_mul (hz i) (ha i h₁ h₂) (v.abs.nonneg _) hr
  change v.abs (∑ i, A j i * z i) ≤ _
  rw [charge, H_inl]
  split
  · apply (v.abs.sum_le ..).trans
    apply le_trans (Finset.sum_le_sum fun i _ => h i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr (termEquiv m), Fintype.card_fin,
      nsmul_eq_mul, Real.exp_add _ (_*1), mul_one, Real.exp_log (by positivity)]
    push_cast; exact le_of_eq (by ring)
  · simp only [mul_zero, add_zero]
    exact AbsPlace.abs_sum_le_of_not_isArch ‹_› (by positivity) (fun i _ => h i)

lemma rows_le {l : ℝ} (hl : 0 ≤ l) (n : ℕ) :
    (rows l n : ℝ) ≤ n.factorial * l :=
  Nat.floor_le (by positivity)

lemma le_rows (l : ℝ) (n : ℕ) :
    (n.factorial : ℝ) * l ≤ rows l n + (1 : ℝ) :=
  (Nat.lt_floor_add_one _).le

section

variable [Fintype α] {l d : ℕ} {b : α → Qbar} {e : α → ℕ}

lemma left (h : Interp u c d l b e A) (z : Vec m) :
    u.Van 0 l (A.mulVec z) := by
  apply (facts.zero ..).mpr
  intro j hj
  simp [Matrix.mulVec, dotProduct, h.left j _ hj]

lemma right (h : Interp u c d l b e A) (z : Vec m)
    {r : ℕ} (hr : l + (∑ i, e i) + d + r ≤ m) :
    u.flip.Van 0 r (A.mulVec z) := by
  apply (facts.zero ..).mpr
  intro j hj
  rw [powIndex_flip] at hj
  simp [Matrix.mulVec, dotProduct, h.right j _ (by omega)]

end

lemma rewrite_edges {d : ℕ} {l r τ : ℝ} (h : Rewrite u c d (rows (l*τ) n) A)
    (hr : rows (l*τ) n + d + rows (r*τ) n ≤ m) (z : Vec m) :
    ((Table.edges u l r).scale τ).Van n (A.mulVec z) := by
  rintro (_|_)
  · exact left h z
  · exact right h z (by simpa)

end Arc
end BSD.P3.Jets

namespace BSD.P3.Marker.Palette

open BSD.P2 Jets Pole Filter Classical

variable {α : Type} (P : Palette Qbar α)

def others (i j : α) : ℝ := if j = i then 0 else P.order j

def rest (u : Ori) (i : α) :=
  Table.panel u P.band P.center (P.others i)

variable [Fintype α]

def fee (u : Ori) := (100 * u.aperture) • (H + P.cost)

variable {P} {u : Ori} (h : P.Valid u)
include h

theorem Valid.others_nonneg (i j : α) : 0 ≤ P.others i j := by
  unfold others; split; exact le_rfl; exact h.nonneg j

theorem Valid.rest_nonneg (i : α) (j) : 0 ≤ (P.rest u i).depth j := by
  rcases j with (_|_)|j
  · exact h.le_span.1
  · exact sub_nonneg.mpr h.le_span.2
  · exact h.others_nonneg i j

theorem Valid.others_total (i : α) :
    P.band.fst + (∑ j, P.others i j) + (u.aperture-P.band.snd) = u.aperture - P.order i := by
  have he (j) : P.others i j = P.order j - if j = i then P.order j else 0 := by
    unfold others; split <;> simp
  simp only [he, Finset.sum_sub_distrib, h.total, NonemptyInterval.length, Finset.sum_ite_eq',
    Finset.mem_univ, _root_.ite_true]
  ring

theorem Valid.rest_total (i : α) :
    ∑ j, (P.rest u i).depth j = u.aperture - P.order i := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool, ← h.others_total i]
  rw [add_assoc, add_comm]; rfl

theorem Valid.le_aperture (i) : P.order i ≤ u.aperture := by
  rw [← sub_nonneg, ← h.rest_total]
  exact Finset.sum_nonneg (fun j _ => h.rest_nonneg i j)

open Real (exp log)
open Canvas (rows)

omit h in
lemma center_bound (P : Palette Qbar α) (v : AbsPlace) (i) :
    v.abs (P.center i) ≤ exp (P.cost (.inl v)) := by
  have := P.box_cost.high i (.inl v)
  rw [growth_inl] at this
  exact le_trans (Real.le_exp_log _) (Real.exp_le_exp.mpr this)

lemma center_lower (v : AbsPlace) (i) (hl : P.band.fst ≠ 0) :
    exp (-P.cost (.inl v)) ≤ v.abs (P.center i) := by
  have := P.box_cost.low i hl (.inl v)
  rw [neg_apply, growth_inl] at this
  rw [← Real.exp_log (v.abs.pos_iff.mpr ((h.head_or_nonzero i).resolve_left hl)), Real.exp_le_exp]
  linarith

lemma center_sep (v : AbsPlace) {i j} (hne : i ≠ j) :
    exp (-P.cost (.inl v)) ≤ v.abs (P.center i - P.center j) := by
  have := P.box_cost.sep i j hne (.inl v)
  rw [neg_apply, growth_inl] at this
  rw [← Real.exp_log (v.abs.pos_iff.mpr (sub_ne_zero.mpr (h.inj.ne hne))), Real.exp_le_exp]
  linarith

theorem Valid.arc (i : α) :
    Arc u (P.center i) (P.order i) .nil (P.rest u i) (P.fee u) 0 where
  nonneg := h.nonneg i
  depth := h.le_aperture i
  out := h.rest_nonneg i
  full e := by
    have hs := h.rest_total i
    rw [e, sub_self, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h.rest_nonneg i j)] at hs
    exact ⟨rfl, fun j => hs j (Finset.mem_univ _)⟩
  start := smul_nonneg (mul_nonneg (by norm_num) u.aperture_pos.le)
    (add_nonneg H_nonneg P.cost_nonneg)
  slope := le_rfl
  start_pin := (isPin_H.add P.cost_pin).smul _
  slope_pin := IsPin.zero
  interpolates := by
    filter_upwards [eventually_all.mpr (fun j => Level.eventually_mem (P.center j))] with F hF
    intro τ hτ hd
    rw [smul_zero, sub_zero]
    refine ⟨(100 : ℝ) • (H + P.cost), fun n m hm => ?_⟩
    let d := u.aperture - (u.aperture-P.order i)*τ
    let d' := rows d n
    let l := rows (P.band.fst*τ) n
    let r := rows ((u.aperture-P.band.snd)*τ) n
    let e j := rows (P.others i j * τ) n
    have size : l + (∑ j, e j) + d' + r ≤ m := by
      have : (l : ℝ) + (∑ j, (e j : ℝ)) + d' + r ≤ m := by
        apply le_trans (add_le_add (add_le_add (add_le_add
          (Arc.rows_le (mul_nonneg h.le_span.1 hτ) n)
          (Finset.sum_le_sum fun j _ => Arc.rows_le (mul_nonneg (h.others_nonneg i j) hτ) n))
          (Arc.rows_le hd n))
          (Arc.rows_le (mul_nonneg ((u.le_span _ |>.mp h.le_span).2 |> sub_nonneg.mpr) hτ) n))
        rw [← Finset.mul_sum, ← Finset.sum_mul, hm, ← h.others_total i]
        exact le_of_eq (by ring)
      exact_mod_cast this
    have hl (hl : 0 < l) : P.band.fst ≠ 0 := by
      intro eq; simp [l, eq, Canvas.rows] at hl
    have he {j} (hj : 0 < e j) : i ≠ j := by
      rintro rfl; simp [e, others, Canvas.rows] at hj
    obtain ⟨A,hA,bnd⟩ := Hermite.facts.coarse u m (P.center i) d' l P.center e
      (by omega)
      (fun h' => (h.head_or_nonzero i).resolve_left (hl h'))
      (fun _ hj => h.inj.ne (he hj))
    refine ⟨A, hA.mem F.toIntermediateField.toSubfield (hF _) hF, hA.jet, ?_, ?_⟩
    · rintro z ((_|_)|j)
      · exact Arc.left hA z
      · exact Arc.right hA z size
      · exact hA.zero z j
    intro z _ v r hr hz j
    apply Arc.mul_bound hr hz
    intro k _ _
    refine le_trans (bnd _ _ _ (Arc.slack v) (P.cost_nonneg (.inl v))
      (center_bound P v i) (fun h' => center_lower h v i (hl h'))
      (fun j hj => ⟨center_bound P v j, center_sep h v (he hj)⟩) _ _) ?_
    rw [Real.exp_le_exp, hm, fee, Pole.smul_apply, Pole.smul_apply, Pole.add_apply]
    exact le_of_eq (by ring)

end BSD.P3.Marker.Palette

namespace BSD.P3.Jets.Arc

open BSD.P2 Marker Ori Hermite Pole
open Canvas (rows)
open Real (exp log)
open Filter Classical

variable {u : Ori} {t s : Qbar} {d e : ℝ} {α : Type}

theorem saveStroke {I : Table α} {r τ : ℝ} {F : Level}
    (ht : t ∈ F.toIntermediateField) (d : ℝ)
    (he : 0 ≤ e) (hr : 0 ≤ r*τ) (h : e + r*τ = u.aperture)
    (hv : t ≠ s → ∀ n {m} (z : Vec m), I.Van n z → u.Van s (rows d n) z) :
    Stroke u t e I ((Table.one u.flip 0 r).scale τ)
      (u.tiny t + (e-d) • saving t s) F := by
  let B := (100 : ℝ) • H + (growth t)⁺
  refine ⟨B + saving t s, fun n m hm => ?_⟩
  have hr' : rows e n + rows (r*τ) n ≤ m := by
    have := add_le_add (rows_le he n) (rows_le hr n)
    rw [← mul_add, h, ← hm] at this
    exact_mod_cast this
  obtain ⟨A,hA,h₁,h₂,hs⟩ := facts.saving u m t (rows e n) (by omega)
  refine ⟨A, hA.mem F.toIntermediateField.toSubfield ht (by simp), hA.jet,
    fun z _ => right hA z (r := rows (r*τ) n) (by simpa using hr'), ?_⟩
  intro z hz v l hl hb j
  rcases (saving_nonneg t s (.inl v)).eq_or_lt with hy | hy
  · apply mul_bound hl hb
    intro i _ _
    have hi₁ := h₁ _ _ (slack v) j i
    have hi₂ := h₂ v.abs j i
    rw [Pole.zero_apply] at hy
    simp only [B,Pole.add_apply,Pole.smul_apply,posPart_apply,growth_inl, ← hy,mul_zero,add_zero,
      tiny_inl, H_inl, ← mul_assoc, ← hm]
    rw [H_inl] at hi₁
    split
    · next hv =>
      rw [_root_.ite_eq_left hv, mul_one] at hi₁
      rw [mul_one]
      rcases le_total (100 + (log (v.abs t))⁺) (2*v.abs t) with hi|hi
      · rw [min_eq_left hi]
        rw [add_mul, one_mul] at hi₁
        exact hi₁
      · rw [min_eq_right hi]
        apply hi₂.trans
        rw [Real.exp_le_exp, add_mul, one_mul]
        gcongr
    · next hv =>
      rw [_root_.ite_eq_right hv, mul_zero, zero_add, add_mul, one_mul] at hi₁
      rw [mul_zero, zero_add]
      exact hi₁
  · rw [Pole.zero_apply] at hy
    have hy' := hy
    rw [saving_inl] at hy'
    split at hy' <;> try exact (lt_irrefl _ hy').elim
    rename_i good
    obtain ⟨hna,ht1,hs1⟩ := good
    have hne : t ≠ s := by intro eq; simp [eq] at hy'
    refine (hs _ (AbsPlace.nonarch hna) ht1 s hs1 _ z l hl hb (hv hne _ _ hz) j).trans ?_
    apply mul_le_mul_of_nonneg_left _ hl
    have hdiff : log (v.abs (t-s)) = -saving t s (.inl v) := by
      rw [saving_inl, _root_.ite_eq_left ⟨hna,ht1,hs1⟩, neg_neg]
    rw [charge, ← Real.exp_log (v.abs.pos_iff.mpr (sub_ne_zero.mpr hne)), ← Real.exp_nat_mul,
      hdiff, Real.exp_le_exp, H_inl, _root_.ite_eq_right hna, mul_zero, add_zero, Pole.add_apply,
      Pole.add_apply, Pole.smul_apply]
    have hround : -((rows d n - rows e n : ℕ) : ℝ) ≤ n.factorial * (e-d) + 1 := by
      have hj : (rows d n : ℝ) ≤ ((rows d n - rows e n : ℕ) : ℝ) + rows e n := by
        norm_cast; omega
      linarith [rows_le he n, le_rows d n]
    have ht0 : 0 ≤ u.tiny t (.inl v) := u.tiny_nonneg t _
    have hb0 : (0 : Pole) ≤ B :=
      add_nonneg (smul_nonneg (by norm_num) H_nonneg) (posPart_nonneg _)
    have hb0' : 0 ≤ B (.inl v) := hb0 _
    linarith only [mul_le_mul_of_nonneg_right hround hy.le, hb0',
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial) ht0]

theorem save {I : Table α} (hd : d ≤ u.aperture)
    (he : 0 ≤ e) (he' : e ≤ u.aperture)
    (hv : t ≠ s → ∀ n {m} (z : Vec m), I.Van n z → u.Van s (rows d n) z) :
    Arc u t e I (.one u.flip 0 (u.aperture-e))
      (u.tiny t + (u.aperture-d) • saving t s)
      ((u.aperture-e) • saving t s) where
  nonneg := he
  depth := he'
  out _ := sub_nonneg.mpr he'
  full h := by simp [h, Table.one]
  start := add_nonneg (u.tiny_nonneg t)
    (smul_nonneg (sub_nonneg.mpr hd) (saving_nonneg t s))
  slope := smul_nonneg (sub_nonneg.mpr he') (saving_nonneg t s)
  start_pin := (u.tiny_pin t).add ((saving_pin t s).smul _)
  slope_pin := (saving_pin t s).smul _
  interpolates := by
    filter_upwards [Level.eventually_mem t] with F ht
    intro τ hτ he''
    have h := saveStroke ht d he'' (mul_nonneg (sub_nonneg.mpr he') hτ)
      (sub_add_cancel ..) hv
    rwa [add_sub_assoc, smul_smul, ← sub_smul,
      show u.aperture-d-τ*(u.aperture-e) = u.aperture-(u.aperture-e)*τ-d by ring]

theorem tiny (t) (he : 0 ≤ e) (he' : e ≤ u.aperture) :
    Arc u t e .nil (.one u.flip 0 (u.aperture-e)) (u.tiny t) 0 := by
  have hz : saving t t = 0 := by
    ext (x|z)
    · simp [saving_inl]
    · exact saving_pin t t z
  simpa [hz] using save (I := .nil) (t := t) (s := t) le_rfl he he' (by simp)

variable {I J : NonemptyInterval ℝ} {m n : ℕ}

lemma index_lower {a : ℝ} (z : Vec m) (h : u.Van 0 (rows a n) z) {i} (hi : z i ≠ 0) :
    (n.factorial : ℝ)*a - 1 ≤ (u.powIndex m i).val := by
  have le : rows a n ≤ (u.powIndex m i).val :=
    le_of_not_gt (fun lt => hi ((facts.zero ..).mp h _ lt))
  exact le_trans (sub_le_iff_le_add.mpr (le_rows a n)) (by exact_mod_cast le)

lemma index_upper {a : ℝ} (z : Vec m) (h : u.flip.Van 0 (rows a n) z) {i} (hi : z i ≠ 0) :
    ((u.powIndex m i).val : ℝ) ≤ m - (n.factorial : ℝ)*a + 1 := by
  have h' := index_lower z h hi
  rw [powIndex_flip, Nat.cast_sub (Nat.lt_succ_iff.mp (u.powIndex m i).isLt)] at h'
  linarith

/-- Floor-rounding estimate. The interpolation per-column bound uses positions
`i j` in the input and moving output bands, up to error 1 in either. -/
lemma sharp_round (u : Ori) (I J : NonemptyInterval ℝ) (v : AbsPlace)
    {τ i j : ℝ} {t : Qbar}
    (hm : (m : ℝ) = n.factorial * u.aperture)
    (ilo : n.factorial * I.fst - 1 ≤ i)
    (ihi : i ≤ m - n.factorial * (u.aperture-I.snd) + 1)
    (jlo : n.factorial * (J.fst*τ) - 1 ≤ j)
    (jhi : j ≤ m - n.factorial * ((u.aperture-J.snd)*τ) + 1) :
    (m+1 : ℝ) * 100 * H (.inl v) + (i-j) * log (v.abs t) ≤
      n.factorial *
        (u.sharp t I u.span - τ • (u.sharp t I u.span - u.sharp t I J)) (.inl v)
      + ((100 : ℝ) • H + (2 : ℝ) • |growth t|) (.inl v) := by
  simp only [Ori.sharp, Pole.sub_apply, Pole.add_apply, Pole.smul_apply, Pole.abs_apply,
    Pole.sup_apply, growth_inl, fst_span, snd_span, hm]
  rw [hm] at ihi jhi
  have l₁ := sub_le_sub I.fst_le_snd J.fst_le_snd
  have l₂ := sub_le_sub I.fst_le_snd u.aperture_pos.le
  rcases le_total 0 (log (v.abs t)) with h|h
  · rw [abs_of_nonneg h, max_eq_right (mul_le_mul_of_nonneg_right l₁ h),
      max_eq_right (mul_le_mul_of_nonneg_right l₂ h)]
    linarith only [mul_le_mul_of_nonneg_right (sub_le_sub ihi jlo) h]
  · rw [abs_of_nonpos h, max_eq_left (mul_le_mul_of_nonpos_right l₁ h),
      max_eq_left (mul_le_mul_of_nonpos_right l₂ h)]
    linarith only [mul_le_mul_of_nonpos_right (sub_le_sub ilo jhi) h]

theorem sharp (hI : I ≤ u.span) (hJ : J ≤ u.span) (ht : t ≠ 0) :
    Arc u t J.length (.band u I) (.band u J)
      (u.sharp t I u.span) (u.sharp t I u.span - u.sharp t I J) := by
  obtain ⟨hl,hr⟩ := (u.le_span J).mp hJ
  refine
    { nonneg := J.length_nonneg
      depth := by unfold NonemptyInterval.length; linarith
      out := by rintro (_|_); exact hl; exact sub_nonneg.mpr hr
      full := ?_
      start := ?_
      slope := ?_
      start_pin := u.sharp_pin _ _ _
      slope_pin := (u.sharp_pin _ _ _).sub (u.sharp_pin _ _ _)
      interpolates := ?_ }
  · intro h
    unfold NonemptyInterval.length at h
    have e : J = u.span := by ext <;> simp <;> linarith
    simp [e]
    exact ⟨rfl, sub_self _⟩
  · have hi : I.fst ∈ I := ⟨le_rfl,I.fst_le_snd⟩
    have h := u.le_sharp t I u.span _ hi I.fst ⟨hI.1,hi.2.trans hI.2⟩
    rw [sub_self, zero_smul, add_zero] at h
    exact le_trans (smul_nonneg (mul_nonneg (by norm_num) u.aperture_pos.le) H_nonneg) h
  · rw [sub_nonneg, sharp_le_iff]
    exact fun i hi j hj => u.le_sharp t I u.span i hi j ⟨hJ.1.trans hj.1,hj.2.trans hJ.2⟩
  filter_upwards [Level.eventually_mem t] with F hF
  intro τ hτ hd
  refine ⟨(100 : ℝ) • H + (2 : ℝ) • |growth t|, fun n m hm => ?_⟩
  let d := u.aperture - (u.aperture-J.length)*τ
  let l := rows (J.fst*τ) n
  let r := rows ((u.aperture-J.snd)*τ) n
  have size : l + rows d n + r ≤ m := by
    have : (l : ℝ) + rows d n + r ≤ m := by
      apply le_trans (add_le_add (add_le_add (rows_le (mul_nonneg hl hτ) n) (rows_le hd n))
        (rows_le (mul_nonneg (sub_nonneg.mpr hr) hτ) n))
      rw [hm, NonemptyInterval.length]; exact le_of_eq (by ring)
    exact_mod_cast this
  obtain ⟨A,hA,bnd⟩ := facts.sharp u m t ht (rows d n) l (by omega)
  have hit (z) := rewrite_edges hA size z
  refine ⟨A,hA.mem F.toIntermediateField.toSubfield hF (by simp),hA.jet,hit,?_⟩
  intro z hz v x hx hb j
  refine mul_bound hx hb j ?_
  intro i hj hi
  apply (bnd _ _ (slack v) j i).trans
  specialize hit (Pi.single i 1)
  rw [Matrix.mulVec_single_one] at hit
  apply Real.exp_le_exp.mpr
  exact sharp_round u I J v hm (index_lower z (hz false) hi)
    (index_upper z (hz true) hi) (index_lower (A.col i) (i := j) (hit false) hj) (index_upper (A.col i) (i := j) (hit true) hj)

end BSD.P3.Jets.Arc

end OAI.NumberTheory.BirchSwinnertonDyer
