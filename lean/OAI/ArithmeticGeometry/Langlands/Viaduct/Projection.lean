module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Bearing
public import OAI.NumberTheory.Langlands.LovaszMajorant
public import OAI.NumberTheory.Langlands.RankHomGrid
public import OAI.NumberTheory.Langlands.Score.ScoreBounds
public import OAI.NumberTheory.Langlands.ScoreCAT
public import OAI.NumberTheory.Langlands.CAT0Projection

/-!
# Pairing projection and quantitative grading
-/

@[expose] public section

open OAI.NumberTheory.Langlands

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Bearing

variable {L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  (i : RankHom L M)
  {F G : Score M}

/-- A cut maximizes the net pairing at rate `t`. -/
def Best (F : Score M) (t : ℝ) (a : L) : Prop :=
  ∀ x : L, F.pair (.ind (i x)) - t * rk x ≤ F.pair (.ind (i a)) - t * rk a

omit [CutOK L] in
theorem load_apply (h : F.L1) (x : L) :
    loadAlong i F.degree x = ↑(F.pair (.ind (i x))) :=
  Score.degree_apply h _

omit [CutOK L] in
theorem load_net (h : F.L1) (t : ℝ) (x : L) :
    (loadAlong i F.degree).net t x = ↑(F.pair (.ind (i x)) - t * rk x) := by
  rw [Degree.net, load_apply i h, EReal.coe_sub]

theorem mean (h : F.L1) : (bearing i F).mean = F.mean := by
  simp [bearing, Degree.mean_hn, Degree.total, load_apply i h]

omit [CutOK M] in
theorem l1 (F : Score M) : (bearing i F).L1 := Degree.hn_l1 _

theorem best_iff (h : F.L1) (t : ℝ) (a : L) :
    Best i F t a ↔ (loadAlong i F.degree).IsOpt t a := by
  let D := loadAlong i F.degree
  simp only [Best, ← EReal.coe_le_coe_iff (y := F.pair (.ind (i a)) - t * rk a),
    ← load_net i h, ← iSup_le_iff, Degree.IsOpt, ← Degree.coe_profit]
  exact (D.net_le_profit t a).ge_iff_eq

theorem opt (h : F.L1) (t : ℝ) :
    Best i F t ((bearing i F).ge t) :=
  (best_iff i h t _).mpr (Degree.opt_hn_ge ..)

theorem opt_gt (h : F.L1) (t : ℝ) :
    Best i F t ((bearing i F).gt t) :=
  (best_iff i h t _).mpr (Degree.opt_hn_gt ..)

theorem greatest (h : F.L1) {t : ℝ} {a : L} (ha : Best i F t a) :
    a ≤ (bearing i F).ge t :=
  ((best_iff i h t _).mp ha).le_hn_ge

theorem least (h : F.L1) {t : ℝ} {a : L} (ha : Best i F t a) :
    (bearing i F).gt t ≤ a :=
  ((best_iff i h t _).mp ha).hn_gt_le

theorem eq_of_best (h : F.L1) (P : Score L)
    (hP : ∀ t, Best i F t (P.ge t)) : bearing i F = P :=
  (Degree.IsHN.eq (F := P) (D := loadAlong i F.degree)
      fun t => (best_iff i h t _).mp (hP t)).symm

theorem major_cut (h : F.L1) (a : L) :
    F.pair (.ind (i a)) ≤ (bearing i F).pair (.ind a) := by
  rw [← EReal.coe_le_coe_iff, ← load_apply i h]
  exact Degree.le_pair_hn ..

theorem sharp_cut (h : F.L1) {t : ℝ} {a : L} (ha : Best i F t a) :
    F.pair (.ind (i a)) = (bearing i F).pair (.ind a) := by
  rw [← EReal.coe_eq_coe_iff, ← load_apply i h]
  exact ((best_iff i h t _).mp ha).tight.eq_pair_hn

theorem thin (h : F.L1) (t : ℝ) :
    (∀ x, F.pair (.ind (i x)) ≤ t * rk x) ↔ bearing i F ≤ .constant t := by
  rw [← Score.gt_eq_bot]
  have e : Best i F t ⊥ ↔ (∀ x, F.pair (.ind (i x)) ≤ t * rk x) := by simp [Best]
  rw [← e]
  exact ⟨fun hp => bot_unique (least i h hp), fun hp => hp ▸ opt_gt i h t⟩

theorem covary (hF : F.L1) (hG : G.L1) (hle : F ≤ G) {x y : M} (hxy : x ≤ y) :
    F.pair (.ind y) - F.pair (.ind x) ≤ G.pair (.ind y) - G.pair (.ind x) := by
  rw [← Score.mean_slice hF hxy, ← Score.mean_slice hG hxy]
  exact Score.mean_monotone (hF.slice _) (hG.slice _) fun t => RankIcc.cut_mono _ (hle t)

theorem mono (hF : F.L1) (hG : G.L1) (hle : F ≤ G) :
    bearing i F ≤ bearing i G := by
  intro t
  let x := (bearing i F).ge t
  let y := (bearing i G).ge t
  suffices Best i G t (x ⊔ y) from le_sup_left.trans (greatest i hG this)
  have h := Score.supermodular_pair_ind hF (i x) (i y)
  dsimp only at h
  rw [← map_sup, ← map_inf] at h
  intro z
  apply (opt i hG t z).trans
  linear_combination
    h + (opt i hF t (x ⊓ y)) +
    (covary hF hG hle (i.monotone (le_sup_right : y ≤ x ⊔ y))) +
    t * (rk_sup_add_rk_inf x y)

theorem lovasz (h : F.L1) {Z : Score L} (hz : F.Pairable (i.mapScore Z)) :
    (loadAlong i F.degree).lovasz Z = ↑(F.pair (i.mapScore Z)) := by
  rw [← Score.lovasz_degree h hz, Degree.lovasz, Degree.lovasz]
  congr 1
  funext t
  simp [Degree.layer, loadAlong]

variable (hi : i.scale = 1)

include hi

theorem retract {Z : Score L} (h : Z.L1) : bearing i (i.mapScore Z) = Z := by
  have e : loadAlong i (i.mapScore Z).degree = Z.degree := by
    ext x
    rw [load_apply i (h.mapScore i), Score.degree_apply h,
        ← i.mapScore_ind, i.pair_mapScore, hi, one_mul]
  rw [bearing, e, Score.hn_degree h]

theorem constant (t : ℝ) : bearing i (.constant t) = .constant t := by
  simpa using retract i hi (Score.bounded_constant t).l2.l1

theorem nonneg (h : F.L1) (h0 : 0 ≤ F) : 0 ≤ bearing i F := by
  rw [Score.zero_def, ← constant i hi]
  exact mono i (Score.bounded_constant _).l2.l1 h h0

theorem inRange {a b} (h : F.InRange a b) : (bearing i F).InRange a b := by
  rw [Score.InRange, ← constant i hi a, ← constant i hi b]
  exact ⟨mono i (Score.bounded_constant _).l2.l1 h.l2.l1 h.1,
    mono i h.l2.l1 (Score.bounded_constant _).l2.l1 h.2⟩

theorem bounded (h : F.Bounded) : (bearing i F).Bounded := by
  obtain ⟨_, _, h⟩ := h
  exact (inRange i hi h).bounded

theorem l2 (h : F.L2) : (bearing i F).L2 := by
  suffices hh : ∀ Z, Z.Bounded → (loadAlong i F.degree).lovasz Z ≤
      ↑((Z.pair Z + F.pair F) / 2) from
    ((Degree.quadratic_iff _ _).mp hh).1
  intro Z hz
  rw [lovasz i h.l1 (h.pairable (hz.l2.mapScore i)), EReal.coe_le_coe_iff]
  have d := Score.d2_sq h (hz.l2.mapScore i)
  rw [i.pair_mapScore, hi] at d
  linarith [sq_nonneg (F.d2 (i.mapScore Z))]

theorem major (h : F.L2) {Z : Score L} (hz : Z.L2) :
    F.pair (i.mapScore Z) ≤ (bearing i F).pair Z := by
  rw [← EReal.coe_le_coe_iff, ← lovasz i h.l1 (h.pairable (hz.mapScore i))]
  exact Degree.lovasz_le_pair _ (l2 i hi h) hz

theorem square (h : F.L2) :
    F.pair (i.mapScore (bearing i F)) = (bearing i F).pair (bearing i F) := by
  rw [← EReal.coe_eq_coe_iff, ← lovasz i h.l1 (h.pairable ((l2 i hi h).mapScore i))]
  exact Degree.lovasz_hn _ (l2 i hi h)

theorem obtuse (h : F.L2) {Z : Score L} (hz : Z.L2) :
    F.d2 (i.mapScore (bearing i F)) ^ 2 + (bearing i F).d2 Z ^ 2 ≤
      F.d2 (i.mapScore Z) ^ 2 := by
  rw [Score.d2_sq h ((l2 i hi h).mapScore i), Score.d2_sq (l2 i hi h) hz,
      Score.d2_sq h (hz.mapScore i), square i hi h,
      i.pair_mapScore, i.pair_mapScore, hi]
  linarith [major i hi h hz]

theorem geo (h : F.L2) :
    IsGeoProj (Set.range i.mapScore2) ⟨F, h⟩
      (i.mapScore2 ⟨bearing i F, l2 i hi h⟩) := by
  refine ⟨Set.mem_range_self _, ?_⟩
  rintro _ ⟨Z, rfl⟩
  simpa [Score2.dist_eq, hi] using obtuse i hi h Z.l2

theorem d2 (h : F.L2) (g : G.L2) :
    (bearing i F).d2 (bearing i G) ≤ F.d2 G := by
  simpa [Score2.dist_eq, hi] using (geo i hi h).dist_le (geo i hi g)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Bearing

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Grading

open _root_.Filter _root_.Topology

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

omit [Ranked L] [CutOK L] in
private theorem mesh {P : Score L} {u v} (hp : P.InRange u v) {w : L → ℝ}
    (hw : w ⊥ < w ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s, u ≤ s ∧ w (P.ge (s+δ)) < w (P.ge s) := by
  by_contra! h
  have hn (n : ℕ) : w ⊤ ≤ w (P.ge (u + n * δ)) := by
    induction n with
    | zero => simp [hp.ge_eq_top le_rfl]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact ih.trans (h _ (le_add_of_nonneg_right (by positivity)))
  obtain ⟨n, hv⟩ := exists_nat_gt ((v-u)/δ)
  rw [div_lt_iff₀ hδ] at hv
  have hm := hn n
  rw [hp.ge_eq_bot (by linarith)] at hm
  exact hw.not_ge hm

theorem cost {P : Score L} (hp : P.L1) {x y : L} {s : ℝ} (hx : x ≤ y) (hy : y ≤ P.ge s) :
    s * (rk y - rk x) ≤ P.pair (.ind y) - P.pair (.ind x) := by
  rw [← Score.mean_slice hp hx, mul_comm, show rk y - rk x = rk (⊤ : RankIcc hx) from rfl,
      ← Score.mean_constant]
  apply Score.mean_monotone (Score.bounded_constant _).l2.l1 (hp.slice _)
  rw [← Score.ge_eq_top, Score.ge_slice]
  ext
  simp [inf_eq_right.mpr hy, sup_eq_left.mpr hx]

/-- If a supermodular bid beats the score by enough, then on a tier
it beats even a flat bid paying the upper end of the tier's price range.
The slack `c` is priced as if bidding that many additional full lots. -/
theorem locate {P : Score L} {u v} (hp : P.InRange u v)
    {m : L → ℝ} (h0 : m ⊥ = 0) (hm : Supermodular m) {c : ℝ} (hc : 0 ≤ c)
    {y : L} (h : P.pair (.ind y) + c * P.mean < m y) :
    ∃ s t, u ≤ s ∧ s < t ∧
      let a := P.ge t
      let b := P.ge s
      a < b ∧ ∃ z, a ≤ z ∧ z ≤ b ∧
        t * (rk z - rk a + c * (rk b - rk a)) < m z - m a := by
  let p (δ : ℝ) (x : L) := P.pair (.ind x) + δ * rk x
  let w (δ : ℝ) (x : L) := m (y ⊓ x) - p δ (y ⊓ x) - c * p δ x
  obtain ⟨δ, hδ, hw⟩ : ∃ δ, 0 < δ ∧ w δ ⊥ < w δ ⊤ := by
    have he : w 0 ⊥ < w 0 ⊤ := by
      simp [w, p, h0]
      linarith
    have ct (x) : Continuous fun δ => w δ x := by unfold w p; fun_prop
    have ev : ∀ᶠ δ in 𝓝[>] 0, w δ ⊥ < w δ ⊤ :=
      ((ct ⊥).continuousAt.eventually_lt (ct ⊤).continuousAt he).filter_mono
        nhdsWithin_le_nhds
    have eb : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    exact (eb.and ev).exists
  obtain ⟨s, hs, hw⟩ := mesh hp hw hδ
  let t := s + δ
  let a := P.ge t
  let b := P.ge s
  have ht : s < t := lt_add_of_pos_right _ hδ
  have hab : a < b := lt_of_le_of_ne (P.ge_antitone ht.le) (ne_of_apply_ne _ hw.ne)
  refine ⟨s, t, hs, ht, hab, y ⊓ b ⊔ a, le_sup_right, sup_le inf_le_right hab.le, ?_⟩
  have h1 := hm (y ⊓ b) a
  have h2 := rk_sup_add_rk_inf (y ⊓ b) a
  rw [inf_assoc, inf_eq_right.mpr hab.le] at h1 h2
  dsimp only [w, p] at hw
  dsimp only [t]
  linear_combination
    hw + h1 + (s+δ) * h2 +
    c * cost hp.l2.l1 hab.le le_rfl +
    cost hp.l2.l1 (inf_le_inf (le_refl y) hab.le) inf_le_right

end OAI.ArithmeticGeometry.Langlands.Viaduct.Grading

