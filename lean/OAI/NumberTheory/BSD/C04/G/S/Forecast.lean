module

public import OAI.NumberTheory.BSD.C04.G.S.Cert
public import OAI.NumberTheory.BSD.C04.G.S.Adaptive
public import OAI.NumberTheory.BSD.C04.G.S.Slot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.G.Search

open ShaFiniteness HeckeWeil.AR HeckeWeil.M.Gauss MeasureTheory

variable {b : GRW}

abbrev Tag (r : Round b) :=
  ((i : Fin b.D) → r.Label i) × Fin r.n × r.Grid

/-- Realization of addresses as slots, capable of tracking all sampled flags
(at all scales) in one credit system per test. -/
structure Canvas (r : Round b) (L : Type*) [RankLat L] where
  slot : r.Addr → Slot L
  before {a d : r.Addr} : a.Valid → d.Valid → a.Before d → (slot a).hi ≤ (slot d).lo
  width {a : r.Addr} : a.Valid → (slot a).width = r.vol a.cells
  sample : r.J → Tag r → F L
  size_eq (j t) : size (sample j t) = r.sd j
  track {a : r.Addr} (j t) : a.Valid → a.Tracks t.1 → 0 < r.score j t.2.1 t.2.2 a.cells →
    r.score j t.2.1 t.2.2 a.cells * (slot a).width ≤ (slot a).delta (sample j t)
  credit (f : F L) : 0 ≤ f → f ≤ anchor 1 →
    ∃ w : r.Credit, w.root = len f ∧
      ∀ a : r.Addr, a.Valid → w.rate a b.D * (slot a).width = (slot a).delta f

namespace Canvas

variable {L : Type*} [RankLat L] {r : Round b} {j : r.J} {z : ℝ}
  (S : Canvas r L) (c : r.Cert j z) (l : c.Leaf)

local notation "K" => Key L r.copies

def tag : Tag r := (c.labels l, c.bin l, c.hit l)

def target : F L := S.sample j (tag c l)

def query (a : c.Atom) : Query L r.copies := ⟨c.fac a, S.slot (c.addr l a)⟩

lemma apart : (c.active l).Pairwise (fun a d => (S.query c l a).Apart (S.query c l d)) := by
  intro a ha d hd h e
  exact (c.order l ha hd e h).imp
    (S.before (c.valid l ha) (c.valid l hd)) (S.before (c.valid l hd) (c.valid l ha))

lemma query_width {a : c.Atom} (ha : a ∈ c.active l) :
    (S.query c l a).slot.width = r.vol (c.addr l a).cells :=
  S.width (c.valid l ha)

def obs : Set K := ⋃ a ∈ c.active l, (S.query c l a).keys

lemma keys {a} (ha : a ∈ c.active l) : (S.query c l a).keys ⊆ S.obs c l :=
  fun _ hx => Set.mem_iUnion₂.mpr ⟨a, ha, hx⟩

def event : Set (Sample K) := (fun ω a => (S.query c l a).X ω) ⁻¹' c.event l

lemma adaptive : Adaptive (S.obs c) (S.event c) where
  finite l := Set.Finite.biUnion (Set.toFinite _) (fun _ _ => Query.finite _)
  meas l := by
    obtain ⟨t, m, e⟩ := c.meas l
    rw [event, ← e]
    let : MeasurableSpace (Sample K) := fields (S.obs c l)
    have hx : Measurable[fields (S.obs c l)]
        (fun ω (a : c.active l) => (S.query c l a).X ω) :=
      Measurable.of_eval (fun a => (S.query c l a).meas (S.keys c l a.2))
    exact hx m
  separate s hs := by
    obtain ⟨B, left, right, sep⟩ := c.sep s hs
    refine ⟨B, left, right, fun l hl l' hl' ω hω ω' hω' => ?_⟩
    obtain ⟨q, active, common, diff⟩ := sep l hl l' hl'
      (fun a => (S.query c l a).X ω) hω (fun a => (S.query c l' a).X ω') hω'
    have same x (hx : x ∈ s) : S.query c x (q x) = S.query c l (q l) :=
      congrArg (fun p => Query.mk p.1 (S.slot p.2)) (common x hx l hl.1)
    rw [same l' hl'.1] at diff
    obtain ⟨k, hk, ne⟩ := Query.separate _ diff
    exact ⟨k, fun x hx => S.keys c x (active x hx) (by rw [same x hx]; exact hk), ne⟩

def X : RV K := ∑ a, c.wt l a • (S.query c l a).X

lemma high {ω} (h : ω ∈ S.event c l) : r.sd j * r.thresh z ≤ S.X c l ω := by
  simp only [X, RV.sum_eval, RV.smul_eval]
  exact c.high l _ h

def forecast (f : F L) : ℝ :=
  (∑ a, c.wt l a * (S.query c l a).slot.delta f) / (r.copies * r.mean j)

lemma forecast_dil (f : F L) {t : ℝ} (ht : 0 ≤ t) :
    S.forecast c l (dil t f) = t * S.forecast c l f := by
  rw [forecast, forecast, ← mul_div_assoc, Finset.mul_sum]
  simp only [Slot.delta_dil _ _ ht, mul_left_comm t]

lemma sum_width :
    ∑ a, c.wt l a * (S.query c l a).slot.width = r.copies * r.mean j := by
  rw [← c.mean l]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases (c.wt_nonneg l a).eq_or_lt with h | h
  · simp [← h]
  · rw [S.query_width c l (c.support l h)]

lemma forecast_eq {w : r.Credit} {f : F L} (hw : ∀ a : r.Addr, a.Valid →
    w.rate a b.D * (S.slot a).width = (S.slot a).delta f) :
    S.forecast c l f = c.Q w l := by
  unfold forecast Round.Cert.Q
  refine congrArg (· / _) (Finset.sum_congr rfl fun a _ => ?_)
  rcases (c.wt_nonneg l a).eq_or_lt with h | h
  · simp [← h]
  · have hv := c.valid l (c.support l h)
    rw [← S.width hv, mul_assoc, mul_comm _ (w.rate _ _), hw _ hv]
    rfl

variable (hr : 0 < (r.copies : ℝ)) (hm : 0 < r.mean j)

section
include hr hm

lemma forecast_mono : Monotone (S.forecast c l) := fun _ _ h =>
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_left (Slot.delta_mono _ h) (c.wt_nonneg ..))
    (mul_pos hr hm).le

lemma forecast_anchor (t : ℝ) : S.forecast c l (anchor t) = t := by
  rw [forecast, div_eq_iff (mul_pos hr hm).ne', ← S.sum_width c l, Finset.mul_sum]
  simp only [Slot.delta_anchor, mul_left_comm t]

lemma forecast_shift (f : F L) (t : ℝ) :
    S.forecast c l (shift f t) = S.forecast c l f + t := by
  nth_rw 2 [← S.forecast_anchor c l hr hm t]
  simp only [forecast, Slot.delta_shift, Slot.delta_anchor, mul_add, Finset.sum_add_distrib, add_div]

end

variable {J : Type*} [RankLat J] {G : Key L r.copies → F J} (hG : IsoGaussPi G)

local notation "D" => diag r.copies

def keysLaw (f : F L) : Set K :=
  (Query.exists_plane hG _ _ (S.apart c l) f).choose

lemma test_key (f : F L) : D f ∈ S.keysLaw c l hG f :=
  (Query.exists_plane hG _ _ (S.apart c l) f).choose_spec.1

lemma active_keys (f : F L) {a} (ha : a ∈ c.active l) :
    (S.query c l a).keys ⊆ S.keysLaw c l hG f :=
  (Query.exists_plane hG _ _ (S.apart c l) f).choose_spec.2.1 _ ha

lemma obs_keys (f : F L) : S.obs c l ⊆ S.keysLaw c l hG f :=
  Set.iUnion₂_subset fun _ => S.active_keys c l hG f

def law (f : F L) : Plane G (S.keysLaw c l hG f) :=
  (Query.exists_plane hG _ _ (S.apart c l) f).choose_spec.2.2.some

lemma var_query (f : F L) {a} (ha : a ∈ c.active l) :
    (S.law c l hG f).c (S.query c l a).X (S.query c l a).X =
      r.vol (c.addr l a).cells / r.copies := by
  rw [Query.var _ hG _ (S.active_keys c l hG f ha), S.query_width c l ha]

lemma orth (f : F L) {a d} (ha : a ∈ c.active l) (hd : d ∈ c.active l) (hne : a ≠ d) :
    (S.law c l hG f).c (S.query c l a).X (S.query c l d).X = 0 :=
  Query.orth _ _ hG _ (S.active_keys c l hG f ha) (S.active_keys c l hG f hd)
    (S.apart c l ha hd hne)

lemma prob_le (f : F L) : c.prob l ≤ (S.law c l hG f).P.real (S.event c l) := by
  refine (c.prob_le l).trans_eq ?_
  obtain ⟨t, m, e⟩ := c.meas l
  rw [event, ← e]
  have eq : _ := (c.S.families (S.law c l hG f).toModel
    (fun a : c.active l => coord a.val) (fun a => (S.query c l a.val).X)
    (by
      rintro ⟨a, ha⟩ ⟨d, hd⟩
      by_cases h : a = d
      · subst d; exact (c.var l ha).trans (S.var_query c l hG f ha).symm
      · exact (c.orth l ha hd h).trans (S.orth c l hG f ha hd h).symm)).measure_mem_eq m
  exact congrArg ENNReal.toReal eq

include hr in
lemma var_Y (f : F L) :
    (S.law c l hG f).c (coord (D f)) (coord (D f)) = size f ^ 2 := by
  rw [Plane.var _ (S.test_key c l hG f)]
  exact congrArg (· ^ 2) ((hG.diag (by exact_mod_cast hr)).size_eq f)

include hr in
lemma var_X (f : F L) : (S.law c l hG f).c (S.X c l) (S.X c l) = r.sd j ^ 2 := by
  have e : r.sd j ^ 2 = (∑ a, c.wt l a ^ 2 * r.vol (c.addr l a).cells) / r.copies := by
    rw [c.second l, mul_div_cancel_left₀ _ hr.ne']
  rw [X, Model.c_sum_left, e, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Model.c_smul_left]
  rcases (c.wt_nonneg l a).eq_or_lt with h | h
  · simp [← h]
  have ha := c.support l h
  rw [Model.c_sum_right, Finset.sum_eq_single_of_mem a (Finset.mem_univ _),
    Model.c_smul_right, S.var_query c l hG f ha]
  · ring
  intro d _ hne
  rw [Model.c_smul_right]
  rcases (c.wt_nonneg l d).eq_or_lt with h | h
  · rw [← h, zero_mul]
  · rw [S.orth c l hG f ha (c.support l h) hne.symm, mul_zero]

lemma cov_key (f : F L) {k} (hk : k ∈ S.keysLaw c l hG f) :
    (S.law c l hG f).c (S.X c l) (coord k) =
      (∑ a, c.wt l a * (S.query c l a).slot.delta (k (c.fac a))) / r.copies := by
  rw [X, Model.c_sum_left, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Model.c_smul_left]
  rcases (c.wt_nonneg l a).eq_or_lt with h | h
  · simp [← h]
  rw [Query.cov _ hG _ (S.active_keys c l hG f (c.support l h)) hk, ← mul_div_assoc]; rfl

include hm in
lemma cov_Y (f : F L) :
    (S.law c l hG f).c (S.X c l) (coord (D f)) = r.mean j * S.forecast c l f := by
  rw [forecast, ← div_div, mul_div_cancel₀ _ hm.ne']
  exact S.cov_key c l hG f (S.test_key c l hG f)

include hr

lemma target_ae :
    S.X c l =ᵐ[(S.law c l hG (S.target c l)).P] coord (D (S.target c l)) := by
  let f := S.target c l
  let V := S.law c l hG f
  let Y := coord (D f)
  have cov : r.sd j ^ 2 ≤ V.c (S.X c l) Y := by
    rw [S.cov_key c l hG f (S.test_key c l hG f),
      le_div_iff₀ hr, mul_comm _ (r.copies : ℝ), ← c.second l]
    refine Finset.sum_le_sum fun a _ => ?_
    rcases (c.wt_nonneg l a).eq_or_lt with h | h
    · simp [← h]
    have ha := c.support l h
    have hw := c.wt_le l h
    rw [pow_two, mul_assoc, ← S.query_width c l ha]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hw (Slot.width_nonneg _)).trans
        (S.track j (tag c l) (c.valid l ha) (c.tracks l h) (h.trans_le hw))) h.le
  have zero : V.c (S.X c l - Y) (S.X c l - Y) = 0 := by
    apply le_antisymm _ (V.psd _)
    rw [Model.c_sub_left, Model.c_sub_right, Model.c_sub_right, Model.symm _ Y (S.X c l),
      S.var_X c l hr hG f, S.var_Y c l hr hG f,
      show size f = r.sd j from S.size_eq ..]
    linarith
  filter_upwards [V.toModel.zero_ae _ zero] with ω hω
  exact sub_eq_zero.mp hω

lemma cov_obs (f : F L) {k} (hk : k ∈ S.obs c l) :
    (S.law c l hG f).c (S.X c l) (coord k) =
      pair (G (D (S.target c l))) (G k) := by
  rw [S.cov_key c l hG f (S.obs_keys c l hG f hk),
    ← S.cov_key c l hG (S.target c l) (S.obs_keys c l hG _ hk),
    Model.c_congr _ (S.target_ae c l hr hG) (Filter.EventuallyEq.refl _ _)]
  exact Plane.cov _ (S.test_key c l hG _) (S.obs_keys c l hG _ hk)

/-- Join of sampled highs. -/
def sampledJoin (S : Canvas r L) (Fwd : F L → F J) (j : r.J) (z : ℝ) : J :=
  Finset.univ.sup fun t => cut (Fwd (S.sample j t)) (r.sd j * r.thresh z)

lemma gap_bound (f : F L) (u : ℝ) (s : Finset c.Leaf) :
    ∑ l ∈ s, (S.law c l hG f).P.real (S.event c l \ {ω | u ≤ ω (D f)}) ≤
      gap (S.sampledJoin (G ∘ D) j z) (cut (G (D f)) u) := by
  refine (S.adaptive c).gap_bound (fun l => S.law c l hG f)
    (fun l => S.obs_keys c l hG f)
    (fun l => .cut (S.test_key c l hG f) u) (fun l => ?_) s
  refine ⟨_, S.law c l hG (S.target c l), S.obs_keys c l hG _, _, _, ?_,
    .cut (S.test_key c l hG (S.target c l)) (r.sd j * r.thresh z), ?_⟩
  · exact Finset.le_sup (f := fun t => cut ((G ∘ D) (S.sample j t)) (r.sd j * r.thresh z))
      (Finset.mem_univ (tag c l))
  · filter_upwards [S.target_ae c l hr hG] with ω heq h
    exact (S.high c l h).trans_eq heq

include hm

/-- Single-target exception budget. Each leaf in s targets f₀, and threshold u exceeds the
predicted value by ≥ slack. -/
lemma tilt_one (f₀ f : F L) (s : Finset c.Leaf) (tagged : ∀ l ∈ s, S.target c l = f₀)
    (hT : 0 < (r.T : ℝ)) (hs : 0 < r.sd j)
    (u slack : ℝ) (hu : ∀ l ∈ s, r.T * r.mean j / r.sd j * S.forecast c l f + slack ≤ u) :
    ∑ l ∈ s, (S.law c l hG f).P.real (S.event c l ∩ {ω | u ≤ ω (D f)}) ≤
      Real.exp (-(r.T : ℝ) ^ 2 / 2 - z + size f ^ 2 / 2 - slack) := by
  let d := r.T / r.sd j
  have dpos : 0 < d := div_pos hT hs
  have did : d * r.sd j = r.T := div_mul_cancel₀ _ hs.ne'
  have did' : d * r.mean j = r.T * r.mean j / r.sd j := by unfold d; ring
  refine (S.adaptive c).tilt_bound (fun l => S.law c l hG f) (fun l => S.obs_keys c l hG f)
    hG.rank s (fun l => d • S.X c l + coord (D f))
    (fun k => d * pair (G (D f₀)) (G k) + pair (G (D f)) (G k)) ?_
    (fun _ _ => measurableSet_le measurable_const (measurable_pi_apply _)) ?_
  · intro l hl k hk
    rw [Model.symm, Model.c_add_left, Model.c_smul_left, S.cov_obs c l hr hG f hk, tagged l hl,
      Plane.cov _ (S.test_key c l hG f) (S.obs_keys c l hG f hk)]
  · rintro l hl ω ⟨he, hy⟩
    rw [Model.c_add_left, Model.c_add_right, Model.c_add_right,
      Model.symm _ (coord _) (d • _), Model.c_smul_left, Model.c_smul_right, Model.c_smul_left,
      S.var_X c l hr hG f, S.var_Y c l hr hG f, S.cov_Y c l hm hG f,
      RV.add_eval, RV.smul_eval, RV.coord_eval]
    have hx := mul_le_mul_of_nonneg_left (S.high c l he) dpos.le
    rw [← mul_assoc, did, Round.thresh, mul_add, mul_div_cancel₀ _ hT.ne'] at hx
    have hy' := (hu l hl).trans hy
    rw [← did'] at hy'
    linarith only [hx, hy', congrArg (· ^ 2) did]

include hG in
lemma sum_prob_le (f : F L) (s : Finset c.Leaf)
    (hT : 0 < (r.T : ℝ)) (hs : 0 < r.sd j)
    (u slack : ℝ) (hu : ∀ l ∈ s, r.T * r.mean j / r.sd j * S.forecast c l f + slack ≤ u) :
    ∑ l ∈ s, c.prob l ≤
      gap (S.sampledJoin (G ∘ D) j z) (cut (G (D f)) u) +
      Fintype.card (Tag r) * Real.exp (-(r.T : ℝ) ^ 2 / 2 - z + size f ^ 2 / 2 - slack) := by
  classical
  let loss : Set (Sample K) := {ω | u ≤ ω (D f)}
  have m : MeasurableSet loss := measurableSet_le measurable_const (measurable_pi_apply _)
  let e := Real.exp (-(r.T : ℝ) ^ 2 / 2 - z + size f ^ 2 / 2 - slack)
  have ex : ∑ l ∈ s, (S.law c l hG f).P.real (S.event c l ∩ loss) ≤
      Fintype.card (Tag r) * e := by
    rw [← Finset.sum_fiberwise s (tag c), ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun t _ => S.tilt_one c hr hm hG (S.sample j t) f _
      (fun l hl => congrArg (S.sample j) (Finset.mem_filter.mp hl).2)
      hT hs u slack (fun l hl => hu l (Finset.mem_filter.mp hl).1)
  refine le_trans ?_ (add_le_add (S.gap_bound c hr hG f u s) ex)
  rw [add_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun l _ =>
    (S.prob_le c l hG f).trans_eq (measureReal_inter_add_sdiff m).symm

end Canvas

end OAI.NumberTheory.BSD.C04.G.Search
