module

public import OAI.Geometry.Langlands.EF.Tag.Ladder
public import OAI.Geometry.Langlands.EF.Tile.TagAPI
public import OAI.Geometry.Langlands.EF.SplitAPI.SplitAPI
import OAI.Geometry.Langlands.EF.Tag.Reduction
import OAI.Geometry.Langlands.EF.BV.Arithmetic
import OAI.Geometry.Langlands.EF.Obar.ObarRules
import OAI.Geometry.Langlands.EF.CheapRules
import OAI.Tactic.Langlands.Grows
import OAI.Tactic.Langlands.Evas

/-!
# At one cell: putting together the tile inputs

Apply `Cell.expand` (algebra of reductions) with stocks:

* Old: tags of length `g = S * u`.
* Tile: one wide tag with addresses of length `u`.
* In the reduction of a tile: one Post.
* New: tags with same width ratio as old, length `u`.

We prepare estimates for the radix step, reduction, packing and
collection (coarsening the combined leaves).
-/

noncomputable section
namespace OAI.Geometry.Langlands.EF.Tag.Cell

open Filter

/-- Gauge per tile. -/
def unit (C u : ℕ) := C * u * 2 ^ u

def jobs (C u : ℕ) (i : Tile.Label (2 * u)) := C * u * i.score

/-! ### Collecting leaves -/

variable {u C M a l : ℕ}

/-- Multiply summed labels by a constant, mod the target word width. -/
def field (l c : ℕ) (x : Fin M → BitVec a) :=
  BitVec.ofNat l (c * ∑ i, (x i).toNat)

def fee (l : ℕ) := 14 * l + 17 * (l + 1)^2

lemma tc_field (M a l c : ℕ) :
    TC (M * fee l) (field (M := M) (a := a) l c) := by
  induction M with
  | zero =>
    unfold field
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    tvolume
    simp
  | succ M ih =>
    refine TC.congr (f := fun x =>
      BitVec.ofNat l c * BitVec.setWidth l (x 0) + field l c (fun i => x i.succ)) ?_ ?_
    · tvolume [ih]
      simp [Nat.succ_mul, fee]
      omega
    · intro x
      rw [field, field, Fin.sum_univ_succ, mul_add, BitVec.ofNat_add,
        BitVec.ofNat_mul _ (x 0).toNat, BitVec.ofNat_toNat]

lemma value {c : ℕ} (h : c * (M * 2 ^ a) < 2 ^ l) (x : Fin M → BitVec a) :
    (field l c x).toNat = c * ∑ i, (x i).toNat := by
  rw [field, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) h
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (x i).isLt.le)
  simpa using hle

def tariff (l : ℕ) := 5 * fee l + 5 * l

variable {s : Scale}

lemma coarsen {f : ℕ} (hm : 0 < M) (pos : 0 < C * u)
    (small : (C * u) * (M * 2 ^ (2 * u)) < 2 ^ (8 * s.h))
    (cost : tariff (8 * s.h) ≤ unit C u) :
    Collects s M (M * unit C u) f Tile.Label.weight (jobs C u) := by
  let l := 8 * s.h
  let F (x : Fin M → Tile.Label (2 * u)) : Mark s :=
    (((field l 1 fun i => (x i).1.1.1, field l 1 fun i => (x i).1.1.2),
      (field l 1 fun i => (x i).1.2.1, field l 1 fun i => (x i).1.2.2)),
      field l (C * u) fun i => (x i).2)
  refine ⟨F, ?_, ?_, ?_⟩
  · have tc : TC (5 * (M * fee l)) F := by
      unfold F
      tvolume [tc_field]
      simp
      omega
    refine tc.graph.mono (le_trans ?_ (Nat.mul_le_mul_left M cost))
    have hw : width (Mark s) = 5 * l := by
      simp only [Mark, Digit, width_prod, width_bitVec, l]
      omega
    change _ ≤ M * tariff l
    rw [hw, tariff, mul_add, mul_left_comm M]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hm) _
  · intro x
    have h1 : 1 * (M * 2 ^ (2 * u)) < 2 ^ l :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ pos) small
    simp only [finsum_eq_sum_of_fintype, wt, F, value h1, one_mul]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp only [Prod.fst_sum, Prod.snd_sum, Tile.Label.weight]
  · intro x
    change (C * u) * (M * 2 ^ (2 * u)) < 2 ^ l at small
    simp only [finsum_eq_sum_of_fintype, score, F, value small, jobs,
      Tile.Label.score, Finset.mul_sum]

/-! ### Split adapters -/

def tile (S V u : ℕ) := single u (4 * S * (V * u))

def post (V c u : ℕ) : Stock where
  Port := Post u c (V * u)
  value y := iv y.Matches

def points {V c u : ℕ} (C : ℕ) (y : (post V c u).Port) := C * u * Post.load y

variable {S V : ℕ}

lemma radix [SplitAPI] (hS : 1 ≤ S) (hv : 3 ≤ V) :
    ∃ D, ∀ C ≥ D, ∀ᶠ u in atTop,
      let g := S * u
      ∀ N, ((tile S V u).copies (Fin (N * tiles S g u))).Makes
        (C * (N * weight g)) (C * (N * weight g)) (tags N g (2 * V * g)).value := by
  obtain ⟨D, h⟩ := SplitAPI.radix S (2 * V) hS (by omega)
  refine ⟨D, fun C hd => ?_⟩
  filter_upwards [h] with u r
  intro g N
  have hm : ((tile S V u).copies (Fin (tiles S g u))).Makes
      (C * weight g) (C * weight g) (single g (2 * V * g)).value := by
    have hw : 4 * S * (V * u) = 2 * (2 * V) * g := by unfold g; ring
    rw [tile, hw]
    obtain ⟨X, tv, val⟩ := r
    refine Stock.makes_iff.mpr ⟨X, (tv.mono ?_).box, val⟩
    have le : u ≤ 2 ^ 16 * g := le_trans (Nat.le_mul_of_pos_left _ hS)
      (Nat.le_mul_of_pos_left _ (by decide))
    rw [mul_assoc]
    exact Nat.mul_le_mul hd (Nat.mul_le_mul_right _ le)
  have many := hm.copies' (Fin N)
  rw [Nat.card_fin, mul_left_comm N] at many
  exact many.flatten finProdFinEquiv

lemma packing [SplitAPI] (hv : 3 ≤ V) (c : ℕ) :
    ∃ D, ∀ C ≥ D, ∀ᶠ u in atTop, 0 < C * u →
      ∀ B : ℕ, B.log2 ≤ 2 ^ u →
        Packs (tags (128 * B) u (2 * V * u)) (post V c u) (points C) B (unit C u) := by
  obtain ⟨D, h⟩ := SplitAPI.pack (2 * V) V c (by omega)
  refine ⟨D, fun C hd => ?_⟩
  filter_upwards [h] with u r
  intro pos B hb
  obtain ⟨X, tv, val⟩ := r B hb
  refine ⟨_, Stock.makes_iff.mpr ⟨X, (tv.mono ?_).box, fun _ => rfl⟩, ?_⟩
  · rw [unit, ← mul_assoc, ← mul_assoc, mul_comm D]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd))
  · intro x hx
    simp only [points, ← mul_finsum] at hx
    have load : ∑ᶠ i, Post.load (x i) ≤ 64 * B * 2 ^ u :=
      Nat.le_of_mul_le_mul_left (hx.trans (le_of_eq (by rw [unit]; ac_rfl))) pos
    exact (val x load).symm.trans (iv_forall _)

/-! ### Tile adapter -/

variable {k : ℕ} {p : Tile.Param k (4 * S) V}
variable {K H P : ℕ} {d : ℝ}

/-- TV multiplier (polylogarithmic in address length). -/
def loss (K u : ℕ) := K * (1 + u.log2) ^ K

lemma reduction (t : p.Stage P K u) (pos : 0 < C) (hm : p.M ≤ C)
    (rate : d * C = p.δ * V) (prec : (1 : ℝ) / P ≤ d / (128 * H)) :
    Reduction k d (d / (128 * H)) (d * (6 * unit C u))
      (loss K u * unit C u) (unit C u)
      (BitVec (p.cap u)) Tile.Label.weight (jobs C u)
      (post V p.c u) (points C)
      (tile S V u).value := by
  have h : p.M * u * 2 ^ u ≤ unit C u :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
  refine ⟨fun x => t.leaf x.1 x.2, fun a x => ?_, fun i => ?_, ?_⟩
  · rw [mul_comm _ (catalyst a)]
    exact (t.expand (a, x)).mono h
  · refine (t.cheap i).mono ?_
    have e : p.δ * (6 * 2 ^ u - i.score) * V * u =
        d * (6 * unit C u) - d * jobs C u i := by
      calc
        _ = (p.δ * V) * (6 * 2 ^ u - i.score) * u := by ring
        _ = _ := by rw [← rate, unit, jobs]; push_cast; ring
    rw [Tile.Param.cost, width_bitVec, e, ← add_sub_assoc, div_eq_inv_mul]
    rw [one_div] at prec
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right prec (by positivity))
  · have v : K * u * 2 ^ u * (1 + u.log2)^K ≤ loss K u * unit C u := by
      calc
        _ = loss K u * (u * 2 ^ u) := by unfold loss; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ pos))
    have height (x) : |t.cut x| ≤ 2 ^ (p.M * u * 2 ^ u) := by
      simpa using (Int.ofNat_le.mpr (t.height x))
    have box := (TBox.mk t.tv height).mono v h
    refine ⟨_, box.rewire (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)), ?_, ?_⟩
    · intro x y hy
      change points C y ≤ jobs C u x.1
      rw [points, t.load x.1 x.2 y hy, jobs]
    · intro x
      exact t.plug x.1 x.2

/-! ### Width and score estimates -/

lemma single_bound {g W : ℕ} (h : 1 + (W + W) ≤ C) :
    length g (W * g) ≤ unit C g := by
  rw [length, mul_comm, ← add_mul, ← one_add_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

lemma old_width {g N W : ℕ} (h : 1 + 4 * W ≤ C) :
    width (tags N g (W * g)).Port ≤ C * (N * weight g) := by
  rw [width_tags, mul_left_comm C]
  apply Nat.mul_le_mul_left
  refine (single_bound (C := C) (by omega)).trans ?_
  rw [unit, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))

lemma tile_width (h : 1 + (4 * S * V + 4 * S * V) ≤ C) :
    width (tile S V u).Port ≤ unit C u := by
  rw [tile, width_single, ← mul_assoc]
  exact single_bound h

lemma cap_width (h : 2 * (2 * p.A) * V ≤ C) :
    2 * width (BitVec (p.cap u)) ≤ unit C u := by
  rw [width_bitVec, Tile.Param.cap, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

lemma topic_card (u c) : Nat.card (Topic u c) = 2 ^ u * 2 ^ c := by
  rw [Bits.card]
  simp [Topic, pow_add]

lemma post_width {c : ℕ} (hu : 0 < u) (h : 2 ^ c * (3 + c + V + V) ≤ C) :
    width (post V c u).Port ≤ unit C u := by
  change width (Post u c (V * u)) ≤ _
  simp only [Post, width_prod, width_fun, topic_card, width_bitVec, width_bool]
  rw [← mul_add, mul_assoc, mul_comm (2 ^ u)]
  refine Nat.mul_le_mul_right _ (le_trans ?_ (Nat.mul_le_mul_right u h))
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  rw [add_mul, add_mul, add_mul]
  have := Nat.le_mul_of_pos_right c hu
  omega

lemma points_bound {c : ℕ} (y : (post V c u).Port) :
    points C y ≤ 2 ^ c * unit C u := by
  have hl : Post.load y ≤ Nat.card (Topic u c) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [topic_card] at hl
  exact le_trans (Nat.mul_le_mul_left _ hl) (le_of_eq (by rw [unit]; ac_rfl))

lemma leaf_width : width (Tile.Label (2 * u)) = 10 * u := by
  simp only [Tile.Label, width_prod, width_bitVec]
  omega

lemma few (pos : 0 < C) (hd : 0 < d) (k : ℕ) : ∀ᶠ u in atTop,
    width (Tile.Label (2 * u)) ≤ unit C u ∧
    (k : ℝ) * width (Tile.Label (2 * u)) ≤ d * unit C u := by
  obtain ⟨N, hn⟩ := exists_nat_gt (k / d)
  have h : (k : ℝ) ≤ d * N := by rw [mul_comm]; exact ((div_lt_iff₀ hd).mp hn).le
  change ∀ᶠ u in atTop, _
  evas u =>
    rw [leaf_width]
    have cost : N * (10 * u) ≤ unit C u := by
      evprove => grows unfold [unit] [pos]
    constructor
    · evprove => grows unfold [unit] [pos]
    · calc
        _ ≤ d * N * (↑(10 * u) : ℝ) := by gcongr
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast cost) hd.le

/-! ### Room for collection and packing -/

structure Room (s : Scale) (C K k f : ℕ) : Prop where
  top : 0 < s.r
  small (u M : ℕ) : u ≤ s.h → M ≤ vol s (s.t ^ 7) s.T →
    C * u * (M * 2 ^ (2 * u)) < 2 ^ (8 * s.h)
  fee (u : ℕ) : s.t ≤ u → tariff (8 * s.h) ≤ unit C u
  pool (u q M : ℕ) : s.t ≤ u → q ≤ s.t ^ 7 → M ≤ vol s (s.t ^ 7) s.T →
    Nat.log 2 (f * q ^ k * M) ≤ 2 ^ u
  loss (u : ℕ) : u ≤ s.h →
    K * (1 + Nat.log 2 u) ^ K + k + 8 ≤ s.t

lemma room (L C K k f : ℕ) (hL : 100 ≤ L) (pos : 0 < C) :
    ∀ᶠ n in atTop, Room ⟨L, n⟩ C K k f := by
  evas n =>
    constructor <;>
      evprove => grows unfold [vol, tariff, fee, unit] [hL, pos]

/-! ### Package the inputs to `Cell.expand` -/

structure Tools (p : Tile.Param k (4 * S) V) (C K H : ℕ) (d : ℝ) (u : ℕ) : Prop where
  tile_width : width (tile S V u).Port ≤ unit C u
  post_width : width (post V p.c u).Port ≤ unit C u
  cap_width : 2 * width (BitVec (p.cap u)) ≤ unit C u
  leaf : width (Tile.Label (2 * u)) ≤ unit C u
  few : (k : ℝ) * width (Tile.Label (2 * u)) ≤ d * unit C u
  radix :
    let g := S * u
    ∀ N, ((tile S V u).copies (Fin (N * tiles S g u))).Makes
      (C * (N * weight g)) (C * (N * weight g)) (tags N g (2 * V * g)).value
  reduction :
    Reduction k d (d / (128 * H)) (d * (6 * unit C u))
      (loss K u * unit C u) (unit C u)
      (BitVec (p.cap u)) Tile.Label.weight (jobs C u)
      (post V p.c u) (points C) (tile S V u).value
  pack (B : ℕ) : B.log2 ≤ 2 ^ u →
    Packs (tags (128 * B) u (2 * V * u)) (post V p.c u) (points C) B (unit C u)

lemma precision (x : ℝ) (h : 0 < x) : ∃ P : ℕ, 0 < P ∧ (1 : ℝ) / P ≤ x := by
  obtain ⟨P, hp⟩ := exists_nat_gt (1 / x)
  have pos : 0 < (P : ℝ) := lt_trans (by positivity) hp
  exact ⟨P, by exact_mod_cast pos, (div_le_iff₀ pos).mpr
    (by rw [mul_comm]; exact ((div_lt_iff₀ h).mp hp).le)⟩

lemma budget (r j m x y z w : ℕ) :
    ∃ a : ℕ, r ≤ 2 ^ a ∧ j ≤ 2 ^ a ∧ m ≤ 2 ^ a ∧ x ≤ 2 ^ a ∧ y ≤ 2 ^ a ∧
      z ≤ 2 ^ a ∧ w ≤ 2 ^ a := by
  let a := r + j + m + x + y + z + w
  have h : a < 2 ^ a := Nat.lt_two_pow_self
  exact ⟨a, by omega⟩

lemma tools [SplitAPI] (hS : 1 ≤ S) (hv : 3 ≤ V) (hH : 7 ≤ H)
    (stages : ∀ P : ℕ, 0 < P → ∃ K, ∀ᶠ u in atTop, Nonempty (p.Stage P K u)) :
    ∃ (a K : ℕ) (d : ℝ), 1 + 4 * (2 * V) ≤ 2 ^ a ∧ 0 < d ∧
      ∀ᶠ u in atTop, Tools p (2 ^ a) K H d u := by
  obtain ⟨R, rad⟩ := radix hS hv
  obtain ⟨J, pack⟩ := packing hv p.c
  let D₀ := 1 + 4 * (2 * V)
  let D₁ := 1 + (4 * S * V + 4 * S * V)
  let D₂ := 2 ^ p.c * (3 + p.c + V + V)
  let D₃ := 2 * (2 * p.A) * V
  obtain ⟨a, hr, hj, hm, h₀, h₁, h₂, h₃⟩ := budget R J p.M D₀ D₁ D₂ D₃
  let C := 2 ^ a
  let d := p.δ * V / C
  have pos : 0 < C := by unfold C; positivity
  have hd : 0 < d := by
    have := p.δ_pos
    unfold d
    positivity
  have rate : d * C = p.δ * V := div_mul_cancel₀ _ (by positivity)
  obtain ⟨P, hP, prec⟩ := precision (d / (128 * H)) (by positivity)
  obtain ⟨K, hk⟩ := stages P hP
  refine ⟨a, K, d, h₀, hd, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), rad C hr, pack C hj, hk, few pos hd k]
    with u hu rad' pack' ⟨t⟩ ⟨leaf, hf⟩
  exact ⟨tile_width h₁, post_width hu h₂, cap_width h₃, leaf, hf, rad',
    reduction t pos hm rate prec, pack' (Nat.mul_pos pos hu)⟩

lemma cell (hS : 1 ≤ S) (hH : 7 ≤ H) (hd : 0 < d)
    (big : 1 + 4 * (2 * V) ≤ C)
    (all : ∀ u ≥ s.t, Tools p C K H d u)
    (r : Room s C K k (2 ^ p.c)) :
    CellAt s k S (2 * V) C (2 ^ p.c) H d := by
  rintro _ u rfl tu gh - q b N hq hq' hb hb' e _ _ _ ready
  have hu : u ≤ s.h := (Nat.le_mul_of_pos_left _ hS).trans gh
  have pos : 0 < C * u :=
    Nat.mul_pos (by omega) (lt_of_lt_of_le (by rw [s.t_eq]; positivity) tu)
  have tools := all u tu
  let M := N * tiles S (S * u) u
  have hy : vol s q b = M * unit C u := by
    rw [e, split_weight hS rfl, unit]
    unfold M
    ac_rfl
  have mp : 0 < M := by
    have : 0 < M * unit C u := by
      have := r.top
      rw [← hy, vol]
      positivity
    exact Nat.pos_of_mul_pos_right this
  have hm : M ≤ vol s (s.t ^ 7) s.T := by
    have up : 0 < unit C u := Nat.mul_pos pos (by positivity)
    refine (Nat.le_mul_of_pos_right _ up).trans ?_
    rw [← hy]
    exact Nat.mul_le_mul hq' (Nat.mul_le_mul_right _ hb')
  refine expand hq hd.le hy ?_ hH ?_ tools.tile_width tools.post_width
    points_bound tools.cap_width tools.leaf tools.few ?_ tools.reduction ?_ (tools.pack _ ?_) ready
  · rw [loss, Nat.log2_eq_log_two]
    exact r.loss _ hu
  · rw [e]; exact old_width big
  · rw [e]; exact tools.radix N
  · rw [hy]
    exact coarsen mp pos (r.small _ _ hu hm) (r.fee _ tu)
  · rw [Nat.log2_eq_log_two]
    exact r.pool _ _ _ tu hq' hm

public theorem of_tile [SplitAPI] (hk : 1 ≤ k) (tile : Tile.Exists k) :
    CellTheorem k := by
  intro L S hL hS
  have hH : 7 ≤ 100 * k := by omega
  obtain ⟨V, hv, p, stages⟩ := ((eventually_ge_atTop (3 : ℕ)).and
    (tile (4 * S) (by positivity))).exists
  obtain ⟨a, K, d, big, hd, ev⟩ := tools hS hv hH stages
  refine ⟨2 * V, a, p.c, d, by positivity, big, hd, ?_⟩
  obtain ⟨U, all⟩ := eventually_atTop.mp ev
  have large : ∀ᶠ n in atTop, U ≤ (Scale.mk L n).t := by grows
  filter_upwards [large, room L (2 ^ a) K k (2 ^ p.c) hL (by positivity)] with n ht r
  exact cell hS hH hd big (fun u hu => all u (ht.trans hu)) r

end OAI.Geometry.Langlands.EF.Tag.Cell
