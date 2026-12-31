module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Fractal.Upper
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Spectrum lower bound

We follow the block concatenation method of VI, with linearly growing
blocks and very long runs of a single target cost.

* `Schedule`: sequence of targets from a finite palette; a barrier lemma
  to use both for the logarithmic mass budget and for reaching costs.
* `Menu`: the family of blocks available from a given state at a given stage.
* `Trail`: record along a single infinite concatenation, with the key mass
  bound from the geometry of siblings.

These interfaces separate the block selection, the construction of the
measure, and the analysis of a typical point (in fact of every coded point).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Fractal

set_option autoImplicit false

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

open scoped StableAttractors.Price
open Law Machine

variable {M : Machine} {P : Profile} {a : M.state}
  {k : Kind} {e d : ℝ} {I J V : Set ℝ}

section

variable {S : Set ℝ}

structure Schedule (S : Set ℝ) where
  color : ℕ → ℝ
  mem (n) : color n ∈ S
  run : ∀ c ∈ S, ∀ N : ℕ, ∃ m ≥ N,
    ∀ i < N * (m+1)^2, color (m+i) = c

abbrev central : Set ℝ := Icc (1/4) (3/4)

/-- At stage n use blocks of length n+1. -/
structure Menu (M : Machine) (P : Profile) (c : ℕ → ℝ) (d : ℝ) where
  options : ℕ → M.state → Finset M.Tile
  ne (n a) : (options n a).Nonempty
  tiles (n a) : options n a ⊆ M.tiles a (n+1)
  collar : ∀ᶠ n in atTop, ∀ a, ∀ v ∈ options n a, v.cell ⊆ central
  gain : ∀ ε > 0, ∀ᶠ n in atTop, ∀ a, ∀ v ∈ options n a,
    |M.gain a v - c n * (n+1 : ℝ)| ≤ ε * (n+1 : ℝ)
  rich : ∀ A : ℝ, ∀ᶠ n in atTop, d < P.curve (c n) → ∀ a,
    A ≤ ∑ v ∈ options n a, v.width ^ d

variable {c : ℕ → ℝ}

def Menu.total (B : Menu M P c d) (n : ℕ) (a : M.state) :=
  ∑ v ∈ B.options n a, v.width ^ d

theorem Menu.total_pos (B : Menu M P c d) (n : ℕ) (a : M.state) : 0 < B.total n a :=
  Finset.sum_pos (fun v _ => Real.rpow_pos_of_pos v.pos d) (B.ne n a)

structure Trail (a : M.state) (B : Menu M P c d) (x : ℝ) (mass : ℝ → ℝ≥0∞) where
  time : ℕ → ℕ
  tile : ℕ → M.Tile
  weight : ℕ → ℝ
  tick (n) : time (n+1) = time n + (n+1)
  mem (n) : tile n ∈ M.tiles a (time n)
  loc (n) : x ∈ (tile n).cell
  pos (n) : 0 < weight n
  next (n) : ∃ v ∈ B.options n (tile n).state, tile (n+1) = (tile n).join v ∧
    weight (n+1) = weight n * v.width ^ d / B.total n (tile n).state
  bound : ∀ᶠ n in atTop, ∀ r ≤ (tile n).width / 4, mass r ≤ ENNReal.ofReal (weight n)

/-! ## Long runs -/

theorem schedule (ne : S.Nonempty) (fin : S.Finite) : Nonempty (Schedule S) := by
  have := ne.to_subtype
  have := fin.fintype
  obtain ⟨f, onto⟩ := exists_surjective_nat (S × ℕ)
  let L (n x : ℕ) := (f n).2 * (x+1)^2
  let t : ℕ → ℕ := Nat.rec (f 0).2 (fun n x => max (x + L n x) (f (n+1)).2)
  let I n := Ico (t n) (t n + L n (t n))
  have ge (n) : (f n).2 ≤ t n := by cases n; exact le_rfl; exact le_max_right ..
  have step n : t n + L n (t n) ≤ t (n+1) := le_max_left ..
  have mono : Monotone t := monotone_nat_of_le_succ (fun n => (Nat.le_add_right ..).trans (step n))
  have uniq {m i j} (hi : m ∈ I i) (hj : m ∈ I j) : j ≤ i :=
    le_of_not_gt fun h => hi.2.not_ge (((step i).trans (mono h)).trans hj.1)
  have ex (m : ℕ) : ∃ c ∈ S, ∀ i, m ∈ I i → c = (f i).1 := by
    rcases em (∃ i, m ∈ I i) with h | h
    · obtain ⟨i, hi⟩ := h
      exact ⟨_, (f i).1.2, fun j hj => by rw [le_antisymm (uniq hi hj) (uniq hj hi)]⟩
    · exact ⟨_, ne.some_mem, fun i hi => (h ⟨_, hi⟩).elim⟩
  choose color mem eq using ex
  refine ⟨color, mem, fun c hc N => ?_⟩
  obtain ⟨n, hn⟩ := onto (⟨c, hc⟩, N)
  refine ⟨t n, by simpa only [hn] using ge n, fun i hi => ?_⟩
  have hm : t n + i ∈ I n :=
    ⟨Nat.le_add_right .., Nat.add_lt_add_left (by simpa only [L, hn] using hi) _⟩
  simpa only [hn] using eq _ _ hm

/-- Linear-in-stage upper bound on the increments; the tested colors
give a favorable increment ≤ -1. A long run overcomes all previous
increments. -/
theorem Schedule.drive (σ : Schedule S) (f : ℕ → ℝ) (C : ℝ)
    {p : ℝ → Prop} (hp : test k S p)
    (inc : ∀ n, f (n+1) ≤ f n + C * (n+1 : ℝ))
    (dec : ∀ᶠ n in atTop, p (σ.color n) → f (n+1) ≤ f n - 1) :
    often k atTop (fun n => f n ≤ 0) := by
  obtain ⟨k₀, dec⟩ := eventually_atTop.mp dec
  obtain ⟨c, hc, pc⟩ := hp.witness ⟨_, σ.mem 0⟩
  have freq (a : ℕ) : ∃ b ≥ a, f b ≤ 0 := by
    obtain ⟨N, hN, hN'⟩ := ((eventually_ge_atTop (max k₀ a)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max (f 0) C)))).exists
    have growth (n) : f n ≤ N * (n+1 : ℝ)^2 := by
      induction n with
      | zero => simpa using (le_of_max_le_left hN')
      | succ n ih => price only [ih, inc n, le_of_max_le_right hN']
    obtain ⟨m, hm, run⟩ := σ.run c hc N
    have descend i (hi : i ≤ N * (m+1)^2) : f (m+i) ≤ f m - i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [← Nat.add_assoc, Nat.cast_succ, ← sub_sub]
        exact (dec _ (by omega) (by rwa [run i hi])).trans
          (sub_le_sub_right (ih (Nat.le_of_succ_le hi)) _)
    exact ⟨_, (show a ≤ m from by omega).trans (Nat.le_add_right ..),
      (descend _ le_rfl).trans (by push_cast; exact sub_nonpos.mpr (growth m))⟩
  cases k with
  | h => exact frequently_atTop.mpr freq
  | p =>
    obtain ⟨n, hn, low⟩ := freq k₀
    refine eventually_atTop.mpr ⟨n, fun m hm => ?_⟩
    induction m, hm using Nat.le_induction with
    | base => exact low
    | succ m hm ih =>
      exact (dec _ (hn.trans hm) (hp _ (σ.mem m))).trans
        ((sub_le_self _ zero_le_one).trans ih)

end

/-! ## Selecting block families

Lower pressure continues to hold if we insist on a central collar.
Simply start with a shorter spacer tile, of fixed depth. Then in the
given block schedule we diagonalize to get estimates improving to
infinity as needed. There are only finitely many target costs.
-/

def valid (a : M.state) (n : ℕ) (T : Finset M.Tile) : Prop :=
  T.Nonempty ∧ T ⊆ M.tiles a n

structure Quality (P : Profile) (a : M.state) (n : ℕ) (c d ε A : ℝ)
    (T : Finset M.Tile) : Prop where
  collar : ∀ w ∈ T, w.cell ⊆ central
  gain : ∀ w ∈ T, |M.gain a w - c * n| ≤ ε * n
  rich : d < P.curve c → A ≤ ∑ w ∈ T, w.width ^ d

theorem gain_bound {n : ℕ} {u : M.Tile} (h : u ∈ M.tiles a n) :
    |M.gain a u| ≤ M.C * (n + 2 : ℝ) := by
  have hx := cell_subset h u.left_mem
  have step := M.read_steps a 0 n hx
  rw [zero_add] at step
  have zero : |M.read a 0 u.left - M.score a| ≤ M.C :=
    read_close (mem_tiles_zero (a := a) |>.mpr rfl) (by rwa [full_cell])
  rw [gain]
  price only [step, zero, read_close h u.left_mem]

theorem spacer (M : Machine) :
    ∃ b, ∀ a, ∃ u ∈ M.tiles a b, u.cell ⊆ central := by
  obtain ⟨b, hb⟩ := ((widths_small M).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1/4 by norm_num))).exists
  refine ⟨b, fun a => ?_⟩
  obtain ⟨u, hu, h, h'⟩ := M.covers a b (show 1/2 ∈ Icc (0:ℝ) 1 from by norm_num)
  refine ⟨u, hu, Icc_subset_Icc ?_ ?_⟩
  · rw [Tile.right] at h'
    price only [h', (tile_bounds hu).2.trans hb]
  · rw [Tile.right]
    price only [h, (tile_bounds hu).2.trans hb]

theorem families (blocks : M.Blocks P) {c ε A : ℝ}
    (hc : c ∈ P.band) (d : ℝ) (hε : 0 < ε) (hA : 0 < A) :
    ∀ᶠ n in atTop, ∀ a : M.state, ∃ T, valid a n T ∧ Quality P a n c d ε A T := by
  classical
  obtain ⟨s, hs, heq⟩ : ∃ s < P.curve c, d < P.curve c → d = s := by
    by_cases h : d < P.curve c
    · exact ⟨_, h, fun _ => rfl⟩
    · obtain ⟨_, hs⟩ := exists_lt (P.curve c)
      exact ⟨_, hs, fun hd => (h hd).elim⟩
  obtain ⟨b, spacer⟩ := spacer M
  let r := (M.p ^ b) ^ |s|
  have rpos : 0 < r := Real.rpow_pos_of_pos (pow_pos M.p_pos b) _
  rw [← map_add_atTop_eq_nat b, eventually_map]
  filter_upwards [blocks.lower c hc s hs (ε/2) (half_pos hε) (A/r),
    eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((M.C * (b+2 : ℝ) + |c * b|) / (ε/2)))]
      with n lower hn hn' a
  rw [Nat.add_comm n]
  obtain ⟨u, hu, collar⟩ := spacer a
  let G := M.goodTiles u.state n c (ε/2)
  let T := G.image u.join
  have rich : A ≤ ∑ w ∈ T, w.width ^ s := by
    rw [Finset.sum_image u.join_injective.injOn]
    have hr : r ≤ u.width ^ s :=
      (Real.rpow_le_rpow (pow_nonneg M.p_pos.le b) (tile_bounds hu).1 (abs_nonneg s)).trans
        (Real.rpow_le_rpow_of_exponent_ge u.pos (width_le hu) (le_abs_self s))
    apply le_trans ((div_le_iff₀' rpos).mp (lower u.state))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Tile.join_width, Real.mul_rpow u.pos.le v.pos.le]
    exact mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg v.pos.le s)
  have each : ∀ w ∈ T, w ∈ M.tiles a (b+n) ∧ w.cell ⊆ central ∧
      |M.gain a w - c * (b+n : ℕ)| ≤ ε * (b+n : ℕ) := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hv, hv'⟩ := Finset.mem_filter.mp hv
    refine ⟨join_mem hu hv, (u.join_subset v (cell_subset hv)).trans collar, ?_⟩
    rw [gain_join]
    price only [hn, hv', hε, (div_le_iff₀ (half_pos hε)).mp hn', gain_bound hu]
  exact ⟨T, ⟨Finset.nonempty_iff_ne_empty.mpr (by
    intro h
    rw [h, Finset.sum_empty] at rich
    exact hA.not_ge rich), fun w hw => (each w hw).1⟩,
    fun w hw => (each w hw).2.1, fun w hw => (each w hw).2.2,
    fun hd => by rw [heq hd]; exact rich⟩

theorem diagonal {p : ℕ → ℕ → Prop} (h : ∀ m, ∀ᶠ n in atTop, p n m) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ᶠ n in atTop, p n (f n) := by
  classical
  refine ⟨fun n => Nat.findGreatest (p n) n, tendsto_atTop.2 fun m => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop m, h m] with n hn hp
    exact Nat.le_findGreatest hn hp
  · exact (h 0).mono fun n hp => Nat.findGreatest_spec (Nat.zero_le n) hp

theorem menu (blocks : M.Blocks P) {S : Set ℝ} (fin : S.Finite) (sub : S ⊆ P.band)
    (σ : Schedule S) (d : ℝ) : Nonempty (Menu M P σ.color d) := by
  let Q (n m : ℕ) (c : ℝ) (a : M.state) := Quality P a (n+1) c d (1 / (m+1)) (m+1)
  let p n m := ∀ a, ∃ T, valid a (n+1) T ∧ Q n m (σ.color n) a T
  have h : ∀ m, ∀ᶠ n in atTop, p n m := by
    intro m
    have all : ∀ᶠ n in atTop, ∀ c ∈ S, ∀ a, ∃ T, valid a (n+1) T ∧ Q n m c a T :=
      fin.eventually_all.mpr fun _ hc => (tendsto_add_atTop_nat 1).eventually
        (families blocks (sub hc) d (by positivity) (by positivity))
    exact all.mono fun n hn => hn _ (σ.mem n)
  obtain ⟨f, hf, hp⟩ := diagonal h
  have ex n a : ∃ T, valid a (n+1) T ∧ (p n (f n) → Q n (f n) (σ.color n) a T) := by
    by_cases hn : p n (f n)
    · obtain ⟨_, hv, hq⟩ := hn a
      exact ⟨_, hv, fun _ => hq⟩
    · obtain ⟨_, hw, -⟩ := M.covers a (n+1) (left_mem_Icc.mpr zero_le_one)
      exact ⟨_, ⟨⟨_, hw⟩, Finset.Subset.refl _⟩, fun h => (hn h).elim⟩
  choose T valid quality using ex
  refine ⟨T, fun n a => (valid n a).1, fun n a => (valid n a).2,
    hp.mono (fun n hn a => (quality n a hn).collar), ?_, ?_⟩
  · intro ε hε
    filter_upwards [hp, hf.eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (ge_mem_nhds hε))] with n hn he a w hw
    rw [← Nat.cast_succ]
    exact ((quality n a hn).gain w hw).trans (mul_le_mul_of_nonneg_right he (by positivity))
  · intro A
    filter_upwards [hp, hf.eventually (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop A))] with n hn hA hit a
    exact (hA.trans (le_add_of_nonneg_right zero_le_one)).trans ((quality n a hn).rich hit)

section

/-! ## Coding by interval subdivision

In the lower-bound construction the source of randomness is a unit
interval. The seed span at each node splits proportionally to the
d-powers of the child widths. A ball with radius up to one quarter
of a tile width stays inside the tile (by the collar), and any path
landing in the ball must follow the same branch up to that stage.
Thus the corresponding seed span bounds even the outer volume.
-/

lemma split {X : Type} {s : Finset X} (ne : s.Nonempty) (l : ℝ) (m : X → ℝ) :
    ∃ start : X → ℝ, ∀ z ∈ Icc l (l + ∑ i ∈ s, m i),
      ∃ i ∈ s, z ∈ Icc (start i) (start i + m i) := by
  classical
  induction ne using Finset.Nonempty.cons_induction generalizing l with
  | singleton i =>
    rw [Finset.sum_singleton]
    exact ⟨fun _ => l, fun _ hz => ⟨_, Finset.mem_singleton_self i, hz⟩⟩
  | cons i s h _ ih =>
    obtain ⟨f, hf⟩ := ih (l + m i)
    rw [Finset.sum_cons, ← add_assoc]
    refine ⟨Function.update f i l, fun z hz => ?_⟩
    rcases le_total z (l + m i) with lo | hi
    · exact ⟨i, Finset.mem_cons_self _ _, by rw [Function.update_self]; exact ⟨hz.1, lo⟩⟩
    · obtain ⟨j, hj, hz⟩ := hf z ⟨hi, hz.2⟩
      exact ⟨j, Finset.mem_cons.mpr (Or.inr hj), by
        rwa [Function.update_of_ne (show j ≠ i from fun e => h (e ▸ hj))]⟩

structure Node (M : Machine) where
  tile : M.Tile
  start : ℝ
  weight : ℝ
  pos : 0 < weight

def Node.span (p : Node M) : Set ℝ := Icc p.start (p.start + p.weight)

variable {c : ℕ → ℝ} (B : Menu M P c d)

def share (n : ℕ) (p : Node M) (v : M.Tile) :=
  p.weight * v.width ^ d / B.total n p.tile.state

def child (n : ℕ) (p : Node M) (v : M.Tile) : Node M where
  tile := p.tile.join v
  start := (split (B.ne n p.tile.state) p.start (share B n p)).choose v
  weight := share B n p v
  pos := div_pos (mul_pos p.pos (Real.rpow_pos_of_pos v.pos _)) (B.total_pos ..)

def step (n : ℕ) (p q : Node M) : Prop :=
  ∃ v ∈ B.options n p.tile.state, q = child B n p v

lemma child_cover (n : ℕ) (p : Node M) {z : ℝ} (hz : z ∈ p.span) :
    ∃ q, z ∈ q.span ∧ step B n p q := by
  have eq : ∑ v ∈ B.options n p.tile.state, share B n p v = p.weight := by
    unfold share
    rw [← Finset.sum_div, ← Finset.mul_sum]
    exact mul_div_cancel_right₀ _ (B.total_pos n p.tile.state).ne'
  obtain ⟨v, hv, hz⟩ := (split (B.ne n p.tile.state) p.start
    (share B n p)).choose_spec z (by rw [eq]; exact hz)
  exact ⟨child B n p v, hz, v, hv, rfl⟩

lemma nested {n : ℕ} {p q : Node M} (h : step B n p q) :
    q.tile.cell ⊆ p.tile.cell := by
  obtain ⟨_, hv, rfl⟩ := h
  exact p.tile.join_subset _ (cell_subset (B.tiles _ _ hv))

lemma same {p q : ℕ → Node M} (init : p 0 = q 0) {t : ℕ → ℕ}
    (pm : ∀ n, (p n).tile ∈ M.tiles a (t n)) (qm : ∀ n, (q n).tile ∈ M.tiles a (t n))
    (ps : ∀ n, step B n (p n) (p (n+1))) (qs : ∀ n, step B n (q n) (q (n+1)))
    {y : ℝ} {n : ℕ} (hp : y ∈ interior (p n).tile.cell) (hq : y ∈ (q n).tile.cell) :
    p n = q n := by
  induction n with
  | zero => exact init
  | succ n ih =>
    have he := ih (interior_mono (nested B (ps n)) hp) (nested B (qs n) hq)
    have eq : (p (n+1)).tile = (q (n+1)).tile := by
      rw [Tile.cell, interior_Icc] at hp
      by_contra h
      rcases apart (pm _) (qm _) h with h | h
      · exact hp.2.not_ge (h.trans hq.1)
      · exact hp.1.not_ge (hq.2.trans h)
    obtain ⟨u, _, eu⟩ := ps n
    obtain ⟨v, _, ev⟩ := qs n
    rw [eu, ev, he] at eq ⊢
    rw [(q n).tile.join_injective eq]

lemma inside (u v : M.Tile) (collar : v.cell ⊆ central)
    {x : ℝ} (hx : x ∈ (u.join v).cell) :
    ball x (u.width / 4) ⊆ interior u.cell := by
  rw [Tile.cell, interior_Icc]
  obtain ⟨z, hz, rfl⟩ := (u.join v).exists_into hx
  obtain ⟨lo, hi⟩ := collar (v.into_iff.mpr hz)
  rw [Tile.join_into]
  intro y hy
  rw [mem_ball, Real.dist_eq, Tile.into] at hy
  rw [Tile.right, mem_Ioo]
  price only [lo, hi, hy, u.pos]

lemma root_tile (a : M.state) (sub : I ⊆ Icc 0 1) (op : IsOpen I) (ne : I.Nonempty) :
    ∃ n, ∃ u ∈ M.tiles a n, u.cell ⊆ I := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  obtain ⟨n, hn⟩ := ((widths_small M).eventually (gt_mem_nhds hr)).exists
  obtain ⟨u, hu, h1, h2⟩ := M.covers a n (sub hx)
  refine ⟨n, u, hu, ?_⟩
  rintro y ⟨h3, h4⟩
  apply hb
  rw [mem_ball, Real.dist_eq]
  rw [Tile.right] at h2 h4
  price only [h1, h2, h3, h4, (tile_bounds hu).2.trans_lt hn]

theorem draw (a : M.state) (sub : I ⊆ Icc 0 1) (op : IsOpen I) (ne : I.Nonempty) :
    ∃ f : ℝ → ℝ, ∀ z ∈ Icc 0 1, f z ∈ I ∧
      Nonempty (Trail a B (f z) (fun r => volume (f ⁻¹' ball (f z) r ∩ Icc 0 1))) := by
  obtain ⟨k, u, hu, hI⟩ := root_tile a sub op ne
  let root : Node M := ⟨u, 0, 1, one_pos⟩
  have : Nonempty (Node M) := ⟨root⟩
  choose! p init span ps using fun z (hz : z ∈ Icc (0 : ℝ) 1) =>
    walk (fun _ q => z ∈ q.span) (step B) (x := root) (by simpa [Node.span, root])
      (fun n q => child_cover B n q)
  let t : ℕ → ℕ := Nat.rec k (fun n i => i + (n+1))
  have pm z (hz : z ∈ Icc (0 : ℝ) 1) n : (p z n).tile ∈ M.tiles a (t n) := by
    induction n with
    | zero => rw [init z hz]; exact hu
    | succ n ih =>
      obtain ⟨_, hv, eq⟩ := ps z hz n
      rw [eq]
      exact join_mem ih (B.tiles _ _ hv)
  have ex z (hz : z ∈ Icc (0 : ℝ) 1) : ∃ x, ∀ n, x ∈ (p z n).tile.cell := by
    obtain ⟨_, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (fun n => nested B (ps z hz n)) (fun n => ⟨_, (p z n).tile.left_mem⟩)
      isCompact_Icc (fun _ => isClosed_Icc)
    exact ⟨_, mem_iInter.mp hx⟩
  choose! f loc using ex
  refine ⟨f, fun z hz => ⟨?_, t, fun n => (p z n).tile, fun n => (p z n).weight,
    fun _ => rfl, pm z hz, loc z hz, fun n => (p z n).pos, ?_, ?_⟩⟩
  · apply hI
    have := loc z hz 0
    rw [init z hz] at this
    exact this
  · intro n
    obtain ⟨_, hv, eq⟩ := ps z hz n
    rw [eq]
    exact ⟨_, hv, rfl, rfl⟩
  filter_upwards [B.collar] with n collar r hr
  have vol : volume (p z n).span = ENNReal.ofReal (p z n).weight := by
    rw [Node.span, Real.volume_Icc, add_sub_cancel_left]
  rw [← vol]
  apply measure_mono
  rintro w ⟨hw, hw'⟩
  obtain ⟨_, hv, eq⟩ := ps z hz n
  have hloc := loc z hz (n+1)
  rw [eq] at hloc
  have hi := inside _ _ (collar _ _ hv) hloc (ball_subset_ball hr hw)
  rw [same B ((init z hz).trans (init w hw').symm)
    (pm z hz) (pm w hw') (ps z hz) (ps w hw') hi (loc w hw' n)]
  exact span w hw' n

end

section

/-! ## Estimates along a trail

The same long-run barrier lemma works twice:

* compare log mass with d times log scale;
* compare the readout to an interval of desired average costs.

Across one block each budget has controlled increments (linear in the
stage number n, as this is the order of the block length). This also
covers interpolation to all scales and times. But on the relevant
test blocks each increment can be made arbitrarily negative. Thus the
barrier lemma gives success at the required frequency.
-/

variable {S : Set ℝ} {σ : Schedule S}

lemma margin (σ : Schedule S) {p : ℝ → Prop}
    (test : test k S p) (f : ℕ → ℝ) (C : ℝ)
    (inc : ∀ n, f (n+1) ≤ f n + C * (n+1 : ℝ))
    (dec : ∀ A : ℝ, ∀ᶠ n in atTop, p (σ.color n) → f (n+1) ≤ f n - A) :
    often k atTop (fun n => f n + C * (n+1 : ℝ) ≤ 0) := by
  apply σ.drive _ (C + |C|) test
  · intro n
    price only [inc n]
  · exact (dec (C + 1)).mono fun n hn hp => by price only [hn hp]

namespace Trail

variable {B : Menu M P σ.color d} {x : ℝ} {mass : ℝ → ℝ≥0∞}
  (T : Trail a B x mass)

lemma strict : StrictMono T.time :=
  strictMono_nat_of_lt_succ fun n => by rw [T.tick]; exact Nat.lt_add_of_pos_right n.succ_pos

/-! ### Mass estimate -/

def scale (n) := (T.tile n).width / 4

lemma positive (n) : 0 < T.scale n :=
  div_pos (T.tile n).pos (by norm_num)

lemma ratio {n : ℕ} {v : M.Tile} (eq : T.tile (n+1) = (T.tile n).join v) :
    T.scale (n+1) = T.scale n * v.width := by
  rw [scale, eq, Tile.join_width, mul_div_right_comm, ← scale]

lemma geometry (n) : T.scale (n+1) ∈ Icc (T.scale n * M.p ^ (n+1)) (T.scale n) := by
  obtain ⟨_, hv, eq, -⟩ := T.next n
  have h := B.tiles _ _ hv
  rw [T.ratio eq]
  exact ⟨mul_le_mul_of_nonneg_left (tile_bounds h).1 (T.positive n).le,
    mul_le_of_le_one_right (T.positive n).le (width_le h)⟩

lemma weight_anti (n) : T.weight (n+1) ≤ T.weight n := by
  obtain ⟨_, hv, -, eq⟩ := T.next n
  rw [eq, div_le_iff₀ (B.total_pos ..)]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (fun w _ => Real.rpow_nonneg w.pos.le d) hv) (T.pos n).le

open Real in
lemma budget (n) :
    log (T.weight (n+1)) - d * log (T.scale (n+1)) =
    log (T.weight n) - d * log (T.scale n) - log (B.total n (T.tile n).state) := by
  obtain ⟨v, _, eq, eq'⟩ := T.next n
  have rp := (rpow_pos_of_pos v.pos d).ne'
  rw [T.ratio eq, log_mul (T.positive n).ne' v.pos.ne',
    eq', log_div (mul_ne_zero (T.pos n).ne' rp) (B.total_pos ..).ne', log_mul (T.pos n).ne' rp,
    log_rpow v.pos]
  price only

open Real in
include T in
theorem light (hit : test k S (fun c => d < P.curve c)) :
    often k (𝓝[>] 0) (fun r => mass r ≤ cost d r) := by
  let f n := log (T.weight n) - d * log (T.scale n)
  let C := |d| * -log M.p
  have interp n r (hr : r ∈ Icc (T.scale (n+1)) (T.scale n)) :
      log (T.weight n) - d * log r ≤ f n + C * (n+1 : ℝ) := by
    have hp := pow_pos M.p_pos (n+1)
    have lo := log_le_log (mul_pos (T.positive n) hp) ((T.geometry n).1.trans hr.1)
    have hi := log_le_log ((T.positive _).trans_le hr.1) hr.2
    rw [log_mul (T.positive n).ne' hp.ne', log_pow] at lo
    unfold f C
    price only [lo, hi]
  have low : often k atTop (fun n => f n + C * (n+1 : ℝ) ≤ 0) := by
    apply margin σ hit
    · intro n
      exact (sub_le_sub_right (log_le_log (T.pos _) (T.weight_anti n)) _).trans
        (interp n _ ⟨le_rfl, (T.geometry n).2⟩)
    · intro A
      filter_upwards [B.rich (exp A)] with n hn hc
      unfold f
      rw [T.budget]
      exact sub_le_sub_left ((le_log_iff_exp_le (B.total_pos ..)).mpr (hn hc _)) _
  have shrink : Tendsto T.scale atTop (𝓝 0) := by
    unfold scale
    simpa using (widths_shrink T.strict.tendsto_atTop T.mem).div_const 4
  apply scales T.positive (fun n => (T.geometry n).2) shrink
  apply low.filter_mono
  filter_upwards [T.bound] with n bound hn r hr
  have rpos := (T.positive _).trans_le hr.1
  rw [cost, ENNReal.ofReal_rpow_of_pos rpos]
  refine (bound r hr.2).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← log_le_log_iff (T.pos n) (rpow_pos_of_pos rpos d), log_rpow rpos]
  exact sub_nonpos.mp ((interp n r hr).trans hn)

/-! ### Average costs -/

lemma ticks {p : ℕ → Prop} (h : often k atTop fun n =>
    ∀ m ∈ Icc (T.time n) (T.time (n+1)), p m) : often k atTop p := by
  cases k with
  | h =>
    exact T.strict.tendsto_atTop.frequently (h.mono fun n hn =>
      hn _ ⟨le_rfl, T.strict.monotone (Nat.le_succ _)⟩)
  | p =>
    obtain ⟨n, h⟩ := eventually_atTop.mp h
    refine eventually_atTop.mpr ⟨T.time n, fun m hm => ?_⟩
    by_contra hp
    have le (i) (hi : n ≤ i) : T.time i ≤ m := by
      induction i, hi using Nat.le_induction with
      | base => exact hm
      | succ i hi ih => exact le_of_not_ge fun he => hp (h i hi m ⟨ih, he⟩)
    obtain ⟨i, hi, lt⟩ := ((eventually_ge_atTop n).and
      (T.strict.tendsto_atTop.eventually (eventually_gt_atTop m))).exists
    exact lt.not_ge (le i hi)

/-- The readout increment over the block has negligible error compared
with block length. -/
lemma increments (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      |M.read a (T.time (n+1)) x - M.read a (T.time n) x - σ.color n * (n+1 : ℝ)| ≤
        ε * (n+1 : ℝ) := by
  filter_upwards [B.gain _ (half_pos hε), tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4 * M.C / ε))] with n gain hn
  obtain ⟨v, hv, eq, -⟩ := T.next n
  have lo := read_close (T.mem n) (T.loc n)
  have hi := read_close (T.mem (n+1)) (T.loc (n+1))
  rw [eq, Tile.join_state] at hi
  specialize gain _ _ hv
  rw [Machine.gain] at gain
  price only [gain, lo, hi, hε, (div_le_iff₀ hε).mp hn]

include T in
lemma track {z r R : ℝ} (hit : test k S (fun c => |c - z| ≤ r)) (lt : r < R) :
    often k atTop fun m => |M.read a m x / m - z| ≤ R := by
  let E (m : ℕ) := |M.read a m x - z * m| - R * m
  let C := M.C + |z| + |R|
  have interp n m (hm : m ∈ Icc (T.time n) (T.time (n+1))) :
      E m ≤ E (T.time n) + C * (n+1 : ℝ) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm.1
    have hj : j ≤ n + 1 := Nat.le_of_add_le_add_left (hm.2.trans_eq (T.tick n))
    have hx := cell_subset (T.mem n) (T.loc n)
    unfold E C
    price only [M.read_steps a (T.time n) j hx, hj, M.C_pos]
  have low : often k atTop (fun n => E (T.time n) + C * (n+1 : ℝ) ≤ 0) := by
    refine margin σ hit (fun n => E (T.time n)) C
      (fun n => interp n _ ⟨T.strict.monotone (Nat.le_succ _), le_rfl⟩) ?_
    intro A
    have gap := half_pos (sub_pos.mpr lt)
    filter_upwards [T.increments _ gap, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (A / ((R-r)/2)))] with n inc hn hc
    unfold E
    rw [T.tick] at inc ⊢
    price only [inc, hc, lt, (div_le_iff₀ gap).mp hn]
  refine T.ticks (low.filter_mono ?_)
  filter_upwards [T.strict.tendsto_atTop.eventually (eventually_ge_atTop 1)]
    with n hpos hn m hm
  have := (interp n m hm).trans hn
  unfold E at this
  price only [this, hpos.trans hm.1]

include T in
lemma reaches : S ⊆ M.cluster a x := by
  intro c hc
  refine mapClusterPt_iff_frequently.mpr fun U hU => ?_
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp hU
  have h := T.track (z := c) (k := .h) ⟨c, hc, by simp⟩ hr
  exact h.mono fun _ hn => sub (by rwa [mem_closedBall, Real.dist_eq])

include T in
theorem cluster (b : M.Blocks P) {l u : ℝ}
    (hl : l ∈ S) (hu : u ∈ S) (sub : S ⊆ Icc l u) :
    M.cluster a x = Icc l u := by
  have hx := cell_subset (T.mem 0) (T.loc 0)
  refine Subset.antisymm ?_
    ((b.within _ _ hx).2.2.1.Icc_subset (T.reaches hl) (T.reaches hu))
  have eq (c : ℝ) : c ∈ Icc l u ↔ |c - (u+l)/2| ≤ (u-l)/2 := by
    rw [mem_Icc, abs_le]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> price only [h₁, h₂]
  intro c hc
  rw [eq]
  refine le_of_forall_gt_imp_ge_of_dense fun R lt => ?_
  have h := T.track (k := .p) (fun y hy => (eq y).mp (sub hy)) lt
  rw [← Real.dist_eq, ← mem_closedBall]
  by_contra bad
  refine mapClusterPt_iff_frequently.mp hc _
    (isClosed_closedBall.isOpen_compl.mem_nhds bad) ?_
  exact h.mono fun _ hn hb => hb (by rwa [mem_closedBall, Real.dist_eq])

end Trail

end

/-! ## Lower bound in sample coordinates -/

public theorem lower (b : M.Blocks P) (a : M.state)
    (hJ : Layer e J) (hI : I ⊆ Icc 0 1) (op : IsOpen I) (ne : I.Nonempty)
    (allow : P.allowed V) (hit : test k.dual V (fun c => d < P.curve c)) :
    {x ∈ I | M.cluster a x = V}.Nonempty ∧
    ENNReal.ofReal (e + d) ≤ dim k ({x ∈ I | M.cluster a x = V} ×ˢ J) := by
  obtain ⟨hne, cp, conn, sub⟩ := allow
  obtain ⟨l, hl⟩ := cp.exists_isLeast hne
  obtain ⟨u, hu⟩ := cp.exists_isGreatest hne
  obtain ⟨c, hc, pc⟩ := hit.witness hne
  have eq : V = Icc l u := Subset.antisymm (fun _ hx => ⟨hl.2 hx, hu.2 hx⟩)
    (conn.Icc_subset hl.1 hu.1)
  let S : Set ℝ := {l, u, c}
  have hS : S ⊆ V := insert_subset hl.1 (insert_subset hu.1 (singleton_subset_iff.mpr hc))
  have fin : S.Finite := ((finite_singleton _).insert _).insert _
  have hitS : test k.dual S (fun y => d < P.curve y) := by
    cases k
    · exact fun _ hy => hit _ (hS hy)
    · exact ⟨c, by simp [S], pc⟩
  obtain ⟨σ⟩ := schedule ⟨l, by simp [S]⟩ fin
  obtain ⟨B⟩ := menu b fin (hS.trans sub) σ d
  obtain ⟨f, h⟩ := draw B a hI op ne
  have hf : MapsTo f (Icc 0 1) {x ∈ I | M.cluster a x = V} := by
    intro z hz
    obtain ⟨hx, ⟨T⟩⟩ := h z hz
    exact ⟨hx, by rw [eq]; exact T.cluster b (by simp [S]) (by simp [S]) (hS.trans eq.le)⟩
  refine ⟨⟨_, hf (left_mem_Icc.mpr zero_le_one)⟩, layer_lower hJ hf ?_⟩
  intro z hz
  obtain ⟨_, ⟨T⟩⟩ := h z hz
  exact T.light hitS

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Fractal
