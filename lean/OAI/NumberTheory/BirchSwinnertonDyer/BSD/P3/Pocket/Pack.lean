module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Profile


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Finset
open scoped Classical

section

namespace Yard

variable (Y : Yard)

def a : ℝ := 1 / (10 * (Y.n : ℝ))
def δ : ℝ := 1 / (Y.n : ℝ)^5
def ρ : ℝ := 1 / (Y.n : ℝ)^6
def η : ℝ := 1 / (Y.n : ℝ)^12
def box : ℝ := 1 / (Y.n : ℝ)^14

theorem million : 1000000 ≤ (Y.n : ℝ) := by exact_mod_cast Y.large
theorem n_one : 1 ≤ (Y.n : ℝ) := by linarith [Y.million]

theorem gaps :
    0 < Y.σ ∧
    10000 * Y.σ ≤ Y.box ∧
    10000 * Y.box ≤ Y.η ∧
    10000 * Y.η ≤ Y.ρ ∧
    10000 * Y.ρ ≤ Y.δ ∧
    10000 * Y.δ ≤ Y.a ∧
    10000 * Y.a ≤ 1 := by
  have h := Y.million
  have pp (k : ℕ) (hk : 1 ≤ k) : 1000000 ≤ (Y.n : ℝ)^k :=
    h.trans (le_self_pow₀ Y.n_one (by omega))
  have pn : 0 < (Y.n : ℝ) := by linarith
  unfold σ box η ρ δ a
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp
  all_goals first | exact le_trans (by norm_num) (pp _ (by decide)) | linarith only [h]

theorem box_pos : 0 < Y.box := by linarith only [Y.gaps]
theorem η_pos : 0 < Y.η := by linarith only [Y.gaps]
theorem ρ_pos : 0 < Y.ρ := by linarith only [Y.gaps]
theorem δ_pos : 0 < Y.δ := by linarith only [Y.gaps]
theorem a_pos : 0 < Y.a := by linarith only [Y.gaps]

theorem n_a : (Y.n : ℝ) * Y.a = 1 / 10 := by
  have pn : 0 < (Y.n : ℝ) := by linarith [Y.million]
  unfold a
  field_simp

theorem offset_cap : (Y.n : ℝ)^2 * Y.δ ≤ Y.a / 1000 := by
  have pn : 0 < (Y.n : ℝ) := by linarith [Y.million]
  unfold a δ
  field_simp
  nlinarith [Y.million]

theorem threshold_cap : (Y.n : ℝ)^2 * Y.η ≤ Y.ρ / 10000 := by
  have pn : 0 < (Y.n : ℝ) := by linarith [Y.million]
  unfold ρ η
  field_simp
  linarith [le_self_pow₀ Y.n_one (show 4 ≠ 0 by decide), Y.million]

def label (r : ℝ) : ℕ := #{x ∈ Y.V | x ≤ r}

theorem label_le (r : ℝ) : Y.label r ≤ Y.n :=
  card_le_card (filter_subset _ _)

theorem label_pos {r : ℝ} (hr : r ∈ Y.V) : 0 < Y.label r :=
  card_pos.mpr ⟨r, mem_filter.mpr ⟨hr, le_rfl⟩⟩

theorem label_strict : StrictMonoOn Y.label Y.V := by
  intro x _ y hy h
  refine card_lt_card ⟨?_, ?_⟩
  · intro _ hz
    rcases mem_filter.mp hz with ⟨m,le⟩
    exact mem_filter.mpr ⟨m,le.trans h.le⟩
  · intro hf
    exact h.not_ge (mem_filter.mp (hf (mem_filter.mpr ⟨hy, le_rfl⟩))).2

end Yard

/-- A group of early vertices; root r among them. -/
@[ext]
structure Pack (Y : Yard) where
  U : Finset ℝ
  r : ℝ
  mem : r ∈ U
  sub : U ⊆ Y.V

namespace Pack

variable {Y : Yard}

theorem rv (A : Pack Y) : A.r ∈ Y.V := A.sub A.mem

instance : Finite (Pack Y) :=
  Finite.of_injective
    (fun A => ((⟨A.U, mem_powerset.mpr A.sub⟩ : Y.V.powerset), (⟨A.r, A.rv⟩ : Y.V)))
    (fun _ _ e => Pack.ext
      (congrArg (fun a => a.1.1) e)
      (congrArg (fun a => a.2.1) e))

noncomputable instance : Fintype (Pack Y) := Fintype.ofFinite _

def q (A : Pack Y) := Y.n * (A.U.card - 1) + Y.label A.r

def key (A : Pack Y) := toLex (A.q, Fintype.equivFin _ A)

instance : LinearOrder (Pack Y) :=
  LinearOrder.lift' key (fun _ _ e => (Fintype.equivFin _).injective
    (congrArg (fun a => (ofLex a).2) e))

theorem q_mono : Monotone (q (Y := Y)) :=
  fun A B h => Prod.Lex.monotone_fst A.key B.key h

def gap (A : Pack Y) : ℝ := A.U.card * Y.a
def d (A : Pack Y) : ℝ := A.q * Y.δ
def p (A : Pack Y) (t : ℝ → ℝ) := t A.r - A.d
def x (A : Pack Y) (t : ℝ → ℝ) (i : ℝ) := t i - A.p t

section
variable (A : Pack Y)

theorem card_pos : 0 < A.U.card := Finset.card_pos.mpr ⟨_, A.mem⟩
theorem card_le : A.U.card ≤ Y.n := card_le_card A.sub

theorem q_bounds :
    Y.n * (A.U.card - 1) < A.q ∧ A.q ≤ Y.n * A.U.card := by
  unfold q
  constructor
  · exact Nat.lt_add_of_pos_right (Y.label_pos A.rv)
  · calc
      _ ≤ Y.n * (A.U.card - 1) + Y.n := Nat.add_le_add_left (Y.label_le _) _
      _ = _ := by rw [← Nat.mul_succ]; congr 1; have := A.card_pos; omega

theorem q_pos : 0 < A.q := (Nat.zero_le _).trans_lt A.q_bounds.1
theorem q_le : A.q ≤ Y.n^2 := by
  simpa [sq] using A.q_bounds.2.trans (Nat.mul_le_mul_left _ A.card_le)

theorem spans :
    Y.a ≤ A.gap ∧ A.gap ≤ 1 / 10 ∧ Y.δ ≤ A.d ∧ A.d ≤ Y.a / 1000 := by
  unfold gap d
  refine ⟨le_mul_of_one_le_left Y.a_pos.le ?_, ?_,
    le_mul_of_one_le_left Y.δ_pos.le ?_, ?_⟩
  · exact_mod_cast A.card_pos
  · rw [← Y.n_a]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast A.card_le) Y.a_pos.le
  · exact_mod_cast A.q_pos
  · refine le_trans ?_ Y.offset_cap
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast A.q_le) Y.δ_pos.le

theorem x_eq (t : ℝ → ℝ) (i : ℝ) : A.x t i = t i - t A.r + A.d := by
  unfold x p
  ring

@[simp] theorem x_r (t : ℝ → ℝ) : A.x t A.r = A.d := by rw [x_eq]; ring

end

variable {A B : Pack Y}

theorem card_of_q (h : B.q ≤ A.q) : B.U.card ≤ A.U.card := by
  by_contra! h'
  exact B.q_bounds.1.not_ge (h.trans (A.q_bounds.2.trans
    (Nat.mul_le_mul_left _ (by omega))))

theorem r_eq (h : B.q = A.q) : B.r = A.r := by
  have hc := le_antisymm (card_of_q h.le) (card_of_q h.ge)
  unfold q at h
  rw [hc] at h
  exact Y.label_strict.injOn B.rv A.rv (Nat.add_left_cancel h)

theorem gap_le (h : B.q ≤ A.q) : B.gap ≤ A.gap :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast card_of_q h) Y.a_pos.le

theorem d_shift (h : B.q < A.q) : B.d + Y.δ ≤ A.d := by
  have h' : (B.q : ℝ)+1 ≤ A.q := by exact_mod_cast h
  simpa only [d, add_mul, one_mul] using mul_le_mul_of_nonneg_right h' Y.δ_pos.le

/-- Margin for one vertex at reference lag x. -/
def band (A : Pack Y) (i x : ℝ) : ℝ :=
  if i ∈ A.U then
    min (x - A.d + Y.ρ) (A.gap - Y.a / 4 - (x - A.d))
  else
    x - A.d - (A.gap + Y.a / 4 + A.d)

variable {s s' : Finset ℝ} {t : ℝ → ℝ} {i x : ℝ}

def score (A : Pack Y) (s : Finset ℝ) (t : ℝ → ℝ) : ℝ :=
  if h : s.Nonempty then min Y.ρ (s.inf' h (fun i => A.band i (A.x t i))) else Y.ρ

theorem le_score {z : ℝ} :
    z ≤ A.score s t ↔ z ≤ Y.ρ ∧ ∀ i ∈ s, z ≤ A.band i (A.x t i) := by
  unfold score
  split
  · rw [le_min_iff, le_inf'_iff]
  · rename_i h; simp [not_nonempty_iff_eq_empty.mp h]

theorem lt_score {z : ℝ} :
    z < A.score s t ↔ z < Y.ρ ∧ ∀ i ∈ s, z < A.band i (A.x t i) := by
  unfold score
  split
  · rw [lt_min_iff, lt_inf'_iff]
  · rename_i h; simp [not_nonempty_iff_eq_empty.mp h]

theorem cap (A : Pack Y) (s : Finset ℝ) (t : ℝ → ℝ) :
    A.score s t ≤ Y.ρ := (le_score.mp (le_refl _)).1

theorem score_le_band (A : Pack Y) (t : ℝ → ℝ) (hi : i ∈ s) :
    A.score s t ≤ A.band i (A.x t i) := (le_score.mp (le_refl _)).2 i hi

theorem shrink_score (A : Pack Y) (t : ℝ → ℝ) (h : s ⊆ s') :
    A.score s' t ≤ A.score s t :=
  le_score.mpr ⟨A.cap _ _, fun _ hi => A.score_le_band t (h hi)⟩

theorem band_close (A : Pack Y) (i : ℝ) {x y e : ℝ} (h : |y - x| ≤ e) :
    A.band i x ≤ A.band i y + e := by
  rw [abs_le] at h
  unfold band
  split
  · rw [← min_add_add_right, le_min_iff]
    constructor
    · refine (min_le_left _ _).trans ?_
      linarith
    · refine (min_le_right _ _).trans ?_
      linarith
  · linarith

theorem score_close {t' : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i ∈ s, |A.x t' i - A.x t i| ≤ e) :
    A.score s t ≤ A.score s t' + e :=
  sub_le_iff_le_add.mp (le_score.mpr ⟨(sub_le_self _ he).trans (A.cap _ _),
    fun i hi => sub_le_iff_le_add.mpr
      ((A.score_le_band _ hi).trans (A.band_close i (h i hi)))⟩)

theorem band_lag_pos (h : -Y.ρ / 2 < A.band i x) : 0 < x := by
  unfold band at h
  split at h
  · linarith only [(lt_min_iff.mp h).1, Y.gaps, A.spans]
  · linarith only [h, Y.gaps, A.spans]

theorem band_late (hi : i ∉ A.U) (hx : 1 / 4 ≤ x) : Y.ρ < A.band i x := by
  rw [band, _root_.ite_eq_right hi]
  linarith only [hx, A.spans, Y.gaps]

theorem band_packed (hi : i ∈ A.U) (h : -Y.ρ / 2 < A.band i x) : x < 1 / 4 := by
  rw [band, _root_.ite_eq_left hi] at h
  linarith only [(lt_min_iff.mp h).2, A.spans, Y.gaps]

theorem band_r (A : Pack Y) : A.band A.r A.d = Y.ρ := by
  rw [band, _root_.ite_eq_left A.mem, sub_self, zero_add, sub_zero]
  exact min_eq_left (by linarith only [A.spans, Y.gaps])

/-- Weakest eligibility (widest collar). -/
structure Active (A : Pack Y) (s : Finset ℝ) (t : ℝ → ℝ) : Prop where
  onFace : A.U ⊆ s
  high : -Y.ρ / 2 < A.score s t

namespace Active

theorem root (a : A.Active s t) : A.r ∈ s := a.onFace A.mem

theorem shrink (a : A.Active s t) (onA : A.U ⊆ s') (sub : s' ⊆ s) :
    A.Active s' t :=
  ⟨onA, a.high.trans_le (A.shrink_score t sub)⟩

theorem packed (a : A.Active s t) (hi : i ∈ A.U) :
    -2 * Y.ρ < t i - t A.r ∧ t i - t A.r < A.gap := by
  have h := a.high.trans_le (A.score_le_band t (a.onFace hi))
  rw [x_eq, band, _root_.ite_eq_left hi, lt_min_iff] at h
  constructor <;> linarith only [h, Y.gaps]

theorem outside_raw (a : A.Active s t) (hi : i ∈ s) (ho : i ∉ A.U) :
    A.gap + Y.a / 4 + A.d - Y.ρ / 2 < t i - t A.r := by
  have h := a.high.trans_le (A.score_le_band t hi)
  rw [x_eq, band, _root_.ite_eq_right ho] at h
  linarith only [h]

theorem outside (a : A.Active s t) (hi : i ∈ s) (ho : i ∉ A.U) :
    A.gap + Y.a / 4 < t i - t A.r := by
  linarith only [a.outside_raw hi ho, A.spans, Y.gaps]

theorem root_early (a : A.Active s t) (hi : i ∈ s) :
    -2 * Y.ρ < t i - t A.r := by
  by_cases hi' : i ∈ A.U
  · exact (a.packed hi').1
  · linarith only [a.outside hi hi', A.spans, Y.gaps]

theorem root_mem (b : B.Active s t) (a : A.Active s t) : A.r ∈ B.U := by
  by_contra h
  linarith only [b.outside a.root h, a.root_early b.root, B.spans, Y.gaps]

theorem packed_sub (b : B.Active s t) (a : A.Active s t) (h : B.q ≤ A.q) :
    B.U ⊆ A.U := by
  intro i hi
  by_contra ho
  linarith only [a.outside (b.onFace hi) ho, b.packed hi, b.root_early a.root,
    gap_le h, Y.gaps]

theorem eq_of_q (b : B.Active s t) (a : A.Active s t) (h : B.q = A.q) : B = A :=
  Pack.ext (Subset.antisymm (b.packed_sub a h.le) (a.packed_sub b h.ge)) (r_eq h)

theorem q_lt (b : B.Active s t) (a : A.Active s t) (h : B < A) :
    B.q < A.q :=
  (q_mono h.le).lt_of_ne fun e => h.ne (b.eq_of_q a e)

theorem time_drop (b : B.Active s t) (a : A.Active s t) (h : B < A) :
    Y.δ - 2 * Y.ρ < B.p t - A.p t := by
  unfold p
  linarith only [a.root_early b.root, d_shift (b.q_lt a h)]

/-- Eligibility of earlier states can be tested just on the packed subset. -/
theorem pack_score (a : A.Active s t) (b : B.Active A.U t) (h : B < A) :
    B.score s t = B.score A.U t := by
  refine le_antisymm (B.shrink_score _ a.onFace) ?_
  refine le_score.mpr ⟨B.cap _ _, ?_⟩
  intro i hi
  by_cases ho : i ∈ A.U
  · exact B.score_le_band _ ho
  have lt := b.q_lt (a.shrink (by rfl) a.onFace) h
  rw [x_eq, band, _root_.ite_eq_right (show i ∉ B.U from fun hi' => ho (b.onFace hi'))]
  linarith only [B.cap A.U t, b.root_early A.mem, a.outside_raw hi ho,
    d_shift lt, gap_le lt.le, Y.gaps]

end Active
end Pack

end

section

namespace Pack

variable {Y : Yard} {A B C : Pack Y} {s s' : Finset ℝ} {t t' : ℝ → ℝ}

def through (Y : Yard) (s : Finset ℝ) (t : ℝ → ℝ) (r : ℝ) (j : ℕ) : Finset ℝ :=
  s.filter (fun i => t i - t r ≤ j * Y.a + Y.a / 2)

structure Greedy (A : Pack Y) (s : Finset ℝ) (t : ℝ → ℝ) : Prop where
  early : ∀ i ∈ s, t A.r ≤ t i
  packed : A.U = through Y s t A.r A.U.card
  tight : ∀ i ∈ A.U, t i - t A.r ≤ A.gap - Y.a / 2
  least : ∀ j, (through Y s t A.r j).card ≤ j → A.U.card ≤ j

theorem exists_greedy (sub : s ⊆ Y.V) (hn : s.Nonempty) (t : ℝ → ℝ) :
    ∃ A : Pack Y, A.Greedy s t := by
  obtain ⟨r, rm, hr⟩ := s.exists_min_image t hn
  have hex : ∃ j, (through Y s t r j).card ≤ j :=
    ⟨s.card, card_le_card (filter_subset _ _)⟩
  let j := Nat.find hex
  have stop : (through Y s t r j).card ≤ j := Nat.find_spec hex
  have rt : r ∈ through Y s t r j := by
    have := Y.a_pos
    exact mem_filter.mpr ⟨rm, by rw [sub_self]; positivity⟩
  have jp : 0 < j := lt_of_lt_of_le (Finset.card_pos.mpr ⟨_,rt⟩) stop
  have prev : j ≤ (through Y s t r (j-1)).card := by
    by_contra! h
    have : j ≤ j-1 := Nat.find_min' hex (show (through Y s t r (j-1)).card ≤ j-1 by omega)
    omega
  have eq : through Y s t r (j-1) = through Y s t r j := by
    refine eq_of_subset_of_card_le ?_ (stop.trans prev)
    intro i hi
    rcases mem_filter.mp hi with ⟨hi, le⟩
    exact mem_filter.mpr ⟨hi, le.trans (by gcongr; exact Y.a_pos.le; omega)⟩
  rw [eq] at prev
  let A : Pack Y := ⟨through Y s t r j, r, rt, (filter_subset _ _).trans sub⟩
  have ac : A.U.card = j := le_antisymm stop prev
  refine ⟨A, hr, by rw [ac], ?_, ?_⟩
  · intro i hi
    change i ∈ through Y s t r j at hi
    rw [← eq] at hi
    have l := (mem_filter.mp hi).2
    rw [Nat.cast_sub jp, Nat.cast_one] at l
    rw [gap, ac]
    change t i - t r ≤ _
    linarith only [l]
  · rw [ac]
    exact fun k hk => Nat.find_min' hex hk

namespace Greedy

theorem onFace (g : A.Greedy s t) : A.U ⊆ s :=
  g.packed.subset.trans (filter_subset _ _)

theorem score_eq (g : A.Greedy s t) : A.score s t = Y.ρ := by
  refine le_antisymm (A.cap s t) (le_score.mpr ⟨le_rfl, ?_⟩)
  intro i hi
  rw [x_eq, band]
  split
  · rename_i hp
    exact le_min (by linarith only [g.early i hi]) (by linarith only [g.tight i hp, Y.gaps])
  · rename_i hp
    have l : A.gap + Y.a / 2 < t i - t A.r := by
      rw [g.packed] at hp
      exact lt_of_not_ge fun h => hp (mem_filter.mpr ⟨hi,h⟩)
    linarith only [l, A.spans, Y.gaps]

theorem active (g : A.Greedy s t) : A.Active s t :=
  ⟨g.onFace, by rw [g.score_eq]; linarith only [Y.gaps]⟩

/-- Re-greedy on a subface when removing at least one packed vertex. -/
theorem drop (b : B.Greedy s t) (a : A.Active s' t)
    (sub : s ⊆ s') (touched : ¬ A.U ⊆ s) :
    Y.δ - 2 * Y.ρ < B.p t - A.p t ∧ (A.r ∈ s → B.q < A.q) := by
  by_cases far : Y.a / 4 ≤ t B.r - t A.r
  · constructor
    · unfold p
      linarith only [far, B.spans, A.spans, Y.gaps]
    · intro h; linarith only [far, b.early _ h, Y.gaps]
  push Not at far
  have inside : through Y s t B.r (A.U.card - 1) ⊆ A.U := by
    intro i hi
    rcases mem_filter.mp hi with ⟨hi, l⟩
    by_contra ho
    have o := a.outside (sub hi) ho
    rw [Nat.cast_sub A.card_pos, Nat.cast_one] at l
    unfold gap at o
    linarith only [l, o, far, Y.gaps]
  have strict := card_lt_card (show through Y s t B.r (A.U.card - 1) ⊂ A.U from
    ⟨inside, fun h => touched (h.trans (filter_subset _ _))⟩)
  have card := b.least (A.U.card - 1) (by omega)
  have lt : B.q < A.q := lt_of_not_ge fun h => by
    have := card_of_q h; omega
  refine ⟨?_, fun _ => lt⟩
  unfold p
  linarith only [d_shift lt, a.root_early (sub b.active.root)]

end Greedy
end Pack

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
