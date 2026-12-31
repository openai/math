module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place.Contact
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place

set_option maxSynthPendingDepth 3

open Set Filter Metric Cplx
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

variable {d : ℕ}

local notation "P" => PC d
local notation "Z" => Cplx (PC d)

section Routes

/-! ## Clouds -/

/-- The index can range over many (continuously many) input points. -/
abbrev Cloud (d : ℕ) (ι : Type) := ι → Set (Cplx (PC d))

variable {ι J : Type} {X Y : Cloud d ι}

/-- Add an error ball. -/
def halo (r : ℝ) (X : Cloud d ι) : Cloud d ι :=
  fun i => {y | ∃ x ∈ X i, dist y x ≤ r}

def points (x : ι → Z) : Cloud d ι := fun i => {x i}

theorem mem_halo_points {r : ℝ} {x : ι → Z} {i y} :
    y ∈ halo r (points x) i ↔ dist y (x i) ≤ r :=
  exists_eq_left

theorem le_halo {r : ℝ} (hr : 0 ≤ r) : X ≤ halo r X :=
  fun _ _ hx => ⟨_, hx, (dist_self _).le.trans hr⟩

theorem halo_mono {r s : ℝ} (h : r ≤ s) : halo r X ≤ halo s X :=
  fun _ _ ⟨_, hx, hd⟩ => ⟨_, hx, hd.trans h⟩

theorem halo_comp {r s t : ℝ} (h : X ≤ halo s Y) (ht : r + s ≤ t) :
    halo r X ≤ halo t Y := by
  intro i _ ⟨_, hx, hd⟩
  obtain ⟨_, hy, he⟩ := h i hx
  exact ⟨_, hy, (dist_triangle ..).trans ((add_le_add hd he).trans ht)⟩

/-- Confined to one ball. -/
def Box (R : ℝ) (X : Cloud d ι) : Prop :=
  ∀ ⦃i x⦄, x ∈ X i → ‖x‖ ≤ R

theorem Box.mono {R R' : ℝ} (h : Box R X) (le : R ≤ R') : Box R' X :=
  fun _ _ hx => (h hx).trans le

theorem box_points {R : ℝ} {x : ι → Z} (h : ∀ i, ‖x i‖ ≤ R) : Box R (points x) :=
  fun _ _ he => (congrArg norm (mem_singleton_iff.mp he)).le.trans (h _)

theorem norm_le_norm_add_dist {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x‖ ≤ ‖y‖ + dist x y := by rw [dist_eq_norm]; exact norm_le_insert' ..

theorem Box.halo {R : ℝ} (h : Box R X) (r : ℝ) : Box (R + r) (halo r X) :=
  fun _ _ ⟨_, hx, hd⟩ =>
    (norm_le_norm_add_dist ..).trans (add_le_add (h hx) hd)

/-- Further clustered in groups about real centers, at a possibly smaller radius. -/
structure Cluster (j : ι → J) (R r : ℝ) (X : Cloud d ι) : Prop where
  box : Box R X
  centers : ∃ c : J → P, (∀ k, ‖c k‖ ≤ R) ∧
    ∀ ⦃i x⦄, x ∈ X i → dist x (ofReal (c (j i))) ≤ r

variable {j : ι → J} {R r : ℝ}

theorem Cluster.mono {R' r' : ℝ} (h : Cluster j R r X) (hR : R ≤ R') (hr : r ≤ r') :
    Cluster j R' r' X := by
  obtain ⟨c, hc, hx⟩ := h.centers
  exact ⟨h.box.mono hR, c, fun k => (hc k).trans hR, fun _ _ e => (hx e).trans hr⟩

private theorem Cluster.halo (h : Cluster j R r X) {a : ℝ} (ha : 0 ≤ a) :
    Cluster j (R + a) (r + a) (halo a X) := by
  obtain ⟨c, hc, hx⟩ := h.centers
  refine ⟨h.box.halo a, c, fun k => (hc k).trans (le_add_of_nonneg_right ha), ?_⟩
  intro _ _ ⟨_, he, hd⟩
  exact (dist_triangle ..).trans ((add_le_add hd (hx he)).trans (add_comm ..).le)

theorem Box.cluster (h : Box R X) (hR : 0 ≤ R) (j : ι → J) : Cluster j R R X :=
  ⟨h, fun _ => 0, fun _ => (norm_zero ..).le.trans hR, fun _ _ e => by
    rw [ofReal_zero, dist_zero_right]; exact h e⟩

/-! ## Robust paths -/

/-- Travel from cloud to cloud with a nonempty word of length at most the
given length budget (`L`). The guard `G` holds before every letter. Coefficients
bounded by `T`. Perturbations up to `σ` allowed before every letter. -/
inductive Can (G : Cloud d ι → Prop) (T σ : ℝ) : ℝ → Cloud d ι → Cloud d ι → Prop
  | letter {L X Y} (hl : 1 ≤ L) (hx : G X) (g : Gen d) (t : ℝ) (ht : |t| ≤ T)
      (maps : ∀ i, MapsTo (step g t) (halo σ X i) (Y i)) :
      Can G T σ L X Y
  | cat {L M N X Y W} (h : Can G T σ L X Y) (k : Can G T σ M Y W)
      (hl : L + M ≤ N) :
      Can G T σ N X W

variable {G : Cloud d ι → Prop} {T σ L : ℝ}

namespace Can

theorem guard (h : Can G T σ L X Y) : G X := by
  induction h with
  | letter _ h => exact h
  | cat _ _ _ h => exact h

theorem mono {G' : Cloud d ι → Prop} {T' σ' L' : ℝ} (h : Can G T σ L X Y)
    (hG : ∀ {V}, G V → G' V) (hT : T ≤ T') (hσ : σ' ≤ σ) (hL : L ≤ L') :
    Can G' T' σ' L' X Y := by
  induction h generalizing L' with
  | letter hl hx g t ht maps =>
    exact .letter (hl.trans hL) (hG hx) g t (ht.trans hT)
      (fun i _ he => maps i (halo_mono hσ i he))
  | cat _ _ hl h k =>
    exact .cat (h le_rfl) (k le_rfl) (hl.trans hL)

theorem finish {W} (h : Can G T σ L X Y) (he : Y ≤ W) :
    Can G T σ L X W := by
  induction h with
  | letter hl hx g t ht maps =>
    exact .letter hl hx g t ht (fun i _ hx => he i (maps i hx))
  | cat h _ hl _ k => exact .cat h (k he) hl

theorem restrict {W} (h : Can (Box R) T σ L X Y) (he : W ≤ X) :
    Can (Box R) T σ L W Y := by
  induction h with
  | letter hl hx g t ht maps =>
    exact .letter hl (fun i _ hw => hx (he i hw)) g t ht
      (fun i _ ⟨_, hw, hd⟩ => maps i ⟨_, he i hw, hd⟩)
  | cat _ k hl h => exact .cat (h he) k hl

end Can

/-- Path with a stretch bound: tolerance `a`, start within `a`, end within `C*a`.
Only required if the latter is small. -/
structure Stretch (G : Cloud d ι → Prop) (T L C : ℝ) (X Y : Cloud d ι) : Prop where
  one : 1 ≤ C
  can {a : ℝ} : 0 ≤ a → C * a ≤ 1 → Can G T a L (halo a X) (halo (C * a) Y)

namespace Stretch

variable {C : ℝ}

theorem cat {M D N : ℝ} {W} (h : Stretch G T L C X Y)
    (k : Stretch G T M D Y W) (hl : L + M ≤ N) :
    Stretch G T N (C * D) X W where
  one := one_le_mul_of_one_le_of_one_le h.one k.one
  can {a} ha he := by
    rw [mul_comm C D, mul_assoc] at he ⊢
    have ha' : a ≤ C * a := le_mul_of_one_le_left ha h.one
    exact (h.can ha ((le_mul_of_one_le_left (ha.trans ha') k.one).trans he)).cat
      ((k.can (ha.trans ha') he).mono (fun g => g) le_rfl ha' le_rfl) hl

theorem mono {G' : Cloud d ι → Prop} {T' L' C' : ℝ} (h : Stretch G T L C X Y)
    (hG : ∀ {V}, G V → G' V) (hT : T ≤ T') (hL : L ≤ L') (hC : C ≤ C') :
    Stretch G' T' L' C' X Y where
  one := h.one.trans hC
  can ha he := by
    have m := mul_le_mul_of_nonneg_right hC ha
    exact ((h.can ha (m.trans he)).mono hG hT le_rfl hL).finish (halo_mono m)

end Stretch

/-- Robust travel as the resolution increases.

Given a precision exponent `D`, obtain for all sufficiently large resolutions
a path to within `N^(-D)`. Its length is `O(n+1)`; coefficients and excursions
(if enforced by guard) on the scale `N^s`. Constants and the tolerance exponent
`E` may depend on `D`. -/
def Travel (s : ℕ) (guard : ℕ → ℝ → Cloud d ι → Prop) (x y : ℕ → ι → Z) : Prop :=
  ∀ D, ∃ E, D ≤ E ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop,
    Can (guard n (C * tier n s)) (C * tier n s) (tiny n E) (C * (n + 1 : ℝ))
      (halo (tiny n E) (points (x n))) (halo (tiny n D) (points (y n)))

/-- Ordinary travel: excursions before each letter are bounded by `O(N^s)`. -/
def Goes (s : ℕ) (x y : ℕ → ι → Z) : Prop :=
  Travel s (fun _ => Box) x y

theorem Goes.trans {s} {x y z : ℕ → ι → Z} (h : Goes s x y) (k : Goes s y z) :
    Goes s x z := by
  intro D
  obtain ⟨E, he, B, hb, k⟩ := k D
  obtain ⟨F, hf, A, ha, h⟩ := h E
  have a : A ≤ A + B := le_add_of_nonneg_right (zero_le_one.trans hb)
  have b : B ≤ A + B := le_add_of_nonneg_left (zero_le_one.trans ha)
  refine ⟨F, he.trans hf, A + B, ha.trans a, ?_⟩
  filter_upwards [h, k] with n h k
  have hA := mul_le_mul_of_nonneg_right a (tier_pos n s).le
  have hB := mul_le_mul_of_nonneg_right b (tier_pos n s).le
  exact (h.mono (fun g => g.mono hA) hA le_rfl le_rfl).cat
    (k.mono (fun g => g.mono hB) hB (tiny_anti n hf) le_rfl)
    (add_mul ..).symm.le

/-! ## Single-scale segments -/

/-- Exact image cloud at scale `S`. -/
def runScaled (S : ℝ) (w : Word d) (X : Cloud d ι) : Cloud d ι :=
  fun i => scaled S w '' X i

theorem run_points (S : ℝ) (w : Word d) (x : ι → Z) :
    runScaled S w (points x) = points (fun i => scaled S w (x i)) :=
  funext fun _ => image_singleton

variable {S : ℝ}

private theorem run_nil (hS : 0 < S) :
    runScaled S [] X = X := by
  have he : scaled S [] = (id : Z → Z) := funext (scaled_nil hS)
  funext i; rw [runScaled, he, image_id]

private theorem run_append (hS : 0 < S) (v w : Word d) :
    runScaled S (v ++ w) X = runScaled S w (runScaled S v X) := by
  have he : scaled S (v ++ w) = scaled S w ∘ scaled S v :=
    funext (scaled_append hS v w)
  funext i
  simp only [runScaled, he, image_comp]

private theorem Cluster.run {w : Word d} {C : ℝ} (h : Cluster j (R * S) r X)
    (hS : 0 < S) (hc : 1 ≤ C) (hw : Controls R C (act w)) :
    Cluster j (C * S) (C * r) (runScaled S w X) := by
  obtain ⟨c, h₁, h₂⟩ := h.centers
  have h₃ (k) : ‖ofReal (c k)‖ ≤ R * S := (norm_ofReal _).le.trans (h₁ k)
  refine ⟨?_, fun k => S • w.act (S⁻¹ • c k), ?_, ?_⟩
  · rintro i _ ⟨x, hx, rfl⟩
    exact hw.scaled_norm hS (h.box hx)
  · intro k
    rw [← norm_ofReal, ← scaled_real]
    exact hw.scaled_norm hS (h₃ k)
  · rintro i _ ⟨x, hx, rfl⟩
    rw [← scaled_real]
    exact (hw.scaled_lip hS (h.box hx) (h₃ _)).trans
      (mul_le_mul_of_nonneg_left (h₂ hx) (zero_le_one.trans hc))

private theorem stretch_letter (hS : 1 ≤ S) (h : Cluster j (R * S) r X)
    {C : ℝ} (hc : 1 ≤ C)
    (a : Gen d × ℝ) (ha : S * |a.2| ≤ T)
    (hw : Controls (R + 2) C (act [a])) :
    Stretch (Cluster j (R * S + 1) (r + 1)) T 1 (2 * C) X (runScaled S [a] X) := by
  have hp := zero_lt_one.trans_le hS
  have hc' : 1 ≤ 2 * C := by est [hc]
  refine ⟨hc', ?_⟩
  intro b hb he
  have hb' := (le_mul_of_one_le_left hb hc').trans he
  exact Can.letter le_rfl
    ((h.halo hb).mono (add_le_add le_rfl hb') (add_le_add le_rfl hb'))
    a.1 (factor S a.1 * a.2)
    (by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (factor_bound hS a.1).1 (abs_nonneg _)).trans ha)
    (by
      rintro i z ⟨_, ⟨x, hx, hd⟩, hd'⟩
      have hz := (dist_triangle ..).trans (add_le_add hd' hd)
      refine ⟨_, mem_image_of_mem _ hx, ?_⟩
      rw [← scaled_single hp a]
      have h₁ : ‖x‖ ≤ (R + 2) * S := by est [h.box hx, hS]
      have h₂ : ‖z‖ ≤ (R + 2) * S := by
        est [norm_le_norm_add_dist z x, h.box hx, hz, hb', hS]
      exact (hw.scaled_lip hp h₂ h₁).trans (by est [hc, hz]))

/-- A modest word on a single scale costs a constant, even for tracking
clusters. Indeed all its prefixes obey uniform estimates by rescaling. -/
theorem segment (j : ι → J) (B : ℕ) (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {S r : ℝ}, 1 ≤ S → 0 ≤ r → ∀ {X : Cloud d ι}, Cluster j (R * S) r X →
        ∀ {w}, Modest B w →
          Stretch (Cluster j (C * S) (C * (r + 1))) (C * S) C C X (runScaled S w X) := by
  obtain ⟨A, hA, h₁⟩ := controls_act d B R
  obtain ⟨D, hD, h₂⟩ := controls_act d (B + 1) (A + 2)
  obtain ⟨C, hB, hA', hC⟩ :
      ∃ C : ℝ, (B : ℝ) + 1 ≤ C ∧ A + 1 ≤ C ∧ (2 * D) ^ (B + 1) ≤ C :=
    ⟨_, le_max_left .., (le_max_left ..).trans (le_max_right ..),
      (le_max_right ..).trans (le_max_right ..)⟩
  refine ⟨C, by est [hB], ?_⟩
  intro S r hS hr X h
  have hp := zero_lt_one.trans_le hS
  let G := Cluster (d := d) j (A * S + 1) (A * r + 1)
  have single {v : Word d} (hv : Modest B v) (a : Gen d × ℝ) (ha : |a.2| ≤ B) :
      Stretch G (C * S) 1 (2 * D)
        (runScaled S v X) (runScaled S [a] (runScaled S v X)) := by
    apply stretch_letter hS (h.run hp hA (h₁ hv)) hD _ (by est [ha, hB, hS])
    exact h₂ ⟨Nat.succ_pos B, List.forall_mem_singleton.mpr
      (ha.trans (Nat.cast_le.mpr (Nat.le_succ B)))⟩
  have all {w : Word d} (hw : Modest B w) :
      Stretch G (C * S) (w.length + 1 : ℝ) ((2 * D) ^ (w.length + 1)) X (runScaled S w X) := by
    induction w using List.reverseRecOn with
    | nil =>
      let a : Gen d × ℝ := (.ct, 0)
      have e : runScaled S [a] X = X := by
        have he : scaled S [a] = id := by
          funext z; rw [scaled_single hp]
          simp only [a, step, mul_zero, zero_smul, add_zero, id_eq]
        funext i; rw [runScaled, he, image_id]
      simpa only [List.length_nil, Nat.cast_zero, zero_add, pow_one, run_nil hp, e] using
        single Modest.nil a (by simp only [a, abs_zero]; exact Nat.cast_nonneg _)
    | append_singleton v a ih =>
      have hv := hw.of_prefix (List.prefix_append v [a])
      have ha := hw.times a (List.mem_append_right _ List.mem_cons_self)
      rw [run_append hp, List.length_append, List.length_singleton, Nat.cast_add,
        Nat.cast_one, pow_succ]
      exact (ih hv).cat (single hv a ha) le_rfl
  intro w hw
  exact (all hw).mono
    (fun g => g.mono (by est [hA', hS]) (by est [hr, hA, hA'])) le_rfl
    ((add_le_add (Nat.cast_le.mpr hw.length) le_rfl).trans hB)
    ((pow_le_pow_right₀ (by est [hD]) (Nat.succ_le_succ hw.length)).trans hC)

/-- Single-segment travel at specified precision; uniform even when
the word and clouds themselves depend on `n`. -/
theorem segment_can (s D B : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ∀ {X Y : Cloud d ι}, Box (R * tier n s) X →
      ∀ {w}, Modest B w →
      runScaled (tier n s) w X ≤ halo (tiny n (D + 1)) Y →
      Can (Box (C * tier n s)) (C * tier n s) (tiny n (D + 1)) C
        (halo (tiny n (D + 1)) X) (halo (tiny n D) Y) := by
  let j (_ : ι) := ()
  obtain ⟨C, hc, seg⟩ := segment (d := d) j B R
  refine ⟨C, hc, ?_⟩
  filter_upwards [eventually_tier (C + 1)] with n hn
  intro X Y hx w hw hy
  have he : C * tiny n (D + 1) + tiny n (D + 1) ≤ tiny n D := by
    rw [← add_one_mul]
    exact tiny_gain hn (Nat.lt_succ_self D)
  have hr := mul_nonneg hR (tier_pos n s).le
  have h := seg (one_tier ..) hr (hx.cluster hr j) hw
  have hp := (tiny_pos n (D + 1)).le
  exact ((h.can hp ((le_add_of_nonneg_right hp).trans (he.trans (tiny_le ..)))).mono
    (fun g => g.box) le_rfl le_rfl le_rfl).finish (halo_comp hy he)

/-! ## Rounding the real words

A coefficient perturbation is a small change *before* this same letter. Thus
it suffices to round tightly compared with the tolerance on the final path.
-/

private def Snaps (d : ℕ) (R σ : ℝ) (b : ℕ) : Prop :=
  ∀ t, |t| ≤ R → ∃ s, (|s| ≤ R + 1 ∧ DyadAt b s) ∧
    ∀ (g : Gen d) (x : Cplx (PC d)), ‖x‖ ≤ R →
      dist (step g (s - t) x) x ≤ σ

private theorem round_path {b : ℕ} (hs : Snaps d R σ b)
    (h : Can (Box R) R σ L X Y) (hy : Box R Y) :
    ∃ w : Word d, (w.length : ℝ) ≤ L ∧ (∀ a ∈ w, |a.2| ≤ R + 1 ∧ DyadAt b a.2) ∧
      ∀ i x, x ∈ X i → act w x ∈ Y i ∧ ∀ v : Word d, v <+: w → ‖act v x‖ ≤ R := by
  induction h with
  | @letter L X Y hl hx g t ht maps =>
    obtain ⟨s, hs, he⟩ := hs t ht
    refine ⟨[(g,s)], ?_, List.forall_mem_singleton.mpr hs, fun i x hi => ?_⟩
    · rw [List.length_singleton, Nat.cast_one]; exact hl
    have hxy : act [(g,s)] x ∈ Y i := by
      have := maps i (show step g (s - t) x ∈ halo σ X i from ⟨x, hi, he g x (hx hi)⟩)
      rw [← step_add, sub_add_cancel] at this
      exact this
    refine ⟨hxy, fun v hv => ?_⟩
    cases v with
    | nil => exact hx hi
    | cons =>
      rw [hv.eq_of_length_le (Nat.succ_pos _)]
      exact hy hxy
  | cat _ h hl ih kh =>
    obtain ⟨v, lv, dv, ev⟩ := ih h.guard
    obtain ⟨w, lw, dw, ew⟩ := kh hy
    refine ⟨v ++ w, ?_, List.forall_mem_append.mpr ⟨dv, dw⟩, fun i x hx => ?_⟩
    · rw [List.length_append, Nat.cast_add]
      exact (add_le_add lv lw).trans hl
    obtain ⟨hv, tv⟩ := ev i x hx
    obtain ⟨hw, tw⟩ := ew _ _ hv
    rw [act_append]
    refine ⟨hw, ?_⟩
    rintro _ ⟨_, eq⟩
    rcases List.append_eq_append_iff.mp eq with ⟨_, e, -⟩ | ⟨_, rfl, e⟩
    · exact tv _ ⟨_, e.symm⟩
    · rw [act_append]; exact tw _ ⟨_, e.symm⟩

private theorem snaps_at (d E : ℕ) :
    ∃ B, ∀ᶠ n in atTop, Snaps d (tier n 9) (tiny n E) (B * n) := by
  obtain ⟨C, hc, h⟩ := step_displacement d
  refine ⟨4 * (18 + (E + 1)), ?_⟩
  filter_upwards [eventually_tier C] with n hn
  intro t ht
  obtain ⟨s, hs, hd⟩ := DyadAt.approx t (4 * (18 + (E + 1)) * n)
  have hd' : |s - t| ≤ tiny n (18 + (E + 1)) := by
    rw [tiny, tier_bits, ← Real.dist_eq, dist_comm]
    exact hd.le
  refine ⟨s, ⟨?_, hs⟩, fun g x hx => (h (one_tier ..) g _ x hx).trans ?_⟩
  · rw [← sub_add_cancel s t, add_comm]
    exact (abs_add_le ..).trans (add_le_add ht (hd'.trans (tiny_le ..)))
  · rw [← tier_add, mul_assoc]
    have h₁ := mul_le_mul_of_nonneg_left hd' (tier_pos n 18).le
    rw [tier_tiny_add] at h₁
    exact (mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hc)).trans
      (tiny_gain hn (Nat.lt_succ_self E))

private theorem length_fits (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n + 1 : ℝ) ≤ tier n 1 := by
  have ht : Tendsto (fun n : ℕ => (8 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop C)] with n hn
  have h : (n + 1 : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
  refine (mul_le_mul hn h (by positivity) (by positivity)).trans ?_
  rw [← mul_pow, tier_bits, pow_mul]
  norm_num

/-- Endpoint size on a scale. -/
def Fits (s : ℕ) (x : ℕ → ι → Z) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, Box (C * tier n s) (points (x n))

theorem Goes.source {s} {x y : ℕ → ι → Z} (h : Goes s x y) : Fits s x := by
  obtain ⟨_, -, C, hc, h⟩ := h 0
  refine ⟨C, hc, ?_⟩
  filter_upwards [h] with n h
  exact fun i _ hx => h.guard (le_halo (tiny_pos ..).le i hx)

/-- Extract short dyadic words from travel on the final scale. -/
theorem Goes.extract {x y : ℕ → ι → Z} (h : Goes 8 x y) (hy : Fits 8 y) (D : ℕ) :
    ∃ B, ∀ᶠ n in atTop, ∃ w, Budget n B w ∧ ∀ i,
      dist (act w (x n i)) (y n i) ≤ tiny n D ∧
      ∀ v : Word d, v <+: w → ‖act v (x n i)‖ ≤ tier n 9 := by
  obtain ⟨E, -, C, -, h⟩ := h D
  obtain ⟨R, -, hy⟩ := hy
  obtain ⟨B, hs⟩ := snaps_at d E
  refine ⟨B, ?_⟩
  filter_upwards [h, hy, hs, length_fits C, eventually_tier C, eventually_tier (R + 1),
    eventually_tier 2] with n h hy hs hl hc hr h₂
  have hc' := tier_gain hc (by decide : 8 < 9)
  have hr' : R * tier n 8 + tiny n D ≤ tier n 9 := by
    refine le_trans ?_ (tier_gain hr (by decide : 8 < 9))
    rw [add_one_mul]
    exact add_le_add le_rfl ((tiny_le ..).trans (one_tier ..))
  obtain ⟨w, lw, dw, ew⟩ := round_path hs (h.mono (fun g => g.mono hc') hc' le_rfl hl)
    ((hy.halo _).mono hr')
  refine ⟨w, ⟨lw, ?_⟩, fun i => ?_⟩
  · intro a ha
    obtain ⟨h₁, h₃⟩ := dw a ha
    have h := tier_gain h₂ (by decide : 9 < 10)
    rw [two_mul] at h
    exact ⟨h₁.trans ((add_le_add le_rfl (one_tier ..)).trans h), h₃⟩
  · obtain ⟨he, hw⟩ := ew i (x n i)
      (mem_halo_points.mpr ((dist_self _).le.trans (tiny_pos ..).le))
    exact ⟨mem_halo_points.mp he, hw⟩

end Routes

variable {ι J : Type} {j : ι → J}

/-! ## Geometry -/

/-- Allowed cluster radius. -/
def slip (n s : ℕ) : ℝ := tiny n 1 * tier n s

theorem slip_le (n s : ℕ) : slip n s ≤ tier n s :=
  mul_le_of_le_one_left (tier_pos ..).le (tiny_le ..)

theorem slip_succ (n s : ℕ) : slip n (1 + s) = tier n s := by
  rw [slip, tier_add, ← mul_assoc, mul_comm (tiny ..), tier_tiny, one_mul]

def offsetAt (n s : ℕ) (v : P) : Z := ofReal (tier n s • v)

private def attach (n s : ℕ) (j : ι → J) (t : J → P) (X : Cloud d ι) : Cloud d ι :=
  fun i => (fun x => x + offsetAt n s (t (j i))) '' X i

/-- Add (possibly scale-dependent) tags. -/
def tagged (s : ℕ) (j : ι → J) (t : ℕ → J → P) (x : ℕ → ι → Z) (n : ℕ) (i : ι) : Z :=
  x n i + ofReal (tier n s • t n (j i))

private theorem attach_halo (n s : ℕ) (j : ι → J) (t : ℕ → J → P) (r : ℝ)
    (x : ℕ → ι → Z) :
    attach n s j (t n) (halo r (points (x n))) =
      halo r (points (tagged s j t x n)) := by
  funext i
  let v := offsetAt n s (t n (j i))
  apply Set.ext
  intro z
  rw [mem_halo_points]
  change _ ↔ dist z (x n i + v) ≤ r
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [dist_add_right]
    exact mem_halo_points.mp hy
  · intro hz
    refine ⟨z - v, mem_halo_points.mpr ?_, sub_add_cancel ..⟩
    rwa [← dist_add_right _ _ v, sub_add_cancel]

/-- About given normalized centers. -/
def About (n s : ℕ) (j : ι → J) (X : Cloud d ι) (c : J → P) : Prop :=
  ∀ ⦃i x⦄, x ∈ X i → dist x (offsetAt n s (c (j i))) ≤ slip n s

private theorem Cluster.about {n s : ℕ} {R} {X : Cloud d ι}
    (h : Cluster j (R * tier n s) (slip n s) X) :
    ∃ c, (∀ k, ‖c k‖ ≤ R) ∧ About n s j X c := by
  obtain ⟨a, ha, hx⟩ := h.centers
  have hp := tier_pos n s
  refine ⟨fun k => (tier n s)⁻¹ • a k, fun k => ?_, fun i x he => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_le_iff₀ hp, mul_comm]
    exact ha k
  · rw [offsetAt, smul_inv_smul₀ hp.ne']
    exact hx he

private theorem offset_add (n s : ℕ) (u v : P) :
    offsetAt n s (u + v) = offsetAt n s u + offsetAt n s v := by
  simp only [offsetAt, smul_add, ofReal_add]

private theorem About.attached {n s : ℕ} {X : Cloud d ι} {c t : J → P}
    (h : About n s j X c) {B ε : ℝ} (ht : Spaced B ε (c + t)) :
    Box ((B + 1) * tier n s) (attach n s j t X) := by
  rintro i _ ⟨x, hx, rfl⟩
  refine (norm_le_norm_add_dist _ (offsetAt n s ((c + t) (j i)))).trans ?_
  rw [add_one_mul]
  apply add_le_add
  · rw [offsetAt, norm_ofReal, norm_smul, Real.norm_eq_abs,
      abs_of_pos (tier_pos ..), mul_comm B]
    exact mul_le_mul_of_nonneg_left (ht.bound _) (tier_pos ..).le
  · rw [Pi.add_apply, offset_add, dist_add_right]
    exact (h hx).trans (slip_le ..)

/-- The motion whose prefix clouds we'll lift. -/
def Trip (s : ℕ) (j : ι → J) : (ℕ → ι → Z) → (ℕ → ι → Z) → Prop :=
  Travel s (fun n R => Cluster j R (slip n s))

/-- At an endpoint the groups are clustered; after adding tags, their centers
are well separated. -/
def Port (s : ℕ) (j : ι → J) (x : ℕ → ι → Z) (t : ℕ → J → P) : Prop :=
  ∃ R ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∃ c,
    (∀ k, ‖c k‖ ≤ R) ∧ About n s j (halo 1 (points (x n))) c ∧
      Spaced R ε (c + t n)

/-! ## Switching -/

/-- Uniform gain from high contact on a shrinking ball in normalized units. -/
theorem high_contact (s D : ℕ) (d : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ n in atTop, ∀ z : Cplx (PC d), ‖z‖ ≤ tiny n 1 →
      ‖z‖ < 1 ∧ ∀ {x y : Cplx (PC d)}, dist x y ≤ C * ‖z‖ ^ (s + D + 1) →
        dist (tier n s • x) (tier n s • y) ≤ tiny n D := by
  filter_upwards [eventually_tier C, eventually_tier 2] with n hn h₂
  intro z hz
  refine ⟨hz.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_two.trans_le h₂)), ?_⟩
  have hp : ‖z‖ ^ (s + D + 1) ≤ tiny n (s + D + 1) := by
    refine (pow_le_pow_left₀ (norm_nonneg z) hz _).trans ?_
    rw [tiny, inv_pow, tier_one]
    exact le_rfl
  intro x y h
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (tier_pos ..), ← tier_tiny_add n s D]
  exact mul_le_mul_of_nonneg_left
    (h.trans ((mul_le_mul_of_nonneg_left hp hc).trans (tiny_gain hn (Nat.lt_succ_self _))))
    (tier_pos ..).le

private theorem switching [Finite J] (hd : 2 ≤ d)
    (s D : ℕ) (j : ι → J) {B ε : ℝ} (hb : 1 ≤ B) (he : 0 < ε) :
    ∃ K : ℝ, B + 2 ≤ K ∧ ∀ᶠ n in atTop,
      ∀ {X : Cloud d ι} {c u v : J → P}, About n s j X c →
        Spaced B ε (c + u) → Spaced B ε (c + v) →
        Can (Box (K * tier n s)) (K * tier n s) (tiny n (D + 1)) K
          (attach n s j u X) (halo (tiny n D) (attach n s j v X)) := by
  obtain ⟨M, C, hc, translated⟩ := translate_uniform (ι := J) hd (s + (D + 1)) B he
  obtain ⟨K, -, seg⟩ :=
    segment_can (d := d) (ι := ι) s D M (show 0 ≤ B + 1 by est [hb])
  refine ⟨max (B + 2) K, le_max_left .., ?_⟩
  filter_upwards [seg, high_contact s (D + 1) d (zero_le_one.trans hc)] with n seg gain
  intro X c u v hx hu hv
  have hp := tier_pos n s
  have hk := mul_le_mul_of_nonneg_right (le_max_right (B + 2) K) hp.le
  obtain ⟨w, hw, ew⟩ := translated hu hv
  refine ((seg (hx.attached hu) hw ?_).restrict (le_halo (tiny_pos ..).le)).mono
    (fun g => g.mono hk) hk le_rfl (le_max_right ..)
  -- On each input point, write the normalized coordinate as a small
  -- displacement plus the tagged center.
  rintro i _ ⟨_, ⟨x, hx', rfl⟩, rfl⟩
  let z := (tier n s)⁻¹ • (x - offsetAt n s (c (j i)))
  have hz : ‖z‖ ≤ tiny n 1 :=
    unit_bound hp (by rw [← dist_eq_norm]; exact hx hx')
  obtain ⟨hz', gain⟩ := gain z hz
  have eq (t : J → P) : x + offsetAt n s (t (j i)) =
      tier n s • (z + ofReal ((c + t) (j i))) := by
    rw [smul_add, ← ofReal_smul]
    change _ = _ + offsetAt n s ((c + t) (j i))
    simp only [z, smul_inv_smul₀ hp.ne', Pi.add_apply, offset_add,
      ← add_assoc, sub_add_cancel]
  refine ⟨_, ⟨x, hx', rfl⟩, ?_⟩
  beta_reduce
  rw [eq u, eq v, scaled, inv_smul_smul₀ hp.ne']
  exact gain (ew _ hz')

/-! ## Spacing and palettes -/

theorem finite_bound {α : Type} [Finite α] (f : α → ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ i, f i ≤ R := by
  obtain ⟨R, h⟩ := (finite_range f).bddAbove
  exact ⟨max 1 R, le_max_left .., fun i => (h (mem_range_self i)).trans (le_max_right ..)⟩

theorem Spaced.mono {t : J → P} {R ε B δ : ℝ} (h : Spaced R ε t)
    (hb : R ≤ B) (he : δ ≤ ε) : Spaced B δ t :=
  ⟨fun i => (h.bound i).trans hb, fun hne => he.trans (h.gap hne)⟩

theorem positive_gap [Finite J] {t : J → P} (h : Function.Injective t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i k, i ≠ k → ε < dist (t i) (t k) := by
  have h : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i k, i ≠ k → ε < dist (t i) (t k) :=
    eventually_all.mpr (fun _ => eventually_all.mpr (fun _ =>
      eventually_all.mpr (fun hne => gt_mem_nhds (dist_pos.mpr (h.ne hne)))))
  exact ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
    (h.filter_mono nhdsWithin_le_nhds)).exists

/-- Tags staying uniformly bounded and separated. -/
def Distinct (t : ℕ → J → P) : Prop :=
  ∃ R ε, 1 ≤ R ∧ 0 < ε ∧ ∀ᶠ n in atTop, Spaced R ε (t n)

theorem distinct_limit [Finite J] {t : ℕ → J → P} {u : J → P}
    (ht : ∀ k, Tendsto (fun n => t n k) atTop (𝓝 (u k))) (hu : Function.Injective u) :
    Distinct t := by
  obtain ⟨ε, he, gap⟩ := positive_gap hu
  obtain ⟨R, hr, bound⟩ := finite_bound (fun k => ‖u k‖ + 1)
  have h₁ : ∀ᶠ n in atTop, ∀ i, ‖t n i‖ ≤ R :=
    eventually_all.mpr (fun i => (ht i).norm.eventually
      (ge_mem_nhds ((lt_add_one _).trans_le (bound i))))
  have h₂ : ∀ᶠ n in atTop, ∀ i k, i ≠ k → ε ≤ dist (t n i) (t n k) :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun k =>
      eventually_all.mpr (fun hne => ((ht i).dist (ht k)).eventually
        (le_mem_nhds (gap i k hne)))))
  exact ⟨R, ε, hr, he, h₁.mp (h₂.mono (fun _ g b => ⟨b, g _ _⟩))⟩

-- A palette that works uniformly regardless of the cluster centers.
private def Huge (R B ε : ℝ) (t : J → P) : Prop :=
  ∀ (c : J → P), (∀ k, ‖c k‖ ≤ R) → Spaced B ε (c + t)

theorem gaps_scaled [Finite J] {t : J → P} (h : Function.Injective t) (r : ℝ) :
    ∀ᶠ a : ℝ in atTop, ∀ i k, i ≠ k → r ≤ dist (a • t i) (a • t k) := by
  refine eventually_all.mpr (fun i => eventually_all.mpr (fun k =>
    eventually_all.mpr (fun hne => ?_)))
  filter_upwards [eventually_ge_atTop (r / dist (t i) (t k))] with a ha
  rw [dist_smul₀, Real.norm_eq_abs]
  exact (div_le_iff₀ (dist_pos.mpr (h.ne hne))).mp (ha.trans (le_abs_self _))

private theorem axis (J : Type) [Finite J] {v : P} (hv : v ≠ 0) (R ε : ℝ) :
    ∃ B, ∃ f : J → ℝ, Huge R B ε (fun k => f k • v) := by
  obtain ⟨p, hp⟩ := labels J
  obtain ⟨a, gap⟩ := (gaps_scaled ((smul_left_injective ℝ hv).comp hp) (ε + 2 * R)).exists
  let t k := (a * p k) • v
  obtain ⟨C, -, hc⟩ := finite_bound (fun k => ‖t k‖)
  refine ⟨R + C, fun k => a * p k, fun c hr =>
    ⟨fun k => (norm_add_le ..).trans (add_le_add (hr k) (hc k)), ?_⟩⟩
  intro i k hne
  have hg : ε + 2 * R ≤ dist (t i) (t k) := by
    simpa only [Function.comp_apply, t, mul_smul] using gap i k hne
  have h := dist_sub_sub_le (c i + t i) (c i) (c k + t k) (c k)
  rw [add_sub_cancel_left, add_sub_cancel_left] at h
  change ε ≤ dist (c i + t i) (c k + t k)
  est [hg, h, hr i, hr k]

private def Slides (g : Gen d) (t : J → P) : Prop :=
  ∀ (n s : ℕ) k r z,
    step g r (z + offsetAt n s (t k)) = step g r z + offsetAt n s (t k)

theorem inject_points (hd : 2 ≤ d) (J : Type) [Finite J] :
    ∃ c : J → P, Function.Injective c := by
  obtain ⟨p, hp⟩ := labels J
  let i : Fin d := ⟨0, by omega⟩
  exact ⟨_, (smul_left_injective ℝ (eQ_ne i)).comp hp⟩

private theorem palette (hd : 2 ≤ d) (J : Type) [Finite J] (R ε : ℝ) :
    ∃ B, R ≤ B ∧ ∀ g : Gen d, ∃ t : J → P, Huge R B ε t ∧ Slides g t := by
  let i : Fin d := ⟨0, by omega⟩
  have hp : eP i ≠ 0 := by
    intro h
    have e := congrArg (fun x : P => x.2 i) h
    simp only [eP, Prod.snd_zero, Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at e
  obtain ⟨A, f, hf⟩ := axis J (eQ_ne i) R ε
  obtain ⟨C, f', hf'⟩ := axis J hp R ε
  refine ⟨max R (max A C), le_max_left .., fun g => ?_⟩
  rcases step_slide g i with h | h
  · refine ⟨_, fun c hc => (hf c hc).mono (by est) le_rfl, ?_⟩
    intro n s k r z
    rw [offsetAt, smul_smul, h]
  · refine ⟨_, fun c hc => (hf' c hc).mono (by est) le_rfl, ?_⟩
    intro n s k r z
    rw [offsetAt, smul_smul, h]

/-! ## Lifting a whole path -/

-- If the tag slides through the letter, carry the switch error
-- into that letter's input perturbation.
private theorem slide_maps {n s : ℕ} {g : Gen d} {t : J → P} (ht : Slides g t)
    {σ a δ : ℝ} (hσ : a + δ ≤ σ)
    {r : ℝ} {X Y : Cloud d ι}
    (maps : ∀ i, MapsTo (step g r) (halo σ X i) (Y i)) (i : ι) :
    MapsTo (step g r)
      (halo a (halo δ (attach n s j t X)) i) (attach n s j t Y i) := by
  intro z hz
  obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ := halo_comp le_rfl hσ i hz
  let v := offsetAt n s (t (j i))
  have e : z - v ∈ halo σ X i := by
    refine ⟨x, hx, ?_⟩
    rw [← dist_add_right _ _ v, sub_add_cancel]
    exact hd
  refine ⟨_, maps i e, ?_⟩
  beta_reduce
  rw [← ht, sub_add_cancel]

private theorem lift_path {n s : ℕ} {R B ε K : ℝ}
    (hr : 1 ≤ R) (hb : R ≤ B) (hk : B + 2 ≤ K)
    (pal : ∀ g : Gen d, ∃ t : J → P, Huge R B ε t ∧ Slides g t)
    {σ a δ : ℝ} (margin : a + δ ≤ σ) (hδ : δ ≤ 1)
    (switch : ∀ {W : Cloud d ι} {c u v : J → P}, About n s j W c →
      Spaced B ε (c + u) → Spaced B ε (c + v) →
      Can (Box (K * tier n s)) (K * tier n s) a K
        (attach n s j u W) (halo δ (attach n s j v W)))
    {X Y : Cloud d ι} {L : ℝ}
    (path : Can (Cluster j (R * tier n s) (slip n s)) (R * tier n s) σ L X Y)
    {c u : J → P} (hc : ∀ k, ‖c k‖ ≤ R)
    (hx : About n s j X c) (hu : Spaced B ε (c + u)) :
    ∃ v, Huge R B ε v ∧
      Can (Box (K * tier n s)) (K * tier n s) a ((K + 1) * L)
        (attach n s j u X) (attach n s j v Y) := by
  have hK : 0 ≤ K + 1 := by est [hr, hb, hk]
  induction path generalizing c u with
  | @letter L X Y hl _ g t ht maps =>
    obtain ⟨v, hv, hs⟩ := pal g
    have hv' := hv c hc
    -- Switch at input; its output is still in budget.
    have safe : Box (K * tier n s) (halo δ (attach n s j v X)) :=
      ((hx.attached hv').halo δ).mono (by est [hk, hδ, one_tier n s])
    have ht' : |t| ≤ K * tier n s := by est [ht, hb, hk, one_tier n s]
    exact ⟨v, hv, (switch hx hu hv').cat
      (.letter le_rfl safe g t ht' (slide_maps hs margin maps))
      (le_mul_of_one_le_right hK hl)⟩
  | cat _ p hl ih kh =>
    -- The ending tag is huge, so works as starting tag for the next piece
    -- regardless of the cluster witness at the join.
    obtain ⟨v, hv, p₁⟩ := ih hc hx hu
    obtain ⟨b, hb, hw⟩ := p.guard.about
    obtain ⟨t, ht, p₂⟩ := kh hb hw (hv b hb)
    exact ⟨t, ht, p₁.cat p₂
      ((mul_add ..).symm.le.trans (mul_le_mul_of_nonneg_left hl hK))⟩

theorem tiny_pair {i k m n : ℕ} (hn : 2 ≤ tier n 1) (hi : m < i) (hk : m < k) :
    tiny n i + tiny n k ≤ tiny n m := by
  refine (add_le_add (tiny_anti n hi) (tiny_anti n hk)).trans ?_
  rw [← two_mul]
  exact tiny_gain hn (Nat.lt_succ_self _)

variable {s : ℕ} {x y : ℕ → ι → Cplx (PC d)}

/-- Lift a clustered trip with tags, changing tags at the ends. -/
theorem Trip.lift [Finite J] (hd : 2 ≤ d) (h : Trip s j x y)
    {u v : ℕ → J → P} (hx : Port s j x u) (hy : Port s j y v) :
    Goes s (tagged s j u x) (tagged s j v y) := by
  intro D
  obtain ⟨E, he, C, hc, h⟩ := h (D + 1)
  obtain ⟨R₁, ε₁, he₁, hx⟩ := hx
  obtain ⟨R₂, ε₂, he₂, hy⟩ := hy
  let ε := min ε₁ ε₂
  obtain ⟨R, hR, h₁, h₂⟩ : ∃ R, C ≤ R ∧ R₁ ≤ R ∧ R₂ ≤ R :=
    ⟨max C (max R₁ R₂), by est, by est, by est⟩
  have hr := hc.trans hR
  obtain ⟨B, hb, pal⟩ := palette hd J R ε
  obtain ⟨K, hk, switch⟩ :=
    switching hd s (E + 1) j (hr.trans hb) (lt_min he₁ he₂)
  have hK : 1 ≤ K := by est [hr, hb, hk]
  have hC : K ≤ (K + 1) * C + K := by est [hK, hc]
  refine ⟨E + 2, by omega, _, hK.trans hC, ?_⟩
  filter_upwards [h, hx, hy, switch, eventually_tier 2]
    with n path ⟨p, hp, hx, hu⟩ ⟨q, hq, hy, hv⟩ switch hn
  have hR' := mul_le_mul_of_nonneg_right hR (tier_pos n s).le
  have margin := tiny_pair hn (by omega : E < E + 2) (Nat.lt_succ_self _)
  obtain ⟨w, huge, lift⟩ :=
    lift_path hr hb hk pal margin (tiny_le ..) switch
      (path.mono (fun g => g.mono hR' le_rfl) hR' le_rfl le_rfl)
      (fun k => (hp k).trans h₁)
      (fun i _ hz => hx (halo_mono (tiny_le ..) i hz))
      (hu.mono (h₁.trans hb) (min_le_left ..))
  -- Final switch to requested tag.
  have hy' : About n s j (halo (tiny n (D + 1)) (points (y n))) q :=
    fun i _ hz => hy (halo_mono (tiny_le ..) i hz)
  have final := switch hy' (huge q (fun k => (hq k).trans h₂))
    (hv.mono (h₂.trans hb) (min_le_right ..))
  have length : (K + 1) * (C * (n + 1 : ℝ)) + K ≤ ((K + 1) * C + K) * (n + 1 : ℝ) := by
    est [hK]
  have both := lift.cat final length
  rw [attach_halo, attach_halo] at both
  have out := tiny_pair hn (by omega : D < E + 1) (Nat.lt_succ_self _)
  have inp := tiny_anti n (by omega : E ≤ E + 2)
  have hC' := mul_le_mul_of_nonneg_right hC (tier_pos n s).le
  exact ((both.finish (halo_comp le_rfl out)).restrict (halo_mono inp)).mono
    (fun g => g.mono hC') hC' le_rfl le_rfl

/-! ## Lifting from a smaller scale -/

theorem Fits.port {r} (gap : r + 2 ≤ s) (hx : Fits r x)
    {t : ℕ → J → P} (ht : Distinct t) : Port s j x t := by
  obtain ⟨R, -, hx⟩ := hx
  obtain ⟨B, ε, hb, he, ht⟩ := ht
  refine ⟨B, ε, he, ?_⟩
  filter_upwards [hx, ht, eventually_tier (R + 1)] with n hx ht hn
  refine ⟨0, fun _ => (norm_zero ..).le.trans (zero_le_one.trans hb), ?_, ?_⟩
  · intro i z hz
    simp only [Pi.zero_apply, offsetAt, smul_zero, ofReal_zero, dist_zero_right]
    refine (hx.halo 1 hz).trans ?_
    have : (R + 1) * tier n r ≤ slip n s := by
      rw [show s = 1 + (s - 1) by omega, slip_succ]
      exact tier_gain hn (by omega)
    rw [add_one_mul] at this
    exact (add_le_add le_rfl (one_tier ..)).trans this
  · rw [zero_add]
    exact ht

theorem Goes.trip {r} (gap : r + 2 ≤ s) (h : Goes r x y) : Trip s j x y := by
  intro D
  obtain ⟨E, he, C, hc, h⟩ := h D
  refine ⟨E, he, C, hc, ?_⟩
  filter_upwards [h, eventually_tier C] with n h hn
  have ht : C * tier n r ≤ slip n s := by
    rw [show s = 1 + (s - 1) by omega, slip_succ]
    exact tier_gain hn (by omega)
  have hR : C * tier n r ≤ C * tier n s :=
    mul_le_mul_of_nonneg_left (tier_mono n (by omega)) (zero_le_one.trans hc)
  have hp := mul_nonneg (zero_le_one.trans hc) (tier_pos n r).le
  exact h.mono (fun g => (g.cluster hp j).mono hR ht) hR le_rfl le_rfl

/-- Carry tags on some larger scale through the whole path. -/
theorem Goes.lift [Finite J] (hd : 2 ≤ d) {r} (gap : r + 2 ≤ s)
    (j : ι → J) (h : Goes r x y) (hy : Fits r y)
    {t : ℕ → J → P} (ht : Distinct t) :
    Goes s (tagged s j t x) (tagged s j t y) :=
  (h.trip gap).lift hd (h.source.port gap ht) (hy.port gap ht)

theorem Trip.goes (h : Trip s j x y) : Goes s x y := by
  intro D
  obtain ⟨E, he, C, hc, h⟩ := h D
  refine ⟨E, he, C, hc, ?_⟩
  filter_upwards [h] with n h
  exact h.mono (fun g => g.box) le_rfl le_rfl le_rfl

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place
