module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Interval.Set.Instances
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Linear interpolation in the continuous budget triangle

Part of the Y packing arguments, following Y8 staircase estimates but
here using the exact continuum of reads.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

namespace Triangle

abbrev I := Set.Icc (0 : ℝ) 1

lemma lo (s : I) : (0 : ℝ) ≤ s := s.2.1
lemma hi (s : I) : (s : ℝ) ≤ 1 := s.2.2
lemma bot (s : I) : 0 ≤ s := s.2.1
lemma top (s : I) : s ≤ 1 := s.2.2
end Triangle

open Triangle

structure Triangle (R A : Type) [Ring R] [AddCommGroup A] [Module R A] where
  /-- Allowed boxes. -/
  L (s t : I) : Submodule R A
  /-- Simultaneous read kernels in a common overmodule. -/
  J (s t : I) : Submodule R A
  grow {s u t v} : s ≤ u → t ≤ v → L s t ≤ L u v
  shrink {s u t v} : s ≤ u → t ≤ v → J u v ≤ J s t
  disj (s t) : Disjoint (L s t) (J s t)
  critical (s t) : L 1 1 ≤ L s t ⊔ J s t
  narrow (s t) : L 1 t ≤ L s t ⊔ J s 1
  width_zero : L 0 1 = ⊥
  height_zero : L 1 0 = ⊥

namespace Triangle

variable {R A : Type} [Ring R] [AddCommGroup A] [Module R A]
  (T : Triangle R A)

/-- Left triangle conditions up to an x-prefix. At `c=1` full triangle. -/
def left (c : I) : Submodule R A :=
  T.L 1 1 ⊓ ⨅ (s : I) (t : I) (_ : s ≤ c) (_ : 1 < (s : ℝ) + t), T.L s 1 ⊔ T.L 1 t

lemma mem_left {x : A} {c} :
    x ∈ T.left c ↔ x ∈ T.L 1 1 ∧
      ∀ s t : I, s ≤ c → 1 < (s : ℝ) + t → x ∈ T.L s 1 ⊔ T.L 1 t := by
  simp only [left, Submodule.mem_inf, Submodule.mem_iInf]

lemma left_le (c) : T.left c ≤ T.L 1 1 := inf_le_left

lemma left_anti : Antitone T.left := by
  intro c d le x h
  rw [mem_left] at *
  exact ⟨h.1, fun s t hs => h.2 s t (hs.trans le)⟩

lemma L_le_left {s t : I} (h : (s : ℝ) + t ≤ 1) : T.L s t ≤ T.left 1 := by
  intro x hx
  refine T.mem_left.mpr ⟨T.grow (top s) (top t) hx, ?_⟩
  intro u v _ huv
  rcases le_or_gt (s : ℝ) u with h' | h'
  · exact Submodule.mem_sup_left (T.grow (show s ≤ u from h') (top t) hx)
  · have ht : (t : ℝ) ≤ v := by linarith
    exact Submodule.mem_sup_right (T.grow (top s) (show t ≤ v from ht) hx)

lemma thin_le_left {c t : I} (h : (c : ℝ) + t ≤ 1) : T.L 1 t ≤ T.left c := by
  intro x hx
  refine T.mem_left.mpr ⟨T.grow le_rfl (top t) hx, ?_⟩
  intro u v hu huv
  change (u : ℝ) ≤ c at hu
  have ht : (t : ℝ) ≤ v := by linarith
  exact Submodule.mem_sup_right (T.grow le_rfl (show t ≤ v from ht) hx)

/-- Vanishing for reads at score `d`. -/
def right (d : ℝ) : Submodule R A :=
  ⨅ (s : I) (t : I) (_ : (s : ℝ) + t < d), T.J s t

lemma mem_right {x : A} {d} :
    x ∈ T.right d ↔ ∀ s t : I, (s : ℝ) + t < d → x ∈ T.J s t := by
  simp only [right, Submodule.mem_iInf]

lemma prefix_span (s t) : T.L 1 t ⊓ T.J s t ≤ T.J s 1 := by
  rintro x ⟨hx, hj⟩
  obtain ⟨l, hl, r, hr, rfl⟩ := Submodule.mem_sup.mp (T.narrow s t hx)
  have hl0 := Submodule.disjoint_def.mp (T.disj s t) l hl
    (by simpa using sub_mem hj (T.shrink le_rfl (top t) hr))
  simpa [hl0]

lemma J_zero : T.L 1 1 ≤ T.J 0 1 := by
  simpa only [T.width_zero, bot_sup_eq] using T.critical 0 1

lemma J_zero' : T.L 1 1 ≤ T.J 1 0 := by
  simpa only [T.height_zero, bot_sup_eq] using T.critical 1 0

abbrev Read := {p : I × I // (p.1 : ℝ) + p.2 < 1}

lemma interpolate_finite {x} (hx : x ∈ T.L 1 1) (F : Finset Read) :
    ∃ l ∈ T.left 1, ∀ p ∈ F, x - l ∈ T.J p.val.1 p.val.2 := by
  induction F using Finset.strongInduction with
  | _ F ih =>
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, zero_mem _, by simp⟩
  obtain ⟨p, hp, max⟩ := F.exists_max_image (fun p => p.val.1) hne
  obtain ⟨l, hl, fit⟩ := ih (F.erase p) (Finset.erase_ssubset hp)
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp
    (T.critical p.val.1 p.val.2 (sub_mem hx (T.left_le 1 hl)))
  refine ⟨l + u, add_mem hl (T.L_le_left p.property.le hu), ?_⟩
  intro q hq
  rw [← sub_sub]
  rcases le_or_gt q.val.2 p.val.2 with ht | ht
  · rw [← he, add_sub_cancel_left]
    exact T.shrink (max q hq) ht hv
  have ne : q ≠ p := fun e => lt_irrefl _ (e ▸ ht)
  have h := fit q (Finset.mem_erase.mpr ⟨ne, hq⟩)
  apply sub_mem h
  apply T.shrink le_rfl (top q.val.2)
  apply T.prefix_span _ p.val.2
  refine ⟨T.grow (top _) le_rfl hu, ?_⟩
  simpa [← he] using sub_mem (T.shrink le_rfl ht.le h) (T.shrink (max q hq) le_rfl hv)

structure Measure where
  d : Submodule R A → ℝ
  V : ℝ
  mono {x y} : x ≤ y → y ≤ T.L 1 1 → d x ≤ d y
  bot : d ⊥ = 0
  law {x y} : x ≤ T.L 1 1 → y ≤ T.L 1 1 →
    d (x ⊔ y) + d (x ⊓ y) = d x + d y
  box (s t) : d (T.L s t) = (s : ℝ) * t * V

lemma box_le (s t) : T.L s t ≤ T.L 1 1 := T.grow (top s) (top t)

lemma thin {a c v : I} (hac : a ≤ c) (hv : 1 < (a : ℝ) + v) :
    T.left c ⊓ T.J a 1 ≤ T.L 1 v := by
  rintro x ⟨hx, hj⟩
  obtain ⟨u, hu, p, hp, rfl⟩ := Submodule.mem_sup.mp ((T.mem_left.mp hx).2 _ _ hac hv)
  obtain ⟨q, hq, z, hz, rfl⟩ := Submodule.mem_sup.mp (T.narrow a v hp)
  rw [← add_assoc] at hj
  have e := Submodule.disjoint_def.mp (T.disj a 1) (u + q)
    (add_mem hu (T.grow le_rfl (top _) hq)) (by simpa using sub_mem hj hz)
  exact add_mem (by rw [eq_neg_of_add_eq_zero_left e]; exact neg_mem (T.grow (top _) le_rfl hq))
    hp

namespace Measure

variable {T} (m : T.Measure)

lemma nonneg {x} (hx : x ≤ T.L 1 1) : 0 ≤ m.d x :=
  m.bot ▸ m.mono bot_le hx

lemma mass_nonneg : 0 ≤ m.V := by
  simpa only [m.box, show ((1 : I) : ℝ) = 1 from rfl, one_mul] using m.nonneg le_rfl

lemma tail {a b : I} (h : a ≤ b) (t : I) :
    m.d (T.L b t ⊓ T.J a 1) = ((b : ℝ) - a) * t * m.V := by
  have hg := T.grow h (le_rfl : t ≤ t)
  have hd : Disjoint (T.L a t) (T.L b t ⊓ T.J a 1) :=
    (T.disj a t).mono_right (inf_le_right.trans (T.shrink le_rfl (top t)))
  have eq : T.L a t ⊔ T.L b t ⊓ T.J a 1 = T.L b t := by
    refine le_antisymm (sup_le hg inf_le_left) ?_
    intro x hx
    obtain ⟨u, hu, p, hp, rfl⟩ := Submodule.mem_sup.mp (T.narrow a t (T.grow (top b) le_rfl hx))
    exact Submodule.add_mem_sup hu ⟨by simpa using sub_mem hx (hg hu), hp⟩
  have k := m.law (T.box_le a t) (inf_le_left (b := T.J a 1) |>.trans (T.box_le b t))
  rw [hd.eq_bot, m.bot, eq, m.box, m.box] at k
  linarith only [k]

lemma step {a b v w : I} (hab : a ≤ b) (hwv : w ≤ v) {K : Submodule R A}
    (hk : K ≤ T.L 1 1)
    (high : K ⊓ T.J a 1 ≤ T.L 1 v) (low : K ≤ T.J b w) :
    m.d (K ⊓ T.J a 1) - m.d (K ⊓ T.J b 1) ≤
      ((b : ℝ) - a) * ((v : ℝ) - w) * m.V := by
  let X := K ⊓ T.J a 1
  let Y := T.L 1 v ⊓ T.J b 1
  let Z := T.L b w ⊓ T.J a 1
  have hx : X ≤ T.L 1 1 := inf_le_left.trans hk
  have hy : Y ≤ T.L 1 1 := inf_le_left.trans (T.box_le 1 v)
  have hz : Z ≤ T.L 1 1 := inf_le_left.trans (T.box_le b w)
  have l := m.law hx hy
  have hxy : X ⊔ Y ≤ T.J b w :=
    sup_le (inf_le_left.trans low) (inf_le_right.trans (T.shrink le_rfl (top w)))
  have d : Disjoint Z (X ⊔ Y) := (T.disj b w).mono inf_le_left hxy
  have p := m.law hz (sup_le hx hy)
  rw [d.eq_bot, m.bot] at p
  have bound : Z ⊔ (X ⊔ Y) ≤ T.L 1 v ⊓ T.J a 1 :=
    sup_le
      (inf_le_inf_right _ (T.grow (top b) hwv))
      (sup_le (le_inf high inf_le_right)
        (inf_le_inf_left _ (T.shrink hab le_rfl)))
  have val := m.mono bound (inf_le_left.trans (T.box_le _ _))
  have val' := m.mono
    (show X ⊓ Y ≤ K ⊓ T.J b 1 from inf_le_inf inf_le_left inf_le_right)
    (inf_le_left.trans hk)
  rw [m.tail (top a)] at val
  unfold Z at p
  rw [m.tail hab] at p
  unfold Y at l
  rw [m.tail (top b)] at l
  linarith only [val, val', l, p]

lemma steps {c : I} {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε)
    {K : Submodule R A} (hl : K ≤ T.left c) (hr : K ≤ T.right (1 - δ))
    {a b : I} (hab : a ≤ b) (hac : a ≤ c) (short : (b : ℝ) - a ≤ ε) :
    m.d (K ⊓ T.J a 1) - m.d (K ⊓ T.J b 1) ≤
      ((b : ℝ) - a) * (δ + 3 * ε) * m.V := by
  have hk := hl.trans (T.left_le c)
  obtain ⟨v, hv, high⟩ : ∃ v : I, 1 - (a : ℝ) ≤ v ∧
      ((v : ℝ) ≤ 1 - a + ε ∧ K ⊓ T.J a 1 ≤ T.L 1 v) := by
    by_cases h : 1 - (a : ℝ) + ε ≤ 1
    · refine ⟨⟨_, by linarith only [hε, hi a], h⟩, ?_, le_rfl, ?_⟩
      · exact le_add_of_nonneg_right hε.le
      · exact (inf_le_inf_right _ hl).trans (T.thin hac (show 1 < (a : ℝ) + (1 - a + ε) by linarith))
    · exact ⟨1, sub_le_self _ (lo a), le_of_not_ge h, inf_le_left.trans hk⟩
  obtain ⟨w, hwv, hw, low⟩ : ∃ w : I, w ≤ v ∧ 1 - δ - b - ε ≤ w ∧ K ≤ T.J b w := by
    rcases le_total 0 (1 - δ - b - ε) with h | h
    · have h' : 1 - δ - b - ε ≤ v := by
        linarith only [show (a : ℝ) ≤ b from hab, hε, hδ, hv]
      refine ⟨⟨_, h, h'.trans (hi v)⟩, h', le_rfl, ?_⟩
      intro x hx
      exact T.mem_right.mp (hr hx) _ _ (show (b : ℝ) + (1 - δ - b - ε) < 1 - δ by linarith)
    · exact ⟨0, Triangle.bot v, h, hk.trans (T.J_zero'.trans (T.shrink (top b) le_rfl))⟩
  apply (m.step hab hwv hk high.2 low).trans
  apply mul_le_mul_of_nonneg_right _ m.mass_nonneg
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab))
  linarith only [high.1, short, hw]

lemma strip_aux {c : I} {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε)
    {K : Submodule R A} (hl : K ≤ T.left c) (hr : K ≤ T.right (1 - δ)) :
    m.d K - m.d (K ⊓ T.J c 1) ≤ c * (δ + 3 * ε) * m.V := by
  suffices h : ∀ (n : ℕ) (b : I), b ≤ c → (b : ℝ) ≤ (n + 1) * ε →
      m.d K - m.d (K ⊓ T.J b 1) ≤ b * (δ + 3 * ε) * m.V by
    obtain ⟨n, hn⟩ := exists_nat_ge ((c : ℝ) / ε - 1)
    exact h n c le_rfl ((div_le_iff₀ hε).mp (by linarith only [hn]))
  intro n
  induction n with
  | zero =>
    intro b _ short
    have e := inf_eq_left.mpr (hl.trans ((T.left_le c).trans T.J_zero))
    simpa only [e, show ((0 : I) : ℝ) = 0 from rfl, sub_zero] using
      m.steps hδ hε hl hr (Triangle.bot b) (Triangle.bot c) (by simpa using short)
  | succ n ih =>
    intro b hbc short
    rcases le_total (b : ℝ) ((n + 1) * ε) with h | h
    · exact ih b hbc h
    · let a : I := ⟨(n + 1) * ε, by positivity, h.trans (hi b)⟩
      have hac := (show a ≤ b from h).trans hbc
      have next := m.steps hδ hε hl hr (show a ≤ b from h) hac (by
        rw [Nat.cast_succ] at short
        change (b : ℝ) - (n + 1) * ε ≤ ε
        linarith only [short])
      linarith only [next, ih a hac le_rfl]

/-- If K satisfies the left conditions down to prefix c, and
vanishes for all reads up to deficit δ, the length seen on that prefix
is at most cδ times full box mass. -/
theorem strip {c : I} {δ : ℝ} (hδ : 0 ≤ δ)
    {K : Submodule R A} (hl : K ≤ T.left c) (hr : K ≤ T.right (1 - δ)) :
    m.d K - m.d (K ⊓ T.J c 1) ≤ c * δ * m.V := by
  apply le_of_forall_pos_le_add
  intro e he
  have hp : 0 < 3 * (c : ℝ) * m.V + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) (lo c)) m.mass_nonneg) one_pos
  have he' := div_pos he hp
  linarith only [m.strip_aux hδ he' hl hr, he',
    div_mul_cancel₀ e hp.ne']

theorem strip_full {δ : ℝ} (hδ : 0 ≤ δ)
    {K : Submodule R A} (hl : K ≤ T.left 1) (hr : K ≤ T.right (1 - δ)) :
    m.d K ≤ δ * m.V := by
  have d := (T.disj 1 1).mono_left (hl.trans (T.left_le 1))
  simpa only [d.eq_bot, m.bot, sub_zero, show ((1 : I) : ℝ) = 1 from rfl, one_mul] using
    m.strip hδ hl hr

end Measure

end Triangle

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
