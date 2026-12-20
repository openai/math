module

public import OAI.NumberTheory.BSD.C04.Down.Core
public import OAI.NumberTheory.BSD.C05.Flags.Joint
import OAI.NumberTheory.ShaFiniteness.Flags.ScoreOrder
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Profile tests and maximal flats

Some algebra of test scores (finite maxima of positively scaled profiles,
also allowing zero). Additive images in flag cones lie on maximal flats;
this will be used to understand multiple intersections even when the match
of flags only immediately compares pairs of tests.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.C04

section Test

variable {α : Type} [Fintype α] {h : ℝ}

inductive IsTest (h : ℝ) : (Age α → ℝ) → Prop where
| zero : IsTest h 0
| atom {β : α → ℝ} {t r : ℝ} (hβ : 0 ≤ β) (ht : t ≤ h) (hr : 0 < r) :
    IsTest h (r • profileScore t β)
| sup {f g : Age α → ℝ} : IsTest h f → IsTest h g → IsTest h (f ⊔ g)

def shave {D : Type*} (ε : ℝ) (f : D → ℝ) : D → ℝ :=
  fun x ↦ max (f x - ε) 0

lemma shave_profile (β : α → ℝ) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    shave ε (profileScore t β) = profileScore (t - ε) β := by
  funext x
  unfold shave profileScore
  cash only [hε]

namespace IsTest

variable {f g : Age α → ℝ}

lemma continuous (hf : IsTest h f) : Continuous f := by
  induction hf with
  | zero => exact continuous_const
  | atom =>
      apply Continuous.const_smul
      unfold profileScore
      fun_prop
  | sup _ _ i j => exact i.sup j


lemma anti (hf : IsTest h f) : Antitone f := by
  induction hf with
  | zero => exact antitone_const
  | atom _ _ hr =>
      exact fun _ _ e ↦ mul_le_mul_of_nonneg_left (profileScore_antitone _ _ e) hr.le
  | sup _ _ i j =>
      exact fun _ _ e ↦ max_le_max (i e) (j e)

lemma nonneg (hf : IsTest h f) : 0 ≤ f := by
  induction hf with
  | zero => exact le_rfl
  | atom _ _ hr => exact fun x ↦ mul_nonneg hr.le (profileScore_nonneg ..)
  | sup _ _ i _ => exact i.trans le_sup_left

lemma profile {β : α → ℝ} {t : ℝ} (hβ : 0 ≤ β) (ht : t ≤ h) :
    IsTest h (profileScore t β) := by
  simpa using atom hβ ht zero_lt_one

lemma smul_pos (hf : IsTest h f) {s : ℝ} (hs : 0 < s) : IsTest h (s • f) := by
  induction hf with
  | zero => rw [smul_zero]; exact zero
  | atom hβ ht hr =>
      rw [smul_smul]
      exact atom hβ ht (mul_pos hs hr)
  | @sup f g _ _ i j =>
      have eq : s • (f ⊔ g) = s • f ⊔ s • g := by
        funext x
        exact (monotone_mul_left_of_nonneg hs.le).map_max
      rw [eq]; exact i.sup j

lemma shaved (hf : IsTest h f) {ε : ℝ} (hε : 0 ≤ ε) :
    IsTest h (shave ε f) := by
  induction hf with
  | zero =>
      have eq : shave ε (0 : Age α → ℝ) = 0 := by
        funext x
        simp [shave, hε]
      rw [eq]; exact zero
  | @atom β t r hβ ht hr =>
      have eq : shave ε (r • profileScore t β) = r • shave (ε/r) (profileScore t β) := by
        funext x
        simp only [shave, Pi.smul_apply, smul_eq_mul]
        cash only [hr]
      have hε' := div_nonneg hε hr.le
      rw [eq, shave_profile _ _ hε']
      exact atom hβ ((sub_le_self _ hε').trans ht) hr
  | @sup f g _ _ i j =>
      have eq : shave ε (f ⊔ g) = shave ε f ⊔ shave ε g := by
        funext x
        simp only [shave, Pi.sup_apply]
        cash only
      rw [eq]; exact i.sup j

private lemma add_atom {β γ : α → ℝ} {t s a b : ℝ}
    (hβ : 0 ≤ β) (ht : t ≤ h) (ha : 0 < a)
    (hγ : 0 ≤ γ) (hs : s ≤ h) (hb : 0 < b) :
    IsTest h (a • profileScore t β + b • profileScore s γ) := by
  let u := (a*t+b*s)/(a+b)
  let δ := fun i ↦ (a*β i + b*γ i)/(a+b)
  have hu : u ≤ h := by dsimp [u]; cash only [ha, hb, ht, hs]
  have hδ : 0 ≤ δ := fun i ↦
    div_nonneg (add_nonneg (mul_nonneg ha.le (hβ i)) (mul_nonneg hb.le (hγ i)))
        (add_pos ha hb).le
  have eq :
      a • profileScore t β + b • profileScore s γ =
      a • profileScore t β ⊔ b • profileScore s γ ⊔ (a+b) • profileScore u δ := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, profileScore, smul_eq_mul, Pi.sup_apply]
    have hsum : (a+b) * (∑ i, max (δ i) 0 * x.2 i) =
        a * (∑ i, max (β i) 0 * x.2 i) + b * (∑ i, max (γ i) 0 * x.2 i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [max_eq_left (show 0 ≤ δ i from hδ i), max_eq_left (show 0 ≤ β i from hβ i),
        max_eq_left (show 0 ≤ γ i from hγ i)]
      dsimp [δ]
      cash only [ha, hb]
    have hu' : (a+b) * u = a*t+b*s := mul_div_cancel₀ _ (add_pos ha hb).ne'
    cash only [hu', hsum, ha, hb]
  rw [eq]
  exact ((atom hβ ht ha).sup (atom hγ hs hb)).sup (atom hδ hu (add_pos ha hb))

lemma add (hf : IsTest h f) (hg : IsTest h g) : IsTest h (f + g) := by
  induction hf with
  | zero => rw [zero_add]; exact hg
  | atom hβ ht ha =>
      induction hg with
      | zero => rw [add_zero]; exact atom hβ ht ha
      | atom hγ hs hb => exact add_atom hβ ht ha hγ hs hb
      | sup _ _ i j => rw [add_sup]; exact i.sup j
  | sup _ _ i j => rw [sup_add]; exact i.sup j

end IsTest


variable {X : Type*} [Flags X]

/-- Action of profile tests on a cone of flags. -/
structure TestAction (h : ℝ) (y : (Age α → ℝ) → X) : Prop where
  zero : y 0 = 0
  nonneg {f} : IsTest h f → 0 ≤ y f
  smul {f} : IsTest h f → ∀ {r : ℝ}, 0 < r → y (r • f) = dil r (y f)
  add {f g} : IsTest h f → IsTest h g → y (f+g) = cadd (y f) (y g)
  sup {f g} : IsTest h f → IsTest h g → y (f ⊔ g) = y f ⊔ y g
  shaved {f} : IsTest h f → ∀ {ε}, 0 ≤ ε → y (shave ε f) = shift (y f) (-ε) ⊔ 0

end Test

section Assoc

/-! Flattening associative cones.
If `cadd` is associative, expanding norm-squared means the defect of
additivity of pair is symmetric. It's homogeneous in the last variable,
hence in each. Scaling all inputs by 2 then gives a multiplier of 8, but
the definition says it must be 4; so the defect vanishes. (Below, scale just the first two arguments.) -/

variable {X : Type*} [Cone X]

private def defect (x y z : X) : ℝ :=
  pair (cadd x y) z - pair x z - pair y z

private lemma defect_right (x y z : X) :
    defect x y (dil 2 z) = 2 * defect x y z := by
  simp only [defect, pair_dil_right (show 0 ≤ (2:ℝ) from zero_le_two)]
  cash only

private lemma defect_left (x y z : X) :
    defect (dil 2 x) (dil 2 y) z = 2 * defect x y z := by
  simp only [defect, ← dil_cadd, pair_dil_left (show 0 ≤ (2:ℝ) from zero_le_two)]
  cash only

private lemma defect_cycle {x y z : X} (h : cadd (cadd x y) z = cadd x (cadd y z)) :
    defect x y z = defect y z x := by
  have h' := congrArg (fun t ↦ size t ^ 2) h
  simp only [size_sq_cadd] at h'
  unfold defect
  cash only [h', pair_comm y x, pair_comm z x, pair_comm (cadd y z) x]

/-- Associative subcone implies flat. -/
lemma flat_of_assoc (S : Set X)
    (zero : 0 ∈ S)
    (scale : ∀ {x}, x ∈ S → ∀ r, dil r x ∈ S)
    (add : ∀ {x y}, x ∈ S → y ∈ S → cadd x y ∈ S)
    (assoc : ∀ {x y z}, x ∈ S → y ∈ S → z ∈ S →
      cadd (cadd x y) z = cadd x (cadd y z)) :
    ConeFlat S := by
  refine ⟨zero, scale, add, ?_⟩
  intro x y z hx hy hz
  have hd := defect_left x y z
  rw [defect_cycle (assoc (scale hx 2) (scale hy 2) hz), defect_right,
    defect_cycle (assoc (scale hy 2) hz hx), defect_right, defect_cycle (assoc hz hx hy)] at hd
  unfold defect at hd
  cash only [hd]

end Assoc

section MaxFlat

variable {X : Type*} [Flags X]
variable {α : Type} [Fintype α] {h : ℝ} {y : (Age α → ℝ) → X}

/-- Maximal flat containing all tests. -/
lemma TestAction.flat (Y : TestAction h y) :
    ∃ S : Set X, MaxFlat S ∧ ∀ {f}, IsTest h f → y f ∈ S := by
  have zero : (0 : X) ∈ y '' {f | IsTest h f} := ⟨0, .zero, Y.zero⟩
  have cf : ConeFlat (y '' {f | IsTest h f}) := by
    apply flat_of_assoc _ zero
    · rintro _ ⟨f, (hf : IsTest h _), rfl⟩ r
      rcases le_or_gt r 0 with hr | hr
      · rw [dil_nonpos hr]; exact zero
      exact ⟨_, hf.smul_pos hr, Y.smul hf hr⟩
    · rintro _ _ ⟨f, (hf : IsTest h _), rfl⟩ ⟨g, hg, rfl⟩
      exact ⟨_, hf.add hg, Y.add hf hg⟩
    · rintro _ _ _ ⟨f, (hf : IsTest h _), rfl⟩ ⟨g, (hg : IsTest h _), rfl⟩ ⟨k, hk, rfl⟩
      rw [← Y.add hf hg, ← Y.add hg hk, ← Y.add (hf.add hg) hk, ← Y.add hf (hg.add hk),
        add_assoc]
  obtain ⟨S, hi, hs⟩ := cf.exists_max
  exact ⟨S, hs, fun hf ↦ hi ⟨_, hf, rfl⟩⟩

/-- Distributive patch containing strict levels of tests. -/
lemma TestAction.patch (Y : TestAction h y) :
    ∃ D : Set (Obj X), Patch D ∧ ∀ {f}, IsTest h f → ∀ t, scut (y f) t ∈ D := by
  obtain ⟨S, hS, hh⟩ := Y.flat
  exact ⟨_, hS.patch, fun hf ↦ hS.scut_mem (hh hf)⟩

lemma cadd_sup {S : Set X} (h : MaxFlat S)
    {x y z} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    cadd x (y ⊔ z) = cadd x y ⊔ cadd x z := by
  obtain ⟨μ, m⟩ := h.scores
  have s := h.sup_mem hy hz
  have t := h.flat.cadd_mem hx hy
  have u := h.flat.cadd_mem hx hz
  refine m.eq_of_ae h (h.flat.cadd_mem hx s) (h.sup_mem t u) ?_
  filter_upwards [m.ae_cadd hx s, m.ae_sup hy hz, m.ae_sup t u, m.ae_cadd hx hy,
    m.ae_cadd hx hz] with ω ha hb hc hd he
  rw [ha, hb, hc, hd, he]
  exact add_sup ..

end MaxFlat


section Match

variable {L M : Type*} [RankLat L] [RankLat M]

/-- Partial correspondence closed under lattice operations, preserving length. -/
structure LatticeMatch (R : L → M → Prop) : Prop where
  bot : R ⊥ ⊥
  sup {x y a b} : R x a → R y b → R (x ⊔ y) (a ⊔ b)
  inf {x y a b} : R x a → R y b → R (x ⊓ y) (a ⊓ b)
  len_eq {x a} : R x a → len a = len x

namespace LatticeMatch

lemma mono {R : L → M → Prop} (m : LatticeMatch R) {x y a b}
    (hx : R x a) (hy : R y b) (h : x ≤ y) : a ≤ b := by
  have ee : b = a ⊔ b := by
    apply eq_of_len_eq le_sup_right
    rw [m.len_eq hy, m.len_eq (m.sup hx hy), sup_of_le_right h]
  exact sup_eq_right.mp ee.symm

lemma eq {R : L → M → Prop} (m : LatticeMatch R) {x y a b}
    (hx : R x a) (hy : R y b) (h : x = y) : a = b :=
  le_antisymm (m.mono hx hy h.le) (m.mono hy hx h.ge)

private lemma distrib {P : Set L} (p : Patch P) {x y t}
    (hx : x ∈ P) (hy : y ∈ P) (ht : t ∈ P) :
    (x ⊓ y) ⊔ t = (x ⊔ t) ⊓ (y ⊔ t) := by
  rw [p.distrib (p.sup_mem hx ht) hy ht, inf_eq_right.mpr (show t ≤ x ⊔ t from le_sup_right),
    inf_comm (x ⊔ t), p.distrib hy hx ht, sup_assoc,
    sup_eq_right.mpr (show y ⊓ t ≤ t from inf_le_right), inf_comm y x]

private lemma split {P : Set L} (p : Patch P) {x y t z}
    (hx : x ∈ P) (hy : y ∈ P) (ht : t ∈ P) (hz : z ∈ P) :
    len ((x ⊓ y) ⊔ t ⊔ z) =
      len (x ⊔ t ⊔ z) + len (y ⊔ t ⊔ z) - len (x ⊔ y ⊔ t ⊔ z) := by
  let v := t ⊔ z
  have ee : (x ⊔ v) ⊔ (y ⊔ v) = x ⊔ y ⊔ v := by
    rw [sup_sup_sup_comm, sup_idem]
  rw [sup_assoc (x ⊓ y), distrib p hx hy (p.sup_mem ht hz), sup_assoc x t,
    sup_assoc y t, sup_assoc (x ⊔ y), ← ee, ← len_val (x ⊔ v) (y ⊔ v), add_sub_cancel_right]

/-- Extend length agreement from joins to the generated distributive sublattice.
Pairs in `W` agree in length even joined with any pair in `R`. Take `S` to consist
of pairs preserving this property of `W` by join. Then `S` extends `R` and is
join-closed, and meet closure follows by distributivity and inclusion-exclusion. -/
lemma extend {P : Set L} {Q : Set M} (p : Patch P) (q : Patch Q)
    (R : L → M → Prop) (bot : R ⊥ ⊥)
    (sup : ∀ {x y a b}, R x a → R y b → R (x ⊔ y) (a ⊔ b))
    (len_eq : ∀ {x a}, R x a → len a = len x) :
    ∃ S : L → M → Prop, LatticeMatch S ∧
      ∀ {x a}, x ∈ P → a ∈ Q → R x a → S x a := by
  let W := fun x a ↦ x ∈ P ∧ a ∈ Q ∧
    ∀ z ∈ P, ∀ c ∈ Q, R z c → len (a ⊔ c) = len (x ⊔ z)
  let S := fun x a ↦ ∀ ⦃t b⦄, W t b → W (x ⊔ t) (a ⊔ b)
  have sub : ∀ {x a}, x ∈ P → a ∈ Q → R x a → S x a := by
    intro x a hx ha h t b wt
    refine ⟨p.sup_mem hx wt.1, q.sup_mem ha wt.2.1, ?_⟩
    intro z hz c hc r
    rw [sup_comm x, sup_comm a, sup_assoc, sup_assoc]
    exact wt.2.2 _ (p.sup_mem hx hz) _ (q.sup_mem ha hc) (sup h r)
  have Wbot : W ⊥ ⊥ := by
    refine ⟨p.bot_mem, q.bot_mem, ?_⟩
    intro z _ c _ r
    simpa using len_eq r
  have mem : ∀ {x a}, S x a → W x a := by
    intro x a h
    simpa using h Wbot
  have join : ∀ {x y a b}, S x a → S y b → S (x ⊔ y) (a ⊔ b) := by
    intro x y a b h k t u wt
    rw [sup_assoc, sup_assoc]
    exact h (k wt)
  refine ⟨S, ⟨sub p.bot_mem q.bot_mem bot, join, ?_, ?_⟩, sub⟩
  · intro x y a b h k t u wt
    obtain ⟨hx, ha, _⟩ := mem h
    obtain ⟨hy, hb, _⟩ := mem k
    refine ⟨p.sup_mem (p.inf_mem hx hy) wt.1, q.sup_mem (q.inf_mem ha hb) wt.2.1, ?_⟩
    intro z hz c hc r
    rw [split p hx hy wt.1 hz, split q ha hb wt.2.1 hc,
      (h wt).2.2 z hz c hc r, (k wt).2.2 z hz c hc r,
      (join h k wt).2.2 z hz c hc r]
  · intro x a h
    simpa using (mem h).2.2 _ p.bot_mem _ q.bot_mem bot

end LatticeMatch
end Match

end OAI.NumberTheory.BSD.C04
