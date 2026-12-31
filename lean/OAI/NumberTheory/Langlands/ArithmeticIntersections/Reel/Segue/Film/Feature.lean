module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Effects

/-!
# Film columns: long jets and short

`Film` packages settings for a section readout (Canvas, pole
list, δ). `deck` is panel region away from the exterior poles;
`Columns` on it indexed by the label set (`block`). If
analytically `Good`, can take both short and long jets:

* `scene`: usual short jet as wanted in `Copy`.
* `wide`: centered long jet (all coefficients at the
  Canvas center up to total number of columns), square matrix.

Both are safe for stock `echoes` columns, and furnish
a `Concert` for analytic purposes in their own right.
In `wide`, the fixed filler columns are identity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Segue

open Literal Panel Filter BLine

variable {p : ℕ} [Fact p.Prime] {S : StudyOf p} {U : Region p} {V : Scan S}
open Study


structure Film (U : Region p) (V : Scan S) where
  c : Canvas U V
  δ : PosReal
  n : ℕ
  v : Fin n → Pt V.P
  vp : ∀ i, v i ∈ c.poles

namespace Film

variable (F : Film U V)

abbrev short (k : ℕ) := order F.δ k
abbrev long (k : ℕ) := (F.n+2) * F.short k

lemma short_le_long (k) : F.short k ≤ F.long k :=
  Nat.le_mul_of_pos_left _ (by omega)

abbrev block := Segue.block F.δ F.n

abbrev Labels (k : ℕ) := Fin (F.n+2) × Fin (F.short k)

def allRows (k : ℕ) : F.Labels k ≃ Fin (F.long k) := finProdFinEquiv

lemma low (k) (j : Fin (F.short k)) : (F.allRows k (0, j)).val = j := by
  simp [allRows, finProdFinEquiv]

def deck := {x | ∀ i, F.c.r ≤ dist x (F.v i)}

lemma inside {z} (hz : z ∈ F.c.D) : V.focus z ∈ F.deck := by
  intro i
  obtain ⟨x, ⟨xE, _⟩, e⟩ := F.vp i
  rw [←e, dist_comm]
  exact F.c.sep xE hz

lemma guard : Guard F.c.pin F.deck :=
  fun _ hx _ hd i => far_guard F.c (F.v i) (hx i) hd

lemma star_in : star F.c ∈ F.deck := F.inside F.c.center.1

abbrev Columns := ∀ k, F.Labels k → Pt V.P → Cp p

def Good (f : F.Columns) :=
  ∀ᶠ E in stages p, ∀ k i, Control F.deck (cap F.c (F.short k)) E (f k i)

lemma cap_one (n) : 1 ≤ cap F.c n :=
  one_le_mul_of_one_le_of_one_le
    ((le_div_iff₀ (r_pos F.c)).mpr (by linarith [F.c.unit]))
    (one_le_pow₀ F.c.pin.R_ge)

lemma costs :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ᶠ k in atTop, ∀ m ≤ F.long k,
      cap F.c (F.short k) * F.c.pin.R ^ m ≤ Real.exp (r*k) := by
  let L := Real.log F.c.pin.R
  have l : 0 ≤ L := Real.log_nonneg F.c.pin.R_ge
  let D := (↑(F.n+2) : ℝ) * F.δ
  have := F.δ.prop
  refine ⟨1+D*L+D*L, by unfold D; positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (Real.log (2/F.c.r)))] with k hk m hm
  change Real.log (2/F.c.r) ≤ k at hk
  have key (n : ℕ) (hn : n ≤ F.long k) : (n : ℝ) * L ≤ D*k*L := by
    apply mul_le_mul_of_nonneg_right _ l
    have u : (n:ℝ) ≤ (F.long k:ℝ) := by exact_mod_cast hn
    apply u.trans
    unfold D
    rw [long, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (order_le ..) (by positivity)
  calc
    _ = Real.exp (Real.log (2/F.c.r) + F.short k * L + m * L) := by
      have := r_pos F.c
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by positivity), Real.exp_log F.c.pin.R_pos]
      rfl
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      linarith [key m hm, key _ (F.short_le_long k)]

variable {Y : Block}

def concert (f : F.Columns) (m : ℕ → ℕ) (row : ∀ k, Y.idx k → ℕ) :
    V.Concert F.block Y where
  score k := {
    n := m k
    c := (star F.c).z
    col := f k
    row := row k
    weight := fun _ => 1
    M := cap F.c (F.short k)
    W := 1
  }

def matrix (f : F.Columns) (m : ℕ → ℕ) (row : ∀ k, Y.idx k → ℕ) (x : Pt V.P) :
    Ink F.block Y (Cp p) :=
  fun k => Matrix.of fun j i =>
    F.c.pin.jet x (star F.c).z (m k) (f k i) (row k j)

def scene (f : F.Columns) : Pt V.P → Ink F.block (jet F.δ) (Cp p) :=
  F.matrix f F.short (fun _ => Fin.val)

def wide (f : F.Columns) : Ink F.block F.block (Cp p) :=
  F.matrix f F.long (fun k i => (F.allRows k i).val) (star F.c)

lemma certify {f : F.Columns} (h : F.Good f)
    (m : ℕ → ℕ) (row : ∀ k, Y.idx k → ℕ) (hm : ∀ k, m k ≤ F.long k) :
    ∃ r : ℝ, ∀ W : Region p, W ⊆ V.dom → (∀ z, pt z ∈ W → V.focus z ∈ F.deck) →
      (V.fountain F.c.pin F.deck r (F.matrix f m row)).Good S W := by
  obtain ⟨r, r0, cost⟩ := F.costs
  refine ⟨r, fun W sub dom => ?_⟩
  have ok : (F.concert f m row).OK F.c.pin F.deck r W := by
    refine ⟨r0, sub, dom _, F.guard, ?_, ?_⟩
    · filter_upwards [h, fields F.c] with E a b k
      exact ⟨(star F.c).norm_z, b.2.1, fun _ => norm_one.le, fun _ => E.one_mem, a k⟩
    · filter_upwards [cost] with k fee
      change _ * 1 ≤ _
      rw [mul_one]
      exact fee _ (hm k)
  have run := ok.good
  unfold Scan.Concert.play at run
  convert run using 2
  funext x k i j
  exact (mul_one _).symm

lemma safe {f : F.Columns} (h : F.Good f)
    (m : ℕ → ℕ) (row : ∀ k, Y.idx k → ℕ) (hm : ∀ k, m k ≤ F.long k) :
    ∃ r, ∀ x ∈ F.c.points, Safe (F.matrix f m row x) r := by
  obtain ⟨r, c⟩ := F.certify h m row hm
  have ok := c ∅ (Set.empty_subset _) fun _ hx => hx.elim
  refine ⟨r, ?_⟩
  rintro _ ⟨z, ⟨hz, gz⟩, rfl⟩
  refine ⟨ok.blue _ ⟨F.inside hz, gz.2⟩, fun b hb => ?_⟩
  filter_upwards [ok.bound] with k ok i j
  exact (ok _ (F.inside hz) i j).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le (by positivity)))

lemma certify_scene {f : F.Columns} (h : F.Good f) :
    ∃ r : ℝ, ∀ W : Region p, W ⊆ V.dom → (∀ z, pt z ∈ W → V.focus z ∈ F.deck) →
      (V.fountain F.c.pin F.deck r (F.scene f)).Good S W :=
  F.certify h _ _ F.short_le_long

lemma safe_scene {f : F.Columns} (h : F.Good f) :
    ∃ r, ∀ x ∈ F.c.points, Safe (F.scene f x) r :=
  F.safe h _ _ F.short_le_long

lemma safe_wide {f : F.Columns} (h : F.Good f) :
    ∃ r, Safe (F.wide f) r := by
  obtain ⟨r, s⟩ := F.safe h F.long (Y := F.block) (fun k i => (F.allRows k i).val) fun _ => le_rfl
  exact ⟨r, s _ star_mem⟩

def power (j : ℕ) (x : Pt V.P) := (x.z - (star F.c).z)^j

lemma power_control {E} (hz : (star F.c).z ∈ E) (j) :
    Control F.deck 1 E (F.power j) := by
  apply Control.pow
  exact ⟨fun x _ => Ultra.sub x.norm_z (star F.c).norm_z,
    fun _ _ e => E.sub_mem e.1 hz,
    fun _ hr _ => Arena.sub _ hr.1 (Arena.const ..)⟩

def echoes : F.Columns := fun k i =>
  Fin.cases (F.power i.2)
    (Fin.cases (F.c.pin.center (star F.c) (F.short k) i.2.rev)
      (fun j => F.c.pin.outer (star F.c) (F.v j) (F.short k) i.2.rev)) i.1

lemma echoes_good : F.Good F.echoes := by
  filter_upwards [fields F.c, eventually_all.mpr (fun i =>
    stages_over (good_pole (F.vp i)))] with E e pole k
  rintro ⟨i, j⟩
  induction i using Fin.cases with
  | zero => exact (F.power_control e.2.1 _).mono (by rfl) (F.cap_one _)
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      refine (Pin.center_control e.1 e.2 j.rev.isLt).mono (Set.subset_univ _)
        (mul_le_mul_of_nonneg_right ?_ (pow_nonneg F.c.pin.R_pos.le _))
      exact (le_div_iff₀ (r_pos F.c)).mpr (by linarith [F.c.unit])
    | succ i =>
      exact (Pin.outer_control e.1 e.2 F.c.small (pole i) ..).mono
        (fun x hx => hx i) le_rfl

lemma scene_echoes (x : Pt V.P) :
    F.scene F.echoes x = readings F.δ F.c.pin (star F.c) F.v x := by
  funext k i
  funext w
  change Fin (F.short k) at i
  change F.Labels k at w
  obtain ⟨p, j⟩ := w
  induction p using Fin.cases with
  | zero =>
    change F.c.pin.jet _ _ _ (F.power j) i = (1 : Matrix ((jet F.δ).idx k) _ _) i j
    unfold power
    rw [Matrix.one_apply, filler _ _ _ _ _ j.isLt]
    simp only [Fin.val_inj]
  | succ p => induction p using Fin.cases <;> rfl

def fixed (k : ℕ) : Set (F.Labels k) := {i | i.1 = 0}

lemma wide_fixed (k : ℕ) (j) (hj : j ∈ F.fixed k) :
    (F.wide F.echoes k).col j = Pi.single j 1 := by
  obtain ⟨p, j⟩ := j
  change p = 0 at hj
  subst p
  funext i
  change F.c.pin.jet _ _ _ (F.power j) (F.allRows k i) = _
  unfold power
  rw [filler _ _ _ _ _ (j.isLt.trans_le (F.short_le_long _)),
    ← F.low k j]
  simp only [Fin.val_inj, Equiv.apply_eq_iff_eq, Pi.single_apply]

end Film

end Segue

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
