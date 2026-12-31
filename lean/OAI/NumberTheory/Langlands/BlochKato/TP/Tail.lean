module

public import Mathlib.Algebra.Module.LinearMap.End
public import OAI.NumberTheory.Langlands.BlochKato.TP.Staff
import Mathlib.Tactic.Linarith
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.Order.Field.Power

/-!
# Extending a pole lattice by a geometric tail
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open Filter

/-- A partition into countably many unit-weight bins. Compact pieces are
bounded in value and supported on finitely many bins. -/
structure Tail {X : Type} (S : Staff X) where
  fee : Voice S →ₗ[ℝ] ℝ
  mono : Monotone fee
  bin : X → ℕ
  bar : ℕ → Voice S
  region n x : bar n x = if bin x = n then 1 else 0
  one n : fee (bar n) = 1
  bounded (f : Voice S) : ∃ C : ℝ, ∀ x, |f x| ≤ C
  finite (f : Voice S) : ∃ n, ∀ x, n ≤ bin x → f x = 0

namespace Tail

variable {X : Type} {S : Staff X} (t : Tail S)

lemma onto (n : ℕ) : ∃ x, t.bin x = n := by
  by_contra! h
  have e : t.bar n = 0 := Voice.ext fun x ↦ by simp [t.region, h x]
  simpa [e] using t.one n

/-- Cost of bin n. -/
def weight (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)

lemma weight_pos (n : ℕ) : 0 < weight n := pow_pos (by norm_num) _

/-- Default tail function. -/
def roof (x : X) : ℝ := weight (t.bin x)

lemma roof_pos (x) : 0 < t.roof x := weight_pos _

def head : ℕ → Voice S
| 0 => 0
| n+1 => head n + weight n • t.bar n


lemma head_apply (n : ℕ) (x : X) :
    t.head n x = if t.bin x < n then t.roof x else 0 := by
  induction n with
  | zero => simp [head]
  | succ n ih =>
    rcases lt_trichotomy (t.bin x) n with h|h|h
    · simp [head, ih, t.region, h.ne, h, Nat.lt_succ_of_lt h]
    · simp [head, ih, t.region, h, roof]
    · simp [head, ih, t.region, h.ne', h.not_gt, not_lt_of_ge (show n + 1 ≤ _ from h)]

lemma fee_head (n : ℕ) : t.fee (t.head n) = 1 - 2 * weight n := by
  induction n with
  | zero => norm_num [head, weight]
  | succ n ih =>
    rw [head, map_add, map_smul, ih, t.one]
    simp only [weight, pow_succ, smul_eq_mul]
    linarith

/-- Tail coefficient, certified by a compact remainder. -/
def Has (f : X → ℝ) (d : ℝ) : Prop :=
  S.test (f - d • t.roof)

variable {t} {f g : X → ℝ} {d e : ℝ}

lemma has_zero_iff : t.Has f 0 ↔ S.test f := by simp [Has]

lemma Has.add (h : t.Has f d) (k : t.Has g e) : t.Has (f + g) (d + e) := by
  rw [Has, add_smul, add_sub_add_comm]
  exact S.add h k

lemma Has.smul (h : t.Has f d) (c : ℝ) : t.Has (c • f) (c * d) := by
  rw [Has, mul_smul, ← smul_sub]
  exact S.smul c h

lemma Has.agree (h : t.Has f d) :
    ∀ᶠ n in atTop, ∀ x, n ≤ t.bin x → f x = d * t.roof x := by
  obtain ⟨n, hn⟩ := t.finite ⟨_, h⟩
  exact eventually_atTop.mpr ⟨n, fun _ a x b ↦ sub_eq_zero.mp (hn x (a.trans b))⟩

lemma Has.le (h : t.Has f d) (k : t.Has g e) (p : f ≤ g) : d ≤ e := by
  obtain ⟨n, hn, hm⟩ := (h.agree.and k.agree).exists
  obtain ⟨x, rfl⟩ := t.onto n
  apply le_of_mul_le_mul_right _ (t.roof_pos x)
  simpa only [hn x le_rfl, hm x le_rfl] using p x

lemma Has.unique (h : t.Has f d) (k : t.Has f e) : d = e :=
  le_antisymm (h.le k le_rfl) (k.le h le_rfl)

private def crop (t : Tail S) (n : ℕ) (f : X → ℝ) (x : X) :=
  if t.bin x < n then f x else 0

private lemma has_iff {n} (a : ∀ x, n ≤ t.bin x → f x = d * t.roof x) :
    t.Has f d ↔ S.test (crop t n f) := by
  have h : f - d • t.roof = crop t n f - d • (t.head n).toFun := by
    ext x
    simp only [Pi.sub_apply, Pi.smul_apply, crop, head_apply, smul_eq_mul]
    split
    · rfl
    · rename_i b
      rw [a x (not_lt.mp b), sub_self, mul_zero, sub_self]
  rw [Has, h]
  have hd := S.smul d (t.head n).valid
  exact ⟨fun hp ↦ by simpa using S.add hp hd, fun hp ↦ Staff.sub hp hd⟩

lemma Has.sup (h : t.Has f d) (k : t.Has g e) : t.Has (f ⊔ g) (d ⊔ e) := by
  obtain ⟨n, hn, hm⟩ := (h.agree.and k.agree).exists
  rw [has_iff hn] at h
  rw [has_iff hm] at k
  rw [has_iff (n := n)]
  · have p : crop t n (f ⊔ g) = crop t n f ⊔ crop t n g := by
      ext x; by_cases a : t.bin x < n <;> simp [crop, a]
    rw [p]
    exact S.sup h k
  · intro x a
    change max (f x) (g x) = max d e * t.roof x
    rw [hn x a, hm x a, max_mul_of_nonneg _ _ (t.roof_pos _).le]

variable (t)

/-- Vector lattice adjoining scalar multiples of one tail. -/
def staff : Staff X where
  test f := ∃ d, t.Has f d
  zero := ⟨0, has_zero_iff.mpr S.zero⟩
  add := by rintro _ _ ⟨_, hf⟩ ⟨_, hg⟩; exact ⟨_, hf.add hg⟩
  smul := by rintro c _ ⟨_, h⟩; exact ⟨_, h.smul c⟩
  sup := by rintro _ _ ⟨_, hf⟩ ⟨_, hg⟩; exact ⟨_, hf.sup hg⟩

abbrev Large := Voice t.staff

/-- Inclusion of compact pieces. -/
def large : Voice S →ₗ[ℝ] t.Large where
  toFun f := ⟨f, show ∃ d, t.Has f d from ⟨0, has_zero_iff.mpr f.valid⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma large_apply (f : Voice S) (x) : t.large f x = f x := rfl

lemma has_coeff (p : t.Large) : ∃ d, t.Has p d := p.valid

/-- Tail coefficient. -/
def coeff : t.Large →ₗ[ℝ] ℝ where
  toFun f := (t.has_coeff f).choose
  map_add' f g := (t.has_coeff (f+g)).choose_spec.unique
    ((t.has_coeff f).choose_spec.add (t.has_coeff g).choose_spec)
  map_smul' c f := (t.has_coeff (c • f)).choose_spec.unique
    ((t.has_coeff f).choose_spec.smul c)

lemma has (p : t.Large) : t.Has p (t.coeff p) := (t.has_coeff p).choose_spec

@[simp] lemma coeff_large (f : Voice S) : t.coeff (t.large f) = 0 :=
  (t.has (t.large f)).unique (has_zero_iff.mpr f.valid)

lemma coeff_mono : Monotone t.coeff :=
  fun f g ↦ (t.has f).le (t.has g)

lemma coeff_sup (p q : t.Large) : t.coeff (p ⊔ q) = t.coeff p ⊔ t.coeff q :=
  (t.has _).unique ((t.has p).sup (t.has q))

lemma has_one : t.Has t.roof 1 := by simp [Has, S.zero]

def unit : t.Large := ⟨t.roof, show ∃ d, t.Has t.roof d from ⟨1, t.has_one⟩⟩

@[simp] lemma coeff_unit : t.coeff t.unit = 1 := (t.has _).unique t.has_one

lemma unit_pos (x : X) : 0 < t.unit x := t.roof_pos x

def body : t.Large →ₗ[ℝ] Voice S where
  toFun p := ⟨_, t.has p⟩
  map_add' p q := Voice.coe_injective (by
    simp only [map_add, add_smul, Voice.coe_add]
    exact add_sub_add_comm ..)
  map_smul' c p := Voice.coe_injective (by
    simp [Voice.coe_smul, smul_sub, mul_smul])

lemma body_apply (p : t.Large) (x : X) :
    t.body p x = p x - t.coeff p * t.roof x := rfl

@[simp] lemma body_large (f : Voice S) : t.body (t.large f) = f :=
  Voice.ext fun _ ↦ by simp [body_apply]

@[simp] lemma body_unit : t.body t.unit = 0 :=
  Voice.ext fun _ ↦ by rw [body_apply, coeff_unit, one_mul]; exact sub_self _

def width : t.Large →ₗ[ℝ] ℝ :=
  t.fee.comp t.body + t.coeff

lemma width_eq (p : t.Large) :
    t.width p = t.fee (t.body p) + t.coeff p := rfl

@[simp] lemma width_large (f : Voice S) : t.width (t.large f) = t.fee f := by simp [width_eq]

@[simp] lemma width_unit : t.width t.unit = 1 := by simp [width_eq]

/-- Compressed tail, shifting leftover mass into bin `n`. -/
def lamp (n : ℕ) : Voice S := t.head n + (2 * weight n) • t.bar n

lemma fee_lamp (n) : t.fee (t.lamp n) = 1 := by
  simp [lamp, fee_head, t.one]

lemma lamp_nn (n) (x) : 0 ≤ t.lamp n x := by
  simp only [lamp, Voice.add_apply, Voice.smul_apply, head_apply, t.region]
  exact add_nonneg (by split; exact (t.roof_pos x).le; exact le_rfl)
    (mul_nonneg (mul_nonneg (by norm_num) (weight_pos _).le) (by split <;> norm_num))

lemma lamp_head (n) (x) (h : t.bin x < n) : t.lamp n x = t.roof x := by
  simp [lamp, head_apply, t.region, h, h.ne]

def trunc (n : ℕ) : t.Large →ₗ[ℝ] Voice S :=
  t.body + t.coeff.smulRight (t.lamp n)

lemma trunc_eq (n : ℕ) (f : t.Large) :
    t.trunc n f = t.body f + t.coeff f • t.lamp n := rfl

@[simp] lemma fee_trunc (n) (f : t.Large) : t.fee (t.trunc n f) = t.width f := by
  simp [trunc_eq, fee_lamp, width_eq]

@[simp] lemma trunc_large (n : ℕ) (f : Voice S) : t.trunc n (t.large f) = f := by
  simp [trunc_eq]

lemma eventually_trunc_eq (p : t.Large) :
    ∀ᶠ n in atTop, ∀ x,
      t.trunc n p x = if t.bin x < n then p x else t.coeff p * t.lamp n x := by
  filter_upwards [(t.has p).agree] with n hn x
  simp only [trunc_eq, Voice.add_apply, Voice.smul_apply, body_apply]
  split
  · rename_i h; rw [lamp_head _ _ _ h, sub_add_cancel]
  · rename_i h; rw [hn x (not_lt.mp h), sub_self, zero_add]

lemma eventually_trunc_sup (p q : t.Large) :
    ∀ᶠ n in atTop, t.trunc n (p ⊔ q) = t.trunc n p ⊔ t.trunc n q := by
  filter_upwards [t.eventually_trunc_eq (p ⊔ q),
    t.eventually_trunc_eq p, t.eventually_trunc_eq q] with n h hp hq
  ext x
  rw [Voice.sup_apply, h x, hp x, hq x, coeff_sup]
  split
  · rfl
  · exact max_mul_of_nonneg _ _ (t.lamp_nn n x)

lemma width_mono : Monotone t.width := by
  intro p q hp
  obtain ⟨n, hn⟩ := (t.eventually_trunc_sup p q).exists
  rw [sup_eq_right.mpr hp] at hn
  simpa using t.mono (sup_eq_right.mp hn.symm)

lemma bound_large (f : Voice S) :
    ∃ c : ℝ, t.large f ≤ c • t.unit := by
  obtain ⟨n, hn⟩ := t.finite f
  obtain ⟨M, hM⟩ := t.bounded f
  let c := |M| / weight n
  have hc : 0 ≤ c := div_nonneg (abs_nonneg _) (weight_pos _).le
  refine ⟨c, fun x ↦ ?_⟩
  change f x ≤ c * weight (t.bin x)
  rcases lt_or_ge (t.bin x) n with h|h
  · have h₁ : weight n ≤ weight (t.bin x) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc
      f x ≤ |M| := (le_abs_self _).trans ((hM x).trans (le_abs_self _))
      _ = c * weight n := (div_mul_cancel₀ _ (weight_pos _).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hc
  · rw [hn x h]; exact mul_nonneg hc (weight_pos _).le

lemma large_body (p : t.Large) :
    t.large (t.body p) = p - t.coeff p • t.unit := rfl

lemma bound (p : t.Large) :
    ∃ c : ℝ, p ≤ c • t.unit := by
  obtain ⟨c, hc⟩ := t.bound_large (t.body p)
  rw [large_body, sub_le_iff_le_add] at hc
  exact ⟨c + t.coeff p, by rwa [add_smul]⟩

end Tail
end OAI.NumberTheory.Langlands.BlochKato.TP
