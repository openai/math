module

public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper
public import OAI.Analysis.AsymptoticField.Growth
public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.NI

/-!
# Growth on the ultrapower

`x.col` is the projection (for `x.Moderate`).
`x.Slow` means its projection exists and has norm ≤ 1.
`n.up` is the internal cast of an integer.

For nearly-internal functions valued in the ultrapower, see `ni_hyper`
at the end of this file.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Hyperfinite.Hyper

theorem seq_mk {α : Type} (x : RepresentativeSequence α) : Ev i, (mk x).seq i = x i :=
  mk_eq.mp (mk_seq _)

theorem seq_mk_symm {α : Type} {x : RepresentativeSequence α} : Ev i, x i = (mk x).seq i :=
  mk_eq.mp (mk_seq _).symm

variable [Scale]

section

variable {E F : Type} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

theorem slow_mk {x : RepresentativeSequence E} : (mk x).Slow ↔ x ≼ 1 :=
  ⟨fun h => Growth.congr h (seq_mk x), fun h => h.congr seq_mk_symm⟩

theorem moderate_mk {u : RepresentativeSequence E} : (mk u).Moderate ↔ PolyGrowth u :=
  ⟨fun h => PolyGrowth.congr h (seq_mk _), fun h => h.congr seq_mk_symm⟩

def hnorm (x : Hyper E) : Hyper ℝ := ⌜‖↧x‖⌝

omit [Scale] in
@[simp] theorem hnorm_real (x : Hyper ℝ) : hnorm x = |x| := by
  -- workaround transfer lattice ops
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h]
    transfer i [h]
    exact abs_of_nonpos h
  · rw [abs_of_nonneg h]
    transfer i [h]
    exact abs_of_nonneg h

omit [Scale] in
section
private theorem hnorm_le {x : Hyper E} {y : Hyper F} (h : x.hnorm ≤ y.hnorm) :
    Ev i, ‖x.seq i‖ ≤ ‖y.seq i‖ := by
  transfer i [h]
  exact h

private theorem hnorm_mono {x y : Hyper ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    x.hnorm ≤ y.hnorm := by
  simpa only [hnorm_real, abs_of_nonneg hx, abs_of_nonneg (hx.trans h)] using h
end

section
variable {x : Hyper E} {y : Hyper F}

theorem Slow.of_hnorm_le (h : y.Slow)
    (hxy : x.hnorm ≤ y.hnorm) : x.Slow :=
  Growth.mono h (hnorm_le hxy)

theorem Slow.of_abs_le {x y : Hyper ℝ} (h : y.Slow) (hxy : |x| ≤ |y|) : x.Slow :=
  h.of_hnorm_le (by simpa using hxy)

theorem Slow.of_le {x y : Hyper ℝ} (h : y.Slow) (hx : 0 ≤ x) (hxy : x ≤ y) : x.Slow :=
  h.of_hnorm_le (hnorm_mono hx hxy)

theorem Moderate.of_hnorm_le (h : y.Moderate)
    (hxy : x.hnorm ≤ y.hnorm) : x.Moderate :=
  PolyGrowth.mono h (hnorm_le hxy)

theorem Moderate.of_abs_le {x y : Hyper ℝ} (h : y.Moderate) (hxy : |x| ≤ |y|) : x.Moderate :=
  h.of_hnorm_le (by simpa using hxy)

theorem Moderate.of_le {x y : Hyper ℝ} (h : y.Moderate) (hx : 0 ≤ x) (hxy : x ≤ y) : x.Moderate :=
  h.of_hnorm_le (hnorm_mono hx hxy)

end

/-! ## Projection -/

variable {x y : Hyper E} {a b : Col E}

theorem Slow.moderate (hx : x.Slow) : x.Moderate := by
  apply Growth.polyGrowth (a := 0)
  rw [scalePower_zero]; exact hx

theorem projectsTo_mk {x : RepresentativeSequence E} : (mk x).ProjectsTo a ↔ Represents x a :=
  ⟨fun h => Represents.dc_congr h (seq_mk x), fun h => h.dc_congr seq_mk_symm⟩

theorem exists_projectsTo (a : Col E) : ∃ x, ProjectsTo x a := by
  obtain ⟨x, h⟩ := exists_represents a
  exact ⟨mk x, projectsTo_mk.mpr h⟩

theorem Moderate.represents (hx : x.Moderate) : x.ProjectsTo x.col :=
  DCol.represents_lift hx

theorem Moderate.rep (h : x.Moderate) : Represents x.seq x.col := h.represents

theorem ProjectsTo.moderate (h : x.ProjectsTo a) : x.Moderate := Represents.dc_poly h

theorem ProjectsTo.col (h : x.ProjectsTo a) : x.col = a := h.moderate.rep.eq h

theorem ProjectsTo.slow_iff (h : x.ProjectsTo a) : x.Slow ↔ ‖a‖ ≤ 1 := by
  rw [← Real.exp_zero, Represents.dc_norm h, scalePower_zero]
  rfl

theorem Slow.norm_le (hx : x.Slow) : ‖x.col‖ ≤ 1 :=
  hx.moderate.represents.slow_iff.mp hx

alias Slow.norm_col := Slow.norm_le

theorem projectsTo_std (x : E) : (std x).ProjectsTo (fixed x) :=
  projectsTo_mk.mpr (represents_fixed x)

theorem slow_std (x : E) : (std x).Slow := slow_mk.mpr (Growth.const x)

theorem moderate_std (c : E) : (std c).Moderate :=
  (slow_std c).moderate

@[simp] theorem col_std (x : E) : (std x).col = fixed x := (projectsTo_std x).col

theorem slow_zero : Slow (0 : Hyper E) := slow_std (0 : E)
@[simp] theorem col_zero : (0 : Hyper E).col = 0 := (col_std 0).trans fixed_zero

/-! ## Operations -/

theorem ProjectsTo.neg (hx : x.ProjectsTo a) :
    (-x).ProjectsTo (-a) := by
  rw [← x.mk_seq]
  exact projectsTo_mk.mpr (Represents.dc_neg hx)

theorem Moderate.neg (hx : x.Moderate) : (-x).Moderate :=
  (hx.represents.neg).moderate

theorem Moderate.col_neg (hx : x.Moderate) :
    (-x).col = -x.col :=
  (hx.represents.neg).col

theorem Slow.neg (hx : x.Slow) : (-x).Slow := by
  rw [← x.mk_seq]
  exact slow_mk.mpr (Growth.neg hx)

theorem ProjectsTo.add (hx : x.ProjectsTo a) (hy : y.ProjectsTo b) :
    (x + y).ProjectsTo (a + b) := by
  rw [← x.mk_seq, ← y.mk_seq]
  exact projectsTo_mk.mpr (Represents.dc_add hx hy)

theorem Moderate.add (hx : x.Moderate) (hy : y.Moderate) : (x + y).Moderate :=
  (hx.represents.add hy.represents).moderate

theorem Moderate.col_add (hx : x.Moderate) (hy : y.Moderate) :
    (x + y).col = x.col + y.col :=
  (hx.represents.add hy.represents).col

theorem Slow.add (hx : x.Slow) (hy : y.Slow) : (x + y).Slow := by
  rw [← x.mk_seq, ← y.mk_seq]
  exact slow_mk.mpr (Growth.add hx hy)

theorem ProjectsTo.sub (hx : x.ProjectsTo a) (hy : y.ProjectsTo b) :
    (x - y).ProjectsTo (a - b) := by
  rw [← x.mk_seq, ← y.mk_seq]
  exact projectsTo_mk.mpr (Represents.dc_sub hx hy)

theorem Moderate.sub (hx : x.Moderate) (hy : y.Moderate) : (x - y).Moderate :=
  (hx.represents.sub hy.represents).moderate

theorem Moderate.col_sub (hx : x.Moderate) (hy : y.Moderate) :
    (x - y).col = x.col - y.col :=
  (hx.represents.sub hy.represents).col

theorem Slow.sub (hx : x.Slow) (hy : y.Slow) : (x - y).Slow := by
  rw [← x.mk_seq, ← y.mk_seq]
  exact slow_mk.mpr (Growth.sub hx hy)

end

section

variable {K : Type} [RCLike K] {x y : Hyper K} {a b : Col K}

theorem slow_one : Slow (1 : Hyper K) := slow_std (1 : K)
@[simp] theorem col_one : (1 : Hyper K).col = 1 := (col_std 1).trans fixed_one

theorem ProjectsTo.mul (hx : x.ProjectsTo a) (hy : y.ProjectsTo b) :
    (x * y).ProjectsTo (a * b) := by
  rw [← x.mk_seq, ← y.mk_seq]
  exact projectsTo_mk.mpr (Represents.mul hx hy)

theorem Moderate.mul (hx : x.Moderate) (hy : y.Moderate) : (x * y).Moderate :=
  (hx.represents.mul hy.represents).moderate

theorem Moderate.col_mul (hx : x.Moderate) (hy : y.Moderate) :
    (x * y).col = x.col * y.col :=
  (hx.represents.mul hy.represents).col

theorem Slow.mul (hx : x.Slow) (hy : y.Slow) : (x * y).Slow := by
  rw [← x.mk_seq, ← y.mk_seq]
  exact slow_mk.mpr (by simpa only [one_mul] using! Growth.mul hx hy)

theorem ProjectsTo.inv (hx : x.ProjectsTo a) (h : a ≠ 0) : (x⁻¹).ProjectsTo (a⁻¹) := by
  rw [← x.mk_seq]
  exact projectsTo_mk.mpr (Represents.inv hx h)

theorem ProjectsTo.pow (hx : x.ProjectsTo a) (n : ℕ) : (x ^ n).ProjectsTo (a ^ n) := by
  induction n with
  | zero => simpa using! projectsTo_mk.mpr (Represents.one (𝕜 := K))
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hx

theorem Slow.pow (hx : x.Slow) (n : ℕ) : (x ^ n).Slow := by
  induction n with
  | zero => simpa using (slow_one (K := K))
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem Moderate.inv (hx : x.Moderate) (h : x.col ≠ 0) : (x⁻¹).Moderate :=
  (hx.represents.inv h).moderate

theorem Moderate.col_inv (hx : x.Moderate) (h : x.col ≠ 0) : (x⁻¹).col = x.col⁻¹ :=
  (hx.represents.inv h).col

theorem Slow.inv (hx : x.Slow) (h : 1 ≤ ‖x.col‖) : (x⁻¹).Slow := by
  have hpos := zero_lt_one.trans_le h
  rw [(hx.moderate.represents.inv (norm_pos_iff.mp hpos)).slow_iff, norm_inv]
  exact inv_le_one_of_one_le₀ h

theorem Moderate.pow (hx : x.Moderate) (n : ℕ) : (x ^ n).Moderate :=
  (hx.represents.pow n).moderate

theorem Moderate.col_pow (hx : x.Moderate) (n : ℕ) : (x ^ n).col = x.col ^ n :=
  (hx.represents.pow n).col

end

section

variable {x y : Hyper ℝ} {a b : 𝓡}

theorem ProjectsTo.le (hx : x.ProjectsTo a) (hy : y.ProjectsTo b) (h : x ≤ y) : a ≤ b :=
  Represents.le hx hy (by transfer i [h]; exact h)

theorem ProjectsTo.lt (hx : x.ProjectsTo a) (hy : y.ProjectsTo b) (h : a < b) : x < y :=
  lt_of_not_ge fun h' => h.not_ge (hy.le hx h')

theorem Moderate.col_le (hx : x.Moderate) (hy : y.Moderate) (h : x ≤ y) : x.col ≤ y.col :=
  hx.represents.le hy.represents h

theorem Moderate.col_nonneg (hx : x.Moderate) (h : 0 ≤ x) : 0 ≤ x.col := by
  simpa using slow_zero.moderate.col_le hx h

theorem ProjectsTo.abs (hx : x.ProjectsTo a) : ProjectsTo |x| |a| := by
  rw [← hnorm_real, show hnorm x = mk (fun i => |x.seq i|) by transfer i; rfl]
  exact projectsTo_mk.mpr (Represents.abs hx)

theorem Moderate.abs (hx : x.Moderate) : Moderate |x| := hx.represents.abs.moderate

theorem Slow.abs (hx : x.Slow) : Slow |x| := hx.of_abs_le (by simp)

theorem Moderate.col_abs (hx : x.Moderate) : col |x| = |x.col| := hx.represents.abs.col

end

/-- Bounded standard powers imply slow growth. -/
theorem slow_of_all_pow_le {x y : Hyper ℝ} (hx : 0 ≤ x) (hy : y.Moderate)
    (h : ∀ k : ℕ, x ^ k ≤ y) : x.Slow := by
  have hm := hy.of_le hx (by simpa using h 1)
  apply hm.represents.slow_iff.mpr
  by_contra! ha
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖y.col‖ ha
  have ht := (hm.represents.pow k).le hy.represents (h k)
  exact (norm_mono (pow_nonneg (hm.col_nonneg hx) _) ht).not_gt (by rwa [norm_pow])

/-! ## Hypernaturals -/

section

variable {n m : Hyper ℕ}

omit [Scale] in
section

@[simp] theorem up_zero : up 0 = 0 := by transfer i; simp
@[simp] theorem up_one : up 1 = 1 := by transfer i; simp
theorem up_std (n : ℕ) : (std n).up = std (n : ℝ) := by transfer i; rfl
theorem up_nonneg (n : Hyper ℕ) : 0 ≤ up n := by transfer i; positivity
theorem up_add (m n : Hyper ℕ) : (m + n).up = m.up + n.up := by transfer i; simp
theorem up_sub (h : m ≤ n) : up (n - m) = n.up - m.up := by
  transfer i [h]
  exact Nat.cast_sub h
theorem up_mul (n m : Hyper ℕ) : (n * m).up = n.up * m.up := by transfer i; simp
theorem up_pow (n : Hyper ℕ) (k : ℕ) : (n ^ k).up = n.up ^ k := by
  transfer i
  simp

@[simp] theorem up_le : n.up ≤ m.up ↔ n ≤ m := by transfer i; simp
@[simp] theorem up_lt : n.up < m.up ↔ n < m := by transfer i; simp

theorem Big.mono (h : m.Big) (l : m ≤ n) : n.Big := fun k => (h k).trans l

theorem Big.gt (h : n.Big) (k : ℕ) : std k < n :=
  (lt_hsucc _).trans_le (h (k + 1))

theorem Big.pos (h : n.Big) : 0 < n := h.gt 0

theorem std_of_le_std {k : ℕ} (h : n ≤ std k) : ∃ j, n = std j := by
  induction k with
  | zero =>
    exact ⟨0, h.antisymm zero_le⟩
  | succ k ih =>
    rcases h.eq_or_lt with h | h
    · exact ⟨_, h⟩
    · exact ih (lt_hsucc_iff.mp h)

theorem big_or_std (n : Hyper ℕ) : n.Big ∨ ∃ k, n = std k := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  unfold Big at h
  obtain ⟨k, hk⟩ := not_forall.mp h
  exact std_of_le_std (le_of_not_ge hk)

/-- The hypernatural is finite (i.e., standard). -/
def FiniteN (n : Hyper ℕ) : Prop := ∃ k, n = std k

theorem FiniteN.mono (h : n.FiniteN) (l : m ≤ n) : m.FiniteN := by
  obtain ⟨_, rfl⟩ := h; exact std_of_le_std l

theorem FiniteN.le (h : m.FiniteN) (b : n.Big) : m ≤ n := by
  obtain ⟨_, rfl⟩ := h; exact b _

theorem finiteN_zero : FiniteN 0 := ⟨0, rfl⟩
theorem finiteN_one : FiniteN 1 := ⟨1, rfl⟩
theorem finiteN_two : FiniteN 2 := ⟨2, rfl⟩

theorem FiniteN.add (h : m.FiniteN) (g : n.FiniteN) : (m + n).FiniteN := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := g
  exact ⟨a + b, rfl⟩

theorem FiniteN.mul (h : m.FiniteN) (g : n.FiniteN) : (m * n).FiniteN := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := g
  exact ⟨a * b, rfl⟩

theorem FiniteN.ipow (h : m.FiniteN) (g : n.FiniteN) : (m.ipow n).FiniteN := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := g
  exact ⟨a ^ b, rfl⟩

@[elab_as_elim]
theorem FiniteN.induction {P : Hyper ℕ → Prop} (hn : n.FiniteN)
    (base : P 0) (step : ∀ i < n, P i → P (i + 1)) : P n := by
  obtain ⟨k, rfl⟩ := hn
  induction k with
  | zero => exact base
  | succ k ih =>
    have l : std k < std (k + 1) := lt_hsucc _
    exact step _ l (ih fun i h => step i (h.trans l))

end

@[simp] theorem colNat_std (k : ℕ) : colNat (std k) = k := by simp [colNat, up_std]
@[simp] theorem colNat_zero : colNat 0 = 0 := by simp [colNat]
@[simp] theorem colNat_one : colNat 1 = 1 := by simp [colNat]

theorem Small.slow (h : n.Small) : n.up.Slow := h
theorem Poly.moderate (h : n.Poly) : n.up.Moderate := h

theorem Small.poly (hn : n.Small) : n.Poly :=
  Slow.moderate hn

theorem Poly.represents (hn : n.Poly) : n.up.ProjectsTo n.colNat :=
  Moderate.represents hn

theorem small_std (k : ℕ) : Small (std k) := by rw [Small, up_std]; exact slow_std _
theorem small_zero : Small 0 := small_std 0
theorem small_one : Small 1 := small_std 1

theorem FiniteN.small (h : n.FiniteN) : n.Small := by
  obtain ⟨_, rfl⟩ := h; exact small_std _

theorem Small.mono (h : n.Small) (l : m ≤ n) : m.Small :=
  h.slow.of_le m.up_nonneg (up_le.mpr l)

theorem Small.add (hn : n.Small) (hm : m.Small) : (n + m).Small := by
  rw [Small, up_add]
  exact hn.slow.add hm

theorem Small.mul (hn : n.Small) (hm : m.Small) : (n * m).Small := by
  rw [Small, up_mul]
  exact hn.slow.mul hm

theorem Small.sub (h : n.Small) (m : Hyper ℕ) : Small (n - m) :=
  h.mono (by transfer i; exact Nat.sub_le ..)

theorem Small.pow (h : n.Small) (k : ℕ) : (n ^ k).Small := by
  rw [Small, up_pow]
  exact h.slow.pow k

theorem poly_std (n : ℕ) : (std n).Poly := (small_std n).poly
theorem poly_zero : (0 : Hyper ℕ).Poly := poly_std 0
theorem poly_one : (1 : Hyper ℕ).Poly := poly_std 1

theorem Poly.mono (h : n.Poly) (l : m ≤ n) : m.Poly :=
  h.moderate.of_le m.up_nonneg (up_le.mpr l)

theorem Poly.add (hn : n.Poly) (hm : m.Poly) : (n + m).Poly := by
  rw [Poly, up_add]
  exact hn.moderate.add hm

theorem Poly.succ (hn : n.Poly) : (n + 1).Poly := hn.add poly_one

theorem Poly.mul (hn : n.Poly) (hm : m.Poly) : (n * m).Poly := by
  rw [Poly, up_mul]
  exact hn.moderate.mul hm

theorem Poly.sub (h : n.Poly) (m : Hyper ℕ) : Poly (n - m) :=
  h.mono (by transfer i; exact Nat.sub_le ..)

theorem Poly.pow (h : n.Poly) (k : ℕ) : (n ^ k).Poly := by
  rw [Poly, up_pow]
  exact h.moderate.pow k

theorem Poly.colNat_nonneg (h : n.Poly) : 0 ≤ n.colNat :=
  h.moderate.col_nonneg n.up_nonneg

theorem Poly.colNat_add (hn : n.Poly) (hm : m.Poly) :
    (n + m).colNat = n.colNat + m.colNat := by
  rw [colNat, up_add]
  exact hn.moderate.col_add hm

theorem Poly.colNat_mul (hn : n.Poly) (hm : m.Poly) :
    (n * m).colNat = n.colNat * m.colNat := by
  rw [colNat, up_mul]
  exact hn.moderate.col_mul hm

theorem Poly.colNat_mono (hn : n.Poly) (h : m ≤ n) : m.colNat ≤ n.colNat :=
  (hn.mono h).moderate.col_le hn (up_le.mpr h)

theorem Poly.represents_colNat (hn : n.Poly) {u : RepresentativeSequence ℕ} (hu : Represents u n) :
    Represents (fun i => (u i : ℝ)) n.colNat := by
  cases hu
  exact projectsTo_mk.mp hn.represents

theorem Poly.colNat_succ (hn : n.Poly) : (n + 1).colNat = n.colNat + 1 := by
  rw [hn.colNat_add poly_one, colNat_one]

theorem Poly.colNat_strictMono (hn : n.Poly) (h : m < n) : m.colNat < n.colNat := by
  apply lt_of_lt_of_le _ (hn.colNat_mono (hsucc_le h))
  rw [(hn.mono h.le).colNat_succ]
  exact lt_add_one _

theorem Poly.colNat_pos (hn : n.Poly) (h : 0 < n) : 0 < n.colNat := by
  simpa using hn.colNat_strictMono h

theorem Poly.colNat_inj (hn : n.Poly) (hm : m.Poly) :
    n.colNat = m.colNat ↔ n = m := by
  constructor
  · contrapose!
    intro h
    rcases h.lt_or_gt with h | h
    · exact (hm.colNat_strictMono h).ne
    · exact (hn.colNat_strictMono h).ne'
  · rintro rfl; rfl

theorem Small.norm_le (hn : n.Small) : ‖n.colNat‖ ≤ 1 :=
  Slow.norm_le hn

alias Small.norm_colNat_le := Small.norm_le

theorem Poly.one_le_norm_colNat (h : n.Poly) (p : 0 < n) : 1 ≤ ‖n.colNat‖ := by
  have := h.colNat_mono (pos_one_le p)
  rw [colNat_one] at this
  simpa using norm_mono zero_le_one this

theorem Small.norm_colNat (h : n.Small) (p : 0 < n) : ‖n.colNat‖ = 1 :=
  h.norm_colNat_le.antisymm (h.poly.one_le_norm_colNat p)

end

end Hyperfinite.Hyper

/-! ## Nearly-internal families -/

namespace Hyperfinite
open Hyper Set
open Filter (Germ)

theorem Model.Germ.hyper {α : Type} : Model.Germ (Hyper α) :=
  fun _ _ _ hx h => (Hyper.mk_eq.mpr h).symm.trans hx

namespace NearlyInternalOn

variable {α β γ X : Type} {X₀ : ℕ → Type} [Model X X₀]

/-! Comparisons give nearly-internal predicates; see `NearlyInternalOn.ni_ite`. -/

section

variable {s : Set X} {f g : X → Hyper α}

private theorem cut {p : Hyper α → Hyper α → Prop}
    (hf : NearlyInternalOn f s) (hg : NearlyInternalOn g s)
    (P : α → α → Prop)
    (h : ∀ u v, p (mk u) (mk v) ↔ (Ev i, P (u i) (v i))) :
    NearlyInternalOn (fun x => p (f x) (g x)) s := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine ⟨fun i x => P (F i x) (G i x), fun _ _ hx r => represents_prop_iff.mpr ?_⟩
  dsimp only
  rw [← show mk _ = f _ from hF hx r, ← show mk _ = g _ from hG hx r]
  exact h ..

theorem cut_eq (hf : NearlyInternalOn f s) (hg : NearlyInternalOn g s) :
    NearlyInternalOn (fun x => f x = g x) s :=
  cut hf hg (· = ·) (fun _ _ => mk_eq)

theorem cut_lt [Preorder α] (hf : NearlyInternalOn f s) (hg : NearlyInternalOn g s) :
    NearlyInternalOn (fun x => f x < g x) s :=
  cut hf hg (· < ·) (fun _ _ => Germ.coe_lt)

theorem cut_le [LE α] (hf : NearlyInternalOn f s) (hg : NearlyInternalOn g s) :
    NearlyInternalOn (fun x => f x ≤ g x) s :=
  cut hf hg (· ≤ ·) (fun _ _ => Iff.rfl)

end

variable {S : Set X}
variable {f : X → Hyper α} {g : X → Hyper β}

theorem hgmap (φ : α → β) (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => Germ.map φ (f x) : X → Hyper β) S := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨fun i x => φ (F i x), fun _ _ hx h => Transfer.term_map _ _ _ (hF hx h)⟩

theorem hgmap₂ (φ : α → β → γ) (hf : NearlyInternalOn f S) (hg : NearlyInternalOn g S) :
    NearlyInternalOn (fun x => Germ.map₂ φ (f x) (g x) : X → Hyper γ) S := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨fun i x => φ (F i x) (G i x),
    fun _ _ hx h => Transfer.term_map₂ _ _ _ _ _ (hF hx h) (hG hx h)⟩

variable {u : X → Hyper (α → β)}

@[fun_prop] theorem happ (hu : NearlyInternalOn u S) (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => (u x) (f x)) S :=
  hgmap₂ (fun (f : α → β) x => f x) hu hf

@[fun_prop] theorem splice (hf : NearlyInternalOn f S) (hu : NearlyInternalOn u S) :
    NearlyInternalOn (fun x => (f x).splice (u x)) S :=
  NearlyInternalOn.happ hu hf

/-- On any subset of the hyper-objects, nearly-internal families of
hyper-objects are exactly restrictions of internal maps. -/
theorem hyper_extension {p : Hyper α → Hyper β} {s : Set (Hyper α)} (h : NearlyInternalOn p s) :
    ∃ P : Hyper (α → β), EqOn P p s := by
  obtain ⟨F, hF⟩ := h
  refine ⟨mk F, fun x hx => ?_⟩
  conv_lhs => rw [← x.mk_seq]
  exact hF hx x.mk_seq

variable [Scale]

@[fun_prop] theorem hcol {E : Type} [SeminormedAddCommGroup E]
    {f : X → Hyper E} (hf : NearlyInternalOn f S) (hm : ∀ x ∈ S, (f x).Moderate) :
    NearlyInternalOn (fun x => (f x).col) S := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨F, fun _ _ hx h => projectsTo_mk.mp (by
    rw [show Hyper.mk _ = f _ from hF hx h]
    exact (hm _ hx).represents)⟩

@[fun_prop] theorem colNat {f : X → Hyper ℕ} (hf : NearlyInternalOn f S) (hm : ∀ x ∈ S, (f x).Poly) :
    NearlyInternalOn (fun x => (f x).colNat) S := by
  exact NearlyInternalOn.hcol (NearlyInternalOn.splice hf
    (NearlyInternalOn.const (std (fun n : ℕ => (n : ℝ))))) hm

/-- Representing a function on a set of hyper-objects. -/
theorem representing {E : Type} [SeminormedAddCommGroup E]
    {s : Set (Hyper α)} {f : Hyper α → Col E} (hf : NearlyInternalOn f s) :
    ∃ F : Hyper (α → E), ∀ x ∈ s, (F x).ProjectsTo (f x) := by
  obtain ⟨F, hF⟩ := hf
  refine ⟨mk F, fun x hx => ?_⟩
  conv_lhs => rw [← x.mk_seq]
  exact projectsTo_mk.mpr (hF hx x.mk_seq)

end NearlyInternalOn
end Hyperfinite
end

public meta section
namespace Hyperfinite.Hyper.NITactic
open Lean Meta Elab Tactic Filter

/- Recursion on internal operations (which are built from `Germ.map`
and `map₂`). -/

inductive Step where
| const (u : Expr)
| id
| unary (β φ u : Expr)
| binary (β γ φ u v : Expr)
| leaf

def step (X f : Expr) : MetaM Step :=
  withLocalDeclD `x X fun x => do
    let dep (e : Expr) := e.containsFVar x.fvarId!
    let t ← Core.betaReduce (mkApp f x)
    if !dep t then return .const t
    if t == x then return .id
    let e ← whnfHeadPred t fun s => return !(s.isAppOf ``Germ.map || s.isAppOf ``Germ.map₂)
    let close (t : Expr) := mkLambdaFVars #[x] t
    match_expr e with
    | Germ.map _ β _ _ φ u =>
      if dep β || dep φ then return .leaf
      return .unary β φ (← close u)
    | Germ.map₂ _ β γ _ _ φ u v =>
      if dep β || dep γ || dep φ then return .leaf
      return .binary β γ φ (← close u) (← close v)
    | _ => return .leaf

partial def prove (X X₀ model S α f : Expr) : StateRefT (Array MVarId) MetaM Expr := do
  checkSystem "ni_hyper"
  let Y := mkApp (mkConst ``Hyper) α
  let Y₀ := mkLambda `i .default (mkConst ``Nat) α
  let args : MetaM (Array Expr) := do
    let inst ← synthInstance (mkApp2 (mkConst ``Model) Y Y₀)
    return #[X, Y, X₀, Y₀, model, inst]
  let recPf := prove X X₀ model S
  match ← step X f with
  | .const u => return mkAppN (mkConst ``NearlyInternalOn.const) ((← args) ++ #[S, u])
  | .id => return mkApp4 (mkConst ``NearlyInternalOn.id) X X₀ model S
  | .unary β φ u =>
    return mkAppN (mkConst ``NearlyInternalOn.hgmap)
      #[β, α, X, X₀, model, S, u, φ, ← recPf β u]
  | .binary β γ φ u v =>
    return mkAppN (mkConst ``NearlyInternalOn.hgmap₂)
      #[β, γ, α, X, X₀, model, S, u, v, φ, ← recPf β u, ← recPf γ v]
  | .leaf =>
    let g := mkAppN (mkConst ``NearlyInternalOn) ((← args) ++ #[f, S])
    let m ← mkFreshExprSyntheticOpaqueMVar g
    modify (·.push m.mvarId!)
    return m

/-- For an `NearlyInternalOn` goal with Hyper target, cancel internal operations,
leaving one `NearlyInternalOn` subgoal per nontrivial atom. -/
elab &"ni_hyper" : tactic => liftMetaTactic fun m => m.withContext do
  let t ← instantiateMVars (← m.getType)
  let some p ← whnfUntil t ``NearlyInternalOn | throwError "ni_hyper: expected NIOn"
  match_expr p with
  | NearlyInternalOn X Y X₀ _ model _ f S =>
    let α ← Transfer.hyperType Y
    let (pf, gs) ← (prove X X₀ model S α f).run #[]
    if pf.isMVar then throwError "ni_hyper: no progress"
    check pf
    unless ← isDefEq t (← inferType pf) do
      throwError "ni_hyper: type mismatch"
    m.assign pf
    return gs.toList
  | _ => throwError "ni_hyper: expected NIOn"

end Hyperfinite.Hyper.NITactic
end

end OAI.Analysis.AsymptoticField
