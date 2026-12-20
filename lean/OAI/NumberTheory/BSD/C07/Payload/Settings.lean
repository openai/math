module

public import OAI.NumberTheory.BSD.C04.Herm.Order
public import OAI.NumberTheory.BSD.C07.Pair.Base
public import OAI.NumberTheory.BSD.C07.Pair.Plus.View
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Width
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Canonical
public import OAI.NumberTheory.BSD.FParts
public import OAI.NumberTheory.BSD.Dyad

/-!
# Settings for phase calibration

`Portrait`: standard setting to test calibration (canonical axes,
singleton cone). Such a test measures an off-diagonal length derivative,
independent of two widths, so these are not part of the data.

`Studio`: settings for the ambient module on many axes. This is a subset
of the `Coupled` data.

Also: `widthProd`, `widthMinor` for factors contributed by spectators.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07

variable {κ η : Type}

/-- Product of widths; we use this for finite index sets. -/
def widthProd (a : κ → ℚ) : ℝ := ∏ᶠ i, (a i : ℝ)

/-- Product of widths away from `i`. -/
def widthMinor (a : κ → ℚ) (i : κ) : ℝ :=
  widthProd (fun j : {j // j ≠ i} => a j)

theorem widthProd_eq [Fintype κ] (a : κ → ℚ) : widthProd a = ∏ i, (a i : ℝ) :=
  finprod_eq_prod_of_fintype _

theorem cast_det_diag [Finite κ] (a : κ → ℚ) :
    ((Herm.diag a).det : ℝ) = widthProd a := by
  cases nonempty_fintype κ
  rw [Herm.det_diag, widthProd_eq, Rat.cast_prod]

theorem widthMinor_eq [Fintype κ] [DecidableEq κ] (a : κ → ℚ) (i : κ) :
    widthMinor a i = ∏ j ∈ Finset.univ.erase i, (a j : ℝ) := by
  rw [widthMinor, widthProd_eq]
  exact (Finset.prod_subtype _ (by simp) (fun j => (a j : ℝ))).symm

theorem widthMinor_mul [Finite κ] (a : κ → ℚ) (i : κ) :
    widthMinor a i * a i = widthProd a := by
  classical
  cases nonempty_fintype κ
  rw [widthMinor_eq, widthProd_eq]
  exact Finset.prod_erase_mul _ (fun j => (a j : ℝ)) (Finset.mem_univ i)

theorem widthMinor_congr {a b : κ → ℚ} {i : κ} (h : ∀ j ≠ i, a j = b j) :
    widthMinor a i = widthMinor b i :=
  congrArg widthProd (funext fun j => h j j.property)

@[simp]
theorem widthMinor_update [DecidableEq κ] (a : κ → ℚ) (i : κ) (x : ℚ) :
    widthMinor (Function.update a i x) i = widthMinor a i :=
  widthMinor_congr (fun _ h => Function.update_of_ne h ..)

theorem widthProd_update [Finite κ] [DecidableEq κ] (a : κ → ℚ) (i : κ) (x : ℚ) :
    widthProd (Function.update a i x) = widthMinor a i * x := by
  rw [← widthMinor_mul _ i, widthMinor_update, Function.update_self]

theorem widthProd_pos [Finite κ] {a : κ → ℚ} (ha : ∀ j, 0 < a j) :
    0 < widthProd a := by
  cases nonempty_fintype κ
  rw [widthProd_eq]
  exact Finset.prod_pos (fun j _ => Rat.cast_pos.mpr (ha j))

theorem widthMinor_pos [Finite κ] {a : κ → ℚ} {i : κ} (ha : ∀ j ≠ i, 0 < a j) :
    0 < widthMinor a i :=
  widthProd_pos (fun j => ha j j.property)

theorem widthProd_empty [IsEmpty κ] (a : κ → ℚ) : widthProd a = 1 := by
  cases nonempty_fintype κ
  rw [widthProd_eq, Fintype.prod_empty]

theorem widthProd_subsingleton [Subsingleton κ] (a : κ → ℚ) (i : κ) :
    widthProd a = a i := by
  cases nonempty_fintype κ
  exact (widthProd_eq a).trans (Fintype.prod_subsingleton _ i)

theorem widthMinor_subsingleton [Subsingleton κ] (a : κ → ℚ) (i : κ) :
    widthMinor a i = 1 := by
  have : IsEmpty {j // j ≠ i} := ⟨fun j => j.property (Subsingleton.elim _ _)⟩
  exact widthProd_empty _

/-- Settings to combine a vertical system (`κ`) with horizontals (`η`),
using axis sets `Y` and `Z` inside `J`. -/
@[ext] structure Studio (κ η : Type) (Y Z J : Scope) where
  B : Box
  w : ℝ
  view : View κ Y
  z : η ≃ Z

namespace Studio

variable {Y Z J : Scope}

structure Valid (W : Studio κ η Y Z J) : Prop where
  view : W.view.Valid .E
  uni : Uniform Z .E
  parts : FParts₂ Y Z J

theorem Valid.uniform {W : Studio κ η Y Z J} (h : W.Valid) :
    Uniform J .E :=
  ⟨fun _ hi => ((h.parts.mem _).mp hi).elim (fun hy => h.view.uni.1 hy) (fun hz => h.uni.1 hz),
   fun _ hi => ((h.parts.mem _).mp hi).elim (fun hy => h.view.uni.2 hy) (fun hz => h.uni.2 hz)⟩

end Studio

/-- Settings for a calibration test: one vertical marker, one horizontal.
The frozen vertical widths `a` are used off `i`; `a i` is immaterial
for validity and width computations (`fill`, `factor`). -/
@[ext] structure Portrait (κ : Type) where
  B : Box
  w : ℝ
  i : κ
  a : κ → ℚ
  τ : Dyad
  l : ℝ
  e : ℝ

namespace Portrait

structure Valid (T : Portrait κ) : Prop where
  pos : ∀ k ≠ T.i, 0 < T.a k
  slope : T.B.band.upper ≤ T.l
  threshold : 0 < T.e

/-- Canonical scope. -/
abbrev J : Scope := {vAxis .E, hAxis .E}

theorem v_mem : vAxis .E ∈ J := by simp [J]
theorem h_mem : hAxis .E ∈ J := by simp [J]

theorem uniform : Uniform J .E := by simp [J, Uniform, AllDiv]
theorem parts : FParts₂ {vAxis .E} {hAxis .E} J := ⟨by simp, by simp [J]⟩

/-- The width in canonical scope. -/
def wt (d c : ℚ) : Width := (vAxis .E).w d + (hAxis .E).w c

theorem wt_good (d c : ℚ) : GoodWidthIn J (wt d c) :=
  .add (.w v_mem rfl) (.w h_mem rfl)

theorem diagW_eq (d : J → ℚ) :
    diagW d = wt (d ⟨_, v_mem⟩) (d ⟨_, h_mem⟩) :=
  diagW_pair vAxis_ne_hAxis _

theorem wt_eq (d c : ℚ) :
    wt d c = diagW (fun i : J => if i.val = vAxis .E then d else c) := by
  rw [diagW_eq]
  simp

theorem wt_diag {d c : ℚ} (hd : 0 ≤ d) (hc : 0 ≤ c) :
    DiagonalWidth (wt d c) := by
  rw [wt_eq]
  exact .diagW uniform.2 (fun _ => ite_nonneg hd hc)

open scoped ComplexOrder

theorem wt_pd {d c : ℚ} (hd : 0 < d) (hc : 0 < c) : (wt d c).PD J := by
  rw [wt_eq, diagW_pd]
  exact fun _ => by split <;> assumption

theorem wt_mono {d c d' c' : ℚ} (hd : d ≤ d') (hc : c ≤ c') :
    wt d c ≤ wt d' c' :=
  add_le_add (Axis.w_le.mpr hd) (Axis.w_le.mpr hc)

/-- The underlying module settings. -/
def studio (T : Portrait κ) : Studio κ Unit {vAxis .E} {hAxis .E} J where
  B := T.B
  w := T.w
  view := View.one (vAxis .E) T.i T.a
  z := Equiv.ofUnique _ _

theorem Valid.studio {T : Portrait κ} (h : T.Valid) : T.studio.Valid :=
  ⟨View.valid_one rfl rfl h.pos, uniform_hAxis, parts⟩

theorem e_studio (T : Portrait κ) (y) : T.studio.view.e y = T.i := rfl

theorem z_studio (T : Portrait κ) (j) :
    T.studio.z j = ⟨hAxis .E, by simp⟩ :=
  Subsingleton.elim _ _

theorem i_range (T : Portrait κ) : T.i ∈ Set.range T.studio.view.e :=
  ⟨⟨vAxis .E, by simp⟩, rfl⟩

/-- Vertical widths, using `d` on the live coordinate. -/
def fill (T : Portrait κ) (d : ℚ) : κ → ℚ :=
  T.studio.view.fill (fun _ => d)

theorem fill_eq [DecidableEq κ] (T : Portrait κ) (d : ℚ) :
    T.fill d = Function.update T.a T.i d :=
  View.fill_one _

@[simp] theorem fill_i (T : Portrait κ) (d : ℚ) : T.fill d T.i = d := by
  classical
  rw [fill_eq, Function.update_self]

theorem fill_of_ne (T : Portrait κ) (d : ℚ) {k : κ} (h : k ≠ T.i) :
    T.fill d k = T.a k := by
  classical
  rw [fill_eq, Function.update_of_ne h]

@[simp] theorem fill_self (T : Portrait κ) :
    T.fill (T.a T.i) = T.a := T.studio.view.fill_self

theorem Valid.fill_pos {T : Portrait κ} (h : T.Valid) {d : ℚ} (hd : 0 < d) (k) :
    0 < T.fill d k :=
  h.studio.view.fill_pos (fun _ => hd) k

/-- Spectator factor in calibration. -/
def factor (T : Portrait κ) : ℝ := widthMinor T.a T.i

theorem Valid.factor_pos [Finite κ] {T : Portrait κ} (h : T.Valid) :
    0 < T.factor :=
  widthMinor_pos h.pos

@[simp] theorem widthMinor_fill (T : Portrait κ) (d : ℚ) :
    widthMinor (T.fill d) T.i = T.factor :=
  widthMinor_congr (fun _ => T.fill_of_ne d)

theorem widthProd_fill [Finite κ] (T : Portrait κ) (d : ℚ) :
    widthProd (T.fill d) = T.factor * d := by
  rw [← widthMinor_mul _ T.i, widthMinor_fill, fill_i]

/-- A useful domain of flatness. -/
structure Fit (T : Portrait κ) (d c : ℚ) : Prop where
  d_pos : 0 < d
  c_pos : 0 < c
  cap : T.e ≤ harm (T.B.band.lower * d) c

theorem Fit.mono {T : Portrait κ} {d c d' c' : ℚ} (h : T.Fit d c)
    (hd : d ≤ d') (hc : c ≤ c') :
    T.Fit d' c' where
  d_pos := h.d_pos.trans_le hd
  c_pos := h.c_pos.trans_le hc
  cap := h.cap.trans <| harm_mono
    (mul_pos T.B.band.lower_pos (Rat.cast_pos.mpr h.d_pos)) (Rat.cast_pos.mpr h.c_pos)
    (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hd) T.B.band.lower_pos.le) (Rat.cast_le.mpr hc)

end Portrait

theorem exists_rat_large_harm {v : ℝ} (hv : 0 < v) (e : ℝ) :
    ∃ d : ℚ, 0 < d ∧ e < harm (v * d) d := by
  obtain ⟨x,hx⟩ := exists_gt (max 0 (e * 2))
  obtain ⟨hpos, he⟩ := max_lt_iff.mp hx
  obtain ⟨d,hd⟩ := exists_rat_gt (max x (x / v))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hd
  refine ⟨d, Rat.cast_pos.mp (hpos.trans h₁), lt_of_lt_of_le ?_
    (harm_mono hpos hpos ((div_lt_iff₀' hv).mp h₂).le h₁.le)⟩
  rw [harm_self]
  exact (lt_div_iff₀ zero_lt_two).mpr he

theorem Portrait.exists_fit (T : Portrait κ) :
    ∃ d : ℚ, T.Fit d d := by
  obtain ⟨d, hd, h⟩ := exists_rat_large_harm T.B.band.lower_pos T.e
  exact ⟨d, hd, hd, h.le⟩

end OAI.NumberTheory.BSD.C07
