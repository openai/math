module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pin
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Contexts for marker grids

`Base μ`: a pin (number-field-place bounds) plus for each marker in μ
a signed real interval, represented as (upper endpoint, **negative**
lower endpoint). `Context A μ` further includes an anchor
cut, recording constraints other than pin conditions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

/-- Anchor cuts. Width is nonpositive. -/
structure Anch where
  carrier : Type
  [lat : Lattice carrier]
  [top : OrderTop carrier]
  width : carrier → ℝ
  mono : Monotone width
  width_top : width ⊤ = 0

attribute [instance] Anch.lat Anch.top

instance : CoeSort Anch Type := ⟨Anch.carrier⟩

abbrev WPin (A : Anch) := Pin × A
abbrev Band (μ : Type) := μ → ℝ × ℝ
abbrev Base (μ : Type) := Pin × Band μ
abbrev Context (A : Anch) (μ : Type) := WPin A × Band μ

variable {A : Anch} {μ : Type}

def wWidth (p : WPin A) : ℝ := Pin.width p.1 + A.width p.2

/-- Volume of the band of markers. Used with μ finite. -/
def bandVol (b : Band μ) : ℝ :=
  ∏ᶠ i, max ((b i).1 + (b i).2) 0

def vol (c : Context A μ) : ℝ := max (wWidth c.1) 0 * bandVol c.2

def Base.attach (p : Base μ) (a : A) : Context A μ :=
  ((p.1, a), p.2)

def Base.full (p : Base μ) : Context A μ := p.attach ⊤

def Context.base (c : Context A μ) : Base μ := (c.1.1, c.2)

def Context.move (c : Context A μ) (p : Base μ) : Context A μ :=
  ((c.1.1 + p.1, c.1.2), c.2 + p.2)

/-- Outlay of archimedean mass and upper marker widths. -/
def fee (h : ℝ) (w : μ → ℝ) : Base μ :=
  (h • Pin.H, fun i => (w i, 0))

/-- A shift at pins only. -/
def spot (p : Pin) : Base μ := (p, 0)

/-- Translation in one marker. -/
def point (i : μ) (r : ℝ) : Base μ := by
  classical
  exact (0, Pi.single i (r, -r))

/-- Starting with μ markers, add n more. -/
def More (μ : Type) : ℕ → Type
  | 0 => μ
  | n + 1 => Option (More μ n)

instance [Finite μ] (n : ℕ) : Finite (More μ n) := by
  induction n with
  | zero => exact (inferInstance : Finite μ)
  | succ n _ => exact (inferInstance : Finite (Option (More μ n)))

instance [Nonempty μ] (n : ℕ) : Nonempty (More μ n) := by
  cases n with
  | zero => exact ‹Nonempty μ›
  | succ _ => exact ⟨none⟩

lemma Anch.width_nonpos (A : Anch) (x : A) : A.width x ≤ 0 :=
  (A.mono le_top).trans A.width_top.le

lemma bandVol_prod [Fintype μ] (b : Band μ) :
    bandVol b = ∏ i, max ((b i).1 + (b i).2) 0 :=
  finprod_eq_prod_of_fintype _

lemma bandVol_nonneg [Finite μ] (b : Band μ) : 0 ≤ bandVol b := by
  let := Fintype.ofFinite μ
  rw [bandVol_prod]
  exact Finset.prod_nonneg fun _ _ => le_max_right ..

lemma bandVol_mono [Finite μ] : Monotone (bandVol (μ := μ)) := by
  let := Fintype.ofFinite μ
  intro b c h
  rw [bandVol_prod, bandVol_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => le_max_right ..)
    (fun i _ => max_le_max (add_le_add (h i).1 (h i).2) le_rfl)

lemma wWidth_mono : Monotone (wWidth (A := A)) :=
  fun _ _ h => add_le_add (Pin.width_mono h.1) (A.mono h.2)

lemma vol_nonneg [Finite μ] (c : Context A μ) : 0 ≤ vol c :=
  mul_nonneg (le_max_right ..) (bandVol_nonneg _)

lemma vol_mono [Finite μ] : Monotone (vol (A := A) (μ := μ)) :=
  fun _ _ h => mul_le_mul (max_le_max (wWidth_mono h.1) le_rfl)
    (bandVol_mono h.2) (bandVol_nonneg _) (le_max_right ..)

lemma Base.attach_le {p q : Base μ} {a b : A} (h : p ≤ q) (ha : a ≤ b) :
    p.attach a ≤ q.attach b := ⟨⟨h.1, ha⟩, h.2⟩

lemma Base.full_mono : Monotone (Base.full (μ := μ) (A := A)) :=
  fun _ _ h => Base.attach_le h le_rfl

namespace Context

lemma move_mono {c d : Context A μ} {p q : Base μ} (h : c ≤ d) (k : p ≤ q) :
    c.move p ≤ d.move q :=
  ⟨⟨add_le_add h.1.1 k.1, h.1.2⟩, add_le_add h.2 k.2⟩

@[simp] lemma move_zero (c : Context A μ) : c.move 0 = c := by
  simp [move]

lemma move_add (c : Context A μ) (p q : Base μ) :
    c.move (p + q) = (c.move p).move q := by
  simp [move, add_assoc]

lemma attach_move (p : Base μ) (a : A) (q) :
    (p.attach a).move q = (p + q).attach a := rfl

lemma le_full (c : Context A μ) : c ≤ c.base.full :=
  ⟨⟨le_rfl, le_top⟩, le_rfl⟩

end Context

lemma fee_mono {h k : ℝ} {w z : μ → ℝ} (ah : h ≤ k) (aw : w ≤ z) :
    fee h w ≤ fee k z :=
  ⟨smul_le_smul_of_nonneg_right ah Pin.H_nonneg, fun i => ⟨aw i, le_rfl⟩⟩

@[simp] lemma fee_zero : fee 0 (0 : μ → ℝ) = 0 :=
  Prod.ext (zero_smul ..) rfl

lemma fee_nonneg {h : ℝ} {w : μ → ℝ} (ah : 0 ≤ h) (aw : 0 ≤ w) :
    0 ≤ fee h w :=
  fee_zero ▸ fee_mono ah aw

lemma fee_add (h k : ℝ) (w z : μ → ℝ) :
    fee (h + k) (w + z) = fee h w + fee k z := by
  refine Prod.ext (add_smul ..) ?_
  funext i
  exact Prod.ext rfl (zero_add _).symm

lemma point_fst (i : μ) (r : ℝ) : (point i r).1 = 0 := rfl

@[simp] lemma point_same (i : μ) (r : ℝ) : (point i r).2 i = (r, -r) := by
  classical
  simp [point]

lemma point_ne {i j : μ} (h : j ≠ i) (r : ℝ) : (point i r).2 j = 0 := by
  classical
  simp [point, h]

lemma bandVol_add_point [Finite μ] (b : Band μ) (i : μ) (r : ℝ) :
    bandVol (b + (point i r).2) = bandVol b := by
  classical
  let := Fintype.ofFinite μ
  rw [bandVol_prod, bandVol_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [Pi.add_apply]
  by_cases h : j = i
  · subst j
    rw [point_same, Prod.fst_add, Prod.snd_add]
    congr 1
    rw [add_add_add_comm]
    simp
  · rw [point_ne h, add_zero]

lemma vol_point [Finite μ] (c : Context A μ) (i : μ) (r : ℝ) :
    vol (c.move (point i r)) = vol c := by
  simp [vol, Context.move, point_fst, bandVol_add_point]

lemma vol_spot (c : Context A μ) {p : Pin} (hp : Pin.width p = 0) :
    vol (c.move (spot p)) = vol c := by
  simp [vol, wWidth, Context.move, spot, hp]

/-! Adding a marker band. -/

def Band.extend (b : Band μ) (w : ℝ × ℝ) : Band (Option μ)
  | some i => b i
  | none => w

def Base.extend (p : Base μ) (w : ℝ × ℝ) : Base (Option μ) := (p.1, p.2.extend w)

def Context.extend (c : Context A μ) (w : ℝ × ℝ) : Context A (Option μ) :=
  (c.1, c.2.extend w)

lemma Band.extend_mono {b c : Band μ} {w z : ℝ × ℝ} (h : b ≤ c) (k : w ≤ z) :
    b.extend w ≤ c.extend z := by
  rintro (_|i)
  · exact k
  · exact h i

lemma Base.extend_mono {p q : Base μ} {w z : ℝ × ℝ} (h : p ≤ q) (k : w ≤ z) :
    p.extend w ≤ q.extend z := ⟨h.1, Band.extend_mono h.2 k⟩

lemma Context.extend_mono {p q : Context A μ} {w z : ℝ × ℝ} (h : p ≤ q) (k : w ≤ z) :
    p.extend w ≤ q.extend z := ⟨h.1, Band.extend_mono h.2 k⟩

lemma Band.extend_add (b c : Band μ) (w z : ℝ × ℝ) :
    (b + c).extend (w + z) = b.extend w + c.extend z := by
  funext i; cases i <;> rfl

lemma Base.extend_add (p q : Base μ) (w z : ℝ × ℝ) :
    (p + q).extend (w + z) = p.extend w + q.extend z :=
  Prod.ext rfl (Band.extend_add ..)

lemma Context.extend_move (c : Context A μ) (p : Base μ) (w z : ℝ × ℝ) :
    (c.move p).extend (w + z) = (c.extend w).move (p.extend z) :=
  Prod.ext rfl (Band.extend_add ..)

lemma Band.extend_inf (b c : Band μ) (w z : ℝ × ℝ) :
    (b ⊓ c).extend (w ⊓ z) = b.extend w ⊓ c.extend z := by
  funext i; cases i <;> rfl

lemma Base.extend_inf (p q : Base μ) (w z : ℝ × ℝ) :
    (p ⊓ q).extend (w ⊓ z) = p.extend w ⊓ q.extend z :=
  Prod.ext rfl (Band.extend_inf ..)

lemma Context.extend_inf (p q : Context A μ) (w z : ℝ × ℝ) :
    (p ⊓ q).extend (w ⊓ z) = p.extend w ⊓ q.extend z :=
  Prod.ext rfl (Band.extend_inf ..)

lemma bandVol_extend [Finite μ] (b : Band μ) (w : ℝ × ℝ) :
    bandVol (b.extend w) = max (w.1 + w.2) 0 * bandVol b := by
  let := Fintype.ofFinite μ
  rw [bandVol_prod, bandVol_prod, Fintype.prod_option]
  rfl

lemma vol_extend [Finite μ] (c : Context A μ) (w : ℝ × ℝ) :
    vol (c.extend w) = max (w.1 + w.2) 0 * vol c := by
  simp [vol, Context.extend, bandVol_extend, mul_left_comm]

def strip (d : ℝ) (c : Context A μ) := c.extend (d, 0)

lemma strip_mono (d : ℝ) : Monotone (strip (A := A) (μ := μ) d) :=
  fun _ _ h => Context.extend_mono h le_rfl

lemma strip_inf (d : ℝ) (p q : Context A μ) : strip d (p ⊓ q) = strip d p ⊓ strip d q := by
  rw [strip, strip, strip, ← Context.extend_inf, inf_idem]

lemma vol_strip [Finite μ] {d : ℝ} (hd : 0 ≤ d) (p : Context A μ) :
    vol (strip d p) = d * vol p := by
  simp [strip, vol_extend, hd]

end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
