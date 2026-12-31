module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Logarithmic linearization of asymptotic inequalities

For `dominance`.

A *lens* turns a finite system of comparisons of nonzero sizes into true
(real) log-linear inequalities. It has a resolution specified by a convex
cone (`Cone`) in log space, ignoring errors of the following sizes:
* bounded (ordinary `Dom`);
* o(log K) (K gauge);
* O(log K) (deep lens: distinguishes moderate vs superpolynomial,
  negligible vs non-negligible).

Strict comparisons at the given resolution become strict inequalities.
For mixed resolutions use multiple lenses. A strict constraint becomes
strict also at finer resolutions; a weak constraint holds also at coarser
resolutions.

This works without moderate-growth assumptions. Take an algebraic projection
of log-size sequences onto a complement to the error subspace. Equalities
then hold exactly and strict inequalities eventually. Last, we normalize to
a reference scale, when working with one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Dominance

set_option autoImplicit false
noncomputable section

@[expose] public section

/-! ## Cones: resolutions on log space -/

abbrev idx [i : Cur] := i

abbrev V := Cur → ℝ

/-- The cone of sequences considered nonpositive, i.e. bounded above by an error. -/
structure Cone where
  small : V → Prop
  const (c : ℝ) : small (fun _ => c)
  add {f g} : small f → small g → small (f + g)
  smul {f} {a : ℝ} : small f → 0 < a → small (a • f)
  down {f g} : small g → Ev (f idx ≤ g idx) → small f

/-- Order from fine to coarse. -/
def Below (c d : Cone) : Prop := ∀ f, c.small f → d.small f

theorem below_id (c : Cone) : Below c c := fun _ h => h
theorem below_trans {c d e : Cone} (h : Below c d) (h' : Below d e) :
    Below c e := fun f hf => h' f (h f hf)

def Log (x : ℋ ℝ) : V := fun i => Real.log (@x i)

def coarse (K : Scale) : Cone where
  small f := ∃ a : ℝ, Ev (f idx ≤ a * Real.log K.val)
  const b := by
    refine ⟨1, ?_⟩
    evt [K.large (Real.exp b)] with h
    rw [one_mul, ← Real.exp_le_exp, Real.exp_log K.pos]
    exact h
  add := by
    rintro f g ⟨a, h⟩ ⟨b, k⟩
    refine ⟨a+b, ?_⟩
    evt [h, k]
    rw [add_mul]
    exact add_le_add h k
  smul := by
    rintro f b ⟨a, h⟩ hb
    refine ⟨b*a, ?_⟩
    evt [h]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h hb.le
  down := by
    rintro f g ⟨a, h⟩ hl
    exact ⟨a, by evt [hl, h]; exact hl.trans h⟩

def byScale (K : Scale) : Cone where
  small f := ∀ a : ℝ, 0 < a → Ev (f idx ≤ a * Real.log K.val)
  const b := by
    intro a ha
    evt [K.large_rpow ha (Real.exp b)] with h
    rw [← Real.log_rpow K.pos, ← Real.exp_le_exp,
        Real.exp_log (Real.rpow_pos_of_pos K.pos _)]
    exact h
  add := by
    intro f g h k a ha
    evt [h _ (half_pos ha), k _ (half_pos ha)] with h k
    rw [← add_halves a, add_mul]
    exact add_le_add h k
  smul := by
    intro f b h hb a ha
    evt [h _ (div_pos ha hb)] with h
    have := mul_le_mul_of_nonneg_left h hb.le
    rw [← mul_assoc, mul_div_cancel₀ _ hb.ne'] at this
    exact this
  down := by
    intro f g h hl a ha
    evt [hl, h _ ha] with hl h
    exact hl.trans h

def fine : Cone where
  small f := ∃ a, Ev (f idx ≤ a)
  const b := ⟨b, Ev.all le_rfl⟩
  add := by
    rintro f g ⟨a, h⟩ ⟨b, k⟩
    exact ⟨a+b, by evt [h, k]; exact add_le_add h k⟩
  smul := by
    rintro f b ⟨a, h⟩ hb
    exact ⟨b*a, by evt [h]; exact mul_le_mul_of_nonneg_left h hb.le⟩
  down := by
    rintro f g ⟨a, h⟩ hl
    exact ⟨a, by evt [hl, h]; exact hl.trans h⟩

def gauge : Gauge → Cone
  | .ordinary => fine
  | .byScale K => byScale K

theorem below_coarse (K : Scale) : Below (byScale K) (coarse K) :=
  fun _ hf => ⟨1, hf 1 zero_lt_one⟩

theorem fine_below (c : Cone) : Below fine c := by
  rintro f ⟨a, h⟩
  exact c.down (c.const a) h

theorem scale_large (K : Scale) : ¬(byScale K).small (Log K.val) := by
  intro h
  have : Ev False := by
    evt [h (1/2) (by norm_num)] with h
    exact lt_irrefl _ (h.trans_lt (mul_lt_of_lt_one_left (Real.log_pos K.one_lt) (by norm_num)))
  exact Ev.const_iff.mp this

/-- Logarithmic scale change by a positive constant. -/
def Ratio (K H : Scale) : Prop := ∃ a : ℝ, 0 < a ∧ ∀ [Cur], Real.log K.val = a * Real.log H.val

theorem ratio_symm {K H : Scale} (h : Ratio K H) : Ratio H K := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a⁻¹, inv_pos.mpr ha, ?_⟩
  intro
  rw [h, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

theorem below_byScale {K H : Scale} (h : Ratio K H) : Below (byScale K) (byScale H) := by
  obtain ⟨a, ha, h⟩ := h
  intro f hf b hb
  refine (hf _ (div_pos hb ha)).mono ?_
  intro _ hf
  rwa [h, ← mul_assoc, div_mul_cancel₀ _ ha.ne'] at hf

theorem below_coarse_ratio {K H : Scale} (h : Ratio K H) : Below (coarse K) (coarse H) := by
  obtain ⟨a, _, h⟩ := h
  rintro f ⟨b, hf⟩
  refine ⟨b*a, hf.mono ?_⟩
  intro _ hf
  rwa [h, ← mul_assoc] at hf

/-! ## Rephrasing comparisons in terms of cones -/

def NZ (x : ℋ ℝ) : Prop := Ev (x ≠ 0)

theorem nz_one : NZ 1 := Ev.all one_ne_zero
theorem not_nz {x : ℋ ℝ} (h : ¬ NZ x) : Ev (x = 0) :=
  (Ev.not_iff.mpr h).mono fun a => not_ne_iff.mp a

/-- At resolution c, x is no bigger than y. When x is nonzero,
asserts y is nonzero and compares logs of absolute values. -/
def Rel (c : Cone) (x y : ℋ ℝ) : Prop :=
  NZ x → NZ y ∧ c.small (Log x - Log y)

section
variable {x y : ℋ ℝ}

private theorem exp_toll (x y a : ℝ) :
    |x| ≤ Real.exp a * |y| ↔ (x ≠ 0 → y ≠ 0 ∧ Real.log x - Real.log y ≤ a) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact iff_of_true (by rw [abs_zero]; exact mul_nonneg (Real.exp_pos a).le (abs_nonneg _))
      (fun h => (h rfl).elim)
  rw [imp_iff_right hx]
  rcases eq_or_ne y 0 with rfl | hy
  · rw [abs_zero, mul_zero]
    exact iff_of_false (abs_pos.mpr hx).not_ge (fun h => h.1 rfl)
  rw [and_iff_right hy, sub_le_iff_le_add]
  symm
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log_eq_abs hx, Real.exp_log_eq_abs hy]

private theorem ev_exp_toll (a : ℋ ℝ) :
    Ev (|x| ≤ Real.exp a * |y|) ↔
      (NZ x → NZ y ∧ Ev ((Log x - Log y) idx ≤ a)) := by
  simp only [exp_toll]
  rw [Ev.imp_iff, Ev.and_iff]
  rfl

private theorem ev_pow_toll (K : Scale) (a : ℝ) :
    Ev (|x| ≤ K.val ^ a * |y|) ↔
      (NZ x → NZ y ∧ Ev ((Log x - Log y) idx ≤ a * Real.log K.val)) := by
  rw [← ev_exp_toll]
  have he [Cur] : K.val ^ a = Real.exp (a * Real.log K.val) := by
    rw [Real.rpow_def_of_pos K.pos a, mul_comm]
  simp only [he]

private theorem commute_support {p q : Prop} {r : ℝ → Prop} :
    (∃ a, p → q ∧ r a) ↔ (p → q ∧ ∃ a, r a) := by
  by_cases hp : p
  · simp only [hp, true_implies, exists_and_left]
  · exact iff_of_true ⟨0, fun h => (hp h).elim⟩ (fun h => (hp h).elim)

theorem dom_real (G : Gauge) : G.Dom x y ↔ Rel (gauge G) x y := by
  cases G with
  | ordinary =>
    trans ∃ a, Ev (|x| ≤ Real.exp a * |y|)
    · constructor
      · rintro ⟨a, h⟩
        have ha : a ≤ Real.exp a := (lt_add_one a).le.trans (Real.add_one_le_exp _)
        exact ⟨a, h.mono fun hi => hi.trans (mul_le_mul_of_nonneg_right ha (abs_nonneg _))⟩
      · exact fun ⟨a, h⟩ => ⟨Real.exp a, h⟩
    · exact (exists_congr fun a : ℝ => ev_exp_toll (x := x) (y := y) a).trans commute_support
  | byScale K =>
    constructor
    · intro h hx
      have step a ha := (ev_pow_toll K a).mp (h a ha) hx
      exact ⟨(step 1 zero_lt_one).1, fun a ha => (step a ha).2⟩
    · intro h a ha
      exact (ev_pow_toll K a).mpr fun hx => ⟨(h hx).1, (h hx).2 a ha⟩

private theorem coarse_iff (K : Scale) :
    Rel (coarse K) x y ↔ ∃ a : ℝ, Ev (|x| ≤ K.val ^ a * |y|) :=
  ((exists_congr (ev_pow_toll K)).trans commute_support).symm

end

section
variable (G : Gauge) (K : Scale) {E : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E]

theorem dom (x : ℋ E) (y : ℋ ℝ) :
    G.Dom x y ↔ Rel (gauge G) ‖x‖ y := by
  rw [← dom_real]
  exact ⟨Gauge.Dom.norm, Gauge.Dom.of_norm⟩

theorem bd (a : ℝ) (x : ℋ E) :
    K.Bd a x ↔ Rel (byScale K) ‖x‖ (K.val ^ a) :=
  Scale.bd_iff_dom.trans (dom ..)

theorem lo (a : ℝ) (x : ℋ E) :
    K.Lo a x ↔ Rel (byScale K) (K.val ^ a) ‖x‖ :=
  Scale.lo_iff_dom.trans (dom_real ..)

theorem mag (a : ℝ) (x : ℋ E) :
    K.Mag a x ↔ (Rel (byScale K) ‖x‖ (K.val ^ a) ∧ Rel (byScale K) (K.val ^ a) ‖x‖) :=
  and_congr (bd ..) (lo ..)

theorem modt (x : ℋ E) :
    K.Modt x ↔ Rel (coarse K) ‖x‖ 1 := by
  rw [coarse_iff]
  simp only [abs_norm, abs_one, mul_one]
  exact ⟨fun ⟨a, h⟩ => ⟨_, h _ (lt_add_one a)⟩,
    fun ⟨a, h⟩ => ⟨a, Scale.Bd.of_le h⟩⟩

theorem negl (x : ℋ E) :
    K.Negl x ↔ ¬ Rel (coarse K) 1 ‖x‖ := by
  rw [← not_iff_not, not_not, Scale.not_negl_iff, coarse_iff]
  have step (a : ℝ) [Cur] : 1 ≤ K.val ^ a * ‖x‖ ↔ K.val ^ (-a) ≤ ‖x‖ := by
    rw [Real.rpow_neg K.pos.le, inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos K.pos a)]
  simp only [abs_norm, abs_one, step]
  constructor
  · rintro ⟨a, h⟩
    exact ⟨-(a-1), h _ (by rw [neg_neg]; exact sub_one_lt a)⟩
  · exact fun ⟨a, h⟩ => ⟨-a, Scale.Lo.of_ge h⟩

end

/-! ## Lens API -/

namespace Cone

variable (c : Cone) {f : V}

theorem zero : c.small 0 := c.const 0

theorem positive (h : ¬c.small f) : Ev (0 < f idx) := by
  by_contra hn
  exact h (c.down c.zero ((Ev.not_iff.mpr hn).mono fun e => le_of_not_gt e))

theorem neg_small (h : ¬c.small f) : c.small (-f) :=
  c.down c.zero ((c.positive h).mono fun e => neg_nonpos.mpr e.le)

end Cone

/-- Reader for log expressions; separate from the index variable in expressions. -/
structure Reader where
  i : Cur

def Often (p : Reader → Prop) : Prop := Ev (p ⟨idx⟩)

namespace Often
variable {p q : Reader → Prop}

theorem pure (h : ∀ i, p i) : Often p := Ev.all (h _)

theorem mono (h : Often p) (k : ∀ i, p i → q i) : Often q := Ev.mono h (k _)

theorem pair (hp : Often p) (hq : Often q) : Often (fun i => p i ∧ q i) := Ev.and hp hq

theorem imp {s : Prop} (h : s → Often q) : Often (fun i => s → q i) := by
  by_cases hs : s
  · exact (h hs).mono fun _ hi _ => hi
  · exact pure fun _ h' => False.elim (hs h')

theorem reject (hp : Often p) (h : ∀ i, p i → False) : False :=
  Ev.const_iff.mp (hp.mono h)

end Often

/-- A logarithmic lens. Strict positivity is seen by almost every reader;
errors are killed even pointwise. Calibrated to assign the anchor a specified
value (`unit`; here either 1 or 0). -/
structure Lens (anchor : ℋ ℝ) where
  cone : Cone
  unit : ℝ
  read : Reader → V →ₗ[ℝ] ℝ
  pos (f : V) : ¬ cone.small f → Often fun i => 0 < read i f
  kill (f : V) : cone.small f → cone.small (-f) → ∀ i, read i f = 0
  calib : Often fun i => read i (Log anchor) = unit

namespace Lens
variable {anchor : ℋ ℝ} (l : Lens anchor)

def Good (i : Reader) : Prop := l.read i (Log anchor) = l.unit

def L (i : Reader) (x : ℋ ℝ) : ℝ := l.read i (Log x)

theorem nonpos {f} (h : l.cone.small f) : Often (fun i => l.read i f ≤ 0) := by
  by_cases hn : l.cone.small (-f)
  · exact Often.pure fun i => (l.kill f h hn i).le
  · exact (l.pos _ hn).mono fun _ hi => by rw [map_neg] at hi; exact (neg_pos.mp hi).le

theorem le {x y : ℋ ℝ} (h : l.cone.small (Log x - Log y)) :
    Often (fun i => l.L i x ≤ l.L i y) :=
  (l.nonpos h).mono fun _ hi => by rw [map_sub] at hi; exact sub_nonpos.mp hi

theorem lt {x y : ℋ ℝ} (h : ¬ l.cone.small (Log y - Log x)) :
    Often (fun i => l.L i x < l.L i y) :=
  (l.pos _ h).mono fun _ hi => by rw [map_sub] at hi; exact sub_pos.mp hi

theorem read_const (i : Reader) (a : ℝ) : l.read i (fun _ => a) = 0 :=
  l.kill _ (l.cone.const a) (l.cone.const (-a)) _

theorem read_congr (i : Reader) {f g : V} (h : Ev (f idx = g idx)) :
    l.read i f = l.read i g := by
  rw [← sub_eq_zero, ← map_sub]
  apply l.kill
  · exact l.cone.down l.cone.zero (h.mono fun e => (sub_eq_zero.mpr e).le)
  · rw [neg_sub]
    exact l.cone.down l.cone.zero (h.mono fun e => (sub_eq_zero.mpr e.symm).le)

end Lens

end -- public section

/-! ## Lens construction -/

namespace Cone

def null (c : Cone) : Submodule ℝ V where
  carrier := {f | c.small f ∧ c.small (-f)}
  zero_mem' := ⟨c.zero, by rw [neg_zero]; exact c.zero⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨c.add hf hg, by rw [neg_add]; exact c.add hf' hg'⟩
  smul_mem' := by
    rintro a f ⟨hf, hf'⟩
    change c.small (a • f) ∧ c.small (-(a • f))
    rcases lt_trichotomy 0 a with h | h | h
    · exact ⟨c.smul hf h, by rw [← smul_neg]; exact c.smul hf' h⟩
    · rw [← h, zero_smul, neg_zero]; exact ⟨c.zero, c.zero⟩
    · rw [← neg_smul]
      exact ⟨by rw [← neg_smul_neg a f]; exact c.smul hf' (neg_pos.mpr h),
             c.smul hf (neg_pos.mpr h)⟩

/-- Linear readout via projection onto a complement to errors. -/
theorem project (c : Cone) : ∃ p : Reader → V →ₗ[ℝ] ℝ,
    (∀ f, ¬ c.small f → Often (fun i => 0 < p i f)) ∧
    (∀ f ∈ c.null, ∀ i, p i f = 0) := by
  obtain ⟨q, hq⟩ := exists_isCompl c.null
  let b := c.null.projectionOnto q hq
  let r : V →ₗ[ℝ] V := LinearMap.id - c.null.subtype.comp b
  refine ⟨fun i => (LinearMap.proj i.i).comp r, ?_, ?_⟩
  · intro f h
    apply c.positive (f := r f)
    intro hk
    have hv := c.add hk (b f).property.1
    change c.small (f - ↑(b f) + _) at hv
    rw [sub_add_cancel] at hv
    exact h hv
  · intro f hf i
    change (f - ↑(b f) : V) i.i = 0
    have hv : (b f : V) = f := Submodule.projection_apply_left hq ⟨f, hf⟩
    rw [hv, sub_self]
    rfl

end Cone

@[expose] public section

namespace Lens

theorem possiblePos (c : Cone) (anchor : ℋ ℝ) (h : ¬ c.small (Log anchor)) :
    ∃ l : Lens anchor, l.cone = c ∧ l.unit = 1 := by
  obtain ⟨p, pos, kill⟩ := c.project
  let pf := pos _ h
  refine ⟨⟨c, 1, fun i => (p i (Log anchor))⁻¹ • p i, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro f hf
    exact (pf.pair (pos _ hf)).mono fun _ hn =>
      mul_pos (inv_pos.mpr hn.left) hn.right
  · intro f hf hf' i
    simp only [LinearMap.smul_apply, kill f ⟨hf, hf'⟩, smul_zero]
  · exact pf.mono fun _ hn => inv_mul_cancel₀ hn.ne'

theorem possibleNull (c : Cone) (anchor : ℋ ℝ)
    (h : c.small (Log anchor)) (h' : c.small (-Log anchor)) :
    ∃ l : Lens anchor, l.cone = c ∧ l.unit = 0 := by
  obtain ⟨p, pos, kill⟩ := c.project
  exact ⟨⟨c, 0, p, pos,
    fun f hf hf' i => kill _ ⟨hf, hf'⟩ i,
    Often.pure (kill _ ⟨h, h'⟩)⟩, rfl, rfl⟩

/-- Make a lens with the requested cone and calibration by definitional equality. -/
def make {anchor : ℋ ℝ} (c : Cone) (u : ℝ)
    (h : ∃ l : Lens anchor, l.cone = c ∧ l.unit = u) : Lens anchor where
  cone := c
  unit := u
  read := h.choose.read
  pos _ hh := h.choose.pos _ (by rw [h.choose_spec.1]; exact hh)
  kill _ h₁ h₂ := h.choose.kill _ (by rw [h.choose_spec.1]; exact h₁)
    (by rw [h.choose_spec.1]; exact h₂)
  calib := h.choose.calib.mono fun _ v => v.trans h.choose_spec.2

def basic (c : Cone) : Lens 1 :=
  make c 0 (possibleNull _ _ (c.const (Real.log 1)) (c.const (-Real.log 1)))

def main (K : Scale) : Lens K.val :=
  make (byScale K) 1 (possiblePos _ _ (scale_large K))

def mainFine (K : Scale) : Lens K.val :=
  make fine 1 (possiblePos _ _ (fun h => scale_large K (fine_below _ _ h)))

def deep (K : Scale) : Lens K.val :=
  make (coarse K) 0 (possibleNull _ _
    ⟨1, Ev.all (by intro; rw [one_mul]; exact le_rfl)⟩
    ⟨-1, Ev.all (by intro; rw [neg_one_mul]; exact le_rfl)⟩)

end Lens

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Dominance
