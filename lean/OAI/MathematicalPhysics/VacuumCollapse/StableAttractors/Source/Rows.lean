module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Bracket
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Frame coordinates and spectral arithmetic

With `Good` rates, diagonal entries `Row.rate` cluster near integer
multiples (`Row.tag`) of ακ/2. Parity separates the pure sector from
everything else. Within a cluster, angular-rate separation helps: for
instance two angular rows of tag zero and equal **positive** rate
would both have rate b₁ − b₀ (0-based indexing), forcing identical
indices.

* `Good.rate_deep`: stability above the low quotient.
* `Good.simple`: simplicity at positive rate.
* Zero-rate sector read off by `Good.select` (four entries);
  `target` writes to precisely those entries.

See also Resonance and Growth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Cyl

variable {c : Config} {v : Rates}

namespace Row

abbrev Box (c : Config) (E : Type) := (Key c → E) × E

variable {E : Type}

def pack (f : Row c → E) : Box c E := (fun i => f (some i), f none)

@[simp] theorem get_pack (r : Row c) (f : Row c → E) : r.get (pack f) = f r := by
  cases r <;> rfl

theorem ext {x y : Box c E} (h : ∀ r : Row c, r.get x = r.get y) : x = y :=
  Prod.ext (funext fun i => h (some i)) (h none)

@[simp] theorem zero [Zero E] (r : Row c) : r.get (0 : Box c E) = 0 := by cases r <;> rfl

@[simp] theorem add [Add E] (r : Row c) (x y : Box c E) :
    r.get (x+y) = r.get x + r.get y := by cases r <;> rfl

@[simp] theorem sub [Sub E] (r : Row c) (x y : Box c E) :
    r.get (x-y) = r.get x - r.get y := by cases r <;> rfl

@[simp] theorem smul {𝕜} [SMul 𝕜 E] (r : Row c) (a : 𝕜) (x : Box c E) :
    r.get (a • x) = a • r.get x := by cases r <;> rfl

variable [NormedAddCommGroup E]

theorem get_norm (r : Row c) (x : Box c E) : ‖r.get x‖ ≤ ‖x‖ := by
  cases r with
  | none => exact le_max_right _ _
  | some i => exact (norm_le_pi_norm x.1 i).trans (le_max_left _ _)

theorem norm_le {x : Box c E} {C : ℝ} (h : ∀ r : Row c, ‖r.get x‖ ≤ C) : ‖x‖ ≤ C :=
  max_le ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (h none))).mpr
    (fun i => h (some i))) (h none)

variable [NormedSpace ℝ E]

def getL (r : Row c) : Box c E →L[ℝ] E :=
  LinearMap.mkContinuous { toFun := r.get, map_add' := r.add, map_smul' := r.smul }
    1 (by intro x; rw [one_mul]; exact r.get_norm x)

theorem get_deriv (r : Row c) {f : ℝ → Box c E} {t : ℝ} {y}
    (h : HasDerivAt f y t) : HasDerivAt (fun s => r.get (f s)) (r.get y) t :=
  (r.getL (E := E)).hasFDerivAt.comp_hasDerivAt _ h

theorem height_le (r : Row c) : r.height ≤ 2*c.N+4 := by
  match r with
  | none | some .vert => simp only [height]; omega
  | some (.pure a) | some (.angular _ a) => have := a.deg_le; simp only [height]; omega

def low : Row c → Bool
  | none => true
  | some k => k.low

theorem zero_low {x : Frame c} (hx : project x = 0) (r : Row c) (hl : r.low) :
    r.get x = 0 := by
  match r with
  | none => exact congrArg Prod.snd hx
  | some k => exact congrArg (fun y : Low c => y.1 ⟨k, hl⟩) hx

/-- Half-step spectral centers. -/
def tag : Row c → ℤ
  | none | some .vert => 0
  | some (.pure a) => 2*((c.N : ℤ)-a.deg) + 1
  | some (.angular _ a) => 2*(1-(a.deg : ℤ))

theorem tag_bounds (r : Row c) : |r.tag| ≤ 2*(c.N : ℤ) + 2 := by
  match r with
  | none | some .vert => simp only [tag, abs_le]; omega
  | some (.pure a) | some (.angular _ a) => have := a.deg_le; simp only [tag, abs_le]; omega

theorem tag_low (r : Row c) : r.low ↔ 0 ≤ r.tag := by
  match r with
  | none | some .vert => simp [tag, low, Key.low]
  | some (.pure _) | some (.angular _ _) =>
    simp only [tag, low, Key.low, decide_eq_true_eq]; omega

end Row

namespace Good
open scoped Price

variable (h : Good c v)
include h

theorem b_close (i : Fin 2) :
    |v.b i - c.α * v.κ| ≤ c.α ^ 3 * v.κ := by
  price only [h.pos, h.b_eq i, h.near i]

theorem dot_close {n} (a : AM n) (ha : a.deg ≤ c.N+1) :
    |a.dot v.b - a.deg*c.α*v.κ| ≤ 0.001*c.α*v.κ := by
  have h₁ : |a.dot v.b - a.deg*c.α*v.κ| ≤ a.deg*c.α^3*v.κ := by
    unfold AM.dot AM.deg
    price! only [h.b_close 0, h.b_close 1]
  apply h₁.trans
  price only [c.Nα, c.α_pos, h.α_small, ha, h.pos]

theorem rate_close (r : Row c) :
    |r.rate v - r.tag*c.α*v.κ/2| ≤ 0.01*c.α*v.κ := by
  match r with
  | none | some .vert =>
    simp only [Row.rate, Key.rate, Row.tag]
    price only [c.α_pos, h.pos]
  | some (.pure a) =>
    simp only [Row.rate, Key.rate, Row.tag]
    price only [h.dot_close a a.deg_le, c.Nα, c.α_pos, h.pos]
  | some (.angular i a) =>
    simp only [Row.rate, Key.rate, Row.tag]
    price only [h.dot_close a (Nat.le_succ_of_le a.deg_le),
      h.b_close i, c.α_pos, h.α_small, h.pos]

theorem rate_bound (r : Row c) : |r.rate v| ≤ 1.1*v.κ := by
  have ht : |(r.tag : ℝ)| ≤ 2*c.N + 2 := by exact_mod_cast r.tag_bounds
  price! only [ht, h.rate_close r, c.Nα, c.α_pos, h.α_small, h.pos]

theorem rate_deep (r : Row c) (hn : ¬r.low) : r.rate v ≤ -0.49*c.α*v.κ := by
  rw [Row.tag_low] at hn
  have ht : r.tag ≤ -1 := by omega
  price only [ht, h.rate_close r, c.α_pos, h.pos]

theorem tag_strict (r s : Row c) (hlt : r.tag < s.tag) : r.rate v < s.rate v := by
  have ht : r.tag + 1 ≤ s.tag := by omega
  price! only [ht, h.rate_close r, h.rate_close s, c.α_pos, h.pos]

theorem tag_eq {r s : Row c} (he : r.rate v = s.rate v) : r.tag = s.tag :=
  le_antisymm (not_lt.mp fun hlt => (h.tag_strict s r hlt).ne he.symm)
    (not_lt.mp fun hlt => (h.tag_strict r s hlt).ne he)

theorem low_of_nonneg {r : Row c} (hp : 0 ≤ r.rate v) : r.low :=
  r.tag_low.mpr (not_lt.mp fun hlt => (h.tag_strict r none hlt).not_ge hp)

theorem b_strict : StrictMono v.b := by
  intro i j hij
  rw [show i = 0 by omega, show j = 1 by omega]
  exact h.ordered.lt

theorem dot_inj {n} {a b : AM n} (hd : a.deg = b.deg)
    (he : a.dot v.b = b.dot v.b) : a = b := by
  unfold AM.dot at he
  unfold AM.deg at hd
  have hl : a.l = b.l := by
    have hd' : (a.l : ℝ)+a.r = b.l+b.r := by exact_mod_cast hd
    have he' : (a.l : ℝ)*(v.b 0-v.b 1) = b.l*(v.b 0-v.b 1) := by
      linear_combination he - v.b 1*hd'
    exact_mod_cast mul_right_cancel₀ (sub_ne_zero.mpr h.ordered.lt.ne) he'
  ext <;> omega

end Good

namespace AM

def single {n} (hn : 1 ≤ n) (i : Fin 2) : AM n where
  l := if i = 0 then 1 else 0
  r := if i = 0 then 0 else 1
  bound := by split <;> omega

@[simp] theorem single_deg {n} (hn : 1 ≤ n) (i : Fin 2) : (single hn i).deg = 1 := by
  unfold deg single; split <;> rfl

@[simp] theorem single_dot {n} (hn : 1 ≤ n) (i : Fin 2) (b : X 2) :
    (single hn i).dot b = b i := by fin_cases i <;> simp [dot, single]

@[simp] theorem single_list {n} (hn : 1 ≤ n) (i : Fin 2) :
    (single hn i).list = [i] := by fin_cases i <;> rfl

theorem single_of_deg {n} (hn : 1 ≤ n) {a : AM n} (ha : a.deg = 1) :
    ∃ i, a = single hn i := by
  unfold deg at ha
  by_cases hl : a.l = 0
  · exact ⟨1, by ext <;> simp [single] <;> omega⟩
  · exact ⟨0, by ext <;> simp [single] <;> omega⟩

theorem dot_zero {n} {a : AM n} (ha : a.deg = 0) (b : X 2) : a.dot b = 0 := by
  obtain ⟨hl, hr⟩ := Nat.add_eq_zero_iff.mp ha
  simp [dot, hl, hr]

end AM

namespace Good

variable (h : Good c v)
include h

theorem large : 2 ≤ c.N := by have := h.many; omega

theorem one : 1 ≤ c.N := by have := h.large; omega

theorem pure_rate {a : AM (c.N+1)} : Key.rate v (c := c) (.pure a) ≠ 0 := by
  intro he
  have ht := h.tag_eq (r := some (.pure a)) (s := none) he
  simp only [Row.tag] at ht
  omega

theorem angular_rate (i : Fin 2) (a : AM c.N) :
    Key.rate v (c := c) (.angular i a) = 0 ↔ a = AM.single h.one i := by
  constructor
  · intro he
    have ht := h.tag_eq (r := some (.angular i a)) (s := none) he
    simp only [Row.tag] at ht
    refine h.dot_inj (by rw [AM.single_deg]; omega) ?_
    rw [AM.single_dot]
    exact (sub_eq_zero.mp he).symm
  · rintro rfl; simp [Key.rate]

theorem angular_pos {i : Fin 2} {a : AM c.N} (ha : a.deg = 1)
    (hp : 0 < Key.rate v (c := c) (.angular i a)) : i = 1 := by
  obtain ⟨j, rfl⟩ := AM.single_of_deg h.one ha
  simp only [Key.rate, AM.single_dot, sub_pos] at hp
  have := h.b_strict.lt_iff_lt.mp hp
  omega

theorem simple_angular {i j : Fin 2} {a b : AM c.N}
    (hp : 0 < Key.rate v (c := c) (.angular i a))
    (he : Key.rate v (c := c) (.angular i a) = Key.rate v (c := c) (.angular j b)) :
    i = j ∧ a = b := by
  have ht := h.tag_eq (r := some (.angular i a)) (s := some (.angular j b)) he
  simp only [Row.tag] at ht
  have hl := h.low_of_nonneg (r := some (.angular i a)) hp.le
  simp only [Row.low, Key.low, decide_eq_true_eq] at hl
  have hij : i = j := by
    by_cases ha : a.deg = 1
    · rw [h.angular_pos ha hp, h.angular_pos (by omega) (hp.trans_eq he)]
    · apply h.b_strict.injective
      simpa [Key.rate, a.dot_zero (by omega), b.dot_zero (by omega)] using he
  subst j
  exact ⟨rfl, h.dot_inj (by omega) (by simpa [Key.rate] using he)⟩

theorem simple {r s : Row c} (hp : 0 < r.rate v) (he : r.rate v = s.rate v) : r = s := by
  have hq := hp.trans_eq he
  have ht := h.tag_eq he
  match r, s with
  | none, _ | some .vert, _ => exact False.elim ((lt_irrefl (0 : ℝ)) hp)
  | _, none | _, some .vert => exact False.elim ((lt_irrefl (0 : ℝ)) hq)
  | some (.pure a), some (.pure b) =>
    simp only [Row.tag] at ht
    rw [show a = b from h.dot_inj (by omega) (by simpa [Row.rate, Key.rate] using he)]
  | some (.pure _), some (.angular _ _) | some (.angular _ _), some (.pure _) =>
    simp only [Row.tag] at ht; omega
  | some (.angular i a), some (.angular j b) =>
    obtain ⟨rfl, rfl⟩ := h.simple_angular hp he
    rfl

theorem target_angular' (w : Rates) (i : Fin 2) (a : AM c.N) :
    (target c w).1 (.angular i a) =
      if Key.rate v (c := c) (.angular i a) = 0 then w.b i else 0 := by
  simp only [target_angular, h.angular_rate]
  have e : a.list = [i] ↔ a = AM.single h.one i := by
    constructor
    · intro he
      obtain ⟨j, rfl⟩ := AM.single_of_deg h.one (a := a) (by rw [← AM.length_list, he]; rfl)
      rw [show j = i by simpa using he]
    · rintro rfl; simp
  simp only [e]

theorem target_zero (w : Rates) (r : Row c) (hr : r.rate v ≠ 0) :
    r.get (target c w) = 0 := by
  match r with
  | none | some .vert => exact (hr rfl).elim
  | some (.pure a) => exact target_pure ..
  | some (.angular i a) =>
    simp [Row.get, h.target_angular', show Key.rate v (c := c) (.angular i a) ≠ 0 from hr]

def select (h : Good c v) (x : Frame c) : Rates :=
  ![x.1 .vert, x.1 (.angular 0 (AM.single h.one 0)), x.1 (.angular 1 (AM.single h.one 1)), x.2]

theorem target_select (x : Frame c) (r : Row c) (hr : r.rate v = 0) :
    r.get (target c (h.select x)) = r.get x := by
  match r with
  | none => rfl
  | some .vert => simp only [Row.get, target_vert]; rfl
  | some (.pure a) => exact (h.pure_rate hr).elim
  | some (.angular i a) =>
    rw [Row.rate] at hr
    dsimp only [Row.get]
    rw [h.target_angular', ite_eq_left hr, (h.angular_rate _ _).mp hr]
    fin_cases i <;> rfl

theorem select_target (w : Rates) : h.select (target c w) = w := by
  unfold select
  simp_rw [target_vert, target_angular, AM.single_list, ite_true]
  funext i; fin_cases i <;> rfl

theorem target_of_support (x : Frame c) (hx : ∀ r : Row c, r.rate v ≠ 0 → r.get x = 0) :
    target c (h.select x) = x := by
  refine Row.ext (fun r => ?_)
  by_cases hr : r.rate v = 0
  · exact h.target_select x r hr
  · rw [h.target_zero _ _ hr, hx _ hr]

end Good

/-- Eliminate non-neutral rows for an evolution in action coordinates,
possibly with rate correction. `kill` should individually rule out a
nonzero homogeneous evolution in such a row, e.g. by periodicity. -/
theorem Good.nonneutral (hv : Good c v)
    {A : ℝ → Frame c →L[ℝ] Frame c} (ha : ∀ t, ∃ P, FrameMatrix v P (A t))
    {dv : Rates} {y : ℝ → Frame c}
    (hy : ∀ t, HasDerivAt y (A t (y t) - target c dv) t)
    (kill : ∀ r : Row c, r.rate v ≠ 0 →
      (∀ t, HasDerivAt (fun t => r.get (y t)) (r.rate v * r.get (y t)) t) →
      ∀ t, r.get (y t) = 0) (r : Row c) (hr : r.rate v ≠ 0) :
    ∀ t, r.get (y t) = 0 := by
  induction r using (measure Row.height).wf.induction with
  | _ r ih =>
    apply kill r hr
    intro u
    obtain ⟨_, m⟩ := ha u
    have a := m.triangular r (y u - target c (hv.select (y u))) (by
      intro s lt
      rw [Row.sub]
      by_cases h : s.rate v = 0
      · rw [hv.target_select _ s h, sub_self]
      · rw [hv.target_zero _ s h, ih s lt h, sub_self])
    rw [map_sub, m.neutral, sub_zero, Row.sub, hv.target_zero _ r hr, sub_zero] at a
    have d := r.get_deriv (hy u)
    rw [Row.sub, hv.target_zero _ r hr, sub_zero, a] at d
    exact d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
