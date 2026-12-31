module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Scatter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Cast

/-!
# Hard tests for the torque divisibility lock
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial

variable {μ : Type}

open Classical in
def pointy (y : μ) (c : ℝ) (i : μ) := if i = y then (1:ℝ) else c

lemma pointy_tip (y : μ) (c : ℝ) : pointy y c y = 1 := by simp [pointy]
lemma pointy_side {i y : μ} (h : i ≠ y) (c : ℝ) : pointy y c i = c := by simp [pointy,h]

lemma pointy_nonneg (y : μ) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ pointy y c := fun i => by
  change 0 ≤ pointy y c i
  unfold pointy; split
  · exact zero_le_one
  · exact hc

def spindle (y : μ) (f : Poly μ) := ∀ i, i ≠ y → width f i = 0

def spear (x : μ → K) (y : μ) {c : ℝ} (hc : 0 ≤ c) : Spot μ :=
  ⟨x, pointy y c, pointy_nonneg y hc, True, ∅⟩

variable [Fintype μ] {x : μ → K} {i y : μ} {c : ℝ} {f : Poly μ}

open Classical in
def sides (y : μ) := Finset.univ.erase y

lemma sides_mem : i ∈ sides y ↔ i ≠ y := by simp [sides]

lemma spindle_patch (x : μ → K) (y : μ) (f : Poly μ) :
    spindle y (patch x (sides y) f) :=
  fun _ h => patch_free _ _ (sides_mem.mpr h)

lemma spindle.focus_moment (hf : spindle y f) (c : ℝ) {e : μ →₀ ℕ}
    (he : e ∈ (focus x f).support) : moment (pointy y c) e = e y := by
  rw [moment,Finset.sum_eq_single_of_mem y (Finset.mem_univ _),pointy_tip,one_mul]
  intro i _ hi
  have : width (focus x f) i = 0 := by rw [width_focus,hf i hi]
  rw [width_free this he,Nat.cast_zero,mul_zero]

lemma spindle.ceiling (hf : spindle y f) {a : ℝ} (h : High x (pointy y c) a f)
    (hne : f ≠ 0) : a ≤ width f y := by
  obtain ⟨e,he,_⟩ := deep_reached x (pointy y c) hne
  have := h _ he
  rw [hf.focus_moment c he] at this
  exact this.trans (by simpa [width_focus] using le_width he y)

lemma spindle.bar_dvd (hf : spindle y f) {a : ℝ} (h : High x (pointy y c) a f) :
    bar y (x y) ^ ⌈a⌉₊ ∣ f := by
  have d : focus x (bar y (x y) ^ ⌈a⌉₊) ∣ focus x f := by
    rw [map_pow,focus_bar,X_pow_dvd]
    intro e he
    rw [Nat.ceil_le,← hf.focus_moment c he]
    exact h _ he
  simpa [defocus] using map_dvd (focus (-x)) d

/-- Negative of the reward for depth certified by a spear. -/
def stinger (x : μ → K) (y : μ) (c : ℝ) (f : Poly μ) :=
  -min c (deep x (pointy y c) f)

lemma stinger_cap (hc : 0 ≤ c) : stinger x y c f ≤ 0 :=
  neg_nonpos.mpr (le_min hc (deep_nonneg (pointy_nonneg _ hc)))

theorem pays_spear (hx : ∀ i, i ≠ y → Low (x i)) (hc : 0 ≤ c) :
    Pays (spear x y hc) (stinger x y c) := by
  intro f hf
  refine scatter (s:=sides y) hf.1 (fun i hi => hx i (sides_mem.mp hi)) c
    (fun _ hi => pointy_side (sides_mem.mp hi) _) (fun _ => ?_)
    (tag y ⌈deep x (pointy y c) f⌉₊) ?_ ?_ (fun _ h => False.elim h)
  · rw [stinger,neg_neg]; exact min_le_left ..
  · apply tag_dvd
    exact (spindle_patch x y f).bar_dvd (high_deep.shrink (sides y))
  · intro _ _
    rw [stinger,neg_neg,tag_dot]
    change _ ≤ pointy y c y * _
    rw [pointy_tip,one_mul]
    exact (min_le_right ..).trans (Nat.le_ceil _)

lemma Case.checks_spear (C : Case μ) (hx : ∀ i, i ≠ y → Low (x i)) (hc : 0 ≤ c)
    {a : ℝ} (ha : a < -bill (stinger x y c) C.t) :
    C.Checks (fun n f => High x (pointy y c) (n.factorial * a) f) := by
  obtain ⟨d,hd⟩ := Weighs.exists_dial x (pointy_nonneg y hc)
  apply C.checks_trial ⟨_, (pays_spear hx hc).hard C.hu trivial hd (fun _ _ => stinger_cap hc)⟩
  intro F g hg
  change (↑g : Raw μ C.u) ∈ d.lit C.u F C.m C.a (0 - bill _ _) at hg
  rw [zero_sub] at hg
  exact mem_highRow.mp (hd.read C.hu ha hg)

omit [Fintype μ] in
lemma focus_constant (x : μ → K) (f : Poly μ) :
    (focus x f).coeff 0 = eval x f := by
  have : constantCoeff.comp (focus x).toRingHom = eval x := by
    ext <;> simp [focus_X]
  rw [← constantCoeff_eq]
  exact DFunLike.congr_fun this f

omit [Fintype μ] in
lemma eval_patch (x : μ → K) (s : Finset μ) (f : Poly μ) :
    eval x (patch x s f) = eval x f := by
  classical
  have e : (aeval x).comp (patch x s) = aeval x := by
    ext i : 1
    by_cases hi : i ∈ s <;> simp [patch_X,hi]
  rw [← aeval_eq_eval]
  exact DFunLike.congr_fun e f

lemma high_eval {w : μ → ℝ} (hw : 0 ≤ w) {a : ℝ}
    (ha : ∀ i, width f i ≠ 0 → a ≤ w i)
    (heval : eval x f = 0) : High x w a f := by
  intro e he
  have ne : e ≠ 0 := by
    rintro rfl
    exact mem_support_iff.mp he ((focus_constant ..).trans heval)
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp ne
  have fi : width f i ≠ 0 := by
    intro h
    rw [← width_focus x] at h
    exact hi (width_free h he)
  refine (ha i fi).trans (le_trans ?_ (moment_le hw i e))
  exact le_mul_of_one_le_right (hw i) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi)

structure Puncture (x : μ → K) (y : μ) (q : Poly μ) : Prop where
  root : eval x q = 0
  good : patch x (sides y) q ≠ 0

variable {q : Poly μ}

lemma Puncture.ne (h : Puncture x y q) : q ≠ 0 := by
  rintro rfl; exact h.good (map_zero _)

lemma Puncture.lower (h : Puncture x y q) (hc : 1 ≤ c) :
    1 ≤ deep x (pointy y c) q :=
  (high_iff h.ne).mp (high_eval (pointy_nonneg y (zero_le_one.trans hc))
    (by intro i _; unfold pointy; split <;> first | exact hc | exact le_rfl) h.root)

lemma Puncture.upper (h : Puncture x y q) (c : ℝ) :
    deep x (pointy y c) q ≤ width q y :=
  ((spindle_patch x y q).ceiling (high_deep.shrink _) h.good).trans (patch_width ..)

lemma Puncture.shrink (h : Puncture x y q) (hc : 0 ≤ c) :
    High x (pointy y c) c (patch x {y} q) :=
  high_eval (pointy_nonneg _ hc) (fun i hi => by
    have ne : i ≠ y := by rintro rfl; exact hi (patch_free _ _ (by simp))
    rw [pointy_side ne]) ((eval_patch ..).trans h.root)

/-- If elimination of the tip coordinate gives `r = f + q*b`, a high
order of `f` descends to `r`. Indeed plugging the tip raises the order
of `q` strictly, so `q*b` can't account for any lower order. -/
lemma Puncture.descend (h : Puncture x y q) (hc : width q y < c)
    {a : ℝ} (hf : High x (pointy y c) a f)
    {r b : Poly μ} (hr : width r y = 0) (eq : r = f + q*b) :
    High x (pointy y c) a r := by
  by_cases nr : r = 0
  · rw [nr]; exact .zero
  rw [high_iff nr]
  by_contra! low
  let d := deep x (pointy y c) r
  let e := deep x (pointy y c) q
  have hb : High x (pointy y c) (d-e) b := by
    have hqb : High x (pointy y c) d (q*b) := by
      rw [show q*b = r-f by rw [eq]; abel]
      exact high_deep.sub (hf.mono low.le)
    exact peel h.ne hqb (by dsimp [e]; linarith)
  have up : d < min a (c+(d-e)) :=
    lt_min low (by have : e < c := (h.upper c).trans_lt hc; linarith)
  apply up.not_ge
  apply (high_iff nr).mp
  have fix : patch x {y} r = r := patch_eq_of_free _ (by simpa)
  rw [← fix,eq,map_add,map_mul]
  exact ((hf.shrink _).mono (min_le_left ..)).add
    (((h.shrink ((width_nonneg q y).trans hc.le)).mul (hb.shrink _)).mono (min_le_right ..))

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
