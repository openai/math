module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.DimDef

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Ad.Dim

variable {I : Type*} {u : Ultrafilter I}
variable {x y : Dim u}

namespace DPoint

/-! Tactic support. Discover u from a propositional combination of Dim comparisons,
then translate to eventual real comparisons. -/

class Uses (_ : Prop) {I : outParam (Type*)} (_ : outParam (Ultrafilter I)) : Prop

variable {P Q : Prop}

instance : Uses (x = y) u where
instance : Uses (x ≤ y) u where
instance : Uses (x < y) u where
instance : Uses (x ≠ y) u where
instance [Uses P u] : Uses (¬ P) u where
instance [Uses Q u] : Uses (P ∧ Q) u where
instance [Uses P u] : Uses (P ∧ Q) u where
instance [Uses Q u] : Uses (P ∨ Q) u where
instance [Uses P u] : Uses (P ∨ Q) u where
instance [Uses Q u] : Uses (P ↔ Q) u where
instance [Uses P u] : Uses (P ↔ Q) u where
instance [Uses Q u] : Uses (P → Q) u where
instance [Uses P u] : Uses (P → Q) u where

class Rep (x : Dim u) (f : outParam (I → ℝ)) : Prop where
  at_eq : x.atPoint = f

instance (priority := low) : Rep x x.atPoint := ⟨rfl⟩
instance (s : ℝ) : Rep (ofReal u s) (fun _ => s) := ⟨by ext; simp⟩
instance : Rep (0 : Dim u) (fun _ => 0) := ⟨by ext; simp⟩
instance : Rep (1 : Dim u) (fun _ => 1) := ⟨by ext; simp⟩
instance (n : ℕ) : Rep (n : Dim u) (fun _ => n) := ⟨by ext; simp⟩
instance (n : ℤ) : Rep (n : Dim u) (fun _ => n) := ⟨by ext; simp⟩
instance (n : ℕ) [n.AtLeastTwo] : Rep (ofNat(n) : Dim u) (fun _ => ofNat(n)) := ⟨by ext; simp⟩

class Translates (u : Ultrafilter I) (P : Prop) (p : outParam (I → Prop)) : Prop where
  iff_ev : P ↔ ∀ᶠ i in u, p i

section
variable {f g : I → ℝ} [X : Rep x f] [Y : Rep y g]

instance : Rep (x + y) (fun i => f i + g i) :=
  ⟨by rw [← X.at_eq, ← Y.at_eq]; ext; simp⟩

instance : Rep (x - y) (fun i => f i - g i) :=
  ⟨by rw [← X.at_eq, ← Y.at_eq]; ext; simp⟩

instance : Rep (-x) (fun i => -f i) :=
  ⟨by rw [← X.at_eq]; ext; simp⟩

instance (s : ℕ) : Rep (s • x) (fun i => s * f i) :=
  ⟨by rw [← X.at_eq]; ext; simp⟩

instance (n : ℕ) [n.AtLeastTwo] : Rep (ofNat(n) • x) (fun i => ofNat(n) * f i) :=
  ⟨by rw [← X.at_eq]; ext; simp⟩

instance (s : ℤ) : Rep (s • x) (fun i => s * f i) :=
  ⟨by rw [← X.at_eq]; ext; simp⟩

instance (s : ℝ) : Rep (s • x) (fun i => s * f i) :=
  ⟨by rw [← X.at_eq]; ext; simp⟩

instance : Translates u (x = y) (fun i => f i = g i) :=
  ⟨by rw [← X.at_eq, ← Y.at_eq]; exact eq_iff⟩

instance : Translates u (x ≤ y) (fun i => f i ≤ g i) :=
  ⟨by rw [← X.at_eq, ← Y.at_eq]; exact le_iff⟩

instance : Translates u (x < y) (fun i => f i < g i) :=
  ⟨by rw [← X.at_eq, ← Y.at_eq]; exact lt_iff⟩

instance : Translates u (x ≠ y) (fun i => f i ≠ g i) :=
  ⟨by rw [← X.at_eq, ← Y.at_eq]; simp only [Ne, eq_iff, Ultrafilter.eventually_not]⟩

end

instance (priority := low) : Translates u P (fun _ => P) := ⟨by simp⟩

section
variable {p q : I → Prop} [h : Translates u P p] [k : Translates u Q q]

instance : Translates u (¬ P) (fun i => ¬ p i) :=
  ⟨by rw [h.iff_ev, Ultrafilter.eventually_not]⟩

instance : Translates u (P ∧ Q) (fun i => p i ∧ q i) :=
  ⟨by rw [h.iff_ev, k.iff_ev, eventually_and]⟩

instance : Translates u (P ∨ Q) (fun i => p i ∨ q i) :=
  ⟨by rw [h.iff_ev, k.iff_ev, Ultrafilter.eventually_or]⟩

instance : Translates u (P → Q) (fun i => p i → q i) :=
  ⟨by simp only [imp_iff_not_or, h.iff_ev, k.iff_ev, Ultrafilter.eventually_or, Ultrafilter.eventually_not]⟩

instance : Translates u (P ↔ Q) (fun i => p i ↔ q i) :=
  ⟨by simp only [iff_iff_implies_and_implies, imp_iff_not_or, h.iff_ev, k.iff_ev,
    eventually_and, Ultrafilter.eventually_or, Ultrafilter.eventually_not]⟩

end

theorem force [Uses P u] {p : I → Prop} [h : Translates u P p] (h' : ∀ i, p i) : P :=
  h.iff_ev.mpr (Eventually.of_forall h')

end DPoint

/-- `dpoint [h,k]` changes goal `g` to the real pointwise calculation
`∀ i, h_i → k_i → g_i`, using a fixed linear section to represent
dimension values. Accepts propositional combinations too. -/
syntax &"dpoint" (" [" term,* "]")? : tactic

macro_rules
| `(tactic| dpoint) => `(tactic| refine DPoint.force ?_)
| `(tactic| dpoint [$hs,*]) => do
  let mut tac ← `(tactic| dpoint)
  for h in hs.getElems do
    tac ← `(tactic| (have temp := $h; revert temp; $tac))
  return tac

/-- `linarith only` after `dpoint`. Supply **all** the hypotheses explicitly;
they may include real inequalities or equalities. Goal must not be a function. -/
syntax &"dlinarith" (" [" term,* "]")? : tactic

macro_rules
| `(tactic| dlinarith) => `(tactic| dlinarith [])
| `(tactic| dlinarith [$hs,*]) => do
  let ns ← hs.getElems.mapM fun _ => Lean.MonadQuotation.withFreshMacroScope `(ident| hyp)
  `(tactic| (dpoint [$hs,*]; intro i $ns*; linarith only [$ns,*]))

/-- Like `dlinarith`, uses `linarith!`. -/
syntax &"dlinarith!" (" [" term,* "]")? : tactic

macro_rules
| `(tactic| dlinarith!) => `(tactic| dlinarith! [])
| `(tactic| dlinarith! [$hs,*]) => do
  let ns ← hs.getElems.mapM fun _ => Lean.MonadQuotation.withFreshMacroScope `(ident| hyp)
  `(tactic| (dpoint [$hs,*]; intro i $ns*; linarith! only [$ns,*]))

example (h : y ≥ x) : x + y ≤ 2 • y := by dlinarith [h]
example (h : x < y) (k : 3 • y = 1) : x + y + x < 1 := by dlinarith [h, k]

noncomputable section

open Topology

instance : CharZero (Dim u) where
  cast_injective m n h := by
    rw [← ofReal_natCast, ← ofReal_natCast, ofReal_eq] at h
    exact_mod_cast h

/-! ## Finite dimensions -/

def Small (x : Dim u) : Prop := ∃ t : ℝ, x = ofReal u t

def real (x : Dim u) : ℝ := by
  classical
  exact if h : x.Small then h.choose else 0

@[simp] lemma small_ofReal (t : ℝ) : (ofReal u t).Small := ⟨t, rfl⟩

@[simp] lemma small_zero : (0 : Dim u).Small := ⟨0, (ofReal_zero _).symm⟩
@[simp] lemma small_one : (1 : Dim u).Small := ⟨1, rfl⟩

lemma Small.ofReal_real (hx : x.Small) : ofReal u x.real = x := by
  rw [real, _root_.dite_eq_left hx]; exact hx.choose_spec.symm

@[simp] lemma real_ofReal (t : ℝ) : (ofReal u t).real = t :=
  ofReal_eq.mp (small_ofReal t).ofReal_real

@[simp] lemma real_zero : (0 : Dim u).real = 0 := by rw [← ofReal_zero, real_ofReal]
@[simp] lemma real_one : (1 : Dim u).real = 1 := real_ofReal 1

lemma small_of_bounds {s t : ℝ} (lo : ofReal u s ≤ x) (hi : x ≤ ofReal u t) : x.Small := by
  have h : Set.Icc s t ∈ u.map x.atPoint := by
    change ∀ᶠ i in u, s ≤ x.atPoint i ∧ x.atPoint i ≤ t
    simpa only [atPoint_ofReal] using (le_iff.mp lo).and (le_iff.mp hi)
  obtain ⟨r, _, hr⟩ := isCompact_iff_ultrafilter_le_nhds'.mp isCompact_Icc _ h
  exact ⟨r, (mk_atPoint x).symm.trans (mk_eq_ofReal.mpr hr)⟩

namespace Small

lemma between {z : Dim u} (hx : x.Small) (hz : z.Small) (lo : x ≤ y) (hi : y ≤ z) : y.Small := by
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hz
  exact small_of_bounds lo hi

lemma of_nonneg_le (hy : y.Small) (lo : 0 ≤ x) (hi : x ≤ y) : x.Small :=
  small_zero.between hy lo hi

lemma add (hx : x.Small) (hy : y.Small) : (x + y).Small :=
  ⟨_, by rw [ofReal_add _ x.real y.real, hx.ofReal_real, hy.ofReal_real]⟩

lemma neg (hx : x.Small) : (-x).Small :=
  ⟨_, by rw [ofReal_neg _ x.real, hx.ofReal_real]⟩

lemma sub (hx : x.Small) (hy : y.Small) : (x - y).Small := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma smul (hx : x.Small) (t : ℝ) : (t • x).Small :=
  ⟨_, by rw [ofReal_mul _ t x.real, hx.ofReal_real]⟩

lemma real_eq {t : ℝ} (hx : x.Small) : x.real = t ↔ x = ↑t := by
  rw [← ofReal_eq (u := u), hx.ofReal_real]

lemma real_le_real (hx : x.Small) (hy : y.Small) : x.real ≤ y.real ↔ x ≤ y := by
  rw [← ofReal_le (u := u), hx.ofReal_real, hy.ofReal_real]

lemma real_add (hx : x.Small) (hy : y.Small) : (x + y).real = x.real + y.real := by
  rw [(hx.add hy).real_eq, ofReal_add, hx.ofReal_real, hy.ofReal_real]

lemma real_sub (hx : x.Small) (hy : y.Small) : (x - y).real = x.real - y.real := by
  rw [(hx.sub hy).real_eq, ofReal_sub, hx.ofReal_real, hy.ofReal_real]

lemma real_smul (hx : x.Small) (t : ℝ) : (t • x).real = t * x.real := by
  rw [(hx.smul t).real_eq, ofReal_mul, hx.ofReal_real]

end Small

lemma exists_gap (h : x < y) : ∃ ε : ℝ, 0 < ε ∧ x + ↑ε ≤ y := by
  by_cases h1 : x + 1 ≤ y
  · exact ⟨1, zero_lt_one, h1⟩
  push Not at h1
  obtain ⟨ε, he⟩ := small_one.of_nonneg_le (sub_nonneg.mpr h.le) (by dlinarith [h1])
  exact ⟨ε, by dlinarith [h, he], by dlinarith [he]⟩

lemma le_of_eps (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ↑ε) : x ≤ y := by
  by_contra! hh
  obtain ⟨ε, he, h'⟩ := exists_gap hh
  dlinarith [he, h', h (ε/2) (half_pos he)]

lemma le_of_eps_smul {z : Dim u} (hz : z.Small)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ε • z) : x ≤ y := by
  obtain ⟨t, rfl⟩ := hz
  apply le_of_eps
  intro ε he
  by_cases ht : 0 < t
  · dlinarith [h (ε/t) (div_pos he ht), div_mul_cancel₀ ε ht.ne']
  · dlinarith [h 1 zero_lt_one, not_lt.mp ht, he]

/-! ## Mk inequalities -/

variable {f g : I → ℝ}

lemma mk_approx (u : Ultrafilter I) (f : I → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in u, |(mk u f).atPoint i - f i| < ε :=
  (mk_eq.mp (mk_atPoint (mk u f))).abs.eventually (gt_mem_nhds (by simpa))

lemma eventually_of_lt (h : mk u f < mk u g) : ∀ᶠ i in u, f i < g i := by
  obtain ⟨ε, he, h'⟩ := exists_gap h
  filter_upwards [le_iff.mp h', mk_approx u f (half_pos he), mk_approx u g (half_pos he)]
    with i hi hf hg
  rw [atPoint_add, atPoint_ofReal] at hi
  linarith [(abs_lt.mp hf).1, (abs_lt.mp hg).2]

lemma mk_mono (h : ∀ᶠ i in u, f i ≤ g i) : mk u f ≤ mk u g := by
  by_contra! hh
  obtain ⟨_, a, b⟩ := (h.and (eventually_of_lt hh)).exists
  exact b.not_ge a

lemma mk_le : mk u f ≤ mk u g ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, f i < g i + ε := by
  constructor
  · intro h ε he
    apply eventually_of_lt
    rw [mk_add, mk_const]
    dlinarith [h, he]
  · intro h
    apply le_of_eps
    intro ε he
    rw [← mk_const, ← mk_add]
    exact mk_mono ((h _ he).mono fun _ hi => hi.le)

lemma mk_lt : mk u f < mk u g ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in u, f i + ε ≤ g i := by
  rw [← not_le, mk_le, not_forall]
  simp only [not_forall, exists_prop, ← Ultrafilter.eventually_not, not_lt]

lemma mk_nonneg (h : ∀ᶠ i in u, 0 ≤ f i) : 0 ≤ mk u f := by
  rw [← ofReal_zero, ← mk_const]; exact mk_mono h

lemma mk_sum {α : Type*} (u : Ultrafilter I) (s : Finset α) (F : α → I → ℝ) :
    mk u (fun i => ∑ j ∈ s, F j i) = ∑ j ∈ s, mk u (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s h ih => simp_rw [Finset.sum_insert h, mk_add, ih]

lemma mk_max (u : Ultrafilter I) (f g : I → ℝ) :
    mk u (fun i => max (f i) (g i)) = max (mk u f) (mk u g) := by
  have h : ∀ᶠ i in u, f i ≤ g i ∨ g i ≤ f i := Eventually.of_forall fun i => le_total _ _
  rcases Ultrafilter.eventually_or.mp h with h | h
  · rw [max_eq_right (mk_mono h)]
    exact mk_congr (h.mono fun _ hi => max_eq_right hi)
  · rw [max_eq_left (mk_mono h)]
    exact mk_congr (h.mono fun _ hi => max_eq_left hi)

lemma mk_min (u : Ultrafilter I) (f g : I → ℝ) :
    mk u (fun i => min (f i) (g i)) = min (mk u f) (mk u g) := by
  have h : ∀ᶠ i in u, f i ≤ g i ∨ g i ≤ f i := Eventually.of_forall fun i => le_total _ _
  rcases Ultrafilter.eventually_or.mp h with h | h
  · rw [min_eq_left (mk_mono h)]
    exact mk_congr (h.mono fun _ hi => min_eq_left hi)
  · rw [min_eq_right (mk_mono h)]
    exact mk_congr (h.mono fun _ hi => min_eq_right hi)

lemma mk_abs (u : Ultrafilter I) (f : I → ℝ) :
    mk u (fun i => |f i|) = |mk u f| := by simp_rw [abs_eq_max_neg, mk_max, mk_neg]

end
end BSD.Ad.Dim

end OAI.NumberTheory.BirchSwinnertonDyer
