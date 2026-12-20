module
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Fee
public import OAI.NumberTheory.BSD.Cat.Grid.NetDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.NumberTheory.BSD.Prob.Degree.Deriv
import OAI.NumberTheory.BSD.Prob.Degree.Compare
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.G
open HeckeWeil.AR MeasureTheory
open scoped Filter

variable {L : Type*} [RankLat L] (D : Degree L)

def boost (w : ℝ) (x : L) : Degree L :=
  D.fee (fun _ : Unit => x) (fun _ => w)

def Attains : Prop :=
  ∀ (w : ℝ), 0 ≤ w → ∀ x, D.reg x → ∀ᵐ t : ℝ, ∃ a, (boost D w x).Opt t a

variable {I : Type} [LinearOrder I] (k K : ℝ) (G C : Net I L)

/-- Optimized filtration, penalty between k and K. -/
structure Stalled : Prop where
  nn : 0 ≤ k
  le : k ≤ K
  reg : ∀ s, D.reg (C s)
  opt : ∀ s, s ≠ ⊥ → s ≠ ⊤ →
    ∃ t ∈ Set.Icc k K, (boost D (k + K) (G s)).Opt t (C s)


variable {D k K G C} {w : ℝ}

@[simp] lemma reg_boost (x : L) : (boost D w x).reg = D.reg := rfl

lemma d_boost {a : L} (hw : 0 ≤ w) (x : L) (ha : D.reg a) :
    (boost D w x).d a = D.d a + w * len (a ⊓ x) := by
  rw [boost, D.d_fee _ (fun _ => hw) ha]
  simp

private lemma below_boost (D : Degree L) (hw : 0 ≤ w) {x y : L} (h : x ≤ y) :
    (boost D w x).Below (boost D w y) := by
  refine ⟨fun _ => Iff.rfl, fun {a b} ha hb hab => ?_⟩
  rw [reg_boost] at ha hb
  rw [d_boost hw _ hb, d_boost hw _ ha, d_boost hw _ hb, d_boost hw _ ha]
  have e := mul_le_mul_of_nonneg_left (gap_mono_left (inf_le_inf_left b h) a) hw
  rw [gap_eq, gap_eq, inf_right_comm b x, inf_right_comm b y, inf_eq_right.mpr hab] at e
  cash

/-- Constructor from a monotone family. -/
def netMk {I : Type} [LinearOrder I] (f : LowerSet I → L)
    (h : Monotone f) (h₀ : f ⊥ = ⊥) (h₁ : f ⊤ = ⊤) : Net I L where
  toFun := f
  map_inf' := h.map_inf
  map_sup' := h.map_sup
  map_bot' := h₀
  map_top' := h₁


theorem exists_stalled [Finite I] (ha : Attains D) (reg : ∀ s, D.reg (G s))
    (hk : 0 ≤ k) (h : k < K) : ∃ C, Stalled D k K G C := by
  classical
  let E (s) := boost D (k + K) (G s)
  have hw := add_nonneg hk (hk.trans h.le)
  have freq : ∃ᶠ t : ℝ in ae volume, t ∈ Set.Icc k K := by
    simp only [Filter.Frequently, ae_iff, not_not]
    change volume (Set.Icc k K) ≠ 0
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne'
  have ae : ∀ᵐ t : ℝ, ∀ s, (E s).Opt t ((E s).weak t) := by
    have : Finite (LowerSet I) := Finite.of_injective (fun s => (s : Set I)) SetLike.coe_injective
    refine ae_all_iff.mpr fun s => ?_
    have diff : ∀ᵐ t : ℝ, DifferentiableAt ℝ (E s).call t :=
      (E s).countable_not_differentiableAt_call.measure_zero _
    filter_upwards [ha _ hw _ (reg s), diff] with t ht hd
    obtain ⟨x, hx⟩ := ht
    exact (hx.eq_weak hd) ▸ hx
  obtain ⟨t, ht, opt⟩ := (freq.and_eventually ae).exists
  let f (s : LowerSet I) := if s = ⊥ ∨ s = ⊤ then G s else (E s).weak t
  have mono : Monotone f := by
    intro s s' le
    rcases le.eq_or_lt with rfl|lt
    · exact le_rfl
    by_cases hs : s = ⊥
    · simp [hs, f]
    by_cases hs' : s' = ⊤
    · simp [hs', f]
    simp only [f, hs, hs', (bot_le.trans_lt lt).ne', (lt.trans_le le_top).ne, or_self, ↓reduceIte]
    have b : (E s).Below (E s') := below_boost D hw (G.mono le)
    exact le_sup_left.trans
      (Degree.Opt.le_weak (b.uncross (opt s) (opt s') le_rfl le_rfl le_rfl).2.1)
  refine ⟨netMk f mono (by simp [f]) (by simp [f]), hk, h.le, fun s => ?_, fun s hb ht' => ⟨t, ht, ?_⟩⟩
  · change D.reg (f _)
    unfold f
    split
    · exact reg s
    · exact (opt s).reg
  · change (E _).Opt t (f _)
    simpa [f, hb, ht'] using opt s

section gaps
variable {a x b : L}

private lemma gup (g : L) (ha : a ≤ x) (hb : x ≤ b) :
    gap x (a ⊔ (b ⊓ g)) =
    len x - len a - (len (x ⊓ g) - len (a ⊓ g)) := by
  rw [gap_eq_sup, ← sup_assoc, sup_eq_left.mpr ha]
  have r := len_val x (b ⊓ g)
  have s := len_val a (b ⊓ g)
  rw [← inf_assoc, inf_eq_left.mpr hb] at r
  rw [← inf_assoc, inf_eq_left.mpr (ha.trans hb)] at s
  cash

private lemma gdn (g : L) (ha : a ≤ x) (hb : x ≤ b) :
    gap (a ⊔ (b ⊓ g)) x =
      len (b ⊓ g) - len (x ⊓ g) := by
  rw [gap_eq_sup, sup_comm _ x, ← sup_assoc, sup_eq_left.mpr ha, sup_comm,
    ← gap_eq_sup, gap_eq, inf_comm _ x, ← inf_assoc, inf_eq_left.mpr hb]
end gaps

namespace Stalled

variable (h : Stalled D k K G C) {x : L} {t : ℝ}
include h

private lemma test {s} (hb : s ≠ ⊥) (ht : s ≠ ⊤) (hx : D.reg x) :
    ∃ p ∈ Set.Icc k K,
      D.d x - D.d (C s) + (k+K) * (len (x ⊓ G s) - len (C s ⊓ G s)) ≤
        p * (len x - len (C s)) := by
  obtain ⟨p, hp, opt⟩ := h.opt s hb ht
  refine ⟨p,hp,?_⟩
  have r := (boost D (k+K) (G s)).le_call hx p
  have hw := add_nonneg h.nn (h.nn.trans h.le)
  rw [← Degree.Opt.eq opt, d_boost hw _ hx, d_boost hw _ (h.reg s)] at r
  cash

open scoped Classical in
lemma up (ht : K ≤ t) (i : I) (hx : D.reg x) (ha : C.lo i ≤ x) (hb : x ≤ C.hi i) :
    D.d x - D.d (C.lo i) + k * (len x - len (C.lo i)) -
        (t+k) * gap x (C.lo i ⊔ (C.hi i ⊓ G.lo i)) ≤
      if LowerSet.Iio i = ⊥ then D.call t else 0 := by
  have neq : LowerSet.Iio i ≠ ⊤ := fun e =>
    (LowerSet.single_Iio_Iic i).out (e.symm ▸ LowerSet.mem_top)
  replace ht := mul_le_mul_of_nonneg_right (add_le_add_left ht k)
    (gap_nonneg x (C.lo i ⊔ (C.hi i ⊓ G.lo i))) -- only non-endpoint
  simp only [Net.lo] at ht ha ⊢
  split
  · rename_i eq
    rw [eq, map_bot, map_bot, inf_bot_eq, sup_bot_eq, gap_of_ge bot_le, len_bot, D.d_bot]
    cash only [D.le_call hx t]
  · rename_i ne
    obtain ⟨p, hp, r⟩ := h.test ne neq hx
    rw [gup _ ha hb] at ht ⊢
    cash only [r, ht, mul_le_mul_of_nonneg_right hp.2 (sub_nonneg.mpr (len_mono ha))]

open scoped Classical in
lemma down (ht : K ≤ t) (i : I) (hx : D.reg x) (ha : C.lo i ≤ x) (hb : x ≤ C.hi i) :
    D.d x - D.d (C.hi i) + k * (len (C.hi i) - len x) -
        (t+k) * gap (C.lo i ⊔ (C.hi i ⊓ G.hi i)) x ≤
      if LowerSet.Iic i = ⊤ then D.put (-t) else 0 := by
  have neq : LowerSet.Iic i ≠ ⊥ := fun e =>
    LowerSet.notMem_bot (e ▸ (LowerSet.single_Iio_Iic i).mem)
  replace ht := mul_le_mul_of_nonneg_right (add_le_add_left ht k)
    (gap_nonneg (C.lo i ⊔ (C.hi i ⊓ G.hi i)) x)
  simp only [Net.hi] at ht hb ⊢
  split
  · rename_i eq
    rw [eq, map_top, map_top, inf_top_eq, sup_top_eq, gap_of_ge le_top, D.put_eq,
      len_top]
    cash only [D.le_call hx (-t)]
  · rename_i ne
    obtain ⟨p, hp, r⟩ := h.test neq ne hx
    rw [gdn _ ha hb] at ht ⊢
    cash only [r, ht, mul_le_mul_of_nonneg_right hp.1 (sub_nonneg.mpr (len_mono hb))]

end Stalled
end OAI.NumberTheory.BSD.C11.G
