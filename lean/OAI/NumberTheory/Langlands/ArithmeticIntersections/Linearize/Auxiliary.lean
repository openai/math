module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Calibration
public import OAI.NumberTheory.Langlands.ConeDefs
public import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.BTMetric.Projection
import OAI.Geometry.Langlands.BTDilations
import OAI.NumberTheory.Langlands.CAT0ParallelSet
import OAI.NumberTheory.Langlands.LMS.Centered
import Mathlib.Data.Fintype.BigOperators
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# The auxiliary Place

To realize a (possibly) non-neutral height with a given upper support,
add an auxiliary place admitting opposites. This lets us define mute
(the preferred neutral labels). Comparing at this place at the end leads
to an upper bound on profit in terms of the support.

We also include the shorter argument for neutral input, no opposite needed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Geometry.Langlands

open Arith LMS

variable {C : Ac.{0}} [Tensor C] [Rows C] {G : LMS C}
  {ι : Type} {n : ι → ℝ} {L : ι → LMS C} {R : ∀ i, G.Solar (L i)}
  {A B : Row C}

section

variable [∀ A, LampOK (G A)] [∀ A, Recognized (G A)]

/-- Can produce clear portraits at all finite families. -/
def Produces (G : LMS C) [∀ A, LampOK (G A)] [∀ A, Recognized (G A)] : Prop :=
  ∀ {ι : Type} [Fintype ι] {n : ι → ℝ} {L : ι → LMS C} {R : ∀ i, G.Solar (L i)},
    (∀ i, 0 < n i) → ∀ (H : G.Height n L R),
    H.Exact → H.Regular → (∀ A, Dense {x : G A | H.d x ≠ ⊥}) →
    ∀ (m : Tuner H), Prepared H ∧
      ∃ E, Full E ∧ Trimmed E ∧ ∃ P : Portrait m E, P.Clear

variable [JTheory.{0}] [Fintype ι] [G.Cone]

def neutralTuner (H : G.Height n L R) (hz : H.Neutral) : Tuner H where
  mute z := z = 0
  exists_mute _ := ⟨0, rfl⟩
  mul := by rintro _ _ _ _ rfl rfl; ext; simp
  top := by rintro _ _ rfl; rw [Ready.adjTop_zero, hz.top_zero]
  nonpos := by
    rintro _ _ rfl x
    simpa [Height.adj, (R _).laws.J_zero_right] using hz.nonpos x

theorem Produces.neutral [Rows.Regular C] [CompletionTheory.{0}] [G.Pure]
    (p : Produces G) (hn : ∀ i, 0 < n i) (H : G.Height n L R)
    (he : H.Exact) (hr : H.Regular) (hd : ∀ A, Dense {x : G A | H.d x ≠ ⊥})
    (hz : H.Neutral) :
    ∃ E : Arith, ∃ _ : Full E, Trimmed E ∧
      ∃ f : Forecast H E, ∀ X : C, Bundle.Neutral (R := E) (f.F X) := by
  obtain ⟨h, E, hf, ht, P, c⟩ := p hn H he hr hd (neutralTuner H hz)
  refine ⟨E, hf, ht, c.forecast h, fun X => ?_⟩
  cases X using wireCases with
  | zero X hX =>
    apply (Bundle.Neutral.zero E).of_iso
    exact (E.obj.map_isZero (P.F.map_isZero hX)).isoZero
  | row A =>
    change Bundle.Neutral (P.bundle A)
    constructor
    · rw [P.deg_bundle, hz.top_zero, mul_zero]
    · intro x
      rw [← Bundle.d_form]
      change (E.genForm (P.F A.obj)).d x ≤ _
      rw [← P.form_zero]
      exact P.mute rfl _

end

theorem Portrait.Clear.profit [Fintype ι] [∀ A, LampOK (G A)]
    {H : G.Height n L R} {m : Tuner H} {E : Arith} [Full E]
    {P : Portrait m E} (c : P.Clear)
    (i : ι) (hn : n i = 1) (y : L i A) (hy : IsScalarBound 0 y)
    (hm : m.mute (Ref.single i y hy)) (t : ℝ) :
    (P.bundle A).degree.profit t ≤ A.dim * gap (shift 0 (-t)) y := by
  refine Degree.profit_le _ fun x => ?_
  have hz := (IsScalarBound.refl (0 : L i A)).shift (-t)
  have net :
      (P.form (Ref.offset L A i (-t))).d x = (P.bundle A).degree.net t x := by
    rw [c.form_offset]
    change ((P.bundle A).form.shift (c.place i) (-t)).d x = _
    rw [Bundle.shift_form, Bundle.d_form, Bundle.d_shift, weight, hn,
      one_mul, mul_neg, mul_comm _ t, EReal.coe_neg]
    rfl
  rw [← net]
  refine (Form.d_mono (c.mono (Ref.single_mono i hz (hz.sup hy) le_sup_left)) x).trans ?_
  refine (Form.d_le_add (c.mono (Ref.single_mono i hy (hz.sup hy) le_sup_right)) x).trans ?_
  refine (add_le_add (P.mute hm _) le_rfl).trans ?_
  rw [P.form_single_deg, P.form_single_deg, hn, one_mul, one_mul,
    add_sub_add_left_eq_sub, zero_add, ← mul_sub, gap_eq]

namespace Auxiliary

def weights (n : ι → ℝ) : Option ι → ℝ
  | none => 1
  | some i => n i

@[reducible] def sites (L : ι → LMS C) (S : LMS C) : Option ι → LMS C :=
  Option.rec S L

variable {S : LMS C}

def suns (R : ∀ i, G.Solar (L i)) (e : G.Embedding S) :
    ∀ i, G.Solar (sites L S i)
  | none => e.toSolar
  | some i => R i

variable [G.Cone] [S.Cone] [JTheory.{0}] (e : G.Embedding S) [Fintype ι]

theorem supermod_all (H : G.Height n L R) (z : ∀ i, sites L S i A) :
    Supermodular fun x => H.d x +
      ↑(∑ i, weights n i * (suns R e i).J x (z i)) := by
  have k : Supermodular fun x : G A => (↑(e.toSolar.J x (z none)) : EReal) := by
    intro x y
    simp only [e.toSolar.laws.J_of_cone, Embedding.toSolar_apply,
      e.map_sup, e.map_inf, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact BTMetric.pairing_supermod_left ..
  simp only [Fintype.sum_option, weights, suns, one_mul, EReal.coe_add]
  simp_rw [add_comm (↑(e.toSolar.J _ _) : EReal), ← add_assoc]
  exact (H.ref_supermod .univ (fun i => z (some i))).add k

def height (H : G.Height n L R) :
    G.Height (weights n) (sites L S) (suns R e) :=
  { H with
    ref_supermod := by
      intro A s z
      classical
      let w : ∀ i, sites L S i A := fun i => if i ∈ s then z i else 0
      have eq (x : G A) :
          (∑ i, weights n i * (suns R e i).J x (w i)) =
          ∑ i ∈ s, weights n i * (suns R e i).J x (z i) := by
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · exact Finset.sum_congr rfl (fun i hi => by simp [w, hi])
        · intro i _ hi
          simp [w, hi, (suns R e i).laws.J_zero_right]
      simpa only [eq] using supermod_all e H w }

def restrict (H : G.Height n L R) (E : Arith) [Full E] [CompletionTheory.{0}]
    (f : Forecast (height e H) E) : Forecast H E where
  F := f.F
  v i := f.v (some i)
  weight i := f.weight _
  coprime := fun _ _ h => f.coprime (by simpa)
  generic := f.generic
  loc i := f.loc (some i)
  deg := f.deg
  lower := f.lower
  lamp_dense := f.lamp_dense
  calibration hx hx' :=
    let ⟨p,w,v,q⟩ := f.calibration hx hx'
    ⟨p,w,v,fun i => q (some i)⟩

end Auxiliary

/-- Opposite supply, with the reflected gap law. -/
def Mirrors (S : LMS C) : Prop :=
  ∀ {A} (x : S A), IsScalarBound 0 x →
    ∃ y : S A, IsScalarBound 0 y ∧ ConeOpposite x y ∧
      ∀ t, gap (shift 0 (-t)) y = gap x (shift 0 t)

namespace Auxiliary

variable {S : LMS C}

theorem emb_bound (e : G.Embedding S) {x : G A} (h : IsScalarBound 0 x) :
    IsScalarBound 0 (e x) := by
  obtain ⟨t, lo, hi⟩ := h
  refine ⟨t, ?_⟩
  simpa only [e.map_shift, e.map_zero] using And.intro (e.monotone A lo) (e.monotone A hi)

variable [S.Cone]

theorem rank_opp {x y : S A} (h : ConeOpposite x y) : rk x + rk y = 0 := by
  have k (t : ℝ) : t * rk x + t * rk y ≤ 0 := by
    simpa [pairing_shift] using h.sum_le (shift 0 t)
  linarith only [k 1, k (-1)]

theorem mul_opp {x x' : S A} {y y' : S B} (hx : ConeOpposite x x') (hy : ConeOpposite y y') :
    ConeOpposite (S.mul x y) (S.mul x' y') := by
  rw [ConeOpposite, coneAdd, ← S.mul_interp, ← S.mul_dilate]
  change S.mul (coneAdd _ _) (coneAdd _ _) = _
  rw [hx.add_eq, hy.add_eq, S.mul_zero_zero]

variable [G.Cone] [JTheory.{0}] [Fintype ι]

def tuner (H : G.Height n L R) (e : G.Embedding S) (hm : Mirrors S)
    (k : G.Section) (hb : ∀ A, IsScalarBound 0 (k A))
    (hdom : ∀ {A} (x : G A), H.d x ≤ ↑(pairing x (k A)))
    (htop : ∀ A, H.top A = rk (k A)) :
    Tuner (height e H) where
  mute {A} z := ConeOpposite (e (k A)) (z none) ∧ ∀ i, z (some i) = 0
  exists_mute A := by
    obtain ⟨y, hy, g, _⟩ := hm _ (emb_bound e (hb A))
    exact ⟨Ref.single none y hy, by rw [Ref.single_self]; exact g, fun i => by simp⟩
  mul := by
    rintro A B z w ⟨hz, hz'⟩ ⟨hw, hw'⟩
    constructor
    · rw [k.mul, e.map_mul]
      exact mul_opp hz hw
    · simp [hz', hw']
  top := by
    rintro A z ⟨g, hz⟩
    rw [Height.adjTop, Fintype.sum_option]
    simp only [weights, hz, rk_zero, mul_zero, Finset.sum_const_zero, one_mul, add_zero]
    change H.top A + _ = 0
    rw [htop, ← e.rk_map (k A)]
    exact rank_opp g
  nonpos := by
    rintro A z ⟨g, hz⟩ x
    rw [Height.adj, Fintype.sum_option]
    simp only [weights, suns, hz, (R _).laws.J_zero_right, mul_zero, Finset.sum_const_zero,
      one_mul, add_zero, e.toSolar.laws.J_of_cone, e.toSolar_apply]
    refine (add_le_add (hdom x) le_rfl).trans ?_
    rw [← EReal.coe_add, EReal.coe_nonpos]
    have p : pairing (e x) (e (k A)) = pairing x (k A) := by
      rw [pairing, pairing, e.dist_zero, e.dist_zero, e.dist_map]
    rw [← p]
    exact g.sum_le (e x)

end Auxiliary

open Auxiliary

theorem Produces.positive [G.Cone] [G.Pure] [∀ A, LampOK (G A)] [∀ A, Recognized (G A)]
    [JTheory.{0}] [CompletionTheory.{0}] [HaveHeight.{0,0}] [Fintype ι]
    (p : Produces G)
    {S : LMS C} [S.Cone] (e : G.Embedding S) (hm : Mirrors S)
    (hn : ∀ i, 0 < n i) (H : G.Height n L R) (he : H.Exact) (hr : H.Regular)
    (hd : ∀ A, Dense {x : G A | H.d x ≠ ⊥})
    (k : G.Section) (hb : ∀ A, IsScalarBound 0 (k A))
    (hdom : ∀ {A} (x : G A), H.d x ≤ ↑(pairing x (k A)))
    (htop : ∀ A, H.top A = rk (k A)) :
    ∃ E : Arith, ∃ _ : Full E, Trimmed E ∧ ∃ f : Forecast H E, f.Profit k := by
  let m := tuner H e hm k hb hdom htop
  have hn' : ∀ i, 0 < weights n i
    | none => zero_lt_one
    | some i => hn i
  obtain ⟨h, E, hf, ht, P, c⟩ := p hn' (height e H) ⟨he.d_mul⟩
    (HaveHeight.regular hr (fun _ => rfl) (fun _ => rfl)) hd m
  refine ⟨E, hf, ht, restrict e H E (c.forecast h), fun A t => ?_⟩
  obtain ⟨y, hy, g, gap⟩ := hm _ (emb_bound e (hb A))
  have hz : m.mute (Ref.single (A := A) none y hy) :=
    ⟨by rw [Ref.single_self]; exact g, fun i => by simp⟩
  rw [← e.gap_map, e.map_shift, e.map_zero, ← gap]
  exact c.profit none rfl y hy hz t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
