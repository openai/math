module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScatterBareLaw
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import Mathlib.MeasureTheory.Group.Integral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDHSum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Scalar integral estimates

For bare scattering (Beam.6),
we need to integrate on a ray in spacetime (event variable in
width units). Here we give value bounds ignoring oscillation.
For instance:

* `GateValid.scalar` adds input costs plus weight cost for the
  weighted scalar line integral, going through receipt labels.
* `GateValid.scalar_thin` gains by a transverse thin-support test.

Since two different input projections control the full event, the
product integrand decays rapidly, allowing readjustment of costs
just via subpower inputs.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section
open scoped Dominance Price
set_option autoImplicit false
open scoped Accelerate FastAdditive

section
namespace Scale

open MeasureTheory

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Enough for integral bounds:
continuous, a power bound, and negligible with weights
at infinity (outside subpower inputs). -/
structure Tails (K : Scale) (c : ℝ) (f : ℋ (E → F)) : Prop where
  continuous : Ev (Continuous f)
  pays : K.Pays c f
  tail (x : ℋ E) : ¬ K.Bd 0 x → ∀ n : ℕ, K.Negl ((1 + ‖x‖)^n • f x)

variable {K : Scale} {a b c c' d : ℝ} {f : ℋ (E → F)}

theorem band_cont [NormedSpace ℝ E] {ι : Type} [Axes E ι] [Finite ι]
    (hf : (View.all K E).Band 0 d c f) : Ev (Continuous f) := by
  simp only [continuous_iff_continuousAt, Ev.forall_iff]
  intro x
  exact (hf.uc x trivial 0 le_top).mono fun h => h.continuousAt

theorem Rapid.tails [NormedSpace ℝ E] {ι : Type} [Axes E ι] [Finite ι]
    (hf : K.Rapid d c f) :
    K.Tails c f :=
  ⟨band_cont hf.band, hf.pays, fun x hx => hf.far x hx []⟩

namespace Tails

theorem negl (h : K.Tails c f) (x : ℋ E) (hx : ¬ K.Bd 0 x) : K.Negl (f x) := by
  simpa using h.tail x hx 0

theorem weight (h : K.Tails c f) (x : ℋ E) (n : ℕ) :
    K.Bd (-c) ((1 + ‖x‖)^n • f x) := by
  by_cases hx : K.Bd 0 x
  · simpa using (((K.const_bd (1 : ℝ)).add hx.norm).pow n).smul (h.pays x)
  · exact h.tail x hx n _

theorem renew (hf : K.Tails c f)
    (h : ∀ x : ℋ E, K.Bd 0 x → K.Bd (-c') (f x)) :
    K.Tails c' f :=
  { hf with
    pays := fun x => by
      by_cases hx : K.Bd 0 x
      · exact h x hx
      · exact hf.negl x hx _ }

theorem mono (hf : K.Tails c f) (h : c' ≤ c) :
    K.Tails c' f := { hf with pays := hf.pays.mono h }

private noncomputable def envelope (t : ℝ) := ((1 + ‖t‖)^2)⁻¹

private theorem envelope_int : Integrable envelope := by
  have h : Integrable (fun t : ℝ => (1 + ‖t‖)^(-(2 : ℝ))) :=
    integrable_one_add_norm (by simp)
  unfold envelope
  simpa only [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖(_ : ℝ)‖), Real.rpow_two] using h

variable {u : ℋ (ℝ → F)}

private theorem kernel
    (h : ∀ t : ℋ ℝ, K.Bd c ((1 + ‖t‖)^2 • u t))
    (hb : c < b) :
    Ev (∀ t, ‖u t‖ ≤ K.val ^ b * envelope t) :=
  Ev.forall_iff.mpr fun t => (h t b hb).mono fun e => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm] at e
    exact (le_mul_inv_iff₀ (by positivity)).mpr e

private theorem kernel_bd
    (h : ∀ t : ℋ ℝ, K.Bd c ((1 + ‖t‖)^2 • u t)) :
    K.Bd c (∫ t, u t) := by
  apply (bd_integral_density (b := c) (w := envelope)
    (Ev.all fun _ => by unfold envelope; positivity) (Ev.all envelope_int) (K.const_bd _) ?_).mono
    (zero_add _).le
  simpa only [envelope, inv_inv]

theorem integrable (h : K.Tails c u) : Ev (Integrable u volume) := by
  evt [kernel (fun t => h.weight t 2) (lt_add_one _), h.continuous] with hk hc
  exact (envelope_int.const_mul _).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hk)

theorem integral (h : K.Tails c u) :
    K.Bd (-c) (∫ t, u t) := kernel_bd (fun t => h.weight t 2)

theorem integral_renew (hu : K.Tails c u)
    (h : ∀ t : ℋ ℝ, K.Bd 0 t → K.Bd b (u t)) :
    K.Bd b (∫ t, u t) := by simpa using (hu.renew (c' := -b) (by simpa using h)).integral

/-- Thin-support gain. Gain cost a since (in powers) support
is inside an interval at cost-a scale. Prove by rescaling about x:
for a positive, can assume x subpower and then after rescaling
the function still falls under the kernel bound. -/
theorem integral_thin (hu : K.Tails c u) {x : ℋ ℝ}
    (h : ∀ t : ℋ ℝ, K.Bd 0 t → ¬ K.Bd (-a) (t - x) → K.Negl (u t)) :
    K.Bd (-(c + a)) (∫ t, u t) := by
  rcases le_or_gt a 0 with ha|ha
  · exact hu.integral.mono (by price)
  by_cases hx : ¬ K.Bd 0 x
  · exact hu.integral_renew fun t ht => h t ht (fun e =>
      hx (by simpa using ht.sub (e.mono (by price)))) _
  have hx := not_not.mp hx
  let r : ℋ ℝ := K.val ^ (-a)
  have hr : K.Mag (-a) r := K.pow_mag _
  have hk (t : ℋ ℝ) : K.Bd (-c) ((1 + ‖t‖)^2 • u (x + r*t)) := by
    by_cases ht : K.Bd 0 t
    · dominance only [ht, hu.pays (x+r*t)]
    by_cases he : K.Bd 0 (x + r*t)
    · have hv := h _ he (by simp only [add_sub_cancel_left]; dominance only [ht, hr])
      dominance only [hx, he, hv, hr]
    · dominance only [hu.tail _ he 2, hx, hr]
  have hv := hr.1.smul (kernel_bd (u := fun t => u (x+r*t)) hk)
  apply (hv.mono (by price)).congr
  evt []
  rw [Measure.integral_comp_mul_left (fun y => u (x+y)), integral_add_left_eq_self]
  have rp : 0 < r := Real.rpow_pos_of_pos K.pos _
  rw [abs_of_pos (inv_pos.mpr rp), smul_inv_smul₀ rp.ne']

variable {D : Type} [NormedAddCommGroup D]

theorem tail_of (hf : K.Tails c f) {x : ℋ D} {y : ℋ E}
    (h : K.g.Dom x (1 + ‖y‖)) (hx : ¬ K.Bd 0 x) (n : ℕ) :
    K.Negl ((1 + ‖x‖)^n • f y) := by
  have hy : ¬ K.Bd 0 y := by dominance only [hx, h]
  have h1 : K.g.Dom (1 + ‖x‖) (1 + ‖y‖) := by dominance only [h]
  dominance only [h1.pow n, hf.tail y hy n]

theorem compose (hf : K.Tails c f) {g : ℋ (D → E)} (hc : Ev (Continuous g))
    (h : ∀ x : ℋ D, K.g.Dom x (1 + ‖g x‖)) : K.Tails c (fun x => f (g x)) :=
  ⟨by evt [hf.continuous, hc] with f g; exact f.comp g,
   fun _ => hf.pays _, fun x => hf.tail_of (h x)⟩

private lemma snd (z : ℋ (E × ℝ)) :
    K.g.Dom z.2 (1 + ‖z‖) := by
  dominance only [show Ev (‖z.2‖ ≤ ‖z‖) from Ev.all (le_max_right ..)]

/-- Integrate in the last variable. Decay is jointly in the pair,
so the same majorization works with any polynomial weights on x. -/
theorem fibre {w : ℋ (E × ℝ → F)} (h : K.Tails c w) :
    K.Tails c (fun x => ∫ t, w (x, t)) := by
  have hz (x : ℋ E) : K.Tails c (fun t => w (x, t)) :=
    h.compose (Ev.all (by intro; fun_prop)) fun t => snd (x, t)
  refine ⟨?_, fun x => (hz x).integral, ?_⟩
  · have hk : Ev (∀ x t, ‖w (x, t)‖ ≤ K.val ^ (-c+1) * envelope t) :=
      Ev.forall_iff.mpr fun x =>
        kernel (u := fun t => w (x, t)) (fun t => (hz x).weight t 2) (lt_add_one _)
    evt [hk, h.continuous] with hk hc
    exact continuous_of_dominated
      (fun _ => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun x => Filter.Eventually.of_forall (hk x))
      (envelope_int.const_mul _)
      (Filter.Eventually.of_forall fun t => hc.comp (continuous_id.prodMk continuous_const))
  · intro x hx n b
    apply (kernel_bd (u := fun t => (1 + ‖x‖)^n • w (x, t)) (c := b) ?_).congr
    · evt []; exact integral_smul ..
    intro t
    have hx' : ¬ K.Bd 0 (x, t) := fun h => hx (h.mono_left (Ev.all (le_max_left ..)))
    apply (h.tail _ hx' (2+n) b).mono_left
    evt []
    rw [smul_smul, norm_smul, norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply le_trans _ (le_abs_self _)
    rw [Real.norm_of_nonneg (by positivity), pow_add]
    gcongr
    · exact le_max_right ..
    · exact le_max_left ..

theorem truncate {u : ℋ (ℝ → F)} {c : ℝ} (h : K.Tails c u)
    {a b : ℋ ℝ} (hab : ∀ t : ℋ ℝ, K.Bd 0 t → Ev (t ∈ Set.Ioc a b)) :
    K.Negl ((∫ t, u t) - ∫ t in a..b, u t) := by
  classical
  intro d
  refine (kernel_bd (c := d) (u := (Set.Ioc a b)ᶜ.indicator u) ?_).congr ?_
  · intro t
    by_cases e : Ev (t ∈ Set.Ioc a b)
    · exact Scale.Bd.zero.congr (by evt [e]; simp [e])
    · exact (h.tail t (fun ht => e (hab t ht)) 2 d).congr
        (by evt [Ev.not_iff.mpr e] with e; simp [e])
  · evt [hab _ (K.const_bd (0 : ℝ)), h.integrable] with e i
    rw [intervalIntegral.integral_of_le (e.1.le.trans e.2),
      integral_indicator measurableSet_Ioc.compl]
    exact setIntegral_compl measurableSet_Ioc i

theorem weighted {K : Scale}
    {v w : ℋ (D → ℂ)} {b c : ℝ}
    (hv : K.Tails c v) (hw : K.Pays b w) (hc : Ev (Continuous w)) :
    K.Tails (c+b) (fun z => w z * v z) :=
  ⟨by evt [hc, hv.continuous] with f g; exact f.mul g,
    fun z => ((hw z).mul (hv.pays z)).mono (by price),
    fun z hz n => by simp only [← mul_smul_comm]; exact (hw z).modt.mul_negl (hv.tail z hz n)⟩

end Tails
end Scale
end

section
namespace Fifth

/-! ### Paying per factor -/

namespace RowCost
variable {r : ℋ Far.Row} {P Q : (ℋ Addr) → ℝ → Prop} {c d : ℝ}

theorem extract (h : RowCost r c P) {i : ℋ Addr} (hi : Ev (i ∈ r.inputs)) : ∃ b, P i b := by
  obtain ⟨_, _, h⟩ := h
  exact (h i hi).imp fun _ => And.right

/-- Refine information on one leaf. -/
theorem boost (h : RowCost r c P) {i : ℋ Addr} (hi : Ev (i ∈ r.inputs))
    (one : ∀ j : ℋ Addr, Ev (j = i) → ∀ b, P j b → Q j (b + d))
    (other : ∀ j : ℋ Addr, Ev (j ∈ r.inputs) → Ev (j ≠ i) → ∀ b, P j b → Q j b) :
    RowCost r (c + d) Q := by
  obtain ⟨p, hp, h⟩ := h
  refine ⟨fun j => p j + if j = i then d else 0, ?_, ?_⟩
  · evt [hp, hi]
    simpa [Finset.sum_add_distrib, hi] using hp
  intro j hj
  obtain ⟨b, hb, H⟩ := h j hj
  by_cases he : Ev (j = i)
  · exact ⟨_, by evt [hb, he]; rw [hb, ite_eq_left he], one j he _ H⟩
  have e := Ev.not_iff.mpr he
  exact ⟨b, by evt [hb, e]; simp [hb, e], other j hj e b H⟩

/-- Multiply factor estimates, adding the prices. -/
theorem product {E : Type} [CommMonoid E] (B : ℝ → (ℋ E) → Prop)
    (unit : B 0 1)
    (mul : ∀ {a b : ℝ} {x y : ℋ E}, B a x → B b y → B (a+b) (x*y))
    (congr : ∀ {a b : ℝ} {x y : ℋ E}, B a x → b ≤ a → Ev (x = y) → B b y)
    {F : ℋ (Addr → E)} (arity : Ev (r.inputs.card = 3 ∨ r.inputs.card = 4))
    (h : RowCost r c (fun i a => B a (F i))) :
    B c (∏ i ∈ r.inputs, F i) := by
  obtain ⟨p, hp, h⟩ := h
  suffices step : ∀ n : ℕ, ∀ s : ℋ (Finset Addr), Ev (s.card = n) → Ev (s ⊆ r.inputs) →
      ∃ a : ℝ, Ev (∑ i ∈ s, p i = a) ∧ B a (∏ i ∈ s, F i) by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, Ev (r.inputs.card = n) := by
      rcases Ev.or_iff.mp arity with h|h <;> exact ⟨_, h⟩
    obtain ⟨a, ha, H⟩ := step n _ hn (Ev.all id)
    have le : c ≤ a := Ev.const_iff.mp (by
      evt [ha, hp, arity]
      exact (hp arity).trans_eq ha)
    exact congr H le (Ev.all rfl)
  intro n
  induction n with
  | zero =>
    intro s hs _
    have hs' : Ev (s = ∅) := hs.mono Finset.card_eq_zero.mp
    exact ⟨0, by evt [hs']; simp [hs'], congr unit le_rfl (by evt [hs']; simp [hs'])⟩
  | succ n ih =>
    intro s hs hsub
    obtain ⟨i, hi⟩ := Ev.exists_iff.mp (show Ev (∃ i, i ∈ s) from
      hs.mono fun e => Finset.card_pos.mp (e.symm ▸ Nat.zero_lt_succ _))
    obtain ⟨a, ha, A⟩ := ih (s.erase i) (by evt [hs, hi]; simp [Finset.card_erase_of_mem hi, hs])
      (by evt [hsub]; exact (Finset.erase_subset ..).trans hsub)
    obtain ⟨b, hb, H⟩ := h i (by evt [hi, hsub]; exact hsub hi)
    refine ⟨b+a, ?_, congr (mul H A) le_rfl (hi.mono fun e => Finset.mul_prod_erase _ _ e)⟩
    evt [ha, hb, hi]
    rw [← ha, ← hb, Finset.add_sum_erase _ _ hi]

end RowCost

/-! ### Rows -/

@[local fun_prop]
private theorem cont_mv {E : Type} [TopologicalSpace E] {n m : ℕ}
    (A : Mat n m) {y : E → X m} (hy : Continuous y) :
    Continuous (fun x => A.mv (y x)) := A.clm.continuous.comp hy

/-- Two projections control the full event. -/
private theorem pair {K : Scale} {s : ℋ Far.Step} (st : Far.Step.Reg K s)
    {z : ℋ (X 4)} (hm : Ev (‖s.minus.proj.mv z‖ ≤ ‖s.plus.proj.mv z‖)) :
    K.g.Dom z (1 + ‖s.plus.proj.mv z‖) := by
  let d : ℋ ℝ := 1 + ‖s.plus.proj.mv z‖
  have small (L : ℋ Label) (h : Ev (‖L.proj.mv z‖ ≤ ‖s.plus.proj.mv z‖)) :
      K.Bd 0 (L.proj.mv (d⁻¹ • z)) := by
    refine .of_le ?_
    evt [h]
    rw [Real.rpow_zero, Mat.mv_smul, norm_smul, norm_inv, Real.norm_eq_abs]
    have hd : 0 < d := by unfold d; positivity
    rw [abs_of_pos hd, inv_mul_le_iff₀ hd, mul_one]
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  have e : K.Bd 0 (d⁻¹ • z) := st.bd_of_proj (small _ hm) (small _ (Ev.all le_rfl))
  dominance +zeta only [e]

private theorem detects_pair {K : Scale} {s : ℋ Far.Step} (st : Far.Step.Reg K s)
    (z : ℋ (X 4)) :
    K.g.Dom z (1 + ‖s.minus.proj.mv z‖) ∨ K.g.Dom z (1 + ‖s.plus.proj.mv z‖) := by
  rcases Ev.or_iff.mp (Ev.all (le_total ‖s.minus.proj.mv z‖ ‖s.plus.proj.mv z‖)) with h|h
  · exact .inr (pair st h)
  · exact .inl (pair st.swap h)

theorem Gate.mismatch_cont (g : Gate) (k : Addr) : Continuous (g.mismatch k) := by
  unfold mismatch Far.Row.mismatch Chirp.eval
  simp only [Mat.bil_eq_dot]
  fun_prop

open Ep (K)
variable [Epoch] {g : ℋ Gate} {k : ℋ Addr} {w : ℋ (X 4 → ℂ)}
variable {u : ℋ (Addr → X 3 → ℂ)} {a b c d : ℝ}

/-- A certified row of the gate. -/
structure RowValid (g : ℋ Gate) (k : ℋ Addr) : Prop where
  valid : GateValid g
  key : Ev (k ∈ g.recipe.keys)

namespace Gate

/-- Input factor at the event; includes possible conjugation. -/
def term (g : Gate) (k : Addr) (f : Addr → X 3 → ℂ) (i : Addr) (z : X 4) : ℂ :=
  g.inputScalar true k i (f i ((g.label i).proj.mv z))

end Gate

namespace RowValid

variable (h : RowValid g k) {i : ℋ Addr}
include h

theorem wf : Ev ((g.recipe.row k).WF g.ins g.outs) := by
  evt [h.valid.clear.wf, h.key] with r k; exact r.row _ k

theorem arity : Ev ((g.recipe.row k).n = 3 ∨ (g.recipe.row k).n = 4) :=
  h.wf.mono fun r => r.arity

theorem card : Ev ((g.recipe.row k).inputs.card = 3 ∨ (g.recipe.row k).inputs.card = 4) := by
  evt [h.wf] with r
  rw [r.card_inputs]
  exact r.arity

theorem port (hi : Ev (i ∈ (g.recipe.row k).inputs)) : Ev (i ∈ g.ports) := by
  evt [h.wf, hi] with r i
  exact Finset.mem_union_left _ (r.inputs_subset i)

theorem out_port : Ev ((g.recipe.row k).out ∈ g.ports) :=
  h.wf.mono fun r => Finset.mem_union_right _ r.out_mem

theorem label (hi : Ev (i ∈ (g.recipe.row k).inputs)) : Label.Reg K (g.label i) :=
  h.valid.clear.label (h.port hi)

theorem out : Label.Reg K (g.label (g.recipe.row k).out) :=
  h.valid.clear.label h.out_port

theorem tx (hl : Ev ((g.recipe.row k).out ∈ g.links)) : Tx.Reg K (g.tx (g.recipe.row k).out) :=
  let t := h.valid.tx _ hl
  ⟨t.ok, t.linear, t.inverse, t.offset⟩

theorem factors (u : ℋ (Addr → X 3 → ℂ)) :
    Ev (∀ z, g.factors k u z = ∏ i ∈ (g.recipe.row k).inputs, g.term k u i z) := by
  evt [h.wf] with r
  intro z
  simp [Far.Row.inputs, Finset.prod_image r.inj.injOn, Gate.factors, Gate.term, Gate.inputScalar,
    r.tone_leaf, Far.signAct]

omit h [Epoch] in
private theorem term_norm (g : Gate) (k u i z) :
    ‖g.term k u i z‖ = ‖u i ((g.label i).proj.mv z)‖ := by
  unfold Gate.term Gate.inputScalar; split <;> simp

private theorem prod_bd {F : ℋ (Addr → ℂ)}
    (hu : RowCost (g.recipe.row k) c (fun i p => K.Bd (-p) (F i))) :
    K.Bd (-c) (∏ i ∈ (g.recipe.row k).inputs, F i) :=
  hu.product (E := ℂ) (fun p => K.Bd (-p)) (by rw [neg_zero]; exact K.const_bd _)
    (fun ha hb => (ha.mul hb).mono (by price))
    (fun hx le e => (hx.mono (neg_le_neg le)).congr e) h.card

private theorem factors_pays (hu : RowCost (g.recipe.row k) c (fun i p => K.Pays p (u i))) :
    K.Pays c (g.factors k u) := fun z =>
  (h.prod_bd (F := fun i => g.term k u i z)
    (hu.map fun _ _ _ hi => (hi _).mono_left (Ev.all (term_norm ..).le))).congr
      ((h.factors u).mono fun e => (e _).symm)

private theorem factors_negl (hu : RowCost (g.recipe.row k) c (fun i p => K.Pays p (u i)))
    {z : ℋ (X 4)} {s : ℋ ℝ} (hi : Ev (i ∈ (g.recipe.row k).inputs))
    (e : K.Negl (s • u i ((g.label i).proj.mv z))) :
    K.Negl (s • g.factors k u z) := by
  let F : ℋ (Addr → ℂ) := fun j => (if j = i then (s : ℂ) else 1) * g.term k u j z
  intro b
  have boost : RowCost (g.recipe.row k) (c + (-b-c)) (fun j p => K.Bd (-p) (F j)) := by
    refine hu.boost hi ?_ ?_
    · intro j hj _ _
      refine (e _).mono_left ?_
      evt [hj]; simp [F, hj, term_norm]
    · intro j _ hj _ hj'
      refine (hj' ((g.label j).proj.mv z)).mono_left ?_
      evt [hj]; simp [F, hj, term_norm]
  apply ((h.prod_bd boost).mono (by price)).congr
  evt [hi, h.factors u] with hi hf
  rw [hf]
  simp only [F, Finset.prod_mul_distrib]; simp [hi, Complex.real_smul]

private theorem detects (z : ℋ (X 4)) :
    ∃ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) ∧
      K.g.Dom z (1 + ‖(g.label i).proj.mv z‖) := by
  have two : Ev (∃ i ∈ (g.recipe.row k).inputs, ∃ j ∈ (g.recipe.row k).inputs, i ≠ j) :=
    h.card.mono fun hc => Finset.one_lt_card.mp (by omega)
  simp only [Ev.exists_iff, Ev.and_iff] at two
  obtain ⟨i, hi, j, hj, hij⟩ := two
  have st : Far.Step.Reg K ⟨g.label i, g.label j⟩ :=
    ⟨h.label hi, h.label hj, h.valid.clear.sep _ _ ((h.port hi).and ((h.port hj).and hij))⟩
  exact (detects_pair st z).elim (fun d => ⟨i, hi, d⟩) fun d => ⟨j, hj, d⟩

/-- Product of leaf factors has full decay.
To see the tail bound, put the decay weight on any one
detecting factor, whose input has size controlling that of the event. -/
theorem factors_tails (hu : RowCost (g.recipe.row k) c (fun i p => K.Tails p (u i))) :
    K.Tails c (g.factors k u) := by
  have hp : RowCost (g.recipe.row k) c (fun i p => K.Pays p (u i)) := hu.map fun _ _ _ h => h.pays
  refine ⟨?_, h.factors_pays hp, ?_⟩
  · have hc : Ev (∀ i ∈ (g.recipe.row k).inputs, Continuous (u i)) :=
      Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hi =>
        let ⟨_, h⟩ := hu.extract hi
        h.continuous
    evt [hc, h.factors u] with hc e
    rw [funext e]
    apply continuous_finsetProd _ _
    intro i hi
    unfold Gate.term Gate.inputScalar
    split <;> fun_prop (disch := exact hc i hi)
  · intro z hz n
    obtain ⟨i, hi, d⟩ := h.detects z
    obtain ⟨_, hi'⟩ := hu.extract hi
    exact h.factors_negl hp hi (hi'.tail_of d hz n)

end RowValid

/-! ### Scalar integrals -/

omit [Epoch] in
private theorem wt_pays (g : ℋ Gate) (k : ℋ Addr) (hw : K.Pays b w) :
    K.Pays b (fun z => w z * Complex.exp (Complex.I * g.mismatch k z)) := by
  intro z
  apply (hw z).mono_left
  evt []
  simp [Complex.norm_exp]

theorem GateValid.integrand (hg : GateValid g) (hk : Ev (k ∈ g.recipe.keys))
    (hw : K.Pays b w) (hc : Ev (Continuous w))
    (hu : RowCost (g.recipe.row k) c (fun i p => K.Tails p (u i))) :
    K.Tails (c + b) (g.integrand k w u) :=
  (RowValid.factors_tails ⟨hg, hk⟩ hu).weighted (wt_pays g k hw)
    (hc.mono fun h => h.mul (continuous_const.mul
      (Complex.continuous_ofReal.comp (g.mismatch_cont k))).cexp)

omit [Epoch] in
private theorem ray_time {K : Scale} {L : ℋ Label} (h : Label.Reg K L) (y : ℋ (X 3)) (t : ℋ ℝ) :
    K.g.Dom t (1 + ‖L.rayAt y t‖) := by
  have e : Ev (‖t * L.freq‖ ≤ ‖L.rayAt y t‖) := by
    evt []; rw [← Label.rayAt_time L y]; exact norm_le_pi_norm ..
  dominance only [e, h.freq]

theorem GateValid.ray (hg : GateValid g) (hk : Ev (k ∈ g.recipe.keys))
    {v : ℋ (X 4 → ℂ)} (hv : K.Tails c v) (y : ℋ (X 3)) :
    K.Tails c (fun t => v ((g.label (g.recipe.row k).out).rayAt y t)) :=
  hv.compose (by evt []; unfold Label.rayAt; fun_prop) (ray_time (RowValid.out ⟨hg, hk⟩) y)

omit [Epoch] in
private theorem ray_tx {L : ℋ Label} (h : Label.Reg K L) {m : ℋ Tx} (hm : Tx.Reg K m)
    (p : ℋ (X 3 × ℝ)) :
    K.g.Dom p (1 + ‖L.rayAt (m.back p.1) p.2‖) := by
  let z : ℋ (X 4) := L.rayAt (m.back p.1) p.2
  have py : K.g.Dom p.1 (1 + ‖z‖) := by
    have e : Ev (m.A.mv (L.proj.mv z) + m.d = p.1) := by
      evt [h.ok, hm.ok] with h m
      unfold z
      rw [h.proj_rayAt]
      exact m.go_back _
    have dz : K.g.Dom z (1 + ‖z‖) := by dominance only
    apply Gauge.Dom.congr _ e
    have dc : K.g.Dom m.d (1 + ‖z‖) := by dominance only [hm.offset]
    exact Gauge.Dom.add (by simpa using hm.linear.dom.mv (h.proj.dom.mv dz)) dc
  exact fun ε hε => ((py ε hε).and (ray_time h _ _ ε hε)).mono fun e => max_le e.1 e.2

/-- Line integration after receipt relabeling: full tail bound
in output label. -/
theorem GateValid.scalar (hg : GateValid g) (hk : Ev (k ∈ g.recipe.keys))
    (hl : Ev ((g.recipe.row k).out ∈ g.links))
    (hw : K.Pays b w) (hc : Ev (Continuous w))
    (hu : RowCost (g.recipe.row k) c (fun i p => K.Tails p (u i))) :
    K.Tails (c + b) (g.scalar k w u) := by
  have r : RowValid g k := ⟨hg, hk⟩
  exact ((hg.integrand hk hw hc hu).compose (g :=
      fun p : X 3 × ℝ =>
        (g.label (g.recipe.row k).out).rayAt ((g.tx (g.recipe.row k).out).back p.1) p.2)
    (by evt []; unfold Label.rayAt Tx.back; fun_prop)
    (ray_tx r.out (r.tx hl))).fibre

/-- For the thin gain only use the line integral in the output
direction. Transversality selects a single center-crossing time. -/
theorem GateValid.scalar_thin (hg : GateValid g) (hk : Ev (k ∈ g.recipe.keys))
    (hw : K.Pays b w) (hc : Ev (Continuous w))
    (hu : RowCost (g.recipe.row k) c (fun i p => K.Tails p (u i)))
    (ht : RowThin g k a u) :
    K.Pays (c + b + a) (g.scalar k w u) := by
  obtain ⟨i, hi, l, hl, hthin⟩ := ht
  intro y
  let L : ℋ Label := g.label (g.recipe.row k).out
  let v : ℋ (X 3) := (g.tx (g.recipe.row k).out).back y
  let S : ℋ (Mat 3 4) := (g.label i).proj
  let x : ℋ ℝ := -(l ⬝ᵥ S.mv (L.lift.mv v)) / (l ⬝ᵥ S.mv L.ray)
  apply (hg.ray hk (hg.integrand hk hw hc hu) v).integral_thin (x := x)
  intro t _ hn
  let z : ℋ (X 4) := L.rayAt v t
  have nz : ¬ K.Bd (-a) (l ⬝ᵥ S.mv z) := by
    intro e
    change K.Lo 0 (l ⬝ᵥ S.mv L.ray) at hl
    apply hn
    apply ((e.div hl).mono (by price)).congr
    evt [hl.ne_zero] with h
    unfold x z Label.rayAt
    rw [Mat.mv_add, Mat.mv_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
      add_div, mul_div_cancel_right₀ _ h, neg_div]
    ring
  have hp := hu.map (Q := fun i p => K.Pays p (u i)) fun _ _ _ h => h.pays
  have hf := RowValid.factors_negl ⟨hg, hk⟩ hp (s := 1) (z := z) hi
    (by simpa using hthin _ nz)
  simp only [one_smul] at hf
  exact (wt_pays g k hw z).modt.mul_negl hf

end Fifth
end

namespace Fifth.Scatter

/-! ### Slicing by helicity -/

section
variable (r : Far.Row)

/-- Assignment of helicity at each leaf. -/
abbrev HV := Fin r.n → Hel

/-- Extend HV to slots, defaulting to positive. -/
def slot (v : HV r) (i : Addr) : Hel :=
  if ∃ j, r.leaf j = i ∧ v j = .neg then .neg else .pos

/-- Pick out those amplitude channels. -/
def slice (v : HV r) (u : Addr → X 3 → Amp) (i : Addr) : X 3 → ℂ :=
  fun x => u i x (slot r v i)

theorem slot_leaf (hr : Function.Injective r.leaf) (v : HV r) (j) :
    slot r v (r.leaf j) = v j := by
  cases e : v j <;> simp [slot, hr.eq_iff, e]

end

section
variable (g : Gate) (k : Addr)
local notation "R" => g.recipe.row k

theorem slice_factors (hr : Function.Injective (R).leaf) (u z v) :
    (g.collision k).factor (u ∘ (R).leaf) z v = g.factors k (slice R v u) z := by
  unfold Gate.factors Collision.factor
  simp only [slice, slot_leaf _ hr]; rfl

end

open Ep (K)
variable {c d : ℝ}

theorem channel_rapid {v : ℋ (X 3 → Amp)} (h : K.Rapid d c v) (l : ℋ Hel) :
    K.Rapid d c (fun x => v x l) := by
  obtain ⟨i, hi⟩ := Ev.exists_const l
  exact (h.clm (ContinuousLinearMap.proj i)).congr (by evt [hi]; rw [hi]; rfl)

variable [Epoch] {g : ℋ Gate} {k : ℋ Addr}
local notation "R" => g.recipe.row k

/-- Helicity sums entail only boundedly many terms, so no extra cost. -/
theorem hv_sum (h : RowValid g k) {f : ℋ (HV R → ℂ)}
    (hf : ∀ v : ℋ (HV R), K.Bd d (f v)) :
    K.Bd d (∑ v, f v) := by
  rw [← zero_add d]
  refine Scale.Bd.dhsum ?_ fun v _ => hf v
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Ev ((R).n = n) := by
    rcases Ev.or_iff.mp h.arity with e | e <;> exact ⟨_, e⟩
  refine (K.const_bd (Fintype.card (Fin n → Hel) : ℝ)).congr ?_
  evt [hn]
  simp only [Finset.card_univ, HV, hn]

end Fifth.Scatter

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
