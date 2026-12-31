module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Rapid
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassGauge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTransform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierEuclid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobIntegralDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierMoment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff

-- internal

/-!
# Symbol estimates and Schwartz bounds

The weight `br`: symbol bounds on the weight itself; total-mass estimates
on negative powers (continuous and discrete); the decay step shared by
`ft` and `fc`.

`RapidBox` is a flexible Fourier exchange principle: rapid decay in
an anisotropic box gives symbol bounds on the transform, while extra
symbol orders here give extra decay orders there. Positivity and the
uncertainty condition are bundled in `DualWidths`. In particular
`RapidBox` at all orders maps into itself with the boxes swapped;
`Rapid` is the isotropic unit-scale case.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

open MeasureTheory Filter
open scoped Real ContDiff ComplexConjugate Topology

open scoped Dominance
open Torus

variable {G : Gauge} {d : ℕ}

theorem sym_id_brR (G : Gauge) (r : ℋ ℝ) (x : ℋ (X d)) (h : Ev (0 < brR r x)) :
    G.Sym ⊤ (fun y => y) x (fun _ => (brR r x)⁻¹) (brR r x) := /-impl-/ by
  apply Sym.pi; intro i
  apply Drift.sym
  · exact Drift.coord_self i (by dominance only [h])
  · apply Dom.of_le
    evt []
    exact (norm_le_pi_norm x i).trans ((norm_le_brR ..).trans (le_abs_self _))

theorem sym_brR (G : Gauge) (r : ℋ ℝ) (x : ℋ (X d)) (h : Ev (0 < brR r x)) :
    G.Sym ⊤ (brR r) x (fun _ => (brR r x)⁻¹) (brR r x) := /-impl-/ by
  have hs := (G.sym_id_brR r x h).apply
  have hd : G.Drift ⊤ (fun y => dotProduct y y) x (fun _ => (brR r x)⁻¹)
      (brR r x * brR r x) :=
    Drift.sum (f := fun i (y : X d) => y i * y i) Finset.univ
      (fun i _ => ((hs i).mul (hs i)).drift)
  apply ((Drift.const (r^2)).add hd).sqrt
  · exact Dom.of_le (by evt []; rw [← sq_brR, pow_two]; exact le_rfl)
  · evt [h]; rw [← sq_brR]; positivity

theorem sym_br (G : Gauge) (x : ℋ (X d)) :
    G.Sym ⊤ br x (fun _ => (br x)⁻¹) (br x) := /-impl-/
  sym_brR G 1 x (by evt []; exact br_pos _)

theorem sym_id_br (G : Gauge) (x : ℋ (X d)) :
    G.Sym ⊤ (fun y => y) x (fun _ => (br x)⁻¹) (br x) := /-impl-/
  sym_id_brR G 1 x (by evt []; exact br_pos _)

theorem sym_lenX (G : Gauge) {x : ℋ (X d)} (hx : Ev (x ≠ 0)) :
    G.Sym ⊤ len x (fun _ => (len x)⁻¹) (len x) := /-impl-/ by
  rw [← show (brR 0 : X d → ℝ) = len from funext brR_zero_left]
  exact sym_brR G 0 x (by simpa only [brR_zero_left, len_pos])

theorem sym_id_len (G : Gauge) {x : ℋ (X d)} (hx : Ev (x ≠ 0)) :
    G.Sym ⊤ (fun y => y) x (fun _ => (len x)⁻¹) (len x) := /-impl-/ by
  rw [← show (brR 0 : X d → ℝ) = len from funext brR_zero_left]
  exact sym_id_brR G 0 x (by simpa only [brR_zero_left, len_pos])

theorem sym_wave (G : Gauge) (ξ x : ℋ (X d)) :
    G.Sym ⊤ (wave ξ) x ξ 1 := /-impl-/ by
  refine ⟨fun _ _ => ?_, fun w _ _ => Dom.of_le ?_⟩
  · evt []; exact (contDiff_wave_right _).contDiffAt
  · evt []
    simp [pds_wave, pdsSymbol_eq]

theorem massDom_br (G : Gauge) (w : ℋ (X d)) (hw : Ev (∀ i, 0 < w i))
    (s : ℝ) (hs : s < -(d : ℝ)) :
    G.MassDom volume (fun x => br (x/w) ^ s) (∏ i, w i) := /-impl-/ by
  refine (MassDom.of_mass ?_).trans (Dom.refl.const_mul (∫ x : X d, br x ^ s))
  evt [hw]
  have eqn (x) : br (w*x/w) ^ s = br x ^ s := by
    rw [show w*x/w = x from funext fun i => mul_div_cancel_left₀ _ (hw i).ne']
  obtain ⟨he, hi⟩ := integral_dilate_pi (g := fun x => br (x/w) ^ s) hw eqn
  refine Mass.of_nonneg (fun _ => by positivity) (hi.mpr (integrable_br hs)) ?_
  exact he.trans_le (mul_comm ..).le

theorem sumDom_br (G : Gauge) (x : ℋ (X d)) (w : ℋ ℝ) (hw : Ev (1 ≤ w))
    (s : ℝ) (hs : s < -(d : ℝ)) :
    G.SumDom (fun k => br (w⁻¹ • (lat k - x)) ^ s) (w ^ d) := /-impl-/ by
  obtain ⟨C, _, h⟩ := sumBd_br d hs
  refine (SumDom.of_sumBd ?_).trans (Dom.refl.const_mul C)
  evt [hw]
  exact h x hw

theorem massDom_tail (G : Gauge) (w : ℋ (X d)) (hw : Ev (∀ i, 0 < w i)) :
    G.MassDom volume (fun x => (br (x/w) ^ (d+1))⁻¹) (∏ i, w i) := /-impl-/ by
  simpa only [Real.rpow_neg (br_pos _).le, Real.rpow_natCast] using
    massDom_br G w hw (-↑(d+1 : ℕ)) (by push_cast; linarith only)

theorem sumDom_tail (G : Gauge) (w : ℋ ℝ) (hw : Ev (1 ≤ w)) :
    G.SumDom (fun k : Z d => (br (w⁻¹ • lat k) ^ (d+1))⁻¹) (w ^ d) := /-impl-/ by
  simpa only [sub_zero, Real.rpow_neg (br_pos _).le, Real.rpow_natCast] using
    sumDom_br G (0 : ℋ (X d)) w hw (-↑(d+1 : ℕ)) (by push_cast; linarith only)

theorem dom_br_iff {x : ℋ (X d)} {a : ℋ ℝ} :
    G.Dom (br x) a ↔ G.Dom (1 : ℋ ℝ) a ∧ G.Dom x a := /-impl-/ by
  constructor
  · intro h
    constructor
    · exact h.mono_left (by evt []; rw [norm_one]; exact (one_le_br _).trans (le_abs_self _))
    · exact h.mono_left (by evt []; exact (norm_le_br _).trans (le_abs_self _))
  · rintro ⟨h1, h2⟩
    apply ((h1.add h2.norm).const_mul (d+1 : ℝ)).mono_left
    evt []
    rw [Real.norm_of_nonneg (br_pos x).le]
    exact (br_le_norm _).trans (le_abs_self _)

/-- Convert the first-order IBP bounds into decay. As usual assume
positive widths (sufficient; no need for the degenerate cases). -/
theorem dom_decay_step {z : ℋ ℂ} {ξ c : ℋ (X d)} {a : ℋ ℝ}
    (hc : Ev (∀ i, 0 < c i))
    (h : G.Dom z a)
    (h' : ∀ i : Fin d, G.Dom (Complex.I * ξ i * z) (a * c i)) :
    G.Dom z (a * (br (ξ/c))⁻¹) := /-impl-/ by
  by_cases hz : Ev (z = 0)
  · dominance only [hz]
  have hne := Ev.not_iff.mpr hz
  have H : G.Dom (br (ξ/c)) (a / ‖z‖) := by
    rw [dom_br_iff]
    refine ⟨by dominance only [hne, h], Dom.of_coord fun i => ?_⟩
    change G.Dom (ξ i / c i) _
    have ci : Ev (0 < c i) := by evt [hc]; exact hc _
    dominance only [ci, hne, h' i]
  have bp : Ev (0 < br (ξ/c)) := by evt []; exact br_pos _
  dominance only [H, bp, hne]

section
variable {w : ℋ (X d)}

theorem dom_coord_br_div (hw : Ev (∀ i, 0 < w i)) (x : ℋ (X d)) (i : Fin d) :
    G.Dom (x i) (w i * br (x/w)) := /-impl-/ by
  apply Dom.of_le
  evt [hw]
  have h := (norm_le_pi_norm (x/w) i).trans (norm_le_br _)
  rw [Pi.div_apply, norm_div, Real.norm_of_nonneg (hw i).le, div_le_iff₀' (hw i)] at h
  exact h.trans (le_abs_self _)

theorem dom_br_mul (hw : Ev (∀ i, 0 < w i)) (x : ℋ (X d)) :
    G.Dom (br x) (br w * br (x/w)) := /-impl-/ by
  obtain ⟨h, i⟩ := (dom_br_iff (G := G) (x := w)).mp .refl
  obtain ⟨h', i'⟩ := (dom_br_iff (G := G) (x := x/w)).mp .refl
  refine dom_br_iff.mpr ⟨by simpa using h.mul h', (i.mul i').congr ?_⟩
  evt [hw]; exact funext fun j => mul_div_cancel₀ _ (hw j).ne'

end

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

-- Regularity helpers (also for parameterized symbols).

lemma ev_global {f : ℋ (X d → F)} {k : ℕ∞} (hf : ∀ x : ℋ (X d), UCAt k f x)
    (n : ℕ) (hn : (n : ℕ∞) ≤ k) : Ev (ContDiff ℝ n f) := /-impl-/ by
  simp only [contDiff_iff_contDiffAt, Ev.forall_iff]
  exact fun x => hf x n hn

lemma ev_joint {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
    {f : ℋ (P × X d → F)} {p : ℋ P} {c a m}
    (hf : ∀ x : ℋ (X d), G.Sym ⊤ f (p, x) c a m)
    (n : ℕ) : Ev (∀ x, CAt n f (p, x)) := /-impl-/
  Ev.forall_iff.mpr fun x => (hf x).uc n le_top

end

/-! ## Rapid decay on anisotropic boxes -/

/-- Widths in space and frequency; allow losses in the uncertainty inequality. -/
structure DualWidths (G : Gauge) (w c : ℋ (X d)) : Prop where
  hw : Ev (∀ i, 0 < w i)
  hc : Ev (∀ i, 0 < c i)
  gap (i : Fin d) : G.Dom (1 : ℋ ℝ) (w i * c i)

lemma DualWidths.swap {w c : ℋ (X d)} (h : G.DualWidths w c) : G.DualWidths c w := /-impl-/
  ⟨h.hc, h.hw, fun i => by dominance only [h.gap i]⟩

lemma DualWidths.one : G.DualWidths (1 : ℋ (X d)) 1 := /-impl-/ by
  have h : Ev (∀ i, 0 < (1 : X d) i) := by evt []; simp
  exact ⟨h, h, fun _ => by simpa using Dom.refl⟩

/-- Symbol of order `k` with rapid decay: spatial widths `w`, derivative costs `c`,
overall size `a`. We'll use both `k=⊤` and `k=0`. -/
structure RapidBox (G : Gauge) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ∞) (f : ℋ (X d → F)) (w c : ℋ (X d)) (a : ℋ ℝ) : Prop where
  widths : G.DualWidths w c
  sym (x : ℋ (X d)) (n : ℕ) : G.Sym k f x c (a * (br (x/w) ^ n)⁻¹)

namespace RapidBox
variable {k : ℕ∞} {w c : ℋ (X d)} {a b : ℋ ℝ}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (X d → F)}

lemma contDiff (h : G.RapidBox k f w c a) (n : ℕ) (hn : (n : ℕ∞) ≤ k) :
    Ev (ContDiff ℝ n f) := /-impl-/
  ev_global (fun x => (h.sym x 0).uc) n hn

lemma continuous (h : G.RapidBox k f w c a) : Ev (Continuous f) := /-impl-/ by
  simpa using h.contDiff 0 (by simp)

lemma moments (h : G.RapidBox k f w c a) (l : ℕ) :
    G.MassDom volume (fun x => br x ^ l • f x) (a * br w ^ l * ∏ i, w i) := /-impl-/ by
  have hw := h.widths.hw
  refine ((massDom_tail G w hw).scale (a * br w ^ l) ?_ ?_).trans (by dominance only)
  · evt [h.continuous] with hc
    exact ((continuous_br.pow _).smul hc).aestronglyMeasurable
  · intro x
    have H := ((dom_br_mul hw x).pow l).smul (h.sym x (l+(d+1))).val
    simp only [pow_add, mul_pow] at H
    dominance only [H]

lemma mass (h : G.RapidBox k f w c a) : G.MassDom volume f (a * ∏ i, w i) := /-impl-/ by
  simpa using h.moments 0

lemma of_support (wc : G.DualWidths w c) (h : ∀ x : ℋ (X d), G.Sym k f x c a)
    (hs : ∀ x : ℋ (X d), Ev (x ∈ tsupport f) → G.Dom (x/w) 1) :
    G.RapidBox k f w c a := /-impl-/ by
  refine ⟨wc, fun x n => Sym.of_tsupport fun hx => ?_⟩
  have hb := (dom_br_iff.mpr ⟨Dom.refl, hs x hx⟩).pow n
  have ne : Ev (br (x/w) ^ n ≠ 0) := by evt []; positivity
  exact (h x).mono (by dominance only [hb, ne])

lemma pd {l : ℕ∞} (h : G.RapidBox k f w c a) (i : Fin d) (hl : l + 1 ≤ k) :
    G.RapidBox l (pd i f) w c (a * c i) := /-impl-/
  ⟨h.widths, fun x n => ((h.sym x n).pd i hl).mono (by dominance only)⟩

lemma one_iff : G.RapidBox ⊤ f 1 1 a ↔ G.Rapid f a := /-impl-/ by
  constructor
  · exact fun h x n => by simpa using! h.sym x n
  · exact fun h => ⟨.one, fun x n => by simpa using! h x n⟩

end

variable {f g : ℋ (X d → ℂ)}

lemma mul_poly (hf : G.RapidBox k f w c a) (n : ℕ)
    (hg : ∀ x : ℋ (X d), G.Sym k g x c (b * br (x/w) ^ n)) :
    G.RapidBox k (fun x => f x * g x) w c (a*b) := /-impl-/ by
  refine ⟨hf.widths, fun x l => ((hf.sym x (l+n)).mul (hg x)).mono ?_⟩
  simp only [pow_add]
  dominance only

-- begin internal

private lemma mul_coord (h : G.RapidBox k f w c a) (i : Fin d) :
    G.RapidBox k (fun x => -Complex.I * x i * f x) w c (a * w i) := by
  simp_rw [fun (x y : ℂ) => mul_comm (-Complex.I * x) y]
  apply h.mul_poly 1
  intro x
  simp only [pow_one]
  have bp : Ev (1 ≤ br (x/w)) := by evt []; exact one_le_br _
  have hz : G.Sym k (fun y => y i) x c (w i * br (x/w)) :=
    (Drift.coord_self i (by dominance only [bp, h.widths.gap i])).sym
      (dom_coord_br_div h.widths.hw x i)
  simpa using (Sym.fixed (-Complex.I)).mul (hz.clm Complex.ofRealCLM)

private lemma dom_ft (h : G.RapidBox k f w c a) (ξ : ℋ (X d)) (n : ℕ) (hn : (n : ℕ∞) ≤ k) :
    G.Dom (ft f ξ) (a * (∏ i, w i) * (br (ξ/c) ^ n)⁻¹) := by
  induction n generalizing k f a with
  | zero =>
    simp only [pow_zero, inv_one, mul_one]
    exact h.mass.bound.mono_left (by evt []; exact (norm_ft_le ..).trans (le_abs_self _))
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    simp only [pow_succ, mul_inv, ← mul_assoc]
    apply dom_decay_step h.widths.hc (ih h (le_self_add.trans hn))
    intro i
    have hi := h.pd i hn
    refine ((ih hi le_rfl).trans (by dominance only)).congr ?_
    evt [h.contDiff 1 (by simpa using le_add_self.trans hn), h.mass.int, hi.mass.int]
      with hr hf hp
    exact ft_pd (hr.differentiable (by simp)) hf i hp _

-- end internal

/-- Each order on the input buys one order of decay on the output, which is
a symbol to *all* orders. First prove this for the value (`dom_ft`, by IBP);
then apply also to polynomial weights times `f`. -/
lemma sym_ft (h : G.RapidBox k f w c a) (ξ : ℋ (X d)) (n : ℕ) (hn : (n : ℕ∞) ≤ k) :
    G.Sym ⊤ (ft f) ξ w (a * (∏ i, w i) * (br (ξ/c) ^ n)⁻¹) := /-impl-/ by
  constructor
  · intro l _
    evt [(h.moments l).int] with hi
    exact (contDiff_ft hi).contDiffAt
  · rintro v - -
    induction v using List.reverseRecOn generalizing f a with
    | nil => simpa using h.dom_ft ξ n hn
    | append_singleton v i ih =>
      simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_singleton]
      refine ((ih (h.mul_coord i)).trans (by dominance only)).congr ?_
      evt [(h.moments 1).int] with hi
      rw [pds_snoc, pd_ft i (by simpa using hi)]

lemma sym_ift (h : G.RapidBox k f w c a) (x : ℋ (X d)) (n : ℕ) (hn : (n : ℕ∞) ≤ k) :
    G.Sym ⊤ (ift f) x w (a * (∏ i, w i) * (br (x/c) ^ n)⁻¹) := /-impl-/ by
  let L := Complex.conjCLE.toContinuousLinearMap
  have bar : G.RapidBox k (fun ξ => conj (f ξ)) w c a :=
    ⟨h.widths, fun ξ j => (h.sym ξ j).clm L⟩
  apply ((bar.sym_ft x n hn).clm (cvol d • L)).congr
  evt []
  exact .of_forall fun y => by simp [L, ift_eq, ft_conj]

lemma ft (h : G.RapidBox ⊤ f w c a) :
    G.RapidBox ⊤ (ft f) c w (a * ∏ i, w i) := /-impl-/
  ⟨h.widths.swap, fun ξ n => h.sym_ft ξ n le_top⟩

lemma ift (h : G.RapidBox ⊤ f w c a) :
    G.RapidBox ⊤ (ift f) c w (a * ∏ i, w i) := /-impl-/
  ⟨h.widths.swap, fun x n => h.sym_ift x n le_top⟩

lemma ift_ft (h : G.RapidBox ⊤ f w c a) : Ev (Torus.ift (Torus.ft f) = f) := /-impl-/ by
  evt [h.mass.int, h.ft.mass.int, h.continuous] with hf ht hc
  exact Torus.ift_ft hf ht hc

lemma ft_ift (h : G.RapidBox ⊤ f w c a) : Ev (Torus.ft (Torus.ift f) = f) := /-impl-/ by
  evt [h.mass.int, h.ift.mass.int, h.continuous] with hf ht hc
  exact Torus.ft_ift hf ht hc

end RapidBox

/-! ## Unit scale -/

namespace Rapid

variable {a b : ℋ ℝ}
section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : ℋ (X d → F)}

lemma box (h : G.Rapid f a) : G.RapidBox ⊤ f 1 1 a := /-impl-/
  RapidBox.one_iff.mpr h

theorem trans (h : G.Rapid f a) (hab : G.Dom a b) : G.Rapid f b := /-impl-/
  fun x n => (h x n).mono (hab.mul_right _)

theorem congr (h : G.Rapid f a) (he : Ev (f = g)) : G.Rapid g a := /-impl-/
  fun x n => (h x n).congr (by evt [he]; rw [he])

theorem sym (h : G.Rapid f a) (x : ℋ (X d)) : G.Sym ⊤ f x (fun _ => 1) a := /-impl-/ by
  simpa using h x 0

theorem contDiff (h : G.Rapid f a) (n : ℕ) : Ev (ContDiff ℝ n f) := /-impl-/
  h.box.contDiff _ le_top

theorem mass (h : G.Rapid f a) : G.MassDom volume f a := /-impl-/ by
  simpa using h.box.mass

theorem zero : G.Rapid (fun _ : X d => (0 : F)) a := /-impl-/
  fun _ _ => Sym.zero

theorem add (hf : G.Rapid f a) (hg : G.Rapid g a) :
    G.Rapid (fun x => f x + g x) a := /-impl-/
  fun x n => (hf x n).add (hg x n)

theorem neg (h : G.Rapid f a) : G.Rapid (fun x => -f x) a := /-impl-/
  fun x n => (h x n).neg

theorem pd (h : G.Rapid f a) (i : Fin d) : G.Rapid (pd i f) a := /-impl-/
  fun x n => by simpa using (h x n).pd (l := ⊤) i le_top

theorem pds (h : G.Rapid f a) (w : List (Fin d)) : G.Rapid (pds w f) a := /-impl-/ by
  induction w with
  | nil => exact h
  | cons i w ih => exact ih.pd i

theorem of_support (h : ∀ x : ℋ (X d), G.Sym ⊤ f x (fun _ => 1) a)
    (hs : ∀ x : ℋ (X d), Ev (x ∈ tsupport f) → G.Dom x 1) :
    G.Rapid f a := /-impl-/
  RapidBox.one_iff.mp (RapidBox.of_support .one h (fun x hx => by simpa using hs x hx))

end

variable {f g : ℋ (X d → ℂ)}

theorem mul_poly (hf : G.Rapid f a) (n : ℕ)
    (hg : ∀ x : ℋ (X d), G.Sym ⊤ g x (fun _ => 1) (b * br x ^ n)) :
    G.Rapid (fun x => f x * g x) (a*b) := /-impl-/
  RapidBox.one_iff.mp (hf.box.mul_poly n (fun x => by simpa using! hg x))

theorem mul (hf : G.Rapid f a) (hg : G.Rapid g b) :
    G.Rapid (fun x => f x * g x) (a*b) := /-impl-/
  hf.mul_poly 0 (fun x => by simpa using hg.sym x)

theorem ft (hf : G.Rapid f a) : G.Rapid (Torus.ft f) a := /-impl-/ by
  apply RapidBox.one_iff.mp
  simpa using hf.box.ft

theorem ift (hf : G.Rapid f a) : G.Rapid (Torus.ift f) a := /-impl-/ by
  apply RapidBox.one_iff.mp
  simpa using hf.box.ift

theorem ift_ft (hf : G.Rapid f a) : Ev (Torus.ift (Torus.ft f) = f) := /-impl-/
  hf.box.ift_ft

theorem ft_ift (hf : G.Rapid f a) : Ev (Torus.ft (Torus.ift f) = f) := /-impl-/
  hf.box.ft_ift

end Rapid

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
