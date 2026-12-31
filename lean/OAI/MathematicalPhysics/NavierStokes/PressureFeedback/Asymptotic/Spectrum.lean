module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Modes.RealProbeHarmonics
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ProbeHarmonicGrading
public import OAI.Analysis.AsymptoticField.FrequencyBand
import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.AsymptoticField.Periodic
import OAI.Analysis.AsymptoticField.Integer
import OAI.Analysis.AsymptoticField.Scalar

/-!
# Finite standard spectra and their interpolation

The basic lemma is induction over finite spectra: functions with spectrum
contained in a given finite set are exactly the span of the corresponding
waves. We index by standard **absolute** frequencies, as we'll ultimately
use this on real functions.
-/

open OAI.Analysis.AsymptoticField
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Asymptotic
open scoped FastCol
variable [Scale]

/-- Real function at a single standard absolute frequency. -/
def Monochrome (n : ℕ) (f : 𝓡 → 𝓡) : Prop :=
  ∃ a : 𝓒, ∀ x, f x = Modes.harmonic n x a

end PressureFeedback.Asymptotic

namespace PressureFeedback.Asymptotic.Prism

open scoped FastCol
open Finset

/-- Support with both signs added. -/
def both (s : Finset ℕ) : Finset ℤ :=
  (s.image fun n : ℕ => (n : ℤ)) ∪ (s.image fun n : ℕ => -(n : ℤ))

@[simp] lemma mem_both {s : Finset ℕ} {m : ℤ} : m ∈ both s ↔ m.natAbs ∈ s := by
  simp only [both, mem_union, mem_image]
  constructor
  · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> simpa
  · intro h
    rcases le_total 0 m with hm | hm
    · exact Or.inl ⟨_, h, by omega⟩
    · exact Or.inr ⟨_, h, by omega⟩

variable [Scale]

namespace Spectral

variable {s t u : Finset ℕ} {f g : 𝓡 → 𝓒}

lemma mono (hf : Spectral s f) (h : s ⊆ t) : Spectral t f where
  band := hf.band
  off m hm := hf.off m (fun e => hm (h e))

lemma zero : Spectral s (fun _ => 0) where
  band := .const _
  off m _ := by simp [pcf_const one_ne_zero _ (intCast_mem _ _)]

lemma add (hf : Spectral s f) (hg : Spectral s g) :
    Spectral s (fun x => f x + g x) where
  band := hf.band.add hg.band
  off m hm := by rw [pcf_add hf.band.niOn hg.band.niOn, hf.off m hm, hg.off m hm, add_zero]

lemma cmul (a : 𝓒) (hf : Spectral s f) : Spectral s (fun x => a * f x) where
  band := (StdBand.const _).mul hf.band
  off m hm := by rw [pcf_cmul _ hf.band.niOn, hf.off m hm, mul_zero]

lemma wave (m : ℤ) (hm : m.natAbs ∈ s) : Spectral s (cchar 1 m) where
  band := .wave m
  off k hk := by
    have h : (k : 𝓡) ≠ m := by exact_mod_cast show k ≠ m from by rintro rfl; exact hk hm
    rw [pcf_cchar one_ne_zero (intCast_mem _ _) (intCast_mem _ _), ite_eq_right h]

lemma sum {ι : Type} {v : Finset ι} {g : ι → 𝓡 → 𝓒} (h : ∀ i ∈ v, Spectral s (g i)) :
    Spectral s (fun x => ∑ i ∈ v, g i x) := by
  classical
  induction v using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i v hi ih =>
    simp_rw [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih (fun j hj => h _ (mem_insert_of_mem hj)))

/-- Spectral induction: zero, addition and constant multiples of single waves. -/
lemma induction {P : (𝓡 → 𝓒) → Prop} (hf : Spectral s f)
    (zero : P (fun _ => 0)) (add : ∀ f g, P f → P g → P (fun x => f x + g x))
    (term : ∀ m : ℤ, m.natAbs ∈ s → ∀ a, P (fun x => a * cchar 1 m x)) : P f := by
  suffices aux : ∀ (v : Finset ℤ), v ⊆ both s → ∀ g : 𝓡 → 𝓒,
      StdBand g → (∀ m : ℤ, m ∉ v → pcf 1 g m = 0) → P g by
    exact aux _ Subset.rfl f hf.band (by simpa using hf.off)
  intro v
  induction v using Finset.induction_on with
  | empty =>
    intro _ g hg hg'
    rw [hg.eq_of_pcf (.const 0) (by
      intro m
      simp [hg' m (by simp), pcf_const one_ne_zero _ (intCast_mem _ _)])]
    exact zero
  | @insert m v _ ih =>
    intro h g hg hg'
    let w := fun x => pcf 1 g m * cchar 1 m x
    have hm := mem_both.mp (h (mem_insert_self m v))
    have hw : Spectral s w := (wave m hm).cmul _
    rw [show g = fun x => (g x - w x) + w x by funext; simp]
    refine add _ _ (ih ((subset_insert m v).trans h) _ (hg.sub hw.band) ?_) (term m hm _)
    intro k hk
    rw [pcf_sub hg.niOn hw.band.niOn, pcf_cmul _ (StdBand.wave m).niOn,
      pcf_cchar one_ne_zero (intCast_mem _ _) (intCast_mem _ _)]
    simp only [Int.cast_inj]
    split
    · subst k; simp
    · rename_i e
      rw [mul_zero, hg' k (by simp [e, hk]), sub_zero]

lemma mul (hf : Spectral s f) (hg : Spectral t g)
    (h : ∀ m n : ℤ, m.natAbs ∈ s → n.natAbs ∈ t → (m + n).natAbs ∈ u) :
    Spectral u (fun x => f x * g x) := by
  refine hf.induction (P := fun f => Spectral u (fun x => f x * g x)) ?_ ?_ ?_
  · simpa only [zero_mul] using (zero (s := u))
  · intro f f' ih ih'
    simpa only [add_mul] using ih.add ih'
  · intro m hm a
    simp only [mul_assoc]
    refine cmul _ ⟨(StdBand.wave m).mul hg.band, fun k hk => ?_⟩
    rw [pcf_shift_freq, ← Int.cast_sub]
    exact hg.off _ (fun e => hk (by simpa using h _ _ hm e))

lemma zero_of_disjoint (hf : Spectral s f) (hf' : Spectral t f) (h : Disjoint s t) :
    f = fun _ => 0 := by
  refine hf.band.eq_of_pcf (.const 0) (fun m => ?_)
  simp only [pcf_const one_ne_zero _ (intCast_mem _ _), ite_self]
  by_cases e : m.natAbs ∈ s
  · exact hf'.off _ (disjoint_left.mp h e)
  · exact hf.off _ e

end Spectral

namespace Spectrum
open Modes
variable {s t u : Finset ℕ} {f g : 𝓡 → 𝓡}

lemma zero : Spectrum s (fun _ => 0) := by unfold Spectrum; simp; exact Spectral.zero

lemma add (hf : Spectrum s f) (hg : Spectrum s g) : Spectrum s (fun x => f x + g x) := by
  unfold Spectrum
  simp only [map_add]
  exact Spectral.add hf hg

lemma cmul (a : 𝓡) (hf : Spectrum s f) : Spectrum s (fun x => a * f x) := by
  unfold Spectrum
  simp only [map_mul]
  exact Spectral.cmul _ hf

lemma mul (hf : Spectrum s f) (hg : Spectrum t g)
    (h : ∀ m n : ℤ, m.natAbs ∈ s → n.natAbs ∈ t → (m + n).natAbs ∈ u) :
    Spectrum u (fun x => f x * g x) := by
  unfold Spectrum
  simp only [map_mul]
  exact Spectral.mul hf hg h

lemma zero_of_disjoint (hf : Spectrum s f) (hf' : Spectrum t f) (h : Disjoint s t) (x : 𝓡) :
    f x = 0 := by
  simpa using congrArg cre (congrFun (Spectral.zero_of_disjoint hf hf' h) x)

private lemma mono_spectral {n} (h : Monochrome n f) : Spectrum {n} f := by
  rcases h with ⟨a, e⟩
  unfold Spectrum
  have formula (x) : (f x : 𝓒) =
      a * cchar 1 (n : ℤ) x + star a * cchar 1 (-n : ℤ) x := by
    rw [e, harmonic_coe, Int.cast_neg, Int.cast_natCast, mul_comm a, mul_comm (star a)]
  simp only [formula]
  exact .add (.cmul _ (.wave _ (by simp))) (.cmul _ (.wave _ (by simp)))

lemma single (n : ℕ) : Spectrum {n} f ↔ Monochrome n f := by
  refine ⟨fun hf => ?_, mono_spectral⟩
  let P (g : 𝓡 → 𝓒) := Monochrome n (fun x => cre (g x))
  suffices P (fun x => (f x : 𝓒)) by simpa [P]
  refine hf.induction (P := P) ?_ ?_ ?_
  · exact ⟨0, by simp⟩
  · rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simp [ha, hb]⟩
  · intro m hm a
    have := mem_singleton.mp hm
    rcases show m = n ∨ m = -n by omega with rfl | rfl
    · exact ⟨(2 : 𝓡)⁻¹ • a, fun x => by dsimp only; rw [harmonic_half, Int.cast_natCast, mul_comm a]⟩
    · refine ⟨(2 : 𝓡)⁻¹ • star a, fun x => ?_⟩
      dsimp only
      rw [harmonic_half, Int.cast_neg, Int.cast_natCast, ← star_cchar]
      exact (cre_star _).symm.trans (by rw [star_mul, star_star])

lemma constant : Spectrum {0} f ↔ ∀ x, f x = f 0 := by
  rw [single]
  constructor
  · rintro ⟨a, h⟩ x
    simp [h, harmonic_apply]
  · intro h
    exact ⟨(2 : 𝓡)⁻¹ • (f 0 : 𝓒), fun x => (h x).trans (by rw [harmonic_half]; simp)⟩

lemma const (a : 𝓡) : Spectrum {0} (fun _ => a) := constant.mpr (fun _ => rfl)

end Spectrum

/-!
## Interpolation on finite spectra

The usual reproduction with `2N+1` samples at bandwidth `N`. We use
the more flexible version with the Dirichlet kernel over any given
symmetric subset of that band. Thus interpolation can **characterize**
frequency support, by identities using only real scalar linear
combinations, without any integration.
-/

open Filter Topology

namespace DFT

def count (N : ℕ) := 2 * N + 1

omit [Scale] in
lemma count_pos (N : ℕ) : 0 < count N := Nat.succ_pos _

def node (N j : ℕ) : 𝓡 := j / (count N : 𝓡)

private lemma character (m : ℤ) (N : ℕ) (hm : m.natAbs < count N) :
    ∑ j ∈ range (count N), cchar 1 m (node N j) = if m = 0 then (count N : 𝓒) else 0 := by
  by_cases e : m = 0
  · simp [e]
  rw [ite_eq_right e]
  let r := cchar 1 m (node N 1)
  have term (j : ℕ) : cchar 1 m (node N j) = r ^ j := by
    induction j with
    | zero => simp [node]
    | succ j ih =>
      have e : node N (j + 1) = node N j + node N 1 := by simp [node, add_div]
      rw [e, cchar_add, ih, pow_succ]
  have pos : (0 : 𝓡) < count N := by exact_mod_cast count_pos N
  have pow : r ^ (count N) = 1 := by
    rw [← term, node, div_self pos.ne', cchar_period _ (intCast_mem _ _)]
  have ne : r ≠ 1 := by
    set x : 𝓡 := (m : 𝓡) / (count N : 𝓡)
    have e₁ : r = wave (2 * cpi * x) := by simp [x, r, cchar, node, div_eq_mul_inv, mul_assoc]
    rw [e₁, Ne, wave_two_pi_mul_eq_one]
    have small : |x| < 1 := by
      rw [show x = _ from rfl, abs_div, abs_of_pos pos, div_lt_one pos]
      exact_mod_cast (show |m| < (count N : ℤ) by rw [← Int.natCast_natAbs]; omega)
    intro hx
    have non : x ≠ 0 := div_ne_zero (by exact_mod_cast e) pos.ne'
    exact non (cInt_eq hx (zero_mem _) (by simpa using small))
  simp_rw [term]
  rw [geom_sum_eq ne, pow, sub_self, zero_div]

/-- Generalized Dirichlet interpolation kernel (distance argument).
Includes sampling weight. -/
def weight (s : Finset ℕ) (N : ℕ) (x : 𝓡) : 𝓡 :=
  cre ((count N : 𝓒)⁻¹ * ∑ m ∈ both s, cchar 1 m x)

lemma norm_weight (s : Finset ℕ) (N : ℕ) (x : 𝓡) : ‖weight s N x‖ ≤ 1 := by
  apply (norm_cre_le _).trans
  rw [norm_mul, norm_inv, norm_natCast_col (count_pos N).ne', inv_one, one_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun _ _ => by simp)

private lemma weight_cast (s : Finset ℕ) (N : ℕ) (x : 𝓡) :
    (weight s N x : 𝓒) = (count N : 𝓒)⁻¹ * ∑ m ∈ both s, cchar 1 m x := by
  unfold weight
  have star_sum_eq : star (∑ m ∈ both s, cchar 1 m x) = ∑ m ∈ both s, cchar 1 m x := by
    rw [star_sum]
    refine sum_nbij' Neg.neg Neg.neg ?_ ?_ ?_ ?_ ?_
    all_goals simp [star_cchar]
  apply mul_left_cancel₀ (two_ne_zero' 𝓒)
  rw [two_cre, star_mul', star_sum_eq]
  simp [two_mul]

/-- Response on one wave: ideal selection below the aliasing threshold. -/
lemma weighted (s : Finset ℕ) (N : ℕ) (hs : ∀ n ∈ s, n ≤ N)
    (x : 𝓡) (k : ℤ) (hk : k.natAbs ≤ N) :
    ∑ j ∈ range (count N), (weight s N (x - node N j) : 𝓒) * cchar 1 k (node N j)
      = if k.natAbs ∈ s then cchar 1 k x else 0 := by
  simp only [weight_cast, mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]
  have part (m : ℤ) (hm : m ∈ both s) :
      ∑ j ∈ range (count N), cchar 1 m (x - node N j) * cchar 1 k (node N j)
        = if k = m then cchar 1 k x * count N else 0 := by
    have fuse (y) : cchar 1 m (x - y) * cchar 1 k y = cchar 1 m x * cchar 1 ↑(k - m) y := by
      rw [Int.cast_sub]
      simp only [sub_eq_add_neg, cchar_add, cchar_add_left, cchar_neg, cchar_neg_left]
      ac_rfl
    simp_rw [fuse, ← mul_sum]
    have := hs _ (mem_both.mp hm)
    rw [character _ _ (by unfold count; omega)]
    simp only [sub_eq_zero]
    split
    · subst m; rfl
    · rw [mul_zero]
  rw [sum_congr rfl part]
  have nz : (count N : 𝓒) ≠ 0 := by exact_mod_cast (count_pos N).ne'
  simp
  split
  · rw [mul_comm _ (↑(count N) : 𝓒), inv_mul_cancel_left₀ nz]
  · rfl

private lemma reproduce {s : Finset ℕ} {N : ℕ} (hs : ∀ n ∈ s, n ≤ N)
    {f : 𝓡 → 𝓒} (hf : Spectral s f) (x : 𝓡) :
    f x = ∑ j ∈ range (count N), (weight s N (x - node N j) : 𝓒) * f (node N j) := by
  refine hf.induction (P := fun f => f x =
    ∑ j ∈ range (count N), (weight s N (x - node N j) : 𝓒) * f (node N j)) ?_ ?_ ?_
  · simp
  · intro f g ih ih'
    simp only [mul_add, sum_add_distrib]
    exact congrArg₂ _ ih ih'
  · intro m hm a
    simp_rw [mul_left_comm _ a, ← mul_sum]
    rw [weighted _ _ hs _ _ (hs _ hm), ite_eq_left hm]

private lemma spectrum (s : Finset ℕ) (N : ℕ) (y : 𝓡) :
    Spectrum s (fun x => weight s N (x - y)) := by
  unfold Spectrum
  simp only [weight_cast, sub_eq_add_neg, add_comm _ (-y), cchar_add]
  exact .cmul _ (.sum (fun m hm => .cmul _ (.wave m (mem_both.mp hm))))

end DFT
open DFT

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- The interpolation identity makes sense in any vector space. -/
def Interpolates (s : Finset ℕ) (f : 𝓡 → X) : Prop :=
  let N := s.sup id
  ∀ x, f x = ∑ j ∈ range (count N), weight s N (x - node N j) • f (node N j)

variable {s : Finset ℕ} {f : 𝓡 → X}

lemma Interpolates.map (h : Interpolates s f) (L : X →L[𝓡] Y) :
    Interpolates s (fun x => L (f x)) := by
  intro x
  dsimp only
  rw [h x]
  simp only [map_sum, map_smul]

lemma interpolates_family {ι : Type} {Z : ι → Type} [∀ i, NormedAddCommGroup (Z i)]
    [∀ i, NormedSpace 𝓡 (Z i)] (L : ∀ i, X →L[𝓡] Z i)
    (ext : ∀ u v : X, (∀ i, L i u = L i v) → u = v) :
    Interpolates s f ↔ ∀ i, Interpolates s (fun x => L i (f x)) := by
  refine ⟨fun h i => h.map _, fun h x => ext _ _ (fun i => ?_)⟩
  simpa only [map_sum, map_smul] using h i x

lemma Interpolates.limit {g : ℕ → 𝓡 → X} (hg : ∀ n, Interpolates s (g n))
    (h : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) : Interpolates s f := by
  intro x
  exact tendsto_nhds_unique (h x) ((tendsto_finsetSum _ (fun j _ =>
    tendsto_const_nhds.smul (h _))).congr (fun n => (hg n x).symm))

lemma spectrum_iff {g : 𝓡 → 𝓡} : Spectrum s g ↔ Interpolates s g := by
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · have e := reproduce (N := s.sup id) (fun _ hn => le_sup (f := id) hn) h x
    simp only [smul_eq_mul]
    apply (algebraMap 𝓡 𝓒).injective
    simpa only [map_sum, map_mul]
  · rw [funext h]
    unfold Spectrum
    simp only [smul_eq_mul, map_sum, map_mul, mul_comm _ (↑(g _) : 𝓒)]
    exact .sum (fun _ _ => .cmul _ (DFT.spectrum ..))

end PressureFeedback.Asymptotic.Prism

end

end OAI.MathematicalPhysics.NavierStokes
