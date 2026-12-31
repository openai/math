module

public import OAI.Analysis.AsymptoticField.GrowthTac.Col.FieldTactic
public import OAI.Analysis.AsymptoticField.StandardScale.ArchBase
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Vector
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Basic

import Mathlib.Algebra.QuadraticDiscriminant
import OAI.Algebra.BigOperators.SumPair

/-!
# Form calculus

We use both true Euclidean lengths and sharp norms through the Morrey argument.
Set up both on finite-dimensional spaces (`len`, compatible with `clen` on
`Vc d`, and usable also on quaternions, matrices, arrays...),
and a corresponding true `L²` norm on fields.
-/

open OAI.Algebra.BigOperators OAI.Analysis.AsymptoticField.SpatialIntegral
open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale]

/-!
## An inner product for finite-dimensional estimates

Unlike the sharp norm, we care about constant factors in `len`.
-/

section

/-- Compatible Euclidean product. -/
class Form (X : Type) [NormedAddCommGroup X] [NormedSpace 𝓡 X] where
  br : X → X → 𝓡
  br_bi : Bi br
  br_comm : ∀ x y, br x y = br y x
  br_nonneg : ∀ x, 0 ≤ br x x
  br_lower : ∀ x, ‖x‖ ^ 2 ≤ ‖br x x‖

export Form (br br_comm br_nonneg)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Form X]

lemma Bi.br : Bi (br (X := X)) := Form.br_bi

/-- Euclidean length. Same sharp norm as the original quantity. -/
def len (x : X) : 𝓡 := csqrt (br x x)

lemma len_nn (x : X) : 0 ≤ len x := csqrt_nonneg _
lemma len_sq (x : X) : len x ^ 2 = br x x := sq_csqrt (br_nonneg _)

@[simp] lemma norm_len (x : X) : ‖len x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← norm_pow, len_sq]
  exact le_antisymm ((Bi.br.bound ..).trans_eq (sq ..).symm) (Form.br_lower _)

lemma len_zero : len (0 : X) = 0 := by simp [← norm_eq_zero]

/-! The two-dimensional Gram matrix calculation, also to be used for L². -/

private lemma cauchy {a b c : 𝓡} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (f : 𝓡 → 𝓡) (hn : ∀ t, 0 ≤ f t) (he : ∀ t, f t = t ^ 2 * a + 2 * t * b + c) :
    |b| ≤ csqrt a * csqrt c ∧ csqrt (f 1) ≤ csqrt a + csqrt c := by
  have d : discrim a (2 * b) c ≤ 0 :=
    discrim_le_zero (fun t => (hn t).trans_eq (by rw [he, sq, mul_comm, mul_right_comm 2]))
  have bound : |b| ≤ csqrt a * csqrt c := by
    apply le_of_sq_le_sq _ (mul_nonneg (csqrt_nonneg _) (csqrt_nonneg _))
    rw [mul_pow, sq_csqrt ha, sq_csqrt hc, sq_abs]
    unfold discrim at d
    linarith only [d]
  refine ⟨bound, (csqrt_le_left (add_nonneg (csqrt_nonneg _) (csqrt_nonneg _))).2 ?_⟩
  rw [he, one_pow, one_mul, mul_one, add_sq, sq_csqrt ha, sq_csqrt hc, mul_assoc]
  gcongr
  exact (le_abs_self _).trans bound

private lemma csqrt_rescale {a : 𝓡} (ha : 0 ≤ a) (t) : csqrt (t ^ 2 * a) = |t| * csqrt a := by
  rw [← sq_eq_sq₀ (csqrt_nonneg _) (mul_nonneg (abs_nonneg _) (csqrt_nonneg _)),
    sq_csqrt (mul_nonneg (sq_nonneg _) ha), mul_pow, sq_abs, sq_csqrt ha]

private lemma br_rescale (x : X) (t : 𝓡) : br (t • x) (t • x) = t ^ 2 * br x x := by
  rw [Bi.br.smul_left, Bi.br.smul_right, sq, mul_assoc]
  rfl

private lemma br_expand (x y : X) (t : 𝓡) :
    br (t • x + y) (t • x + y) = t ^ 2 * br x x + 2 * t * br x y + br y y := by
  rw [Bi.br.add_left, Bi.br.add_right, Bi.br.add_right, br_rescale, br_comm y, Bi.br.smul_left,
    smul_eq_mul, mul_assoc, two_mul, ← add_assoc, ← add_assoc]

private lemma br_ineq (x y : X) :
    |br x y| ≤ len x * len y ∧ len (x + y) ≤ len x + len y := by
  simpa only [one_smul] using!
    cauchy (br_nonneg _) (br_nonneg _) _ (fun _ => br_nonneg _) (br_expand x y)

lemma br_cs (x y : X) : |br x y| ≤ len x * len y := (br_ineq x y).1

lemma len_add (x y : X) : len (x + y) ≤ len x + len y := (br_ineq x y).2

lemma len_smul (a : 𝓡) (x : X) : len (a • x) = |a| * len x := by
  rw [len, len, br_rescale, csqrt_rescale (br_nonneg _)]

lemma len_neg (x : X) : len (-x) = len x := by simpa using len_smul (-1) x

lemma len_sum {ι : Type} (s : Finset ι) (f : ι → X) :
    len (∑ i ∈ s, f i) ≤ ∑ i ∈ s, len (f i) := by
  refine sum_induction₂ (fun (x : X) a => len x ≤ a) len_zero.le ?_ ?_
  · exact fun h k => (len_add ..).trans (add_le_add h k)
  · exact fun _ _ => le_rfl

instance : Form 𝓡 where
  br x y := x * y
  br_bi := Bi.smul
  br_comm := mul_comm
  br_nonneg := mul_self_nonneg
  br_lower x := by rw [norm_mul, sq]

lemma len_real (x : 𝓡) : len x = |x| := by
  change csqrt (x * x) = _
  rw [← sq, csqrt_sq_eq_abs]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Form Y]

variable {ι : Type}

instance : Form (X × Y) where
  br x y := br x.1 y.1 + br x.2 y.2
  br_bi := (Bi.br.pull Lin.fst Lin.fst).plus (Bi.br.pull Lin.snd Lin.snd)
  br_comm x y := congrArg₂ (· + ·) (br_comm ..) (br_comm ..)
  br_nonneg x := add_nonneg (br_nonneg _) (br_nonneg _)
  br_lower x := by
    rw [Prod.norm_def]
    ctrop (mode := fine) [br_nonneg x.1, br_nonneg x.2, Form.br_lower x.1, Form.br_lower x.2,
      add_nonneg (br_nonneg x.1) (br_nonneg x.2)]

lemma len_prod (x : X × Y) : len x ^ 2 = len x.1 ^ 2 + len x.2 ^ 2 := by
  rw [len_sq, len_sq, len_sq]; rfl

lemma len_fst (x : X × Y) : len x.1 ≤ len x := by
  ctrop (mode := sharp) [len_prod x, len_nn x]

lemma len_snd (x : X × Y) : len x.2 ≤ len x := by
  ctrop (mode := sharp) [len_prod x, len_nn x]

variable [Fintype ι]

instance : Form (ι → X) where
  br x y := ∑ i, br (x i) (y i)
  br_bi := Bi.sum _ fun i => Bi.br.pull (Lin.index i) (Lin.index i)
  br_comm x y := Finset.sum_congr rfl fun _ _ => br_comm ..
  br_nonneg x := Finset.sum_nonneg fun _ _ => br_nonneg _
  br_lower x := by
    rw [← Real.le_sqrt (norm_nonneg _) (norm_nonneg _),
      pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.le_sqrt (norm_nonneg _) (norm_nonneg _)]
    exact (Form.br_lower _).trans (norm_mono (br_nonneg _)
      (Finset.single_le_sum (fun _ _ => br_nonneg _) (Finset.mem_univ i)))

lemma len_pi (x : ι → X) : len x ^ 2 = ∑ i, len (x i) ^ 2 := by
  simp only [len_sq]; rfl

lemma len_index (x : ι → X) (i : ι) : len (x i) ≤ len x := by
  rw [← sq_le_sq₀ (len_nn _) (len_nn _), len_pi]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (len (x j))) (Finset.mem_univ i)

instance : Form AsymptoticMatrix3 := inferInstanceAs (Form (Fin 3 → AsymptoticVector3))

lemma len_coord (x : ι → 𝓡) (i : ι) : |x i| ≤ len x := (len_real _).symm.trans_le (len_index x i)

lemma len_matrix (M : AsymptoticMatrix3) : len M = len (fun i => M i) := rfl

lemma len_rows (M : AsymptoticMatrix3) : len M ^ 2 = ∑ i, len (M i) ^ 2 := by rw [len_matrix, len_pi]

lemma len_vecMulVec (a b : AsymptoticVector3) : len (Matrix.vecMulVec a b) = len a * len b := by
  rw [← sq_eq_sq₀ (len_nn _) (mul_nonneg (len_nn _) (len_nn _)),
    len_rows, mul_pow, len_pi a, Finset.sum_mul]
  change ∑ i, len (a i • b) ^ 2 = _
  simp only [len_smul, mul_pow, len_real]

lemma Shear.len_bound {M} (h : Shear M) {d : ℝ} (hd : 1 < d) :
    len M ≤ fixed d := by
  obtain ⟨a, b, rfl, -, hc⟩ := h
  rw [len_vecMulVec]
  exact hc _ hd

lemma len_tr (M : AsymptoticMatrix3) : len Mᵀ = len M := by
  rw [← sq_eq_sq₀ (len_nn _) (len_nn _)]
  simp only [len_rows, len_pi]
  exact Finset.sum_comm

lemma len_lengths (x : ι → X) : len (fun i => len (x i)) = len x := by
  rw [← sq_eq_sq₀ (len_nn _) (len_nn _), len_pi, len_pi]
  simp only [len_real, sq_abs]

end

/-! ## Operations bounded also in the Archimedean sense -/

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Form X]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Form Y]
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [Form Z]
variable {ι : Type} [Fintype ι]

/-- Archimedean-bounded linear operation. As for `ABi`, the sharp bound in `Lin`
is redundant but convenient: immediate access to the existing API. -/
structure ALin (L : X → Y) : Prop extends Lin L where
  arch : ∀ x, len (L x) ≼ₐ len x

/-- Archimedean-bounded bilinear operation. -/
structure ABi (B : X → Y → Z) : Prop extends Bi B where
  arch : ∀ x y, len (B x y) ≼ₐ len x * len y

lemma norm_of_arch {x : X} (h : len x ≼ₐ 1) : ‖x‖ ≤ 1 := by
  simpa using Arch.norm_le h

lemma arch_prod {x : X × Y} {A} (h : len x.1 ≼ₐ A) (k : len x.2 ≼ₐ A) :
    len x ≼ₐ A := by ctrop [len_prod x, h, k]

lemma arch_pi {x : ι → X} {A} (h : ∀ i, len (x i) ≼ₐ A) :
    len x ≼ₐ A := by
  have e : (∑ i, len (x i) ^ 2) ≼ₐ A ^ 2 :=
    Finset.sum_induction _ (· ≼ₐ A ^ 2) (fun _ _ => Arch.add) (Arch.zero _)
      (fun i _ => Arch.pow (h i) _)
  ctrop [len_pi x, e]

lemma arch_rows {M : AsymptoticMatrix3} {A} (h : ∀ i, len (M i) ≼ₐ A) : len M ≼ₐ A := by
  rw [len_matrix]
  exact arch_pi h

namespace ALin

lemma fst : ALin (fun x : X × Y => x.1) :=
  ⟨Lin.fst, fun x => Arch.of_le (len_nn _) (len_fst x)⟩

lemma snd : ALin (fun x : X × Y => x.2) :=
  ⟨Lin.snd, fun x => Arch.of_le (len_nn _) (len_snd x)⟩

lemma prod {L : X → Y} {K : X → Z} (h : ALin L) (k : ALin K) :
    ALin (fun x => (L x, K x)) :=
  ⟨Lin.prod h.toLin k.toLin, fun x => arch_prod (h.arch x) (k.arch x)⟩

lemma comp {L : Y → Z} {K : X → Y} (h : ALin L) (k : ALin K) :
    ALin (fun x => L (K x)) :=
  ⟨Lin.comp h.toLin k.toLin, fun x => Arch.trans (h.arch _) (k.arch x)⟩

lemma ident : ALin (fun x : X => x) := ⟨Lin.ident, fun _ => Arch.refl _⟩
lemma null : ALin (fun _ : X => (0 : Y)) := ⟨Lin.null, fun _ => by rw [len_zero]; exact Arch.zero _⟩
lemma neg : ALin (fun x : X => -x) :=
  ⟨Lin.ident.negative, fun x => by rw [len_neg]; exact Arch.refl _⟩

lemma tr : ALin (fun M : AsymptoticMatrix3 => Mᵀ) :=
    ⟨Lin.tr, fun M => by rw [len_tr]; exact Arch.refl _⟩

lemma index (i : ι) : ALin (fun x : ι → X => x i) :=
  ⟨Lin.index i, fun x => Arch.of_le (len_nn _) (len_index x i)⟩

lemma row (i : Fin 3) : ALin (fun M : AsymptoticMatrix3 => M i) :=
  ⟨Lin.row _, fun M => by rw [len_matrix]; exact (index i).arch (fun i => M i)⟩

lemma col (i : Fin 3) : ALin (fun M : AsymptoticMatrix3 => M.col i) := (row i).comp tr

lemma pi {L : X → ι → Y} (h : ∀ i, ALin (fun x => L x i)) : ALin L :=
  ⟨Lin.pi (fun i => (h i).toLin), fun x => arch_pi (fun i => (h i).arch x)⟩

lemma ax : ALin (fun M : AsymptoticMatrix3 => axial M) := by
  refine ⟨Lin.ax, fun M => arch_pi (fun i => ?_)⟩
  have bd (i j) : M i j ≼ₐ len M := by
    ctrop [((index j).comp (row i)).arch M, len_real (M i j)]
  rw [axial_apply, len_real]
  exact Arch.abs (Arch.sub (bd ..) (bd ..))

end ALin

lemma ABi.swap {B : X → Y → Z} (h : ABi B) : ABi (fun y x => B x y) :=
  ⟨h.toBi.swap, fun y x => by rw [mul_comm]; exact h.arch x y⟩

lemma ABi.smul : ABi (fun (a : 𝓡) (x : X) => a • x) :=
  ⟨Bi.smul, fun a x => by rw [len_smul, len_real]; exact Arch.refl _⟩

lemma ABi.smul_map {L : X → Y} (h : ALin L) :
    ABi (fun (a : 𝓡) x => a • L x) :=
  ⟨Bi.smul.pull Lin.ident h.toLin, fun _ x =>
    Arch.trans (ABi.smul.arch ..) (Arch.mul (Arch.refl _) (h.arch x))⟩

lemma len_dot (x : AsymptoticVector3) : len x ^ 2 = x ⬝ᵥ x := len_sq _

lemma len_cross (x y : AsymptoticVector3) : len (x ⨯₃ y) ≤ len x * len y := by
  rw [← sq_le_sq₀ (len_nn _) (mul_nonneg (len_nn _) (len_nn _)), mul_pow,
    len_dot, len_dot, len_dot, cross_dot_cross, dotProduct_comm y x]
  exact sub_le_self _ (mul_self_nonneg _)

lemma ABi.cross : ABi (fun x y : AsymptoticVector3 => x ⨯₃ y) :=
  ⟨Bi.cross, fun x y => Arch.of_le (len_nn _) (len_cross x y)⟩

lemma ABi.cof : ABi cof :=
  ⟨Bi.cof, fun M N => arch_rows fun _ =>
    Arch.trans (ABi.cross.arch ..) (Arch.mul ((ALin.col _).arch M) ((ALin.col _).arch N))⟩

lemma ABi.mulVec : ABi (fun (M : AsymptoticMatrix3) x => M *ᵥ x) :=
  ⟨Bi.mulVec, fun M x => arch_pi fun i =>
    Arch.trans (by rw [len_real]; exact Arch.of_le (abs_nonneg _) (br_cs (M i) x))
      (Arch.mul ((ALin.row i).arch M) (Arch.refl _))⟩

lemma ABi.mat : ABi (fun M N : AsymptoticMatrix3 => M * N) :=
  ⟨Bi.mat, fun M N => by
    rw [← len_tr (M * N)]
    exact arch_rows fun i =>
      Arch.trans (ABi.mulVec.arch M (N.col i)) (Arch.mul (Arch.refl _) ((ALin.col i).arch N))⟩

end

/-! ## True L² pairing -/

section

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Form X]

/-- Unnormalized spatial L² inner product. -/
def pair (f g : AsymptoticVector3 → X) : 𝓡 := spaceIntegral (fun x => br (f x) (g x))

/-- Unnormalized spatial L² norm. -/
def ltwo (f : AsymptoticVector3 → X) : 𝓡 := csqrt (pair f f)

lemma ltwo_nn (f : AsymptoticVector3 → X) : 0 ≤ ltwo f := csqrt_nonneg _

end

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [Form X] [FiniteDimensional 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] [Form Y] [FiniteDimensional 𝓡 Y]
variable {T : Type} {T₀ : ℕ → Type} [Model T T₀]

lemma ni_br {s : Set T} {f g : T → X} (hf : NearlyInternalOn f s) (hg : NearlyInternalOn g s) :
    NearlyInternalOn (fun x => br (f x) (g x)) s :=
  hf.bilinear hg Bi.br.clm

variable {f g : AsymptoticVector3 → X}

lemma space_br (hf : Spaceable f) (hg : Spaceable g) :
    Spaceable (fun x => br (f x) (g x)) :=
  hf.of_support (ni_br hf.ni hg.ni) (fun _ e => by rw [e, Bi.br.zero_left])

lemma pair_nn (hf : Spaceable f) : 0 ≤ pair f f :=
  spaceIntegral_nonneg (space_br hf hf) (fun _ => br_nonneg _)

lemma ltwo_sq (hf : Spaceable f) : ltwo f ^ 2 = pair f f := sq_csqrt (pair_nn hf)

lemma ni_ltwo {s : Set T} {f : T → AsymptoticVector3 → X}
    (hf : NearlyInternalOn (uncurry f) (s ×ˢ univ))
    (hc : UniformSupportOn (uncurry f) s) : NearlyInternalOn (fun x => ltwo (f x)) s := by
  apply ni_csqrt.after
  refine NearlyInternalOn.spaceIntegral (ni_br hf hf) ?_
  obtain ⟨A, h⟩ := hc
  refine ⟨A, fun _ hx _ hy => ?_⟩
  simp only [uncurry] at h
  simp only [h _ hx _ hy, Bi.br.zero_left]

private lemma pair_expand (hf : Spaceable f) (hg : Spaceable g) (t : 𝓡) :
    pair (t • f + g) (t • f + g) = t ^ 2 * pair f f + 2 * t * pair f g + pair g g := by
  have s := (space_br hf hf).smul_left (NearlyInternalOn.const (t ^ 2))
  have e := (space_br hf hg).smul_left (NearlyInternalOn.const (2 * t))
  simp only [pair, Pi.add_apply, Pi.smul_apply, br_expand, ← smul_eq_mul (t ^ 2),
    ← smul_eq_mul (2 * t)]
  rw [spaceIntegral_add (s.add e) (space_br hg hg), spaceIntegral_add s e,
    spaceIntegral_smul (space_br hf hf), spaceIntegral_smul (space_br hf hg)]

private lemma pair_ineq (hf : Spaceable f) (hg : Spaceable g) :
    |pair f g| ≤ ltwo f * ltwo g ∧ ltwo (f + g) ≤ ltwo f + ltwo g := by
  simpa only [one_smul] using! cauchy (pair_nn hf) (pair_nn hg) _
    (fun t => pair_nn ((hf.smul_left (.const t)).add hg)) (pair_expand hf hg)

lemma pair_cs (hf : Spaceable f) (hg : Spaceable g) : |pair f g| ≤ ltwo f * ltwo g :=
  (pair_ineq hf hg).1

lemma ltwo_add (hf : Spaceable f) (hg : Spaceable g) : ltwo (f + g) ≤ ltwo f + ltwo g :=
  (pair_ineq hf hg).2

lemma ltwo_smul (hf : Spaceable f) (c : 𝓡) : ltwo (c • f) = |c| * ltwo f := by
  rw [ltwo, ltwo, ← csqrt_rescale (pair_nn hf)]
  simp only [pair, Pi.smul_apply, br_rescale]
  exact congrArg csqrt (spaceIntegral_smul (space_br hf hf) _)

lemma ltwo_sub (hf : Spaceable f) (hg : Spaceable g) :
    ltwo (f - g) ≤ ltwo f + ltwo g := by
  have h : ltwo (-g) = ltwo g := by simpa using ltwo_smul hg (-1)
  rw [sub_eq_add_neg, ← h]
  exact ltwo_add hf hg.neg

variable {k : AsymptoticVector3 → Y}

lemma ltwo_mono (hf : Spaceable f) (hk : Spaceable k)
    (h : ∀ x, len (f x) ≤ len (k x)) : ltwo f ≤ ltwo k :=
  csqrt_le_csqrt (spaceIntegral_mono (space_br hf hf) (space_br hk hk) (fun x => by
    rw [← len_sq, ← len_sq]
    exact pow_le_pow_left₀ (len_nn _) (h x) _))

lemma ltwo_congr (hf : Spaceable f) (hk : Spaceable k)
    (h : ∀ x, len (f x) = len (k x)) : ltwo f = ltwo k :=
  le_antisymm (ltwo_mono hf hk (fun x => (h x).le)) (ltwo_mono hk hf (fun x => (h x).ge))

lemma ltwo_le_mul (hf : Spaceable f) (hk : Spaceable k) {a : 𝓡} (ha : 0 ≤ a)
    (h : ∀ x, len (f x) ≤ a * len (k x)) : ltwo f ≤ a * ltwo k := by
  rw [← abs_of_nonneg ha, ← ltwo_smul hk]
  exact ltwo_mono hf (hk.smul_left (.const _))
    (fun x => by rw [Pi.smul_apply, len_smul, abs_of_nonneg ha]; exact h x)

lemma arch_test {u v : 𝓡}
    (h : ∀ C : 𝓡, 0 < C → 1 ≺ₐ C → u ≼ₐ C * v) :
    u ≼ₐ v := by
  by_contra hn
  by_cases hv : v = 0
  · ctrop [hn, hv, h (cpowN 1) (cpowN_pos _) (by ctrop)]
  · ctrop [hn, hv, h (csqrt |u / v|) (by ctrop [hn, hv]) (by ctrop [hn, hv])]

lemma ltwo_arch (hf : Spaceable f) (hk : Spaceable k) (a : 𝓡)
    (h : ∀ x, len (f x) ≼ₐ a * len (k x)) : ltwo f ≼ₐ a * ltwo k := by
  apply arch_test
  intro C hc hi
  ctrop [ltwo_nn f, ltwo_le_mul hf hk (mul_nonneg hc.le (abs_nonneg a)) (fun x => by
    ctrop [h x, hc, hi, len_nn (k x)])]

end

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
