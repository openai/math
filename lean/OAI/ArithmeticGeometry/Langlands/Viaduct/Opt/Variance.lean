module

public import OAI.NumberTheory.Langlands.PairInd
public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.IndepPair.ScoreTensorMoments
import OAI.NumberTheory.Langlands.ScoreTensorSlice

/-!
# Pin dispersion on rectangular cuts

On a cut x normalized by weight k, read an L² flag F;
`rate` and `noise` are mean and variance under that pin.
Both add on tensoring, by slicing the tensor flag to a rectangle.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Opt

open NumberTheory.Langlands

open MeasureTheory

variable {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]

def rate (F : Score A) (x : A) (k : ℝ) := k * F.pair (.ind x)

def second (F : Score A) (x : A) := ∫ t, t ^ 2 ∂(F.cutLaw x)

def noise (F : Score A) (x : A) (k : ℝ) :=
  k * second F x - (rate F x k) ^ 2

lemma second_eq (F : Score A) (x : A) :
    second F x = let D := F.slice (bot_le (a := x)); D.pair D :=
  (Score.pair_self_eq_integral _).symm

lemma noise_scale (F : Score A) (x : A) (k) {a} (ha : 0 < a) :
    noise (F.scale a) x k = a ^ 2 * noise F x k := by
  have e : ((F.scale a).slice (bot_le (a := x))) =
      (F.slice (bot_le (a := x))).scale a := Score.ext (funext fun _ => by
        simp only [Score.ge_slice, Score.ge_scale _ ha])
  simp only [noise, rate, second_eq, e, Score.scale_pair _ _ ha.le, Score.pair_scale _ _ ha.le]
  ring

lemma noise_le {F : Score A} (hf : F.L2) (x : A) {k : ℝ} (hk : 0 ≤ k) :
    noise F x k ≤ k * F.pair F := by
  refine (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ hk)
  rw [Score.pair_self_eq_integral]
  exact integral_mono_measure (F.cutLaw_le x) (.of_forall fun _ => sq_nonneg _) hf

lemma loss {F : Score A} (hf : F.L2) {x : A} {k : ℝ} (hm : k * rk x = 1) :
    let p := rate F x k
    Integrable (fun t => k * (t - p) ^ 2) (F.cutLaw x) ∧
    (∫ t, k * (t - p) ^ 2 ∂(F.cutLaw x)) = noise F x k := by
  intro p
  have l : Integrable (fun t => t ^ 2) (F.cutLaw x) := hf.slice bot_le
  have m := (hf.l1.integrable_cutLaw x).const_mul (2 * p)
  have c : Integrable (fun _ => p ^ 2) (F.cutLaw x) := integrable_const _
  have e (t : ℝ) : (t - p) ^ 2 = t ^ 2 - (2 * p) * t + p ^ 2 := by ring
  simp only [e]
  refine ⟨((l.sub m).add c).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add (l.sub' m) c, integral_sub l m, integral_const_mul,
    integral_const, Score.cutLaw_real_univ, smul_eq_mul, ← Score.pair_ind]
  change k * (second F x - _ + _) = k * second F x - p ^ 2
  have r : p = k * F.pair (.ind x) := rfl
  linear_combination p ^ 2 * hm + 2 * p * r

private lemma pair_change (F : Score A) {a x : A} (h : a ≤ x) (e : a = ⊥) :
    F.pair (.ind x) = (F.slice h).mean := by
  subst a; exact F.pair_ind_eq_mean x

private lemma second_change (F : Score A) {a x : A} (h : a ≤ x) (e : a = ⊥) :
    second F x = (F.slice h).pair (F.slice h) := by
  subst a; exact second_eq F x

variable {B : Type} [CompleteLattice B] [Ranked B] [CutOK B]
variable {C : Type} [CompleteLattice C] [Ranked C] [CutOK C]

lemma tensor_pin (P : IndepPair A B C) {F : Score A} {G : Score B} (hf : F.L2) (hg : G.L2)
    {x : A} {y : B} {k l : ℝ} (hx : k * rk x = 1) (hy : l * rk y = 1) :
    rate (P.tensor F G) (P.rect x y) (k * l) = rate F x k + rate G y l ∧
    noise (P.tensor F G) (P.rect x y) (k * l) = noise F x k + noise G y l := by
  have h : ⊥ ≤ x := bot_le
  have i : ⊥ ≤ y := bot_le
  have e : P.rect ⊥ y ⊔ P.rect x ⊥ = ⊥ := by simp
  have mx : rk (⊤ : RankIcc h) = rk x := by simp [RankIcc.rk_eq]
  have my : rk (⊤ : RankIcc i) = rk y := by simp [RankIcc.rk_eq]
  have u : rate (P.tensor F G) (P.rect x y) (k * l) = rate F x k + rate G y l := by
    unfold rate
    rw [pair_change _ (P.cell_le h i) e, P.slice_tensor_cell _ _ h i,
      IndepPair.mean_tensor _ (hf.slice h).l1 (hg.slice i).l1, mx, my,
      ← F.pair_ind_eq_mean, ← G.pair_ind_eq_mean]
    linear_combination (l * G.pair (.ind y)) * hx + (k * F.pair (.ind x)) * hy
  refine ⟨u, ?_⟩
  unfold noise
  rw [u, second_change _ (P.cell_le h i) e, P.slice_tensor_cell _ _ h i,
    IndepPair.pair_tensor_self _ (hf.slice h) (hg.slice i), mx, my,
    ← F.pair_ind_eq_mean, ← G.pair_ind_eq_mean,
    ← second_change F h rfl, ← second_change G i rfl]
  unfold rate
  linear_combination (l * second G y) * hx + (k * second F x) * hy

end OAI.ArithmeticGeometry.Langlands.Viaduct.Opt
