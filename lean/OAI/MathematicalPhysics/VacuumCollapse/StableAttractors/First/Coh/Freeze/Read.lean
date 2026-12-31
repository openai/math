module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovFidelity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Run
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Norm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic

/-!
# Frozen planes: finite-array algebra

We use a root-sum-square error relation for a real array and its
putative rotation to complex coordinates. Linear and tensor product
operations act on such comparisons.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Stat
attribute [local instance] Run.curr

@[expose] public section
open scoped Dominance Price TensRing

open scoped ComplexConjugate

abbrev MatC (I : Type) := I → I → ℂ

section
variable {I J : Type} [Fintype I] [Fintype J]

def tensor (U : MatC I) (V : MatC J) : MatC (I × J) :=
  fun ij kl => U ij.1 kl.1 * V ij.2 kl.2

/-- The rotation matrix will be unitary (despite the shorthand "Orth"). -/
abbrev Orth (U : MatC I) := Cov.Fidelity U

def rotate (U : MatC I) (f : I → ℝ) : I → ℂ :=
  fun j => ∑ i, U i j * f i

variable {U : MatC I} {V : MatC J}

lemma rotate_eq (f : I → ℝ) : rotate U f = act U (fun i => f i) := by
  funext; simp [rotate, act, mul_comm]

lemma rotate_add (U : MatC I) (f g : I → ℝ) :
    rotate U (fun i => f i + g i) = rotate U f + rotate U g := by
  funext; simp [rotate, mul_add, Finset.sum_add_distrib]

lemma rotate_mul (U : MatC I) (r : ℝ) (f : I → ℝ) :
    rotate U (fun i => r * f i) = fun i => r * rotate U f i := by
  funext; simp only [rotate, Complex.ofReal_mul]; tens_ring

lemma rotate_tensor (f : I → ℝ) (g : J → ℝ) :
    rotate (tensor U V) (fun ij => f ij.1 * g ij.2) =
      fun ij => rotate U f ij.1 * rotate V g ij.2 := by
  funext; simp only [rotate, tensor, Complex.ofReal_mul, Fintype.sum_prod_type]; tens_ring

lemma Orth.rss_rotate (h : Orth U) (f : I → ℝ) :
    rss (rotate U f) = rss f := by
  rw [rotate_eq, h.iso]; simp [rss]

lemma Orth.tensorial (h : Orth U) (h' : Orth V) : Orth (tensor U V) := by
  classical
  rintro ⟨i, j⟩ ⟨k, l⟩
  simp only [tensor, Fintype.sum_prod_type, map_mul]
  calc
    _ = (if i = k then 1 else (0 : ℂ)) * (if j = l then 1 else 0) := by
      rw [← h, ← h']
      tens_ring
    _ = _ := by by_cases hi : i = k <;> simp [hi]

def zip (f : I → ℂ) (g : I × J → ℂ) : J → ℂ :=
  fun j => ∑ i, conj (f i) * g (i, j)

lemma rss_zip (f : I → ℂ) (g : I × J → ℂ) :
    rss (zip f g) ≤ rss f * rss g := by
  rw [mul_comm, rss_prod]
  rw [← rss_conj f]
  exact rss_act_le_hs (fun i j => g (i, j)) _

lemma Orth.rotate_zip (h : Orth U) (f : I → ℝ) (g : I × J → ℝ) :
    rotate V (fun j => ∑ i, f i * g (i, j)) =
      zip (rotate U f) (rotate (tensor U V) g) := by
  funext
  simp only [rotate, Complex.ofReal_sum, Complex.ofReal_mul, zip, map_sum, map_mul,
    Complex.conj_ofReal, tensor, Fintype.sum_prod_type]
  unfold Orth Cov.Fidelity at h; tens_ring [h]

end

variable [Run] {I J : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Fintype J]
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {a b : ℝ}

lemma rss_dom [∀ [Cur], Nonempty I] {f : ℋ (I → E)} {c : ℋ ℝ} {e : ℋ (I → ℝ)}
    (h : ∀ i : ℋ I, N.g.Dom (f i) (c * e i)) :
    N.g.Dom (rss f) (c * rss e) := by
  intro ε hp
  have he : Ev (∀ i, ‖f i‖ ≤ N.val^ε * |c * e i|) :=
    Ev.forall_dep.mpr fun i => h i ε hp
  evt [he] with he
  rw [Real.norm_of_nonneg (rss_nonneg _), abs_mul, abs_of_nonneg (rss_nonneg e), ← mul_assoc]
  have := N.pos
  refine rss_le_mul _ (by positivity) fun i => ?_
  simpa [mul_assoc] using he i

/-- Square-root sum-of-squares at most the indicated exponent. -/
def Budget (a : ℝ) (f : ℋ (I → E)) : Prop :=
  N.Bd a (rss f)

namespace Budget

variable {f g : ℋ (I → E)}

lemma bd (h : Budget a f) : N.Bd a (rss f) := h

lemma up (h : Budget a f) (hab : a ≤ b) : Budget b f := h.bd.mono hab

lemma congr (h : Budget a f) (he : Ev (f = g)) : Budget a g :=
  h.bd.congr (he.mono fun e => congrArg rss e)

lemma zero : Budget a (fun _ : I => (0 : E)) := by
  unfold Budget
  simpa [rss] using (show N.Bd a (fun [Cur] => (0 : ℝ)) from .zero)

lemma of_le {t : ℋ ℝ} (ht : N.Bd a t) (h : Ev (rss f ≤ t)) : Budget a f :=
  ht.mono_left (by
    evt [h]
    rw [Real.norm_of_nonneg (rss_nonneg _)]
    exact h.trans (le_abs_self _))

lemma add (hf : Budget a f) (hg : Budget a g) :
    Budget a (fun i => f i + g i) := by
  change N.Bd _ (rss (f+g))
  exact of_le (hf.bd.add hg.bd) (Ev.all (rss_add f g))

lemma neg (hf : Budget a f) : Budget a (fun i => -f i) := by
  simpa only [Budget, rss, norm_neg] using hf

lemma sub (hf : Budget a f) (hg : Budget a g) : Budget a (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma sum {ι : Type} (s : Finset ι) {f : ℋ (ι → I → E)}
    (hf : ∀ j, Budget a (f j)) :
    Budget a (fun i => ∑ j ∈ s, f j i) := by
  refine of_le (Scale.Bd.sum s fun j _ => (hf j).bd) ?_
  evt []; simpa only [← Finset.sum_apply] using rss_sum s f

/-- Transfer by pointwise estimate. -/
lemma pointwise [∀ [Cur], Nonempty I] {g : ℋ (I → F)} (hf : Budget a f)
    (h : ∀ i : ℋ I, N.g.Dom (g i) (freq ^ b * ‖f i‖)) :
    Budget (a+b) g := by
  have h' : N.g.Dom (rss g) (freq ^ b * rss f) := by
    simpa only [rss_norm] using rss_dom (f := g) (e := fun i => ‖f i‖) (c := freq ^ b) h
  unfold Budget
  rw [add_comm]
  have hb : N.Bd b (freq ^ b) := (N.pow_mag b).bd
  exact .of_dom (h'.trans (hb.mul hf.bd).dom)

lemma point [∀ [Cur], Nonempty I] {g : ℋ (I → F)} (hf : Budget a f)
    (h : ∀ i : ℋ I, N.g.Dom (g i) ‖f i‖) :
    Budget a g := by
  simpa using hf.pointwise (b := 0) (by simpa using h : ∀ i : ℋ I, N.g.Dom (g i) _)

lemma cx {f : ℋ (I → ℝ)} (hf : Budget a f) :
    Budget a (fun i => (f i : ℂ)) := by
  simpa only [Budget, rss, Complex.norm_real] using hf

lemma clm [NormedSpace ℝ E] [NormedSpace ℝ F] (hf : Budget a f) (L : E →L[ℝ] F) :
    Budget a (fun i => L (f i)) :=
  of_le (((N.const_bd ‖L‖).mul hf.bd).mono (by price)) (Ev.all
    (rss_le_mul f (norm_nonneg L) (fun _ => L.le_opNorm _)))

variable {ι : Type} [Fintype ι] [NormedSpace ℝ E] {f : ℋ (I → ι → E)}

lemma entry (hf : Budget a f) (i : ι) :
    Budget a (fun j => f j i) :=
  hf.clm (ContinuousLinearMap.proj i)

lemma pi (hf : ∀ i, Budget a (fun j => f j i)) :
    Budget a f := by
  classical
  refine (sum Finset.univ (fun i => (hf i).clm
    (ContinuousLinearMap.single ℝ (fun _ => E) i))).congr ?_
  evt []; funext j; exact Finset.univ_sum_single _

variable {x : ℋ (I → ℂ)}

lemma prod {y : ℋ (J → ℂ)} (hx : Budget a x) (hy : Budget b y) :
    Budget (a+b) (fun ij : I × J => x ij.1 * y ij.2) := by
  refine of_le (hx.bd.mul hy.bd) ?_
  evt []
  simp only [rss_prod, rss_mul]
  rw [rss_mul_right, rss_norm, Real.norm_of_nonneg (rss_nonneg _)]

lemma zipWith {y : ℋ (I × J → ℂ)} (hx : Budget a x) (hy : Budget b y) :
    Budget (a+b) (zip x y) :=
  of_le (hx.bd.mul hy.bd) (Ev.all (rss_zip x y))

lemma mul {r : ℋ ℂ} (hx : Budget a x) (hr : N.Bd b r) :
    Budget (b+a) (fun i => r * x i) :=
  of_le (hr.norm.mul hx.bd) (Ev.all (rss_mul _ _).le)

end Budget

/-- A real amplitude array f is read upon rotation by a complex array p,
both of size N^a or less; the error saves d in the exponent. -/
structure Read (U : ℋ (MatC I)) (a d : ℝ) (f : ℋ (I → ℝ)) (p : ℋ (I → ℂ)) : Prop where
  est : Budget a p
  actual : Budget a (rotate U f)
  error : Budget (a-d) (rotate U f - p)

namespace Read

variable {U : ℋ (MatC I)} {d : ℝ} {f g : ℋ (I → ℝ)} {p q : ℋ (I → ℂ)}

lemma of_error (hd : 0 ≤ d)
    (hp : Budget a p) (he : Budget (a-d) (rotate U f - p)) :
    Read U a d f p := by
  refine ⟨hp, ?_, he⟩
  simpa using (he.up (by price)).add hp

lemma mono {d' : ℝ} (h : Read U a d f p) (ha : a ≤ b) (hd : a-d ≤ b-d') :
    Read U b d' f p := ⟨h.est.up ha, h.actual.up ha, h.error.up hd⟩

lemma congr (h : Read U a d f p) (he : Ev (f = g)) (he' : Ev (p = q)) :
    Read U a d g q :=
  ⟨h.est.congr he', h.actual.congr (he.mono fun e => congrArg _ e),
    h.error.congr (by evt [he, he']; rw [he, he'])⟩

lemma of_actual (hd : 0 ≤ d) (hu : Ev (Orth U))
    (hf : Budget a f) (he : Budget (a-d) (rotate U f - p)) :
    Read U a d f p := by
  have h : Budget a (rotate U f) :=
    .of_le hf.bd (hu.mono fun h => (h.rss_rotate _).le)
  refine ⟨?_, h, he⟩
  simpa using h.sub (he.up (by price))

lemma unrotate (h : Read U a d f p) (hu : Ev (Orth U)) : Budget a f :=
  .of_le h.actual.bd (hu.mono fun h => (h.rss_rotate _).ge)

lemma zero : Read U a d (fun _ => 0) (fun _ => 0) := by
  have he : Ev (rotate U (fun _ => 0) = 0) := by evt []; funext; simp [rotate]
  refine ⟨.zero, Budget.zero.congr (he.mono fun e => e.symm), Budget.zero.congr ?_⟩
  evt [he]; rw [he]; funext; simp

lemma add (h : Read U a d f p) (h' : Read U a d g q) :
    Read U a d (fun i => f i + g i) (fun i => p i + q i) := by
  refine ⟨h.est.add h'.est, ?_, (h.error.add h'.error).congr ?_⟩
  · simp only [rotate_add]; exact h.actual.add h'.actual
  · evt []; funext; simp only [rotate_add, Pi.add_apply, Pi.sub_apply]; ring

lemma sum {ι : Type} (s : Finset ι) {f : ℋ (ι → I → ℝ)} {p : ℋ (ι → I → ℂ)}
    (h : ∀ j, Read U a d (f j) (p j)) :
    Read U a d (fun i => ∑ j ∈ s, f j i) (fun i => ∑ j ∈ s, p j i) := by
  rw [← sum_fn₂, ← sum_fn₂]
  exact sum_induction₂ _ add zero (fun j _ => h j)

lemma mul_approx (h : Read U a d f p) {r : ℋ ℝ} {s : ℋ ℂ}
    (hr : N.Bd b r) (hs : N.Bd b s) (he : N.Bd (b-d) ((r : ℂ) - s)) :
    Read U (b+a) d (fun i => r * f i) (fun i => s * p i) := by
  have hc : N.Bd b (fun [Cur] => (r : ℂ)) := by simpa [Scale.Bd] using hr
  refine ⟨h.est.mul hs, ?_, ?_⟩
  · simp only [rotate_mul]; exact h.actual.mul hc
  · refine (((h.error.mul hc).up (by price)).add
      ((h.est.mul he).up (by price))).congr ?_
    evt []; funext; simp only [rotate_mul, Pi.sub_apply]; ring

lemma mul (h : Read U a d f p) {r : ℋ ℝ} (hr : N.Bd b r) :
    Read U (b+a) d (fun i => r * f i) (fun i => r * p i) :=
  h.mul_approx hr (by simpa [Scale.Bd] using hr) (by simp only [sub_self]; exact .zero)

lemma fixed (h : Read U a d f p) (r : ℝ) :
    Read U a d (fun i => r * f i) (fun i => r * p i) := by
  simpa using h.mul (N.const_bd r)

lemma sub (h : Read U a d f p) (h' : Read U a d g q) :
    Read U a d (fun i => f i - g i) (fun i => p i - q i) := by
  simpa [sub_eq_add_neg] using h.add (h'.fixed (-1))

variable {V : ℋ (MatC J)}

lemma prod {f' : ℋ (J → ℝ)} {p' : ℋ (J → ℂ)}
    (h : Read U a d f p) (h' : Read V b d f' p') :
    Read (tensor U V) (a+b) d
      (fun ij => f ij.1 * f' ij.2) (fun ij => p ij.1 * p' ij.2) := by
  refine ⟨h.est.prod h'.est, ?_, ?_⟩
  · simp only [rotate_tensor]; exact h.actual.prod h'.actual
  · refine (((h.error.prod h'.actual).up (by price)).add
      ((h.est.prod h'.error).up (by price))).congr ?_
    evt []; funext; simp only [rotate_tensor, Pi.sub_apply]; ring

lemma zipWith (hu : Ev (Orth U)) {f' : ℋ (I × J → ℝ)} {p' : ℋ (I × J → ℂ)}
    (h : Read U a d f p) (h' : Read (tensor U V) b d f' p') :
    Read V (a+b) d (fun j => ∑ i, f i * f' (i, j)) (zip p p') := by
  refine ⟨h.est.zipWith h'.est,
    (h.actual.zipWith h'.actual).congr (hu.mono fun h => (h.rotate_zip ..).symm), ?_⟩
  refine (((h.error.zipWith h'.actual).up (by price)).add
    ((h.est.zipWith h'.error).up (by price))).congr ?_
  evt [hu]; funext; simp only [hu.rotate_zip, zip, Pi.sub_apply, map_sub]; tens_ring

lemma improve (h : Read U a d f p) (hu : Ev (Orth U))
    (hp : Budget b p) (he : a-d ≤ b) : Budget b f := by
  have h' : Budget b (rotate U f) := by simpa using (h.error.up he).add hp
  exact .of_le h'.bd (hu.mono fun h => (h.rss_rotate _).ge)

end Read

def pair {I : Type} [Fintype I] (p q : I → ℂ) := (∑ i, p i * conj (q i)).re

lemma pair_bound {p q : ℋ (I → ℂ)} {e d : ℝ} (hp : Budget e p) (hq : Budget d q) :
    N.Bd (e+d) (pair p q) := by
  refine (hp.bd.mul hq.bd).mono_left ?_
  evt []
  refine (Complex.abs_re_le_norm _).trans (le_trans ?_ (le_abs_self _))
  simpa using norm_sum_mul_le p (fun i => conj (q i))

lemma pair_error {p q : ℋ (I → ℂ)} {f g : ℋ (I → ℝ)} {U : ℋ (MatC I)} {d : ℝ}
    (hu : Ev (Orth U)) (hf : Read U 0 d f p) (hg : Read U 0 d g q) :
    N.Bd (-d) ((∑ i, f i * g i) - pair p q) := by
  have h₁ := pair_bound hf.error hg.actual
  have h₂ := pair_bound hf.est hg.error
  simp only [zero_add, add_zero, zero_sub] at h₁ h₂
  refine (h₁.add h₂).congr ?_
  evt [hu] with hu
  have k : pair (rotate U f) (rotate U g) = ∑ i, f i * g i := by
    rw [rotate_eq, rotate_eq, pair, hu.pair]
    simp
  rw [← k]
  simp only [pair, Pi.sub_apply, map_sub, sub_mul, mul_sub, Finset.sum_sub_distrib, Complex.sub_re]
  ring

variable {s : ℋ Spectrum} {x : ℋ (X 4)} {f : ℋ (I × Bool → X 4 → Mat 4)}
   {U : ℋ (MatC (I × Bool))} {q : ℋ (PlaneList I)}
   {r : ℝ} {t : ℋ (X 4)}

lemma test_error (ht : PlaneList.Test N s x f U q) (p : JetProbe)
    (hr : 0 ≤ r) (hr' : r ≤ 0.46) (hb : N.Bd r t) :
    Budget (-1 + 2*r)
      (rotate U (fun j => p.read freq (f j) x t) - q.row s x p t) := by
  exact .of_dom ((ht.read p t (hb.mono hr')).trans (by
    have h := ((N.const_bd (1 : ℝ)).mono hr).add hb.norm
    dominance only [h]))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze
