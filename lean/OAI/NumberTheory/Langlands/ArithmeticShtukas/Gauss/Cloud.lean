module

public import OAI.NumberTheory.Langlands.CAT0Projection
public import OAI.NumberTheory.Langlands.UltraCAT0
public import OAI.NumberTheory.Langlands.UltraLimit.UltraComplete
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Dyadic exact split

Abstract availability lemma. Think:
* `x n` = an available dyadic family of states at rates 2^-n;
* `y n` = split projection, coherently dyadic too;
* `d`, `d'` fuse two copies without/with swap on one register.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

/-- Running through dyadics, variance bound for swap discrepancy. -/
private lemma variance {X : Type*} [PseudoMetricSpace X] {A : Set X}
    {y q : X} (h : IsGeoProj A y q) {u v : X}
    (hu : u ∈ A) (hv : v ∈ A) (he : dist y u ^ 2 = dist y v ^ 2) :
    dist u v ^ 2 ≤ 4 * (dist y u ^ 2 - dist y q ^ 2) := by
  have h1 : dist u v ^ 2 ≤ (dist q u + dist q v) ^ 2 := by
    gcongr
    exact dist_triangle_left u v q
  linear_combination h1 + sq_nonneg (dist q u - dist q v)
    + 2*h.obtuse u hu + 2*h.obtuse v hv - 2*he

/-- If `q` approximately split to within ε and `x` available, then `y` close to `q`. -/
private lemma turn {X : Type*} [PseudoMetricSpace X] {A : Set X}
    {y q : X} (h : IsGeoProj A y q) {x : X} (hx : x ∈ A)
    {ε : ℝ} (hne : dist y x ≤ dist q x + ε) :
    (dist y q ^ 2)^2 ≤ 4 * dist y x ^ 2 * ε ^ 2 := by
  have h2 : dist y q ^ 2 ≤ 2 * dist y x * ε := by
    linear_combination h.obtuse x hx + (2*dist y x)*hne + sq_nonneg (dist y x - dist q x)
  linear_combination pow_le_pow_left₀ (sq_nonneg _) h2 2

private lemma contradiction (μ : ℕ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hb : ∀ n, μ n ≤ B)
    (mono : Monotone μ)
    (step : ∀ n, μ (n+1)^2 ≤ 128 * B * (μ (n+1) - μ n)) :
    μ 0 ≤ 0 := by
  by_contra! h
  have acc (n : ℕ) : n * μ 0 ^ 2 ≤ 128 * B * (μ n - μ 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      linear_combination ih + step n + pow_le_pow_left₀ h.le (mono (Nat.zero_le (n+1))) 2
  have he : 0 < μ 0 ^ 2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (128*B^2 / μ 0^2)
  rw [div_lt_iff₀ he] at hn
  exact (not_lt_of_ge (show _ ≤ 128*B^2 from by
    linear_combination acc n + (128*B)*(hb n) + (128*B)*h.le)) hn

public theorem dyadic
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, CAT0 (X n)]
    (x y : ∀ n, X n) (A : ∀ n, Set (X n))
    (hc : ∀ n, GeoConvex (A n)) (hc' : ∀ n, IsComplete (A n))
    (hx : ∀ n, x n ∈ A n)
    (d d' : ∀ n, X (n+1) → X n)
    (dm : ∀ n, Set.MapsTo (d n) (A (n+1)) (A n))
    (dm' : ∀ n, Set.MapsTo (d' n) (A (n+1)) (A n))
    (dd : ∀ n a b, dist (d n a) (d n b) ^ 2 = 2 * dist a b ^ 2)
    (dd' : ∀ n a b, dist (d' n a) (d' n b) ^ 2 = 2 * dist a b ^ 2)
    (dx : ∀ n, d n (x (n+1)) = x n)
    (dy : ∀ n, d n (y (n+1)) = y n)
    (dy' : ∀ n, d' n (y (n+1)) = y n)
    (swap : ∀ n a, dist (y (n+1)) (x (n+1)) ≤
      dist a (x (n+1)) + 2 * dist (d n a) (d' n a)) :
    y 0 ∈ A 0 := by
  let q n := geoProj (A n) (y n)
  have h n : IsGeoProj (A n) (y n) (q n) := (hc n).isGeoProj (hc' n) ⟨_,hx n⟩ _
  let B := dist (y 0) (x 0) ^ 2
  have b n : 2^n * dist (y n) (x n) ^ 2 = B := by
    induction n with
    | zero => simp [B]
    | succ n ih => rw [← ih, ← dy n, ← dx n, dd, pow_succ, mul_assoc]
  let μ n := 2^n * dist (y n) (q n) ^ 2
  suffices μ 0 ≤ 0 by
    have he : y 0 = q 0 := by simpa [μ] using this
    rw [he]; exact (h 0).mem
  have D n a : dist (y n) (d n a) ^ 2 = 2 * dist (y (n+1)) a ^ 2 := by rw [← dy n, dd]
  apply contradiction μ B (sq_nonneg _)
  · intro n
    rw [← b n]
    unfold μ
    gcongr
    exact (h n).min (hx _)
  · apply monotone_nat_of_le_succ
    intro n
    dsimp [μ]
    rw [pow_succ _ n, mul_assoc, ← D]
    gcongr
    exact (h n).min (dm n (h _).mem)
  intro n
  have t := turn (h (n+1)) (hx _) (swap _ _)
  have v := variance (h n) (dm n (h _).mem) (dm' n (h _).mem)
    (by rw [D, ← dy' n, dd'])
  rw [D] at v
  rw [← b (n+1)]
  dsimp [μ]
  rw [pow_succ _ n]
  linear_combination
    (2^n*2)^2 * t + (16*(2^n*2)^2*dist (y (n+1)) (x (n+1)) ^ 2)*v

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

/-! Metric ultrapowers: total constructors; closed predicates on sequences. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open _root_.Filter Topology NNReal

variable {I : Type*}

abbrev Cloud (U : Ultrafilter I) (X : Type*) [PseudoMetricSpace X] [Zero X] :=
  UltraLimit U 1 (fun _ => (0:X))

variable {X Y : Type*} [PseudoMetricSpace X] [Zero X] [PseudoMetricSpace Y] [Zero Y]

def Light (U : Ultrafilter I) (x : I → X) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in U, dist (x i) 0 ≤ C

variable {U : Ultrafilter I} {x y : I → X}

lemma light_const (z : X) : Light U (fun _ => z) :=
  ⟨dist z 0, Eventually.of_forall (fun _ => le_rfl)⟩

lemma light_zero : Light U (0:I → X) := light_const _

lemma Light.near (hx : Light U x) (C : ℝ) (h : ∀ᶠ i in U, dist (y i) (x i) ≤ C) : Light U y := by
  obtain ⟨D,hD⟩ := hx
  refine ⟨C+D, ?_⟩
  filter_upwards [h,hD] with i hi hi'
  exact (dist_triangle _ _ _).trans (add_le_add hi hi')

lemma Light.map {K : ℝ≥0} {f : X → Y} (hx : Light U x) (hf : LipschitzWith K f) :
    Light U (fun i => f (x i)) := by
  obtain ⟨C,hC⟩ := hx
  exact (light_const (f 0)).near (K*C) <| hC.mono fun i hi =>
    (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hi K.2)

lemma light_iff : Light U x ↔ UltraBound U 1 (fun _ => 0) x := by
  simp [Light, UltraBound]

open Classical in
def puff (U : Ultrafilter I) (x : I → X) : Cloud U X :=
  if h : Light U x then .mk x (light_iff.mp h) else 0

open UltraLimit

lemma Light.represents (hx : Light U x) : Represents x (puff U x) := by
  rw [puff, dite_eq_left hx]
  exact represents_mk ..

lemma Light.dist (hx : Light U x) (hy : Light U y) :
    Tendsto (fun i => dist (x i) (y i)) U (𝓝 (dist (puff U x) (puff U y))) := by
  simpa using hx.represents.tendsto_dist hy.represents

lemma light_rep (z : Cloud U X) : Light U z.rep :=
  light_iff.mpr z.represents_rep.bound

@[simp] lemma puff_rep (z : Cloud U X) : puff U z.rep = z :=
  (light_rep z).represents.unique z.represents_rep

@[simp] lemma puff_zero : puff U (0:I → X) = 0 :=
  light_zero.represents.unique represents_zero

lemma puff_interp [CAT0 X] (hx : Light U x) (hy : Light U y) (t : ℝ) :
    puff U (fun i => interp (x i) (y i) t) = interp (puff U x) (puff U y) t := by
  have h := hx.represents.interp hy.represents (a := fun _ => t) tendsto_const_nhds
  exact (light_iff.mpr h.bound).represents.unique h

def fog (f : X → Y) (z : Cloud U X) : Cloud U Y := puff U (fun i => f (z.rep i))

private lemma puff_map_le {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hx : Light U x) (hy : Light U y) :
    dist (puff U (fun i => f (x i))) (puff U (fun i => f (y i))) ≤
      K * dist (puff U x) (puff U y) :=
  le_of_tendsto_of_tendsto' ((hx.map hf).dist (hy.map hf)) ((hx.dist hy).const_mul _)
    (fun _ => hf.dist_le_mul ..)

lemma fog_puff {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) (hx : Light U x) :
    fog f (puff U x) = puff U (fun i => f (x i)) := by
  simpa [fog] using puff_map_le hf (light_rep (puff U x)) hx

lemma fog_lipschitz {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith K (fog (U:=U) f) :=
  .of_dist_le_mul fun x y => by
    simpa [fog] using puff_map_le hf (light_rep x) (light_rep y)

structure Shaded (U : Ultrafilter I) (A : (I → X) → Prop) : Prop where
  light {x : I → X} : A x → Light U x
  shade {x : I → X} : (∀ ε : ℝ, 0 < ε → ∃ y, A y ∧ ∀ᶠ i in U, dist (x i) (y i) ≤ ε) → A x
  interp {x y : I → X} : A x → A y → ∀ t, A (fun i => interp (x i) (y i) t)

def shadow (U : Ultrafilter I) (A : (I → X) → Prop) : Set (Cloud U X) :=
  puff U '' {x | A x}

lemma puff_mem {A : (I → X) → Prop} (hx : A x) : puff U x ∈ shadow U A := ⟨x,hx,rfl⟩

namespace Shaded

variable {A : (I → X) → Prop} (h : Shaded U A)

include h

lemma closure (hx : Light U x) (ha : puff U x ∈ closure (shadow U A)) : A x := by
  apply h.shade
  intro ε hε
  obtain ⟨_, ⟨y,hy,rfl⟩, hy'⟩ := Metric.mem_closure_iff.mp ha ε hε
  exact ⟨y,hy,(hx.dist (h.light hy)).eventually (ge_mem_nhds hy')⟩

lemma closed : IsClosed (shadow U A) := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  nth_rw 1 [← puff_rep z]
  exact puff_mem (h.closure (light_rep _) (by simpa))

lemma iff (hx : Light U x) : puff U x ∈ shadow U A ↔ A x :=
  ⟨fun hy => h.closure hx (subset_closure hy), puff_mem⟩

lemma convex [CAT0 X] : GeoConvex (shadow U A) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t _ _
  rw [← puff_interp (h.light hx) (h.light hy)]
  exact puff_mem (h.interp hx hy t)

end Shaded


private def double (f : X → Y) : Prop := ∀ a b, dist (f a) (f b) ^ 2 = 2 * dist a b ^ 2

omit [Zero X] [Zero Y] in
private lemma double.lip {f : X → Y} (hf : double f) : LipschitzWith 2 f := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [NNReal.coe_ofNat]
  exact le_of_sq_le_sq (by rw [hf, mul_pow]; gcongr; norm_num) (by positivity)

private lemma double.fog {f : X → Y} (hf : double f) : double (fog (U:=U) f) := by
  intro a b
  apply tendsto_nhds_unique
    (((light_rep a).map hf.lip).dist ((light_rep b).map hf.lip) |>.pow 2)
  simp_rw [hf _ _]
  simpa using ((((light_rep a).dist (light_rep b)).pow 2).const_mul 2)

private lemma Shaded.double {A : (I → X) → Prop} (h : Shaded U A) {f : X → Y} (hf : double f)
    {B : (I → Y) → Prop} (fA : ∀ x, A x → B (fun i => f (x i))) :
    Set.MapsTo (fog f) (shadow U A) (shadow U B) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [fog_puff hf.lip (h.light hx)]
  exact puff_mem (fA _ hx)

lemma dyadic_shade
    {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] [∀ n, CAT0 (X n)]
    [∀ n, Zero (X n)] [∀ n, CompleteSpace (X n)]
    (x y : ∀ n, I → X n) {A : ∀ n, (I → X n) → Prop}
    (hc : ∀ n, Shaded U (A n))
    (hx : ∀ n, A n (x n)) (hy : ∀ n, Light U (y n))
    (d d' : ∀ n, X (n+1) → X n)
    (dm : ∀ n a, A (n+1) a → A n (fun i => d n (a i)))
    (dm' : ∀ n a, A (n+1) a → A n (fun i => d' n (a i)))
    (dd : ∀ n a b, dist (d n a) (d n b) ^ 2 = 2 * dist a b ^ 2)
    (dd' : ∀ n a b, dist (d' n a) (d' n b) ^ 2 = 2 * dist a b ^ 2)
    (dx : ∀ n i, d n (x (n+1) i) = x n i)
    (dy : ∀ n i, d n (y (n+1) i) = y n i)
    (dy' : ∀ n i, d' n (y (n+1) i) = y n i)
    (swap : ∀ n i a, dist (y (n+1) i) (x (n+1) i) ≤
      dist a (x (n+1) i) + 2 * dist (d n a) (d' n a)) :
    A 0 (y 0) := by
  change ∀ n, double (d n) at dd
  change ∀ n, double (d' n) at dd'
  have lx n := (hc n).light (hx n)
  rw [← (hc 0).iff (hy _)]
  apply dyadic (fun n => puff U (x n)) (fun n => puff U (y n)) (fun n => shadow U (A n))
    (fun n => (hc n).convex) (fun n => (hc n).closed.isComplete)
    (fun n => puff_mem (hx n))
    (fun n => fog (d n)) (fun n => fog (d' n))
    (fun n => (hc _).double (dd n) (dm n))
    (fun n => (hc _).double (dd' n) (dm' n))
    (fun n => (dd n).fog) (fun n => (dd' n).fog)
  · intro n; rw [fog_puff (dd n).lip (lx _), funext (dx n)]
  · intro n; rw [fog_puff (dd n).lip (hy _), funext (dy n)]
  · intro n; rw [fog_puff (dd' n).lip (hy _), funext (dy' n)]
  intro n a
  have l := light_rep a
  simpa [fog] using le_of_tendsto_of_tendsto' ((hy (n+1)).dist (lx _))
    ((l.dist (lx _)).add (((l.map (dd n).lip).dist (l.map (dd' n).lip)).const_mul 2))
    (fun i => swap n i (a.rep i))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

end
