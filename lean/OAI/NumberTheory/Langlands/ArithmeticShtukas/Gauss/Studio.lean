module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Regular
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Panel
public import OAI.NumberTheory.Langlands.Fr.Clear

/-! Manufacturing common polynomial digit displays. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open LatticeModifications

open Digit Matrix Fr Period

variable {p : ℕ} [Fact p.Prime] {Z : Type*} {T : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => AinfC p
local notation "R" => FrameC p

open Filter

/-- Regular family of frames (canonical slit). -/
structure Studio (e : ℕ → Z → A) (M : Z → ℝ → Fr p ι) : Prop where
  step : StepOn (fun u z => M z u) (slit p)
  regular : ∀ u ∈ slit p, ∀ i j, Regular e (fun z => (M z u).val i j)
  inverse : ∀ u ∈ slit p, ∀ i j, Regular e (fun z => (M z u)⁻¹.val i j)
  same : ∀ z z', height (M z) = height (M z')

namespace Studio

variable {e : ℕ → Z → AinfC p} {M : Z → ℝ → Fr p ι}

lemma pull (h : Studio e M) {Y : Type*} (q : Y → Z) :
    Studio (fun n => e n ∘ q) (M ∘ q) where
  step := h.step.map (fun x => x ∘ q)
  regular u hu i j := (h.regular u hu i j).pull q
  inverse u hu i j := (h.inverse u hu i j).pull q
  same _ _ := h.same _ _

variable (p ι) in
private lemma widen_uniform (k : ℕ) :
    lat (uniform p ι ^ k) ≤ lat (uniform p ι ^ k)⁻¹ := by
  simpa using (lat_uniform_pow (1 : GL ι ℚ_[p]) k).trans (le_lat_uniform_pow 1 k)

private lemma exp_width (T : ℝ) {u} (hu : u ∈ slit p) :
    T * Real.exp (-u) ≤ max T 0 * p :=
  mul_le_mul (le_max_left ..) (exp_neg_bounds p hu).2.le (Real.exp_pos _).le (le_max_right ..)

lemma bounds (hM : Studio e M) (T : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ z, Bounds (uniform p ι ^ k)⁻¹ (uniform p ι ^ k) (M z) T := by
  let d := max T 0 * p
  let f u z := M z u
  have clear : ∀ᶠ k : ℕ in atTop, ∀ x ∈ f '' slit p, ∀ z,
      IntM d (rat (uniform p ι)^k * x z).val ∧
      IntM d (rat (uniform p ι)^k * (x z)⁻¹).val := by
    apply (eventually_all_finite hM.step.finite_image).mpr
    rintro _ ⟨u,hu,rfl⟩
    simp_rw [rat_uniform_mul_val]
    filter_upwards [
      eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
        (hM.regular u hu i j).eventually_int d)),
      eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
        (hM.inverse u hu i j).eventually_int d))] with k h h' z
    exact ⟨fun i j => h i j z,fun i j => h' i j z⟩
  filter_upwards [clear] with k hk z
  refine ⟨hM.step.map (· z),widen_uniform .., ?_, ?_⟩
  · intro u hu
    rw [SubAt,map_pow,← ((rat_uniform_commute _).pow_left k).eq]
    exact (hk _ ⟨u,hu,rfl⟩ z).2.mono (exp_width T hu)

  · intro u hu
    rw [SubAt,map_inv,map_pow,inv_inv]
    exact (hk _ ⟨u,hu,rfl⟩ z).1.mono (exp_width T hu)

open Polynomial in
private lemma eval_sum (P : Polynomial A) (x : A) {s : Finset ℕ} (h : P.support ⊆ s) :
    P.eval x = ∑ i ∈ s, x ^ i * P.coeff i := by
  rw [eval_eq_sum, sum_def]
  calc
    _ = ∑ i ∈ P.support, x ^ i * P.coeff i :=
      Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    _ = _ := Finset.sum_subset h (fun i _ hi => by
      simp [notMem_support_iff.mp hi])

private lemma together (he : Root e) {I : Type*} [Finite I] {f : I → Z → FrameC p}
    (h : ∀ i, Regular e (f i)) (d : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, ∃ (n : ℕ) (s : Finset ℕ) (c : ℕ → I → A),
      ∀ i z, Match d m ((p : R)^k * f i z) (∑ a ∈ s, e n z ^ a * c a i) := by
  filter_upwards [eventually_all.mpr (fun i => (h i).often he d)] with k hk m
  obtain ⟨n,hn⟩ := (eventually_all.mpr (fun i => hk i m)).exists
  choose P hP using hn
  let := Fintype.ofFinite I
  let s := Finset.univ.biUnion (fun i => (P i).support)
  refine ⟨n,s,fun a i => (P i).coeff a,fun i z => ?_⟩
  have sub : (P i).support ⊆ s :=
    fun _ ha => Finset.mem_biUnion.mpr ⟨i,by simp,ha⟩
  rw [← eval_sum _ _ sub]
  exact hP i z

lemma panels (he : Root e) (hM : Studio e M) (T : ℝ) :
    ∀ᶠ k : ℕ in atTop, Panel e (uniform p ι ^ k)⁻¹ (uniform p ι ^ k) M T := by
  classical
  let f u z := M z u
  let s := f '' slit p
  have : Finite s := hM.step.finite_image
  let I := s × ι × ι
  let g (b : I) (z : Z) := (b.1.val z).val b.2.1 b.2.2
  have h : ∀ b, Regular e (g b) := by
    rintro ⟨⟨_,u,hu,rfl⟩,i,j⟩
    exact hM.regular u hu i j
  filter_upwards [hM.bounds T, together he h (max T 0 * p)] with k hb hk
  refine ⟨hb,hM.same,fun m => ?_⟩
  obtain ⟨n,t,c,hc⟩ := hk m
  let v a (x : Z → Fr p ι) : Matrix ι ι A :=
    if h : x ∈ s then Matrix.of (fun i j => c a (⟨x,h⟩,i,j)) else 0
  refine ⟨n,t,fun a u => v a (f u), fun a => hM.step.map (v a),?_⟩
  intro z u hu i j
  have hx : f u ∈ s := ⟨u,hu,rfl⟩
  rw [map_inv,map_pow,inv_inv,rat_uniform_mul_val]
  simp only [v,dite_eq_left hx, Matrix.of_apply]
  exact (hc (⟨_,hx⟩,i,j) z).weaken (exp_width T hu)

end Studio

lemma Match.trans {d m} {x : R} {a b : A} (hx : Match d m x a)
    (h : Match d m (algebraMap A R a) b) : Match d m x b := by
  have := hx.sub ((Match.scalar a).sub h)
  simpa using this

lemma Match.sum {d m} {I : Type*} {x : I → R} {a : I → A}
    (h : ∀ i, Match d m (x i) (a i)) (s : Finset I) :
    Match d m (∑ i ∈ s, x i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => exact Match.exact_of (by simp)
  | @insert i s hi ih => simpa [hi] using (h i).add ih

open Filter

/-- Digit local constancy whenever all root readings are locally constant
at every finite precision. -/
lemma Panel.locally [Fr.API p] {e : ℕ → Z → A} {g b : GL ι ℚ_[p]}
    [PPower p (Period.Rel g b)] {M : Z → ℝ → Fr p ι} (P : Panel e g b M T)
    {z : Z} {F : Filter Z}
    (h : ∀ d m n, ∀ᶠ y in F, Match d m (algebraMap A R (e n y)) (e n z)) :
    ∀ᶠ y in F, ∀ t ∈ Set.Icc 0 T,
      Set.EqOn (path g b (M y) t) (path g b (M z) t) (slit p) := by
  obtain ⟨m,kill⟩ :=
    PPower.exists_kill (p := p) (D := DA p (Period.Rel g b))
  obtain ⟨n,s,c,_,hc⟩ := P.columns m
  filter_upwards [h (max T 0 * p) m n] with y hy t ht u hu
  have hy := hy.weaken (Studio.exp_width T hu)
  have l := mul_le_mul_of_nonneg_right ht.2 (Real.exp_pos (-u)).le
  have hd := mul_nonneg ht.1 (Real.exp_pos (-u)).le
  refine Eq.trans (Panel.raw_poly hd s (e n z) (fun k => c k u) kill ?_)
    (Panel.raw_poly hd s (e n z) (fun k => c k u) kill
      (fun i j => (hc z u hu i j).weaken l)).symm
  intro i j
  apply Match.weaken _ l
  apply (hc y u hu i j).trans
  simp only [map_sum,map_mul,map_pow]
  exact Match.sum (fun k => (hy.pow k).mul (Match.scalar _)) s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
