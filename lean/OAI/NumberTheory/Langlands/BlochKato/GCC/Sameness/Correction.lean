module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Seed
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Cocycle correction

Recover phases on the whole weight lattice from cycle values.
Adjust them trivially on invariant weights so as to annihilate
the independent root vectors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness

open Equiv

variable {I : Type}

lemma bw_apply [DecidableEq I] (i j : I) : basisWt i j = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [basisWt, h]

lemma bw_nonneg (i j : I) : 0 ≤ basisWt i j := by
  classical
  simp only [bw_apply]
  split <;> simp

lemma bw_perm (s : Perm I) (i j : I) : basisWt (s i) (s j) = basisWt i j := by
  classical
  simp [bw_apply]

def turn (s : Perm I) (i : I) (n : ℕ) : I → ℤ :=
  ∑ k ∈ Finset.range n, basisWt ((s^k) i)

def Fixed (s : Perm I) (w : I → ℤ) : Prop := ∀ i, w (s i) = w i
def Dom (r : Set I) (w : I → ℤ) : Prop := ∀ i ∈ r, 0 ≤ w i

lemma turn_nonneg (s : Perm I) (i : I) (n : ℕ) (j : I) :
    0 ≤ turn s i n j := by
  rw [turn, Finset.sum_apply]
  exact Finset.sum_nonneg fun k _ => bw_nonneg _ _

lemma turn_fixed (s : Perm I) (i : I) (n : ℕ) (h : (s^n) i = i) :
    Fixed s (turn s i n) := by
  intro j
  have h' := (Finset.sum_range_succ (fun k => basisWt ((s^k) i) (s j)) n).symm.trans
    (Finset.sum_range_succ' _ _)
  simpa only [h, pow_succ', Perm.mul_apply, bw_perm, pow_zero, Perm.one_apply,
    add_left_inj, turn, Finset.sum_apply] using h'

variable [Fintype I]

private lemma turn_induction (s : Perm I) {P : (I → ℤ) → Prop} (zero : P 0)
    (step : ∀ (i : I) (n : ℕ), 0 < n → (s^n) i = i → ∀ (v : I → ℤ),
      Fixed s v → (∀ j, 0 ≤ v j) → P v → P (v + turn s i n))
    (v : I → ℤ) (hv : Fixed s v) (h : ∀ j, 0 ≤ v j) : P v := by
  classical
  induction h0 : (∑ j, (v j).toNat) using Nat.strong_induction_on generalizing v with
  | h len ih =>
  by_cases hex : ∃ i, 0 < v i
  swap
  · have : v = 0 := funext fun j =>
      le_antisymm (not_lt.mp fun e => hex ⟨j, e⟩) (h j)
    exact this.symm ▸ zero
  obtain ⟨i, hi⟩ := hex
  let n := Function.minimalPeriod s i
  have hn : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts
    (s.injective.mem_periodicPts i)
  have hs : (s^n) i = i := by
    rw [Perm.coe_pow]
    exact Function.isPeriodicPt_minimalPeriod s i
  have hi' (k : ℕ) : 0 < v ((s^k) i) := by
    induction k with
    | zero => simpa
    | succ k ihk => rwa [pow_succ', Perm.mul_apply, hv]
  let t := turn s i n

  have ti (k : ℕ) (hk : k < n) : t ((s^k) i) = 1 := by
    simp only [t, turn, Finset.sum_apply, bw_apply, Perm.coe_pow]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
    · simp
    · intro b hb hbk
      exact ite_eq_right fun e => hbk (Function.iterate_injOn_Iio_minimalPeriod
        (Finset.mem_range.mp hb) hk e.symm)
  let u := v - t
  have hu : Fixed s u := by
    intro j
    exact congrArg₂ (· - ·) (hv j) (turn_fixed s i n hs j)
  have h' (j : I) : 0 ≤ u j := by
    apply sub_nonneg.mpr
    by_cases hex : ∃ k < n, j = (s^k) i
    · obtain ⟨k, hk, rfl⟩ := hex
      rw [ti k hk]
      have := hi' k
      omega
    · apply le_trans _ (h j)
      simp only [t, turn, Finset.sum_apply, bw_apply]
      exact le_of_eq (Finset.sum_eq_zero fun k hk =>
        ite_eq_right fun e => hex ⟨k, Finset.mem_range.mp hk, e⟩)
  rw [show v = u + turn s i n from (sub_add_cancel _ t).symm]
  apply step i n hn hs u hu h'
  refine ih _ ?_ u hu h' rfl
  rw [← h0]
  apply Finset.sum_lt_sum
  · intro j _
    apply Int.toNat_le_toNat
    exact sub_le_self _ (turn_nonneg ..)
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    have e : t i = 1 := by simpa using ti 0 hn
    rw [show u i = v i - t i from rfl, e]
    omega

lemma phase_bw (t : I → Circle) (i : I) : phase t (basisWt i) = t i := by
  classical
  simp [phase, bw_apply, apply_ite]

lemma phase_add (t : I → Circle) (u v : I → ℤ) :
    phase t (u + v) = phase t u * phase t v := by
  simp [phase, zpow_add, Finset.prod_mul_distrib]

lemma phase_mul (t u : I → Circle) (v : I → ℤ) :
    phase (t * u) v = phase t v * phase u v := by
  simp [phase, mul_zpow, Finset.prod_mul_distrib]

lemma phase_comp (t : I → Circle) (s : Perm I) (u v : I → ℤ) (h : ∀ j, v (s j) = u j) :
    phase (t ∘ s) u = phase t v :=
  Fintype.prod_equiv s _ _ fun j => by rw [h]; rfl

lemma phase_extend {R : Type} (a : R → I → ℤ) (ha : LinearIndependent ℤ a)
    (p : R → Circle) : ∃ t : I → Circle, ∀ i, phase t (a i) = p i := by
  classical
  choose x hx using fun i => Circle.exp_surjective (p i)
  obtain ⟨L, hL⟩ := (Module.Baer.of_divisible ℝ).extension_property
    (Finsupp.linearCombination ℤ a) ha (Finsupp.linearCombination ℤ x)
  refine ⟨fun j => Circle.exp (L (basisWt j)), fun i => ?_⟩
  have h : L (a i) = x i := by
    simpa only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul] using
      DFunLike.congr_fun hL (Finsupp.single i 1)

  have he (s : Finset I) :
      Circle.exp (L (∑ j ∈ s, a i j • basisWt j)) =
        ∏ j ∈ s, Circle.exp (L (basisWt j)) ^ (a i j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, map_add, Circle.exp_add, ih,
        map_smul, Circle.exp_zsmul]
  have h' : ∑ j, a i j • basisWt j = a i := by
    ext k
    simp [Finset.sum_apply, bw_apply]
  rw [phase, ← he, h', h, hx]

variable {F : Type} [Group F] [TopologicalSpace F]

/-- Abstract input to phase correction. The function d at invariant dominant
weights records discrepancies obtained by matched-extension traces. -/
structure Disciplined (s : F →* Perm I) (r : Set I) (a : I → I → ℤ)
    (d : F → (I → ℤ) → Circle) : Prop where
  local_perm : IsLocallyConstant (s : F → Perm I)
  preserve (f : F) (i : I) : s f i ∈ r ↔ i ∈ r
  compat (f : F) (i : I) : i ∈ r → ∀ j, a (s f i) (s f j) = a i j
  independent : LinearIndependent ℤ (fun i : r => a i)
  cont (i : I) : ContinuousOn (fun f => d f (basisWt i)) {f | s f i = i}
  mult (f g : F) (i : I) : s f i = i → s g i = i →
    d (f*g) (basisWt i) = d f (basisWt i) * d g (basisWt i)
  conj (f g : F) (i : I) : s f i = i →
    d (g*f*g⁻¹) (basisWt (s g i)) = d f (basisWt i)
  add (f : F) (u v : I → ℤ) : Dom r u → Dom r v → Fixed (s f) u → Fixed (s f) v →
    d f (u + v) = d f u * d f v
  cycle (f : F) (i : I) (n : ℕ) : 0 < n → ((s f)^n) i = i →
    d f (turn (s f) i n) = d (f^n) (basisWt i)

  second (f : F) (i : I) : i ∈ r → s f i = i →
    let b := basisWt i
    Dom r (b+b - a i) ∧ d f (b+b - a i) = d f b * d f b

structure Calibrated (s : F →* Perm I) (r : Set I) (a : I → I → ℤ)
    (d : F → (I → ℤ) → Circle) (c : F → I → Circle) : Prop where
  cont : Continuous c
  mul (f g : F) (i : I) : c (f*g) i = c f (s g i) * c g i
  render (f : F) (v : I → ℤ) : Dom r v → Fixed (s f) v → phase (c f) v = d f v
  clear (f : F) (i : I) : i ∈ r → phase (c f) (a i) = 1

variable {s : F →* Perm I} {r : Set I} {a : I → I → ℤ} {d : F → (I → ℤ) → Circle}
  (hd : Disciplined s r a d)

omit [Fintype I] [TopologicalSpace F] in
private lemma arrows (s : F →* Perm I) :
    ∃ (b : I → I) (u : I → F),
      (∀ i, s (u i) i = b i) ∧ ∀ f i, b (s f i) = b i := by
  let o i := Set.range (fun f : F => s f i)
  have ho (f : F) (i : I) : o (s f i) = o i := by
    ext j
    constructor
    · rintro ⟨g,rfl⟩; exact ⟨g*f, by simp⟩
    · rintro ⟨g,rfl⟩; exact ⟨g*f⁻¹, by simp⟩

  let pick (S : Set I) (h : S.Nonempty) := h.choose
  let b i := pick (o i) (Set.range_nonempty _)
  have hex (i : I) : ∃ f, s f i = b i :=
    show b i ∈ o i from (show (o i).Nonempty from Set.range_nonempty _).choose_spec
  choose u hu using hex
  refine ⟨b, u, hu, fun f i => ?_⟩
  simp only [b, ho]

include hd

open Filter Topology

omit [Fintype I] in
private lemma extend [IsTopologicalGroup F] :
    ∃ c : F → I → Circle, Continuous c ∧
      (∀ f g i, c (f*g) i = c f (s g i) * c g i) ∧
      ∀ f i, s f i = i → c f i = d f (basisWt i) := by
  obtain ⟨b, u, hu, hb⟩ := arrows s
  let v (f : F) i := u (s f i) * f * (u i)⁻¹
  have hv f i : s (v f i) (b i) = b i := by
    conv_lhs => rw [← hu i]
    simp [v]
    rw [hu, hb]
  refine ⟨fun f i => d (v f i) (basisWt (b i)), ?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    have cv : Continuous (v · i) := by
      have : IsLocallyConstant (fun f => u (s f i)) :=
        hd.local_perm.comp (fun p => u (p i))
      exact (this.continuous.mul continuous_id).mul continuous_const
    exact (hd.cont (b i)).comp_continuous cv (fun f => hv f i)

  · intro f g i
    dsimp only
    rw [show v (f*g) i = v f (s g i) * v g i from by simp [v, mul_assoc], hb]
    exact hd.mult _ _ _ (by simpa only [hb] using hv f (s g i)) (hv g i)
  · intro f i h
    have := hd.conj f (u i) i h
    simpa only [v, h, hu] using this

private lemma render (c : F → I → Circle)
    (hc : ∀ f g i, c (f*g) i = c f (s g i) * c g i)
    (hc' : ∀ f i, s f i = i → c f i = d f (basisWt i))
    (f : F) (v : I → ℤ) (hv : Dom r v) (fv : Fixed (s f) v) :
    phase (c f) v = d f v := by
  have chain i (n : ℕ) : phase (c f) (turn (s f) i n) = c (f^n) i := by
    induction n with
    | zero =>
      have : c 1 i = 1 := by simpa using hc 1 1 i
      simp [turn, phase, this]
    | succ n ih =>
      have h : turn (s f) i (n+1) = turn (s f) i n + basisWt ((s f ^ n) i) :=
        Finset.sum_range_succ _ _
      rw [h, phase_add, ih, phase_bw, pow_succ', hc, map_pow, mul_comm]
  have pos : ∀ u : I → ℤ, Fixed (s f) u → (∀ j, 0 ≤ u j) → phase (c f) u = d f u := by
    apply turn_induction
    · have z : Dom r 0 := fun _ _ => le_rfl
      have : d f 0 = 1 := by simpa using hd.add f 0 0 z z (fun _ => rfl) (fun _ => rfl)
      simp [phase, this]

    · intro i n hn hs u fu hu ih
      rw [phase_add, ih, chain,
        hd.add f _ _ (fun j _ => hu j) (fun j _ => turn_nonneg ..) fu
          (turn_fixed _ _ _ hs),
        hd.cycle _ _ _ hn hs, hc' _ _ (by rwa [map_pow])]
  let w i := max (-v i) 0
  have hw i : 0 ≤ w i := le_max_right _ _
  have fw : Fixed (s f) w := by intro i; simp only [w, fv i]
  have fw' : Fixed (s f) (v + w) := fun i => congrArg₂ (· + ·) (fv i) (fw i)
  have hw' i : 0 ≤ (v + w) i := by rw [Pi.add_apply]; dsimp [w]; omega
  have h := pos _ fw' hw'
  rw [phase_add, hd.add f _ _ hv (fun j _ => hw j) fv fw, pos _ fw hw] at h
  exact mul_right_cancel h

omit hd in
lemma phase_div (t u : I → Circle) (v : I → ℤ) :
    phase (t / u) v = phase t v / phase u v := by
  simp [phase, div_zpow, Finset.prod_div_distrib]

theorem Disciplined.calibrate [IsTopologicalGroup F] :
    ∃ c, Calibrated s r a d c := by
  obtain ⟨c, cc, hc, hc'⟩ := extend hd
  have rend := render hd c hc hc'
  let p f i := phase (c f) (a i)
  have triv f i (hi : i ∈ r) (hf : s f i = i) : p f i = 1 := by
    have hb : Fixed (s f) (basisWt i) :=
      fun j => by simpa only [hf] using bw_perm (s f) i j
    have ha : Fixed (s f) (a i) := by
      simpa only [Fixed, hf] using hd.compat f i hi
    obtain ⟨h1, h2⟩ := hd.second f i hi hf
    have hfix : Fixed (s f) (basisWt i + basisWt i - a i) :=
      fun j => congrArg₂ (· - ·) (congrArg₂ (· + ·) (hb j) (hb j)) (ha j)
    have h := phase_add (c f) (basisWt i + basisWt i - a i) (a i)
    rw [sub_add_cancel, phase_add, phase_bw, hc' _ _ hf, rend _ _ h1 hfix, h2] at h
    simpa [p] using h
  have pmul f g i (hi : i ∈ r) : p (f*g) i = p f (s g i) * p g i := by
    dsimp [p]
    rw [show c (f*g) = (c f ∘ s g) * c g from funext (hc f g), phase_mul,
      phase_comp _ _ _ _ (hd.compat _ _ hi)]

  -- p trivial on stabilizers implies coboundary
  have pq f g i (hi : i ∈ r) (h : s f i = s g i) : p f i = p g i := by
    have e : s (f⁻¹*g) i = i := by simp [← h]
    have := pmul f (f⁻¹*g) i hi
    rw [mul_inv_cancel_left, e, triv _ _ hi e, mul_one] at this
    exact this.symm
  obtain ⟨b,u,hu,hb⟩ := arrows s
  let q i := p (u i) i
  have cob f i (hi : i ∈ r) : q (s f i) * p f i = q i := by
    dsimp [q]
    rw [← pmul _ _ _ hi]
    exact pq _ _ _ hi (by simp [hu,hb])
  -- lift through independent system
  obtain ⟨t, ht⟩ := phase_extend _ hd.independent (fun i => q i)
  have ht' i (hi : i ∈ r) : phase t (a i) = q i := ht ⟨i,hi⟩
  let c' f := c f * (t ∘ s f) / t
  refine ⟨c', ?_, ?_, ?_, ?_⟩
  · have : IsLocallyConstant (fun f => t ∘ s f) :=
      hd.local_perm.comp (fun v => t ∘ v)
    exact (cc.mul this.continuous).div' continuous_const
  · intro f g i
    simp only [c', Pi.div_apply, Pi.mul_apply, hc, Function.comp_apply, map_mul,
      Perm.mul_apply]
    rw [mul_comm (c g i) (t _), ← mul_div_assoc, ← mul_assoc (_ / _), div_mul_cancel]
    congr 1
    ac_rfl
  · intro f v hv fv
    dsimp [c']
    rw [phase_div, phase_mul, rend _ _ hv fv, phase_comp _ _ _ _ fv,
      mul_div_cancel_right]

  · intro f i hi
    dsimp [c']
    rw [phase_div, phase_mul, phase_comp _ _ _ _ (hd.compat _ _ hi),
      ht' i hi, ht' _ ((hd.preserve f i).mpr hi), div_eq_one, mul_comm]
    exact cob f i hi

end OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness
