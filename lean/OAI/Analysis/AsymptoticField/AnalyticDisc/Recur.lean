module

public import OAI.Analysis.AsymptoticField.Offset
public import OAI.Analysis.AsymptoticField.ISum
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
import OAI.Analysis.AsymptoticField.Proper
import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam

/-!
# Evolution on hyperinteger intervals

Discrete Gronwall and internal orbit lifting. Disc preservation
through iteration on short spans. The regular family iteration
theorem `DSpan.evolve`, used in Paper II: bi-Lipschitz steps
with cumulative growth allowance and uniform spatial jets;
run jointly regular (index × initial point), also inverse.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace AnalyticDisc
open Set Function
open scoped FastCol
variable [Scale]

section

variable {a b i j : 𝓡}

private theorem step_inc (hi : i ∈ irange a b) (hj : j ∈ irange a b) :
    irange i (j - 1) ⊆ irange a (b - 1) :=
  irange_mono hi.2.1 (sub_le_sub_right hj.2.2 1)

theorem NearlyInternalOn.irange_le {f : 𝓡 → 𝓡} (nf : NearlyInternalOn f (irange a b))
    (hi : i ∈ irange a b) (hj : j ∈ irange a b) (hij : i ≤ j)
    (step : ∀ k ∈ irange a (b - 1), i ≤ k → f k ≤ f (k + 1)) : f i ≤ f j :=
  irange_increase hi.1 hj.1 hij (nf.mono (irange_mono hi.2.1 hj.2.2))
    fun _ h => step _ (step_inc hi hj h) h.2.1

theorem NearlyInternalOn.irange_ge {f : 𝓡 → 𝓡} (nf : NearlyInternalOn f (irange a b))
    (hi : i ∈ irange a b) (hj : j ∈ irange a b) (hij : i ≤ j)
    (step : ∀ k ∈ irange a (b - 1), i ≤ k → f (k + 1) ≤ f k) : f j ≤ f i :=
  neg_le_neg_iff.mp (NearlyInternalOn.irange_le
    (f := fun x => -f x) nf.neg hi hj hij fun _ h ik => neg_le_neg (step _ h ik))

theorem NearlyInternalOn.irange_eq {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] {f : 𝓡 → X} (nf : NearlyInternalOn f (irange a b))
    (hi : i ∈ irange a b) (hj : j ∈ irange a b) (hij : i ≤ j)
    (step : ∀ k ∈ irange a (b - 1), i ≤ k → f (k + 1) = f k) : f j = f i := by
  rw [← sub_eq_zero, ← isum_zero i (j - 1)]
  exact (isum_half_open_of_primitive hi.1 hj.1 hij (nf.mono (irange_mono hi.2.1 hj.2.2))
    fun _ h => sub_eq_zero.mpr (step _ (step_inc hi hj h) h.2.1)).symm

/-- A short discrete interval: ordered integer endpoints, subpower length. -/
structure DSpan (a b : 𝓡) : Prop where
  start : a ∈ cInt
  stop : b ∈ cInt
  le : a ≤ b
  short : ‖b - a‖ ≤ 1

namespace DSpan

theorem left (s : DSpan a b) : a ∈ irange a b := ⟨s.start, le_rfl, s.le⟩

theorem right (s : DSpan a b) : b ∈ irange a b := ⟨s.stop, s.le, le_rfl⟩

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [∀ n, SeminormedAddCommGroup (X₀ n)] [∀ n, NormedSpace ℝ (X₀ n)]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X X₀]

/-- Sharp bound from Gronwall recurrence with additive errors
controlled only in sharp norm. The homogeneous part must satisfy a
non-expansion in the field order. -/
theorem propagate (s : DSpan a b) {x : 𝓡 → X} (nx : NearlyInternalOn x (irange a b))
    (hi : i ∈ irange a b) (hj : j ∈ irange a b) (hij : i ≤ j) {A : ℝ} (ha : ‖x i‖ ≤ A)
    (step : ∀ k ∈ irange a (b - 1), i ≤ k → ∃ e, ‖e‖ ≤ A ∧ cmag (x (k + 1) - e) ≤ cmag (x k)) :
    ‖x j‖ ≤ A := by
  obtain ⟨n, t⟩ := isum_succ_sub hi.1 hj.1 hij
    ((ni_cmag.after nx).mono (irange_mono hi.2.1 hj.2.2))
  have n' := (NearlyInternalOn.const 0).max n
  have bound := sub_le_iff_le_add.mp
    (t.ge.trans (isum_mono n n' fun _ _ => le_max_right ..))
  rw [← norm_cmag] at ha ⊢
  have short := (norm_mono (sub_nonneg.mpr hij) (sub_le_sub hj.2.2 hi.2.1)).trans s.short
  refine (norm_mono (cmag_nonneg _) bound).trans (um_add ?_ ha)
  rw [← isize_half_open hi.1 hj.1 hij] at short
  refine (norm_isum_bound n' ?_).trans
    (mul_le_of_le_one_left ((norm_nonneg _).trans ha) short)
  intro k hk
  obtain ⟨e, h, evo⟩ := step k (step_inc hi hj hk) hk.2.1
  rw [← norm_cmag] at h
  refine (norm_mono (le_max_left ..) (max_le (cmag_nonneg e)
    (sub_le_iff_le_add'.mpr ?_))).trans h
  simpa using (cmag_add_le (x (k + 1) - e) e).trans (add_le_add_left evo _)

section Capped

variable {Y : Type} [SeminormedAddCommGroup Y]

omit [Scale] in
private theorem capped (g : ℤ → Y → Y) (A : ℤ) (x : Y) :
    ∃ u : ℤ → Y, u A = x ∧
      ∀ i, A ≤ i →
        ‖u i‖ ≤ ‖x‖ + ((i - A : ℤ) : ℝ) ∧
        (‖g i (u i)‖ < ‖u i‖ + 1 → u (i + 1) = g i (u i)) := by
  let step i y := if ‖g i y‖ < ‖y‖ + 1 then g i y else y
  let v : ℕ → Y := Nat.rec x fun n => step (A + n)
  let u i := v (i - A).toNat
  have ua : u A = x := by simp [u, v]
  have recurs i (hi : A ≤ i) : u (i + 1) = step i (u i) := by
    dsimp only [u]
    rw [show (i + 1 - A).toNat = (i - A).toNat + 1 by omega]
    change step (A + _) _ = _
    rw [show A + (i - A).toNat = i by omega]
  refine ⟨u, ua, fun i hi => ⟨?_, fun h => (recurs _ hi).trans (ite_eq_left h)⟩⟩
  induction i, hi using Int.leInduction with
  | base => simp [ua]
  | succ i hi ih =>
    rw [recurs _ hi, add_sub_right_comm, Int.cast_add, Int.cast_one, ← add_assoc]
    refine le_trans ?_ (add_le_add_left ih _)
    dsimp [step]
    split
    · exact le_of_lt ‹_›
    · simp
end Capped

variable {g : 𝓡 → X → X}

theorem unique (s : DSpan a b)
    (lip : ∀ i ∈ irange a (b - 1), ∀ x y, cmag (g i x - g i y) ≤ cmag (x - y))
    {x y : 𝓡 → X} (nx : NearlyInternalOn x (irange a b)) (ny : NearlyInternalOn y (irange a b))
    (hx : ∀ i ∈ irange a (b - 1), x (i + 1) = g i (x i))
    (hy : ∀ i ∈ irange a (b - 1), y (i + 1) = g i (y i))
    (ha : x a = y a) : EqOn x y (irange a b) := by
  intro i hi
  have h : ‖x i - y i‖ ≤ 0 :=
    s.propagate (nx.sub ny) s.left hi hi.2.1 (by simp [ha])
      fun k hk _ => ⟨0, by simp, by rw [sub_zero, hx k hk, hy k hk]; exact lip k hk ..⟩
  simpa [sub_eq_zero] using h

-- On representatives, cap growth at +1 per step to stay polynomial,
-- then show each step projects correctly so long as previous position
-- projects (cap inactive). We get an orbit for each choice of represented
-- initial condition. Uniqueness at Col level then gives joint NI.
/-- Nearly internal orbits for a non-expanding pointed evolution. -/
theorem iterate (s : DSpan a b) (ng : NearlyInternalOn (uncurry g) (irange a (b - 1) ×ˢ univ))
    (zero : ∀ i ∈ irange a (b - 1), g i 0 = 0)
    (lip : ∀ i ∈ irange a (b - 1), ∀ x y, cmag (g i x - g i y) ≤ cmag (x - y)) :
    ∃ f : 𝓡 → X → X, NearlyInternalOn (uncurry f) (irange a b ×ˢ univ) ∧
      (∀ x, f a x = x) ∧ ∀ i ∈ irange a (b - 1), ∀ x, f (i + 1) x = g i (f i x) := by
  obtain ⟨G, hG⟩ := ng
  obtain ⟨A, hA⟩ := mem_cInt_iff.mp s.start
  choose u base h using fun n => capped (fun i y => G n (i, y)) (A n)
  let solves x (v : 𝓡 → X) := NearlyInternalOn v (irange a b) ∧ v a = x ∧
    ∀ i ∈ irange a (b - 1), v (i + 1) = g i (v i)
  have projects {x : X} {y} (hy : Represents y x) :
      ∃ v, solves x v ∧ RepOnInt (fun n => u n (y n)) v (irange a b) := by
    have rep i (hi : i ∈ irange a b) : ∃ z : X, ∀ I, RepInt I i →
        Represents (fun n => u n (y n) (I n)) z := by
      obtain ⟨I, hI⟩ := mem_cInt_iff.mp hi.1
      obtain ⟨z, hz⟩ : ∃ z : X, Represents (fun n => u n (y n) (I n)) z := by
        refine poly_iff_represents.mp ((hy.cmag.add (hI.sub hA)).poly.mono ?_)
        filter_upwards [(hA.le_iff hI).mp hi.2.1] with n hn
        exact (h n _ _ hn).1.trans (le_abs_self _)
      exact ⟨z, fun J hJ => hz.congr (((hI.eq_iff hJ).mp rfl).mono
        fun n he => congrArg (u n (y n)) he)⟩
    choose! v hv using rep
    have r : RepOnInt (fun n => u n (y n)) v (irange a b) := fun _ hi _ => hv _ hi _
    refine ⟨v, ⟨niOn_irange_iff.mpr ⟨_, r⟩, ?_, ?_⟩, r⟩
    · exact ((r s.left hA).congr (.of_forall fun n => base n _)).eq hy
    · intro i hi
      obtain ⟨I, hI⟩ := mem_cInt_iff.mp hi.1
      have h₀ := r (irange_here hi) hI
      have h₁ := hG ⟨hi, trivial⟩ (Represents.prod hI h₀)
      have small : cmag (g i (v i)) < cmag (v i) + 1 := by
        have h := lip i hi (v i) 0
        rw [zero _ hi, sub_zero, sub_zero] at h
        exact h.trans_lt (lt_add_one _)
      refine ((r (irange_succ hi) (hI.add RepInt.one)).congr ?_).eq h₁
      filter_upwards [(hA.le_iff hI).mp hi.2.1, h₁.cmag.lt (h₀.cmag.add Represents.one) small]
        with n hn he
      exact (h n _ _ hn).2 he
  have ex x : ∃ v, solves x v := by
    obtain ⟨_, hy⟩ := exists_represents x
    obtain ⟨v, hv, _⟩ := projects hy
    exact ⟨v, hv⟩
  choose f hf using ex
  refine ⟨fun i x => f x i, ⟨fun n p => u n p.2 ⌊p.1 + 1 / 2⌋, ?_⟩,
    fun x => (hf x).2.1, fun i hi x => (hf x).2.2 i hi⟩
  rintro y ⟨i, x⟩ ⟨hi, -⟩ hy
  obtain ⟨v, ⟨nv, va, hv⟩, r⟩ := projects hy.2
  obtain ⟨nf, fa, e⟩ := hf x
  change Represents _ (f x i)
  rw [s.unique lip nf nv e hv (fa.trans va.symm) hi]
  exact r hi (repInt_round hy.1 hi.1)

end DSpan
end

namespace DSpan

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {a b : 𝓡}

private theorem vanish [CompleteSpace X] [IsUltrametricDist X]
    {r : 𝓡} (hr : ‖r‖ < 1) {u : ℕ → 𝓡} (hu : UnitNodes u)
    {p q : 𝓡 → X} {c : X} {A : ℝ} (hp : WDisc c A p) (hq : WDisc c A q) {n : ℕ}
    (he : ∀ k < n, p (r * u k) = q (r * u k)) {z} (hz : ‖z‖ ≤ 1) :
    ‖p (r * z) - q (r * z)‖ ≤ ‖r‖ ^ n * A := by
  let f t := p t - q t
  have hf : BDisc f A := (hp.disc.sub hq.disc).bdisc fun _ h =>
    um_trans (hp.width h) (um_symm (hq.width h))
  have ha := hf.approx_rescale hr n
  refine ha.norm_le (hu.comp Fin.val_injective) (fun k => ?_) hz
  dsimp only [f, Function.comp]
  rw [he _ k.isLt, sub_self, norm_zero]
  exact mul_nonneg (by positivity) hp.nonneg

private theorem newtonianPotential {r : 𝓡} (hr : ‖r‖ < 1) {u : ℕ → 𝓡} (hu : UnitNodes u)
    (n : ℕ) : ∃ w : 𝓡 → 𝓡, BDisc w 1 ∧ (∀ k < n, w (r * u k) = 0) ∧
      ∀ k, n ≤ k → ‖w (r * u k)‖ = ‖r‖ ^ n := by
  induction n with
  | zero => exact ⟨_, (BDisc.const 1).weaken (by simp), by simp, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, h0, h1⟩ := ih
    have hp : BDisc (fun t => t - r * u n) 1 :=
      (BDisc.id.sub (BDisc.const _)).weaken
        (max_le le_rfl (BDisc.norm_rescale hr (hu.norm_le n)).le)
    refine ⟨_, (hw.mul hp).weaken (by simp), fun k hk => ?_, fun k hk => ?_⟩
    · rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with rfl | hk
      · rw [sub_self, mul_zero]
      rw [h0 k hk, zero_mul]
    · have h : n < k := hk
      rw [norm_mul, h1 k h.le, ← mul_sub, norm_mul, hu.apart h.ne', mul_one, pow_succ]

variable {X₀ : ℕ → Type} [Model X X₀]
  [∀ n, SeminormedAddCommGroup (X₀ n)] [∀ n, NormedSpace ℝ (X₀ n)] [ModelNorm X X₀]

/-- Propagation of bounded analytic discs across a short evolution. We
don't induct directly: analyticity isn't an internal condition. Instead
construct disc approximants through n nodes (induction on standard n). For
these, the evolution error vanishes at n nodes; hence its cost on the
disc of radius r is of order rⁿ. Telescope: hence the same bound on
distance to the true orbit. This gives the estimate for the Newton
correction to add one more node. -/
theorem disc (s : DSpan a b) {g : 𝓡 → X → X} {A : ℝ} (hA : 0 < A)
    (lip : ∀ i ∈ irange a (b - 1), ∀ u v, cmag (g i u - g i v) ≤ cmag (u - v))
    (hg : ∀ i ∈ irange a (b - 1), ∀ c p, WDisc c A p → Disc (fun z => g i (p z)))
    {x : 𝓡 → 𝓡 → X}
    (nx : ∀ z, NearlyInternalOn (fun i => x i z) (irange a b))
    (hx : WDisc (x a 0) A (x a))
    (step : ∀ i ∈ irange a (b - 1), ∀ z, x (i + 1) z = g i (x i z))
    {j} (hj : j ∈ irange a b) : Disc (x j) := by
  have : CompleteSpace X := ModelVectorSpace.complete
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  intro r hr
  by_cases hr0 : r = 0
  · simp only [hr0, zero_mul]
    exact IsTate.const _
  let u : ℕ → 𝓡 := fun k => k
  have hu : UnitNodes u := unitNodes_natCast
  have est (n : ℕ) {p : 𝓡 → 𝓡 → X}
      (np : ∀ t, NearlyInternalOn (fun i => p i t) (irange a b))
      (hp : ∀ i ∈ irange a b, WDisc (x i 0) A (p i))
      (he : ∀ i ∈ irange a b, ∀ k < n, x i (r * u k) = p i (r * u k))
      {i} (hi : i ∈ irange a b) {z} (hz : ‖z‖ ≤ 1) :
      ‖x i (r * z) - p i (r * z)‖ ≤ ‖r‖ ^ n * A := by
    refine s.propagate ((nx _).sub (np _)) s.left hi hi.2.1
      (vanish hr hu hx (hp _ s.left) (he _ s.left) hz) ?_
    intro l hl _
    have hp₀ := hp _ (irange_here hl)
    have next : WDisc (x (l + 1) 0) A (fun z => g l (p l z)) := by
      rw [step l hl]
      refine ⟨congrArg _ hp₀.center, hg _ hl _ _ hp₀, fun _ hz => ?_⟩
      rw [← norm_cmag]
      exact (norm_mono (cmag_nonneg _) (lip _ hl ..)).trans
        ((norm_cmag _).trans_le (hp₀.width hz))
    refine ⟨_, vanish hr hu next (hp _ (irange_succ hl)) ?_ hz, ?_⟩
    · intro k hk
      rw [← he _ (irange_here hl) _ hk, ← he _ (irange_succ hl) _ hk, step l hl]
    · rw [step l hl, sub_sub_sub_cancel_right]
      exact lip l hl ..
  have approx (n : ℕ) : ∃ p : 𝓡 → 𝓡 → X,
      (∀ t, NearlyInternalOn (fun i => p i t) (irange a b)) ∧
      (∀ i ∈ irange a b, WDisc (x i 0) A (p i)) ∧
      ∀ i ∈ irange a b, ∀ k < n, x i (r * u k) = p i (r * u k) := by
    induction n with
    | zero => exact ⟨_, fun _ => nx 0, fun _ _ => .const _ hA.le, by simp⟩
    | succ n ih =>
      obtain ⟨p, np, hp, he⟩ := ih
      obtain ⟨w, hw, h0, h1⟩ := newtonianPotential hr hu n
      have pos : 0 < ‖w (r * u n)‖ := (h1 _ le_rfl).symm ▸ pow_pos (norm_pos_iff.mpr hr0) _
      let c i := (w (r * u n))⁻¹ • (x i (r * u n) - p i (r * u n))
      have nc : NearlyInternalOn c (irange a b) :=
        (NearlyInternalOn.const _).smul ((nx _).sub (np _))
      let q i t := p i t + w t • c i
      have e i (hi : i ∈ irange a b) k (hk : k < n + 1) : x i (r * u k) = q i (r * u k) := by
        unfold q
        rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with rfl | hk
        · dsimp only [c]
          rw [smul_inv_smul₀ (norm_pos_iff.mp pos), add_sub_cancel]
        · rw [h0 _ hk, zero_smul, add_zero, he _ hi _ hk]
      refine ⟨q, fun t => (np t).add ((NearlyInternalOn.const _).smul nc), fun i hi => ?_, e⟩
      refine WDisc.of_sub ?_ (by simpa [u] using (e i hi 0 (Nat.zero_lt_succ n)).symm)
      simp only [q, add_sub_right_comm]
      refine ((hp i hi).bdisc_sub.add (hw.smul (BDisc.const _))).weaken (max_le le_rfl ?_)
      dsimp only [c]
      rw [one_mul, norm_smul, norm_inv, inv_mul_le_iff₀ pos, h1 _ le_rfl]
      exact est n np hp he hi (hu.norm_le n)
  apply IsTate.of_approx
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hA) hr
  obtain ⟨p, np, hp, he⟩ := approx n
  exact ⟨_, (hp _ hj).disc _ hr, fun _ hz =>
    (est n np hp he hj hz).trans ((lt_div_iff₀ hA).mp hn).le⟩

end DSpan

/-! ### Joint regularity with a discrete index

Line discs in a family, with a uniform radius but not necessarily a
uniform cost. Near-internality on the family then implies regularity
jointly (as needed e.g. to differentiate family members).

Use suspension by smooth bumps to get regularity even on an open
neighborhood, exploiting the line-disc criterion for entire maps.
-/
namespace Suspension

variable {a b : 𝓡}
variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] {r : ℝ}

private theorem joint_extension (hr : 0 < r) {f : 𝓡 → X → Y}
    (nf : NearlyInternalOn (uncurry f) (irange a b ×ˢ univ))
    (hf : ∀ i ∈ irange a b, ∀ x v, ‖v‖ ≤ r → Disc fun z => f i (x + z • v)) :
    ∃ U, OpenRep U ∧ irange a b ⊆ U ∧ ∃ g : 𝓡 → X → Y,
      RegularOn (uncurry g) (U ×ˢ univ) ∧ EqOn g f (irange a b) ∧
      ∀ t ∈ U, ∃ i ∈ irange a b, g t = f i := by
  -- Suspend on disjoint narrow tubes around the nodes. On a thinner
  -- open neighborhood, detected by q, we read off a node value exactly.
  let L := cpowN (-1)
  have pos : 0 < L := cpowN_pos _
  have L0 := norm_pos_iff.mpr pos.ne'
  have tiny : ‖L‖ < 1 := by rw [norm_cpowN, Real.exp_lt_one_iff]; norm_num
  let q t := isum a b (fun i => ccut (L * L) (t - i))
  let U := {t | q t ≠ 0}
  let g t x := isum a b (fun i => ccut L (t - i) • f i x)
  have nq : NearlyInternal q := NearlyInternalOn.isum ((regular_ccut _).ni.after (by fun_prop))
  have rg : Regular (uncurry g) := by
    let k (p : 𝓡 × X) i := ccut L (p.1 - i) • f i p.2
    have nk : NearlyInternalOn (uncurry k) (univ ×ˢ irange a b) :=
      ((regular_ccut _).ni.after (by fun_prop)).smul
        (nf.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.snd) fun _ h => ⟨h.2, trivial⟩)
    apply regular_of_line_disc (lt_min L0 hr) nk.isum
    rintro ⟨t, x⟩ ⟨s, v⟩ hv
    refine Disc.isum (f := fun z => k ((t, x) + z • (s, v))) (fun i hi => ?_)
      (fun _ _ => nk.holdLeft trivial)
    have hs := (le_min_iff.mp ((norm_fst_le _).trans hv)).1
    have hd : Disc (fun z => ccut L (t + z • s - i)) := by
      simp_rw [add_sub_right_comm t]
      exact (BDisc.of_cjet_line isOpen_univ (regular_ccut _)
        (P := {u | ‖u‖ ≤ ‖L‖}) (fun z _ => (cjet_ccut pos z).mono_set
          (fun u hu => le_max_of_le_right (show ‖u‖ ≤ ‖L‖ from hu))) hs (fun _ _ => trivial)).disc
    exact hd.smul (hf i hi x v (le_min_iff.mp ((norm_snd_le _).trans hv)).2)
  have sep {i j} (hi : i ∈ irange a b) (hj : j ∈ irange a b) (h : j ≠ i) :
      ‖L‖ < ‖i - j‖ := tiny.trans_le
    (one_le_norm_int (sub_mem hi.1 hj.1) (sub_ne_zero.mpr h.symm))
  have S0 := mul_pos pos pos
  have small : ‖L * L‖ < ‖L‖ := by rw [norm_mul]; exact mul_lt_of_lt_one_left L0 tiny
  have read {t i} (hi : i ∈ irange a b) (h : ‖t - i‖ < ‖L‖) : g t = f i := by
    funext x
    unfold g
    rw [isum_eq_single hi, ccut_eq_one_of_lt pos h, one_smul]
    exact fun j hj ne => by
      rw [ccut_eq_zero_of_lt pos (lt_of_not_ge fun e =>
        (sep hi hj ne).not_ge (um_trans (um_symm h.le) e)), zero_smul]
  refine ⟨U, (OpenRep.compl_singleton 0).preimage nq, ?_, g, rg.onSet,
    fun i hi => read hi (by simpa using L0), ?_⟩
  · intro i hi
    change q i ≠ 0
    unfold q
    rw [isum_eq_single hi, ccut_eq_one_of_lt S0 (by simpa using norm_pos_iff.mpr S0.ne')]
    · exact one_ne_zero
    · exact fun j hj ne => ccut_eq_zero_of_lt S0 (small.trans (sep hi hj ne))
  · intro t ht
    obtain ⟨i, hi, h⟩ : ∃ i ∈ irange a b, ‖t - i‖ ≤ ‖L * L‖ := by
      by_contra! he
      exact ht ((isum_congr (fun _ hi => ccut_eq_zero_of_lt S0 (he _ hi))).trans (isum_zero ..))
    exact ⟨i, hi, read hi (h.trans_lt small)⟩

theorem joint (hr : 0 < r) {f : 𝓡 → X → Y}
    (nf : NearlyInternalOn (uncurry f) (irange a b ×ˢ univ))
    (hf : ∀ i ∈ irange a b, ∀ x v, ‖v‖ ≤ r → Disc fun z => f i (x + z • v)) :
    RegularOn (uncurry f) (irange a b ×ˢ univ) := by
  obtain ⟨_, _, inc, _, rg, e, _⟩ := joint_extension hr nf hf
  exact (rg.mono (prod_mono_left inc)).congr fun _ h => congrFun (e h.1).symm _

theorem discrete {g : 𝓡 → Y} (ng : NearlyInternalOn g (irange a b)) : RegularOn g (irange a b) :=
  letI : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  (joint zero_lt_one (f := fun i (_ : 𝓡) => g i)
    (ng.comp NearlyInternalOn.id.fst (fun _ h => h.1))
    (fun _ _ _ _ _ => Disc.const _)).comp
    (RegularOn.id.prod (RegularOn.const 0)) fun _ h => ⟨h, trivial⟩

end Suspension

namespace DSpan

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Regular families giving cumulative maps on a hyperinteger interval. -/
structure Run (a b : 𝓡) (g f : 𝓡 → X → X) : Prop where
  start (x) : f a x = x
  step ⦃i⦄ : i ∈ irange a (b - 1) → ∀ x, f (i + 1) x = g i (f i x)
  reg : RegularOn (uncurry f) (irange a b ×ˢ univ)
  bij ⦃i⦄ : i ∈ irange a b → Bijective (f i)
  inv : RegularOn (fun p => invFun (f p.1) p.2) (irange a b ×ˢ univ)

variable {a b : 𝓡} {g f : 𝓡 → X → X}

namespace Run

theorem path (h : Run a b g f) (x) : NearlyInternalOn (fun i => f i x) (irange a b) :=
  h.reg.ni.holdRight trivial

theorem congr (h : Run a b g f) (s : DSpan a b) {f'}
    (e : EqOn f' f (irange a b)) : Run a b g f' where
  start _ := by rw [e s.left, h.start]
  step _ hi _ := by rw [e (irange_succ hi), e (irange_here hi), h.step hi]
  reg := h.reg.congr (fun _ hp => congrFun (e hp.1) _)
  bij _ hi := e hi ▸ h.bij hi
  inv := h.inv.congr (fun _ hp => congrArg (fun k => invFun k _) (e hp.1))

variable [ModelVectorSpace X X₀]

/-- Uniqueness of the cumulative evolution. -/
theorem follow (h : Run a b g f) (s : DSpan a b)
    {p : 𝓡 → X} (n : NearlyInternalOn p (irange a b))
    (d : ∀ i ∈ irange a (b - 1), p (i + 1) = g i (p i))
    {i} (hi : i ∈ irange a b) : f i (p a) = p i := by
  let v i := invFun (f i) (p i)
  have ni : NearlyInternalOn v (irange a b) :=
    h.inv.ni.comp (NearlyInternalOn.id.prod n) (fun _ hi => ⟨hi, trivial⟩)
  have eq i (hi : i ∈ irange a b) : f i (v i) = p i := rightInverse_invFun (h.bij hi).surjective _
  have e : v i = v a := by
    refine NearlyInternalOn.irange_eq ni s.left hi hi.2.1 ?_
    intro j hj _
    apply (h.bij (irange_succ hj)).injective
    rw [eq _ (irange_succ hj), h.step hj, eq _ (irange_here hj), d j hj]
  rw [← eq a s.left, h.start, ← e, eq i hi]

end Run

variable [FiniteDimensional 𝓡 X]
  [∀ n, SeminormedAddCommGroup (X₀ n)] [∀ n, NormedSpace ℝ (X₀ n)] [ModelNorm X X₀]

private theorem finish (s : DSpan a b)
    (nf : NearlyInternalOn (uncurry f) (irange a b ×ˢ univ))
    (fa : ∀ x, f a x = x)
    (fe : ∀ i ∈ irange a (b - 1), ∀ x, f (i + 1) x = g i (f i x))
    (anti : ∀ i ∈ irange a b, ∃ C, 0 ≤ C ∧ ∀ x y, ‖x - y‖ ≤ C * ‖f i x - f i y‖)
    {R : ℝ} (hR : 0 < R)
    (line : ∀ i ∈ irange a b, ∀ x v, ‖v‖ ≤ R → Disc fun z => f i (x + z • v)) :
    ∃ F, Run a b g F := by
  obtain ⟨U, ou, inc, F, rF, E, localizes⟩ := Suspension.joint_extension hR nf line
  have inv t (ht : t ∈ U) :
      Bijective (F t) ∧ ∀ x, Bijective (fderiv 𝓡 (F t) x) := by
    obtain ⟨i, hi, e⟩ := localizes t ht
    obtain ⟨_, hC, h⟩ := anti i hi
    exact invertible_of_coercive (rF.holdLeft ht) hC (e.symm ▸ h)
  exact ⟨F,
    fun x => by rw [E s.left, fa],
    fun i hi _ => by rw [E (irange_succ hi), E (irange_here hi), fe i hi],
    rF.mono (prod_mono_left inc),
    fun _ hi => (inv _ (inc hi)).1,
    (rF.invFun_fiber ou (fun _ ht => (inv _ ht).1) (fun _ ht => (inv _ ht).2)).mono
      (prod_mono_left inc)⟩

/-- Run using a cumulative growth allowance `w`, compensating
the Lipschitz factors `L` of the steps (both directions). No
normalization needed: disc tests at some uniform radius suffice. -/
theorem evolve (s : DSpan a b)
    (ng : NearlyInternalOn (uncurry g) (irange a (b - 1) ×ˢ univ))
    {w : 𝓡 → 𝓡} (nw : NearlyInternalOn w (irange a b))
    (pos : ∀ i ∈ irange a b, 0 < w i)
    {r : ℝ} (hr : 0 < r)
    (step : ∀ i ∈ irange a (b - 1),
      g i 0 = 0 ∧ Regular (g i) ∧
      (∀ x, CJetOffset {v | ‖v‖ ≤ r} (g i) x 1) ∧
      ∃ L, w (i + 1) = w i * L ∧
        (∀ x y, cmag (g i x - g i y) ≤ L * cmag (x - y)) ∧
        (∀ x y, cmag (x - y) ≤ L * cmag (g i x - g i y))) :
    ∃ f, Run a b g f := by
  -- Run in coordinates normalized by w; the steps are non-expanding.
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  let h i x := (w (i + 1))⁻¹ • g i (w i • x)
  have nw' := nw.inv (fun i hi => (pos i hi).ne')
  have nh : NearlyInternalOn (uncurry h) (irange a (b - 1) ×ˢ univ) :=
    (nw'.comp (NearlyInternalOn.id.fst.add (NearlyInternalOn.const 1))
      (fun _ hi => irange_succ hi.1)).smul
      (ng.comp (NearlyInternalOn.id.fst.prod
        ((nw.comp NearlyInternalOn.id.fst
          (fun _ hi => irange_here hi.1)).smul NearlyInternalOn.id.snd))
        (fun _ hi => ⟨hi.1, trivial⟩))
  have hlip i (hi : i ∈ irange a (b - 1)) x y : cmag (h i x - h i y) ≤ cmag (x - y) := by
    have wa := pos i (irange_here hi)
    have wb := pos (i + 1) (irange_succ hi)
    dsimp only [h]
    rw [← smul_sub, cmag_smul, abs_inv, abs_of_pos wb, inv_mul_le_iff₀ wb]
    obtain ⟨L, e, lip, -⟩ := (step i hi).2.2.2
    refine (lip _ _).trans ?_
    rw [← smul_sub, cmag_smul, abs_of_pos wa, e, ← mul_assoc, mul_comm L]
  obtain ⟨p, np, pa, pe⟩ := s.iterate nh (fun i hi => by simp [h, (step i hi).1]) hlip

  -- Return to the original scale.
  have wa := pos a s.left
  have hw := norm_pos_iff.mpr wa.ne'
  let f i x := w i • p i ((w a)⁻¹ • x)
  have nf : NearlyInternalOn (uncurry f) (irange a b ×ˢ univ) :=
    nw.liftLeft.smul
      (np.comp (NearlyInternalOn.id.fst.prod
        ((NearlyInternalOn.const _).smul NearlyInternalOn.id.snd))
        (fun _ h => ⟨h.1, trivial⟩))
  have fa (x) : f a x = x := by simp only [f, pa, smul_inv_smul₀ wa.ne']
  have fe i (hi : i ∈ irange a (b - 1)) x : f (i + 1) x = g i (f i x) := by
    dsimp only [f]
    rw [pe i hi]
    exact smul_inv_smul₀ (pos _ (irange_succ hi)).ne' _

  -- Uniform testing radius (in normalized coordinates) and two criteria
  -- for genuine regular indexed bijections: anti-Lipschitz and line discs.
  obtain ⟨m, hm, bound⟩ := kSet_irange.exists_max_norm ⟨_, s.left⟩ nw
  have pm := norm_pos_iff.mpr (pos _ hm).ne'
  let A := r / ‖w m‖
  have hA : 0 < A := div_pos hr pm
  refine s.finish nf fa fe ?_ (mul_pos hw hA) ?_
  · intro i hi
    refine ⟨_, mul_nonneg (inv_nonneg.mpr hw.le) (norm_nonneg (w i)), fun x y => ?_⟩
    have nf' z : NearlyInternalOn (fun i => f i z) (irange a b) :=
      nf.holdRight trivial
    have hr : w a * cmag (f a x - f a y) ≤ w i * cmag (f i x - f i y) := by
      refine NearlyInternalOn.irange_le
        (nw.mul (ni_cmag.after ((nf' x).sub (nf' y)))) s.left hi hi.2.1 ?_
      intro j hj _
      rw [fe j hj, fe j hj]
      obtain ⟨_, e, -, back⟩ := (step j hj).2.2.2
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_left (back _ _) (pos j (irange_here hj)).le
    rw [mul_assoc, le_inv_mul_iff₀ hw]
    simpa [fa, norm_mul] using norm_mono (mul_nonneg wa.le (cmag_nonneg _)) hr
  · intro i hi x v hv
    apply Disc.smul (Disc.const _)
    refine s.disc hA hlip ?_ (fun z => np.holdRight trivial) ?_ (fun j hj z => pe j hj _) hi
    · intro j hj c q hq
      obtain ⟨-, reg, jet, -⟩ := step j hj
      have small : ‖w j‖ * A ≤ r :=
        (mul_le_mul_of_nonneg_right (bound _ (irange_here hj)) hA.le).trans
          (mul_div_cancel₀ _ pm.ne').le
      exact (Disc.const _).smul (((hq.const_smul (w j)).mono small).of_cjet_offset hr
        reg.onSet (fun y _ => by rw [← um_box_eq]; exact jet y)).disc
    · simp only [uncurry_apply_pair, pa, zero_smul, add_zero]
      exact ((WDisc.line x hv).const_smul _).mono
        (by rw [norm_inv, inv_mul_cancel_left₀ hw.ne'])

end DSpan
end AnalyticDisc

end

end OAI.Analysis.AsymptoticField
