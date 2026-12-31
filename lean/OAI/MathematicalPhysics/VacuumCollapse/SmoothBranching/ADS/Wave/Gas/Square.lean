module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gas.Cycle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.GScale

/-!
# Equilibrium and the square identity

Reflecting proof; equilibrium lattice solver.
The solver uses one local iteration for both gap control and period
normalization. Here we verify that fixed points mean precisely equilibrium
with the right period, and show the cancellation that will give locality.
As in the manuscript, squaring the equilibrium equations converts
the long-range forces to a short-range kernel. We use an exact
maximum principle for the converse, without approximate squaring. We also prove contraction
and locality with a weighted gap norm; and describe uniform
lattices in the absence of a primary mass.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gas

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Work throughout with a common stack of contracts for these internal lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped ZoomCalc.GScale KArith
open ZoomCalc Vapor Loom

variable [Request] [Design] [Block] [Loom] [GenericTheory] [SiteTheory]

/-- Allowed also a massless primary (to compare with a ghost lattice). -/
structure Fine (σ : Vec) : Prop where
  lifts : Lifts σ
  primary : σ 0 ∈ Set.Icc 0 (2*light)
  ordinary (i : Site) : i ≠ 0 → |σ i - 1| ≤ light

structure Load (σ b : Vec) : Prop extends Fine σ where
  lifts_b : Lifts b
  small (i : Site) : |b i| ≤ light / N^2
  compat : mass (fun i => σ i * b i) = 0

variable {x y σ b : Vec} {i j : Site}

lemma p_pos : 0 < p₀ := by price []
lemma light_pos : 0 < light := by
  simpa using K.real_strictMono p_pos

lemma tiny : light ≤ 1 / 10^500 := by
  have h : p₀ ≤ 1 / 10^500 := by price []
  simpa only [light, map_div₀, map_one, map_pow, map_ofNat] using K.real_strictMono.monotone h

lemma light_small : light ≤ 1/4 := by gscale [tiny, light_pos]

lemma Fine.heavy (h : Fine σ) (i : Site) (hi : i ≠ 0) :
    σ i ∈ Set.Icc (1/2) 2 := by
  constructor <;> karith [abs_le.mp (h.ordinary i hi), light_small]

lemma Fine.range (h : Fine σ) (i : Site) :
    σ i ∈ Set.Icc 0 2 := by
  by_cases e : i = 0
  · subst i; exact ⟨h.primary.1, h.primary.2.trans (by karith [light_small])⟩
  constructor <;> gscale [h.heavy i e]

lemma Fine.total_pos (h : Fine σ) : 0 < mass σ :=
  (by gscale [h.heavy _ last_ne] : 0 < σ Site.last).trans_le <|
    le_siteZ h.lifts (fun i => (h.range i).1) _

lemma Load.mild (h : Load σ b) (i : Site) : |b i| ≤ 1 := by
  gscale [h.small i, light_small, one_le]

lemma Fine.rest (h : Fine σ) : Load σ 0 :=
  ⟨h, .const 0, fun i => by rw [Pi.zero_apply]; gscale [light_pos, N_pos],
    by simp [m_const]⟩

lemma admitted (h : Weights σ) : Fine σ :=
  ⟨h.lifts, by constructor <;> karith [abs_le.mp h.primary], h.ordinary⟩

/-! ## The equations -/

def tap (x σ v : Vec) (i : Site) := mass fun j => σ j * v j * cot x i j
def B (x σ : Vec) (i : Site) := mass fun j => σ j * cot x i j
def err (x σ b : Vec) (i : Site) := B x σ i - b i

def A (x σ b : Vec) (i : Site) :=
  (B x σ i)^2 - (b i)^2 - 2 * tap x σ (err x σ b) i +
    (k x * mass σ)^2 - K.pi^2

abbrev t : K := 1e-8
abbrev rate : K := 1e-45

def W (x σ b : Vec) (i : Site) :=
  H x i * (err x σ b (step i) - err x σ b i) + t * H x i ^ 2 * A x σ b i

def T (σ b x : Vec) (i : Site) := x i + rate * W x σ b i

structure Root (x σ b : Vec) : Prop extends Box x where
  load : Load σ b
  length : mass (H x) = mass σ
  force (i : Site) : B x σ i = b i

section
variable {P R : Type} [Reps P R] {D : Set P}

lemma lift_inv {f : P → K} (hf : LiftsOn f D) (hz : LiftsOn (fun p => f p = 0) D) :
    LiftsOn (fun p => (f p)⁻¹) D := by
  classical
  refine (hz.if_then_else (.const 0)
    ((hz.if_then_else (.const 1) hf).inv (fun p _ => ?_))).congr ?_
  · split
    · exact one_ne_zero
    · assumption
  · intro p _; by_cases h : f p = 0 <;> simp [h]

lemma lift_zero_set {X : P → Vec} {i j : P → Site}
    (g : ∀ p ∈ D, Box (X p)) (hi : LiftsOn i D) (hj : LiftsOn j D) :
    LiftsOn (fun p => (Q (X p) (i p) - Q (X p) (j p)).sin = 0) D :=
  (hi.site_eq hj).congr fun p hp => propext ⟨fun h => by simp [h],
    fun h => by_contra fun ne => (g p hp).regular ne h⟩

lemma lift_cot_of {X : P → Vec} {i j : P → Site}
    (g : ∀ p ∈ D, Box (X p)) (hi : LiftsOn i D) (hj : LiftsOn j D)
    (d : LiftsOn (fun p => Q (X p) (i p) - Q (X p) (j p)) D)
    (lk : LiftsOn (fun p => k (X p)) D) :
    LiftsOn (fun p => cot (X p) (i p) (j p)) D := by
  unfold cot; simp only [div_eq_mul_inv]
  exact lk.mul (d.cos.mul (lift_inv d.sin (lift_zero_set g hi hj)))

lemma Box.lift_cot {i j : P → Site} (g : Box x) (hi : LiftsOn i D) (hj : LiftsOn j D) :
    LiftsOn (fun p => cot x (i p) (j p)) D :=
  lift_cot_of (fun _ _ => g) hi hj ((hi.post g.lift_Q).sub (hj.post g.lift_Q)) (.const _)

end

lemma lift_err (g : Box x) (h : Load σ b) : Lifts (err x σ b) := by
  apply LiftsOn.sub _ h.lifts_b
  apply liftsOn_siteZ
  exact (LiftsOn.id.snd.post h.lifts).mul (g.lift_cot LiftsOn.id.fst LiftsOn.id.snd)

lemma peak {v : Vec} (l : Lifts v) : ∃ i, ∀ j, v j ≤ v i :=
  let ⟨i, _, h⟩ := Site.compact.exists_isMaxOn Set.univ_nonempty l
  ⟨i, fun _ => h (Set.mem_univ _)⟩

def double (f : Site → Site → K) := mass fun i => mass (f i)

lemma swap (f : Site → Site → K) (l : Lifts (fun p : Site × Site => f p.1 p.2)) :
    double (fun i j => f j i) = double f :=
  (integralZ_swap (l.mono (Set.subset_univ _))
    ⟨_, Site.compact.prod Site.compact, Set.Subset.rfl, fun _ h _ => h⟩).symm

lemma error_mean (g : Box x) (h : Load σ b) :
    mass (fun i => σ i * err x σ b i) = 0 := by
  let f (i j : Site) := σ i * (σ j * cot x i j)
  have a : double (fun i j => f j i) = double f :=
    swap _ ((LiftsOn.id.fst.post h.lifts).mul <| (LiftsOn.id.snd.post h.lifts).mul
      (g.lift_cot LiftsOn.id.fst LiftsOn.id.snd))
  have b : double (fun i j => f j i) = -double f := by
    rw [show (fun i j => f j i) = fun i j => -f i j from by
      funext i j; unfold f; rw [cot_skew]; karith]
    simp only [double, m_neg]
  have d : double f = 0 := by karith [a, b]
  unfold double f at d
  simp only [m_mul] at d
  simp only [err, B, mul_sub, m_sub, d, h.compat, sub_self]

/-! ## Exactness -/

lemma Root.fixed (r : Root x σ b) : T σ b x = x := by
  funext i
  have per := r.toBox.period
  rw [r.length] at per
  simp [T, W, A, tap, err, r.force, per, m_const]

private lemma centered (x σ b : Vec) (i : Site) (z : K) :
    A x σ b i =
      (err x σ b i - z) ^ 2 + 2 * (err x σ b i - z) * b i -
      2 * tap x σ (fun j => err x σ b j - z) i +
      (k x * mass σ)^2 - K.pi^2 - z^2 := by
  have d : tap x σ (fun j => err x σ b j - z) i =
      tap x σ (err x σ b) i - z * B x σ i := by
    rw [tap, tap, B, ← m_mul, ← m_sub]; apply m_congr; intro; karith
  rw [d, A, err]; karith

private lemma propagate (g : Box x) (h : Load σ b) (w : ∀ j, W x σ b j = 0)
    (i : Site) (peak : ∀ j, err x σ b j ≤ err x σ b (step i)) :
    err x σ b i = err x σ b (step i) ∧
    ∀ j, j ≠ 0 → err x σ b j = err x σ b (step i) := by
  let z := err x σ b (step i)
  let v (j : Site) := err x σ b j - z
  let d := z - err x σ b i
  have dn : 0 ≤ d := sub_nonneg.mpr (peak i)
  have vn (j : Site) : v j ≤ 0 := sub_nonpos.mpr (peak j)
  have vi : v i = -d := by unfold v d; karith
  have w' (j : Site) :
      t * H x j ^ 2 * A x σ b j = -H x j * (err x σ b (step j)-err x σ b j) := by
    have := w j; unfold W at this; karith [this]
  have hi : 1000*d ≤ - A x σ b i := by
    have a : t * H x i ^ 2 * A x σ b i = -H x i * d := w' i
    gscale [a, g.H_range i, dn]
  have hs : 0 ≤ A x σ b (step i) := by
    gscale [w' (step i), g.H_range (step i), sub_nonpos.mpr (peak (step (step i)))]
  have md : tap x σ v (step i) - tap x σ v i ≤ -200*d := by
    rw [centered x σ b _ z, show err x σ b i - z = -d from vi] at hi
    rw [centered x σ b _ z, show err x σ b (step i) - z = 0 from sub_self _] at hs
    karith [hi, hs, dn, dn * (abs_le.mp (h.mild i)).2, sq_nonneg d]
  -- The cot-difference tap is nonnegative except at i (cost ≤ 20d).
  let f (j : Site) := σ j * v j * (cot x (step i) j - cot x i j) +
    if j = i then 50*d else 0
  have lf : Lifts f :=
    ((h.lifts.mul ((lift_err g h).sub (.const z))).mul
     ((g.lift_cot (.const _) .id).sub (g.lift_cot (.const _) .id))).add
      ((LiftsOn.id.site_eq (.const i)).if_then_else (.const _) (.const _))
  have cot_neg {j : Site} (hj : j ≠ i) (hs : j ≠ step i) :=
    sub_neg.mpr (g.cot_lt hj.symm hs.symm)
  have fn (j : Site) : 0 ≤ f j := by
    unfold f; split
    next e =>
      subst j; rw [vi, cot_self, sub_zero]
      apply neg_le_iff_add_nonneg.mp
      gscale [g.cot_small (step i) i, h.range i, dn]
    next hj =>
      by_cases es : j = step i
      · simp [es, v, z]
      gscale [vn j, cot_neg hj es, h.range j]
  have mg : mass f ≤ -150*d := by
    unfold f
    simp only [mul_sub, m_add, m_sub, m_spike]
    unfold tap at md; karith [md]
  have ie : err x σ b i = z :=
    (sub_eq_zero.mp (by karith [mg, dn, m_nn lf fn] : d = 0)).symm
  refine ⟨ie, fun j hj => ?_⟩
  by_cases hi : j = i
  · rw [hi]; exact ie
  by_cases hs : j = step i
  · rw [hs]
  have p : f j ≤ 0 := (le_siteZ lf fn j).trans (mg.trans (by karith [dn]))
  unfold f at p
  rw [ite_eq_right hi, add_zero] at p
  have : 0 ≤ v j := by gscale [p, cot_neg hi hs, h.heavy j hj]
  exact sub_eq_zero.mp (le_antisymm (vn j) this)

lemma root (g : Box x) (h : Load σ b) (hf : T σ b x = x) : Root x σ b := by
  have w (j : Site) : W x σ b j = 0 := by
    have := congrFun hf j; unfold T rate at this; karith [this]
  obtain ⟨p, peak⟩ := peak (lift_err g h)
  obtain ⟨i, rfl⟩ := step_surj p
  have ord := (propagate g h w i peak).2
  have same (j : Site) : err x σ b j = err x σ b (step i) := by
    by_cases e : j = 0
    · subst j
      have o := ord _ (step_ne 0)
      exact (propagate g h w 0 (fun j => (peak j).trans_eq o.symm)).1.trans o
    exact ord j e
  have ez : err x σ b (step i) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left h.total_pos.ne'
    rw [← m_mulR, ← error_mean g h]
    exact m_congr (fun j => by rw [same j])
  have z (j : Site) := (same j).trans ez
  refine ⟨g, h, ?_, fun j => sub_eq_zero.mp (z j)⟩
  have az : A x σ b i = 0 := by
    have := w i
    rw [W, z, z, sub_self, mul_zero, zero_add] at this
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt (by gscale [g.H_range i]))
  have bi : B x σ i = b i := sub_eq_zero.mp (z i)
  have e : (k x * mass σ)^2 = K.pi^2 := by
    simpa [A, tap, z, bi, m_const, sub_eq_zero] using az
  apply mul_left_cancel₀ g.k_pos.ne'
  rw [g.period]
  exact (sq_eq_sq₀ K.pi_pos.le (mul_nonneg g.k_pos.le h.total_pos.le)).mp e.symm

/-! ## Square identity

Turns the nonlocal A into a decaying kernel plus a tiny forcing term.
-/

/-- k² + cot². At the diagonal we just have k². -/
def S (x : Vec) (i j : Site) := cot x i j ^ 2 + k x ^ 2

@[simp] lemma S_self (x : Vec) (i : Site) : S x i i = k x ^ 2 := by simp [S]

def selfTerm (x σ : Vec) (i j : Site) := σ j ^ 2 * S x i j
def crossTerm (x σ : Vec) (i j : Site) :=
  if j = i then 0 else 2 * σ i * σ j * S x i j

private def residual (x σ : Vec) (i j l : Site) :=
  (σ j * cot x i j) * (σ l * cot x i l) -
  σ j * (σ l * cot x j l) * cot x i j * 2 +
  (k x ^ 2 * σ j) * σ l -
  ((if l = j then selfTerm x σ i j else 0) +
   (if l = i then crossTerm x σ i j else 0))

private lemma skew (g : Box x) (σ : Vec) (i j l : Site) :
    residual x σ i j l = -residual x σ i l j := by
  by_cases h : j = l
  · subst l
    have c : (if j = i then crossTerm x σ i j else 0) = 0 := by
      split; exact ite_eq_left ‹_›; rfl
    unfold residual
    rw [c, cot_self, ite_eq_left rfl, selfTerm, S]; karith
  unfold residual
  rw [ite_eq_right (Ne.symm h), ite_eq_right h, cot_skew x j l]
  by_cases d : j = i
  · subst j
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm h), crossTerm, ite_eq_right (Ne.symm h), S, cot_self]; karith
  by_cases e : l = i
  · subst l
    rw [ite_eq_left rfl, ite_eq_right d, crossTerm, ite_eq_right d, S, cot_self, cot_skew x i j]; karith
  rw [ite_eq_right d, ite_eq_right e]
  karith [g.triple (Ne.symm d) (Ne.symm e) h * (σ j * σ l)]

lemma lift_selfTerm (g : Box x) (h : Fine σ) (i : Site) : Lifts (selfTerm x σ i) :=
  (h.lifts.pow 2).mul (((g.lift_cot (.const i) .id).pow 2).add (.const _))

lemma lift_crossTerm (g : Box x) (h : Fine σ) (i : Site) : Lifts (crossTerm x σ i) :=
  (LiftsOn.id.site_eq (.const i)).if_then_else (.const _)
    (((LiftsOn.const _).mul h.lifts).mul (((g.lift_cot (.const i) .id).pow 2).add (.const _)))

private lemma cancel (g : Box x) (h : Fine σ) (i : Site) :
    double (residual x σ i) = 0 := by
  have j : Lifts (Prod.fst : Site × Site → Site) := LiftsOn.id.fst
  have l : Lifts (Prod.snd : Site × Site → Site) := LiftsOn.id.snd
  have a := j.post h.lifts
  have b := l.post h.lifts
  have c := g.lift_cot (.const i) j
  have u := swap (residual x σ i) <|
    ((((a.mul c).mul (b.mul (g.lift_cot (.const i) l))).sub
      (((a.mul (b.mul (g.lift_cot j l))).mul c).mul (.const _))).add
        (((LiftsOn.const _).mul a).mul b)).sub
    (((l.site_eq j).if_then_else (j.post (lift_selfTerm g h i)) (.const _)).add
      ((l.site_eq (.const i)).if_then_else (j.post (lift_crossTerm g h i)) (.const _)))
  have v : double (fun j l => residual x σ i l j) = -double (residual x σ i) := by
    rw [double, double, ← m_neg]
    exact m_congr fun j => (m_congr (fun l => skew g σ i l j)).trans (m_neg _)
  karith [u, v]

lemma square (g : Box x) (h : Load σ b) (i : Site) :
    A x σ b i =
      mass (fun j => selfTerm x σ i j + crossTerm x σ i j) +
      2 * tap x σ b i - (b i)^2 - K.pi ^ 2 := by
  have c := cancel g h.toFine i
  unfold double residual at c
  simp only [m_add, m_sub, m_mul, m_mulR, m_spike] at c
  have l : tap x σ (err x σ b) i = tap x σ (B x σ) i - tap x σ b i := by
    simp only [tap, err, mul_sub, sub_mul, m_sub]
  rw [A, l, m_add]
  unfold tap B
  karith [c]

/-! ## Contraction

We upper bound changes in W, in particular exploiting monotonicity
in the partner U's. The self scaling restoring term then gives a
strict contraction, even after losing small errors in the estimates.
-/

def partner (x σ : Vec) (i j : Site) :=
  H x i * (σ j * cot x (step i) j - σ j * cot x i j) +
  t * H x i ^ 2 * (selfTerm x σ i j + crossTerm x σ i j)

def source (x σ b : Vec) (i : Site) :=
  H x i * (b i - b (step i)) + t * H x i ^ 2 * (2 * tap x σ b i - b i ^ 2)

def spring (x : Vec) (i : Site) := t * K.pi ^ 2 * H x i ^ 2

lemma lift_partner (g : Box x) (h : Fine σ) (i : Site) : Lifts (partner x σ i) :=
  ((LiftsOn.const _).mul ((h.lifts.mul (g.lift_cot (.const _) .id)).sub
    (h.lifts.mul (g.lift_cot (.const _) .id)))).add
  ((LiftsOn.const _).mul ((lift_selfTerm g h i).add (lift_crossTerm g h i)))

lemma local_form (g : Box x) (h : Load σ b) (i : Site) :
    W x σ b i = mass (partner x σ i) + source x σ b i - spring x i := by
  rw [W, square g h]
  unfold partner source spring err B
  simp only [m_add, m_mul, m_sub]
  karith

def α (x : Vec) (i : Site) := angle x i (step i)
def s (x : Vec) (i : Site) := sinc (α x i)

lemma α_eq (x : Vec) (i : Site) : α x i = k x * H x i := by
  rw [α, angle, leg_step]

namespace Box
variable (g : Box x)
include g

lemma α_range (i : Site) : α x i ∈ Set.Icc 0 1 := by
  rw [α_eq]; constructor <;> gscale [g.k_range, g.H_range i, huge]

lemma s_times (i : Site) : s x i * (k x * H x i) = sine x i (step i) := by
  rw [← α_eq]; exact sinc_mul (g.angle_pos (step_ne i).symm)

lemma s_range (i : Site) : s x i ∈ Set.Icc (1/10) 1 := by
  refine ⟨?_, (g.sinc_range (step_ne i).symm).2⟩
  gscale [g.s_times i, g.sine_range i (step i), steps_step i, g.k_pos, g.H_range i]

lemma U_step (i : Site) : U x i i (step i) = (s x i)⁻¹ := by
  rw [U, div_eq_iff (g.sine_pos (step_ne i).symm).ne', ← g.s_times,
    inv_mul_cancel_left₀ (ne_of_gt (by gscale [g.s_range i]))]

lemma S_H (hi : i ≠ j) : S x i j * H x i ^ 2 = U x i i j ^ 2 := by
  rw [U, div_pow, eq_div_iff (pow_ne_zero _ (g.sine_pos hi).ne'), S]
  karith [g.square_mul hi * H x i ^ 2]

lemma partner_left (i : Site) (σ : Vec) :
    partner x σ i i =
      σ i * ((α x i).cos * (s x i)⁻¹ + t * σ i * α x i ^ 2) := by
  have h := g.cot_times i (step i)
  rw [← α, g.U_step, α_eq] at h
  rw [partner, cot_self, selfTerm, crossTerm, ite_eq_left rfl, S_self, cot_skew, α_eq]
  karith [h * σ i]

lemma partner_right (i : Site) (σ : Vec) :
    partner x σ i (step i) =
      σ (step i) * ((α x i).cos * (s x i)⁻¹ +
        t * (σ (step i) + 2*σ i) * ((s x i)⁻¹)^2) := by
  rw [partner, cot_self, selfTerm, crossTerm, ite_eq_right (step_ne i), ← g.U_step, α]
  karith [g.cot_times i (step i) * σ (step i),
    g.S_H (step_ne i).symm * (t * σ (step i) * (σ (step i) + 2 * σ i))]

end Box

def term (u v c b p : K) := -b * p * u * v + t * b * c * u^2

lemma Box.partner_bulk (g : Box x) (σ : Vec) (hi : i ≠ j) (hs : step i ≠ j) :
    partner x σ i j =
      term (U x i i j) (U x i (step i) j) (σ j + 2*σ i) (σ j) (s x i) := by
  have d : H x i * (cot x (step i) j - cot x i j) = -s x i * U x i i j * U x i (step i) j := by
    have a := g.adjacent hi hs
    rw [← g.s_times] at a
    have p := g.sine_pos hi
    have q := g.sine_pos hs
    rw [U, U]; field_simp
    karith [a * H x i]
  rw [partner, selfTerm, crossTerm, ite_eq_right hi.symm, term]
  karith [d * σ j, g.S_H hi * (t * σ j * (σ j+2*σ i))]

/-- A paired estimate with relative error scale e. -/
structure Duo (e r x y : K) : Prop where
  nn : 0 ≤ e
  left : |x| ≤ r
  right : |y| ≤ r
  delta : |x-y| ≤ e*r

namespace Duo
variable {e r u a b c d : K}

lemma mono (p : Duo e r a b) (h : r ≤ u) : Duo e u a b :=
  ⟨p.nn, p.left.trans h, p.right.trans h, p.delta.trans (mul_le_mul_of_nonneg_left h p.nn)⟩

lemma const (e0 : 0 ≤ e) (a : K) : Duo e |a| a a :=
  ⟨e0, le_rfl, le_rfl, by rw [sub_self]; gscale [e0]⟩

lemma neg (p : Duo e r a b) : Duo e r (-a) (-b) :=
  ⟨p.nn, by simpa using p.left, by simpa using p.right,
    by rw [neg_sub_neg, abs_sub_comm]; exact p.delta⟩

lemma add (p : Duo e r a b) (q : Duo e u c d) : Duo e (r+u) (a+c) (b+d) where
  nn := p.nn
  left := (abs_add_le ..).trans <| add_le_add p.left q.left
  right := (abs_add_le ..).trans <| add_le_add p.right q.right
  delta := by
    rw [show a+c-(b+d) = (a-b)+(c-d) from by karith, mul_add]
    exact (abs_add_le ..).trans <| add_le_add p.delta q.delta

lemma sub (p : Duo e r a b) (q : Duo e u c d) : Duo e (r+u) (a-c) (b-d) := by
  simpa [sub_eq_add_neg] using p.add q.neg

lemma mul (p : Duo e r a b) (q : Duo e u c d) : Duo e (2*r*u) (a*c) (b*d) where
  nn := p.nn
  left := by gscale [p.left, q.left]
  right := by gscale [p.right, q.right]
  delta := by
    rw [show a*c-b*d = (a-b)*c + b*(c-d) from by karith]
    gscale [p.delta, q.delta, p.right, q.left, p.nn]

lemma scale (c : K) (p : Duo e r a b) : Duo e (2*|c| *r) (c*a) (c*b) :=
  (const p.nn c).mul p

lemma sq (p : Duo e r a b) : Duo e (2*r*r) (a^2) (b^2) := by
  rw [pow_two, pow_two]; exact p.mul p

lemma finish (p : Duo e r a b) (h : e*r ≤ u) : |a-b| ≤ u :=
  p.delta.trans h

lemma upper (p : Duo e r a b) (h : e*r ≤ u) : a-b ≤ u :=
  (le_abs_self _).trans <| p.finish h

end Duo

lemma duo_mass {v u : Vec} {e r : K} (lv : Lifts v) (lu : Lifts u)
    (p : ∀ j, Duo e r (v j) (u j)) :
    Duo e ((N+1)*r) (mass v) (mass u) where
  nn := (p 0).nn
  left := (m_abs lv (.const _) (fun j => (p j).left)).trans_eq (m_const _)
  right := (m_abs lu (.const _) (fun j => (p j).right)).trans_eq (m_const _)
  delta := by
    have := m_abs (lv.sub lu) (.const _) (fun j => (p j).delta)
    rw [m_sub, m_const] at this; karith [this]

structure Match (σ b τ c : Vec) (i : Site) (δ : K) : Prop where
  left : Load σ b
  right : Load τ c
  nonneg : 0 ≤ δ
  masses (j : Site) : |σ j - τ j| ≤ η*δ*w i j
  forces (j : Site) : |b j - c j| ≤ η*δ*w i j / N^2

variable {τ c : Vec} {δ : K}

lemma Match.symm (p : Match σ b τ c i δ) : Match τ c σ b i δ :=
  ⟨p.right, p.left, p.nonneg, fun j => (abs_sub_comm ..).trans_le (p.masses j),
    fun j => (abs_sub_comm ..).trans_le (p.forces j)⟩

lemma Match.mass_pair (p : Match σ b τ c i δ) (j : Site) {e : K} (he : η*δ*w i j ≤ 10*e) :
    Duo e 10 (σ j) (τ j) := by
  refine ⟨by gscale [he, p.nonneg, w_lower i j], by gscale [p.left.range j],
    by gscale [p.right.range j], ?_⟩
  karith [p.masses j, he]

section
variable (d : Drift x y i δ) (p : Match σ b τ c i δ)
include d p

lemma source_change :
    |source x σ b i - source y τ c i| ≤ slack x y i δ := by
  let e := δ*N.sqrt
  have nn : 0 ≤ e := by unfold e; gscale [p.nonneg]
  have m (j : Site) : Duo e 10 (σ j) (τ j) := p.mass_pair _ (by
    unfold e; gscale [w_top i j, huge, p.nonneg])
  have l (j : Site) : Duo e (1/N^2) (b j) (c j) :=
    ⟨nn, by gscale [p.left.small j, N_pos, light_small],
     by gscale [p.right.small j, N_pos, light_small],
     by unfold e; gscale [p.forces j, w_top i j, N_pos, p.nonneg]⟩
  have q (j : Site) : Duo e 10 (cot x i j) (cot y i j) :=
    ⟨nn, d.first.cot_small i j, d.second.cot_small i j,
     by unfold e; gscale [d.cot_change j, n_range i j, p.nonneg, huge]⟩
  have gap : Duo e 2 (H x i) (H y i) :=
    ⟨nn, by gscale [d.first.H_range i], by gscale [d.second.H_range i],
     by unfold e; gscale [d.at_root, one_le]⟩
  have a : Duo e (1e3/N) (tap x σ b i) (tap y τ c i) :=
    (duo_mass ((p.left.lifts.mul p.left.lifts_b).mul (d.first.lift_cot (.const i) .id))
      ((p.right.lifts.mul p.right.lifts_b).mul (d.second.lift_cot (.const i) .id))
      (fun j => ((m j).mul (l j)).mul (q j))).mono (by gscale [one_le])
  apply ((gap.mul ((l i).sub (l (step i)))).add
    ((gap.sq.scale t).mul ((a.scale 2).sub (l i).sq))).finish
  unfold e; gscale [d.budget, huge]

end

private lemma root_dist {a : Site} (ha : i.steps a ≤ 1) (h : a ≠ j) :
    a.steps j ∈ Set.Icc (n i j /3) (n i j) := by
  unfold n
  constructor
  · karith [i.steps_triangle a j, Site.one_le_steps h, ha]
  · karith [a.steps_triangle i j, a.steps_comm i, ha]

private lemma move_both {u u' v v' c b p r z : K}
    (hr : 1 ≤ r) (hz : 0 ≤ z)
    (hu : u ∈ Set.Icc (1/(10*r)) (100/r))
    (hu' : u' ∈ Set.Icc (1/(10*r)) (100/r))
    (hv : v ∈ Set.Icc (1/(10*r)) (100/r))
    (hc : c ∈ Set.Icc 0 10) (hb : b ∈ Set.Icc 0 2) (hp : p ∈ Set.Icc (1/10) 1)
    (du : u' - u ≤ 1e12*z / r.sqrt) (dv : v' - v ≤ 1e12*z / r.sqrt) :
    term u v c b p - term u' v' c b p ≤ 1e16*z / r.sqrt^3 := by
  have q : 0 ≤ p*v - t*c*(u+u') := sub_nonneg.mpr (by gscale [hu, hu', hv, hc, hp, hr])
  rw [show term u v c b p - _ =
    b * ((p*v - t*c*(u+u')) * (u'-u) + p*u'*(v'-v)) from by unfold term; karith]
  gscale [du, dv, hu, hu', hv, hc, hb, hp, q, hr, hz]

section
variable (d : Drift x y i δ) (p : Match σ b τ c i δ)
include d p

private lemma endpoint (ej : j = i ∨ j = step i) :
    partner x σ i j - partner y τ i j ≤ 1e25 * slack x y i δ / (n i j).sqrt^3 := by
  let e := 1e10 * slack x y i δ
  have enn : 0 ≤ e := by unfold e; gscale [d.budget]
  have h := (step_ne i).symm
  have a : Duo e 1 (α x i) (α y i) :=
    ⟨enn, by gscale [d.first.α_range i], by gscale [d.second.α_range i],
      by unfold α e; gscale [d.separation h, steps_step i, d.budget]⟩
  have u : Duo e 10 (s x i)⁻¹ (s y i)⁻¹ := by
    have f := d.first.s_range i
    have g := d.second.s_range i
    have z := d.symm.sinc_change h
    change |s y i - s x i| ≤ _ at z
    refine ⟨enn, by gscale [f], by gscale [g], ?_⟩
    rw [inv_sub_inv (ne_of_gt (by gscale [f])) (ne_of_gt (by gscale [g]))]
    unfold e; gscale [f, g, z, steps_step i, d.budget]
  have m := p.mass_pair i (e := e) (by rw [w_self]; unfold e; gscale [d.budget])
  have n' : n i (step i) = 2 := by rw [n, steps_step]; karith
  have o := p.mass_pair (step i) (e := e) (by unfold e; gscale [d.budget, w_n i (step i), n'])
  have ac : Duo e 1 (α x i).cos (α y i).cos :=
    ⟨enn, K.abs_cos_le_one _, K.abs_cos_le_one _, (K.abs_cos_sub_cos_le ..).trans a.delta⟩
  rcases ej with ej|ej
  · rw [ej, d.first.partner_left, d.second.partner_left, n, Site.steps_self]
    apply (m.mul ((ac.mul u).add ((m.scale t).mul a.sq))).upper
    unfold e; gscale [d.budget]
  · rw [ej, d.first.partner_right, d.second.partner_right, n']
    apply (o.mul ((ac.mul u).add (((o.add (m.scale 2)).scale t).mul u.sq))).upper
    unfold e; gscale [d.budget]

lemma partner_change (j : Site) :
    partner x σ i j - partner y τ i j ≤ 1e25 * slack x y i δ / (n i j).sqrt^3 := by
  by_cases hi : i = j
  · exact endpoint d p (.inl hi.symm)
  by_cases hs : step i = j
  · exact endpoint d p (.inr hs.symm)
  have one := (n_range i j).1
  have r {x} (g : Box x) {a : Site} (ha : i.steps a ≤ 1) (h : a ≠ j) :
      U x i a j ∈ Set.Icc (1/(10*n i j)) (100/n i j) := by
    constructor <;> gscale [g.U_range i h, root_dist ha h, one]
  have diff {a : Site} (ha : i.steps a ≤ 1) (h : a ≠ j) :
      U y i a j - U x i a j ≤ 1e12 * slack x y i δ / (n i j).sqrt := by
    gscale [d.U_change h ha, d.budget, root_dist ha h, one]
  have ii : i.steps i ≤ 1 := by simp
  have ss := (steps_step i).le
  have hc : σ j + 2*σ i ∈ Set.Icc 0 10 := by
    constructor <;> gscale [p.left.range i, p.left.range j]
  have ui := r d.second ii hi
  have us := r d.second ss hs
  have shift := move_both one d.budget.2.1 (r d.first ii hi) ui (r d.first ss hs)
    hc (p.left.range j) (d.first.s_range i) (diff ii hi) (diff ss hs)
  let e := 1e8 * slack x y i δ * (n i j).sqrt
  have nn : 0 ≤ e := by unfold e; gscale [d.budget]
  have m := p.mass_pair i (e := e) (by rw [w_self]; unfold e; gscale [one, d.budget])
  have b := p.mass_pair j (e := e) (by unfold e; gscale [one, d.budget, w_n i j])
  have st : Duo e 1 (s x i) (s y i) :=
    ⟨nn, by gscale [d.first.s_range i], by gscale [d.second.s_range i],
      by unfold s α e; gscale [one, d.budget, d.sinc_change (step_ne i).symm, steps_step i]⟩
  have u := Duo.const nn (U y i i j)
  have v := Duo.const nn (U y i (step i) j)
  have par := ((((b.neg.mul st).mul u).mul v).add
    (((b.scale t).mul (b.add (m.scale 2))).mul u.sq)).upper
      (u := 1e20 * slack x y i δ / (n i j).sqrt^3) (by unfold e; gscale [ui, us, one, d.budget])
  rw [d.first.partner_bulk σ hi hs, d.second.partner_bulk τ hi hs]
  apply (sub_add_sub_cancel _ (term (U y i i j) _ _ _ _) _).symm.trans_le
  exact (add_le_add shift par).trans (by gscale [one, d.budget])

end

abbrev shrink : K := 1 - 1e-60

lemma shrink_nn : 0 ≤ shrink := by unfold shrink; karith
lemma shrink_lt : shrink < 1 := by unfold shrink; karith

lemma spring_change (d : Drift x y i δ) :
    1e-9 * δ - loss x y i δ ≤ spring x i - spring y i := by
  let a := t*K.pi^2*base i*(H x i + H y i)
  have lo : 1e-9 ≤ a := by
    unfold a; gscale [circle, base_range i, d.first.H_range i, d.second.H_range i]
  have hi : a ≤ 1 := by
    unfold a; gscale [circle, base_range i, d.first.H_range i, d.second.H_range i]
  rw [show spring x i - spring y i = a * (δ - loss x y i δ) from by
    unfold a loss spring H; karith]
  karith [lo * d.nn, hi * d.loss_nn]

lemma upper (d : Drift x y i δ) (p : Match σ b τ c i δ) :
    T σ b x i - T τ c y i ≤ shrink * δ := by
  have k := at_zero (show 0 ≤ 1e25 * slack x y i δ from by gscale [d.budget])
    ((lift_partner d.first p.left.toFine i).sub (lift_partner d.second p.right.toFine i))
    (partner_change d p)
  have s := (abs_le.mp (source_change d p)).2
  have spring := spring_change d
  have z := d.loss_nn
  rw [m_sub] at k
  rw [T, T, local_form d.first p.left, local_form d.second p.right]
  unfold slack loss η shrink rate at *
  karith [d.nn, z, k, s, spring]

lemma contraction (d : Drift x y i δ) (p : Match σ b τ c i δ) :
    |T σ b x i - T τ c y i| ≤ shrink * δ :=
  abs_sub_le_iff.mpr ⟨upper d p, upper d.symm p.symm⟩

lemma Match.refl (h : Load σ b) (i : Site) (nn : 0 ≤ δ) :
    Match σ b σ b i δ := by
  refine ⟨h, h, nn, ?_, ?_⟩ <;> intro j <;> rw [sub_self] <;> gscale [w_lower i j, N_pos, nn]

lemma damp (h : Load σ b) (g : Box x) (f : Box y)
    (bd : ∀ j, |x j - y j| ≤ δ) (i : Site) :
    |T σ b x i - T σ b y i| ≤ shrink * δ := by
  have nn := (abs_nonneg _).trans (bd i)
  exact contraction ⟨g, f, nn, fun j => by gscale [bd j, w_lower i j]⟩ (.refl h i nn)

lemma fixed_drift (p : Match σ b τ c i δ) (r : Root x σ b) (s : Root y τ c) :
    Drift x y i δ := by
  let q (j : Site) := |x j - y j| / w i j
  have pos (j : Site) : 0 < w i j := by gscale [w_lower i j]
  have ql : Lifts q :=
    (r.lifts.sub s.lifts).abs.div (w_lifts i) (fun j _ => (pos j).ne')
  obtain ⟨j, h⟩ := peak ql
  suffices a : q j ≤ δ by
    exact ⟨r.toBox, s.toBox, p.nonneg, fun l => (div_le_iff₀ (pos l)).mp ((h l).trans a)⟩
  by_contra! hi
  have z := p.nonneg
  let D := |x j - y j|
  have nn : 0 < D := by unfold q at hi; unfold D; gscale [z, hi, pos j]
  have transport (l : Site) : q j * w i l ≤ D * w j l := by
    unfold D q; gscale [w_triangle i j l, pos j, pos l, w_lower j l]
  have d : Drift x y j D :=
    ⟨r.toBox, s.toBox, nn.le,
     fun l => ((div_le_iff₀ (pos l)).mp (h l)).trans (transport l)⟩
  have bd := contraction d (show Match σ b τ c j D from
    ⟨p.left, p.right, nn.le,
     fun l => by gscale [p.masses l, transport l, z, hi, pos l, nn, w_lower j l],
     fun l => by gscale [p.forces l, transport l, z, hi, pos l, nn, w_lower j l, N_pos]⟩)
  rw [r.fixed, s.fixed] at bd
  change D ≤ _ at bd
  karith [bd, shrink_lt * nn]

lemma Root.unique (r : Root x σ b) (s : Root y σ b) : x = y := by
  funext i
  exact sub_eq_zero.mp <| abs_nonpos_iff.mp (fixed_drift (.refl r.load i le_rfl) r s).core

/-! ## Adjusted potential and reflection -/

def kernel (x : Vec) (i j : Site) := (2 * (Q x i - Q x j).sin).log

def P (x σ : Vec) (i : Site) :=
  -mass (fun j => σ j * kernel x i j) - σ i * (2*k x).log + adjust σ

def back (i : Site) : Site :=
  ⟨N - i, N_int.sub i.int, sub_nonneg.mpr i.le_N, sub_le_self _ i.nonneg⟩

@[simp] lemma back_twice (i : Site) : back (back i) = i := Site.ext (sub_sub_cancel ..)

lemma lift_back : Lifts back := by
  change Lifts (fun i : Site => N - i)
  exact (LiftsOn.const N).sub Site.lifts_val

lemma back_zero (i : Site) : back i = 0 ↔ i = Site.last :=
  Site.coe_injective.eq_iff.symm.trans
    ((sub_eq_zero.trans eq_comm).trans (Site.coe_injective.eq_iff : (i : K) = Site.last ↔ _))

def reverse (x : Vec) : Vec := x ∘ back

lemma m_reverse (l : Lifts x) : mass (reverse x) = mass x :=
  integral_siteZ_reindex _ ⟨back, back, back_twice, back_twice⟩ l lift_back

lemma H_reverse (x : Vec) : H (reverse x) = reverse (H x) := by
  funext i
  change base i * x (back i) = base (back i) * x (back i)
  rw [base, base]
  simp [back_zero, show back i = Site.last ↔ i = 0 from by
    rw [← back_zero, back_twice], or_comm]

lemma lift_log {P R : Type} [Reps P R] {D : Set P} {f : P → K}
    (hf : LiftsOn f D) (hz : LiftsOn (fun p => f p = 0) D) :
    LiftsOn (fun p => (2*f p).log) D := by
  classical
  refine (hz.if_then_else (.const ((2*0 : K).log))
    (((LiftsOn.const 2).mul (hz.if_then_else (.const 1) hf)).log
      (fun p _ => mul_ne_zero (ne_of_gt (by karith)) ?_))).congr ?_
  · split
    · exact one_ne_zero
    · assumption
  · intro p _; by_cases h : f p = 0 <;> simp [h]

lemma Box.lift_kernel (g : Box x) (i : Site) : Lifts (kernel x i) :=
  lift_log ((LiftsOn.const _).sub g.lift_Q).sin (lift_zero_set (fun _ _ => g) (.const i) .id)

lemma complementary (hi : i ≠ 0) (l : Site) :
    lap i (back l) + lap i.flip l = 1 := by
  unfold lap; split_ifs with a d d
  · have r := stride a
    have q := stride d
    change N - l + 1 ≤ (i : K) at r
    karith [r, q, Site.flip_val hi]
  · karith
  · karith
  · have r : (i : K) ≤ N - l := not_lt.mp a
    karith [r, Site.coe_le_coe.mpr (not_lt.mp d), Site.flip_val hi]

lemma Box.rev (g : Box x) : Box (reverse x) :=
  ⟨lift_back.post g.lifts, fun i => g.close (back i)⟩

lemma Box.k_rev (g : Box x) : k (reverse x) = k x := by
  unfold k spacing; rw [H_reverse, m_reverse g.lift_H]

@[simp] lemma Q_zero (x : Vec) : Q x 0 = 0 := by simp [Q]

lemma Box.Q_rev (g : Box x) (hi : i ≠ 0) :
    Q (reverse x) i = K.pi - Q x i.flip := by
  have p : past i (H (reverse x)) = mass (H x) - past i.flip (H x) := by
    rw [past, past, ← m_reverse ((lap_lifts i).mul g.rev.lift_H), H_reverse, ← m_sub]
    apply m_congr; intro l
    change lap i (back l) * H x (back (back l)) = _
    rw [back_twice]
    karith [complementary hi l * H x l]
  rw [Q, Q, p, g.k_rev, mul_sub, g.period]

private def obs (u v : K) :=
  u.cos / u.sin = v.cos / v.sin ∧ (2*u.sin).log = (2*v.sin).log

private lemma obs_period {u v : K} (h : u = v ∨ u = v + K.pi ∨ u = v - K.pi) :
    obs u v := by
  rcases h with rfl|rfl|rfl
  · exact ⟨rfl, rfl⟩
  · simp [obs, K.cos_add_pi, K.sin_add_pi, K.log_neg]
  · simp [obs, K.cos_sub_pi, K.sin_sub_pi, K.log_neg]

lemma kernel_swap (x : Vec) (i j : Site) : kernel x j i = kernel x i j := by
  rw [kernel, kernel, ← neg_sub (Q x i), K.sin_neg, mul_neg, K.log_neg]

lemma Box.interaction_rev (g : Box x) (i j : Site) :
    cot (reverse x) i j = -cot x i.flip j.flip ∧
    kernel (reverse x) i j = kernel x i.flip j.flip := by
  have p : obs (Q (reverse x) i - Q (reverse x) j) (Q x j.flip - Q x i.flip) := by
    apply obs_period
    by_cases hi : i = 0
    · subst i; rw [Site.flip_zero, Q_zero, Q_zero]
      by_cases hj : j = 0
      · subst j; left; simp
      · right; right; karith [g.Q_rev hj]
    by_cases hj : j = 0
    · subst j; right; left; rw [Site.flip_zero, Q_zero, Q_zero]; karith [g.Q_rev hi]
    · left; karith [g.Q_rev hi, g.Q_rev hj]
  rw [← kernel_swap x, ← cot_skew x]
  exact ⟨congrArg₂ _ g.k_rev p.1, p.2⟩

def mirror (σ : Vec) : Vec := σ ∘ Site.flip

lemma m_mirror (l : Lifts σ) : mass (mirror σ) = mass σ := siteZ_flip l

lemma Fine.reflect (h : Fine σ) : Fine (mirror σ) :=
  ⟨Site.lifts_flip.post h.lifts, by simpa [mirror] using h.primary,
    fun _ hi => h.ordinary _ (Site.flip_ne hi)⟩

lemma Box.B_rev (g : Box x) (h : Fine σ) (i : Site) :
    B (reverse x) (mirror σ) i = - B x σ i.flip := by
  rw [B, B, ← m_mirror (h.lifts.mul (g.lift_cot (.const i.flip) .id)), ← m_neg]
  apply m_congr; intro j
  rw [(g.interaction_rev i j).1, mul_neg]; rfl

lemma Root.mirror_root (r : Root x σ 0) : Root (reverse x) (mirror σ) 0 :=
  ⟨r.rev, r.load.reflect.rest,
    by rw [H_reverse, m_reverse r.lift_H, m_mirror r.load.lifts, r.length],
    fun i => by rw [r.B_rev r.load.toFine, r.force]; simp⟩

lemma Box.P_rev (g : Box x) (h : Fine σ) (i : Site) :
    P (reverse x) (mirror σ) i = P x σ i.flip := by
  have a : adjust (mirror σ) = adjust σ := by
    unfold adjust; rw [m_mirror h.lifts]
    exact congrArg₂ _ (m_mirror (h.lifts.pow 2)) rfl
  rw [P, P, g.k_rev, a, ← m_mirror (h.lifts.mul (g.lift_kernel i.flip))]
  refine congrArg₂ _ (congrArg₂ _ (congrArg _ (m_congr fun j => ?_)) rfl) rfl
  rw [(g.interaction_rev i j).2]; rfl

/-! ## Uniform ghost equilibrium -/

def const (u : K) : Vec := fun _ => u
def ghost (u : K) (i : Site) := if i = 0 then 0 else u

lemma m_ghost (u : K) : mass (ghost u) = N*u := by
  rw [show ghost u = fun i => u - (if i = 0 then u else 0) from by
    funext i; rw [ghost]; split <;> karith, m_sub, m_const, m_spike]; karith

lemma const_H (u : K) :
    H (const u) = fun i => u - (if i = 0 then u/2 else 0) - if i = Site.last then u/2 else 0 := by
  funext i
  unfold H base const
  by_cases h : i = Site.last
  · subst i; rw [ite_eq_left (.inr rfl), ite_eq_right last_ne, ite_eq_left rfl]; karith
  simp only [h, or_false, ite_false]; split <;> karith

lemma total_const (u : K) : mass (H (const u)) = N * u := by
  rw [const_H, m_sub, m_sub, m_spike, m_spike, m_const]; karith

lemma Q_const (u : K) (hi : i ≠ 0) :
    Q (const u) i = k (const u) * (((i : K) - 1/2) * u) := by
  have p : past i (H (const u)) = mass (fun j => lap i j * u - if j = 0 then u/2 else 0) := by
    rw [past, const_H]
    apply m_congr; intro j
    dsimp only
    by_cases hz : j = 0
    · subst j
      rw [lap, ite_eq_left ((all_sites i).lt_of_ne hi.symm), ite_eq_left rfl, ite_eq_right last_ne.symm]; karith
    rw [ite_eq_right hz]
    split
    next h => subst j; rw [lap, ite_eq_right (not_lt.mpr (Site.le_last i))]; karith
    · karith
  have m : mass (lap i) = i := siteZ_past_one i
  rw [Q, p, m_sub, m_mulR, m, m_spike]; karith

lemma mirror_ghost (u : K) : mirror (ghost u) = ghost u := by
  funext i; simp [mirror, ghost]

def first := step 0
lemma first_ne : first ≠ 0 := step_ne 0
lemma first_val : (first : K) = 1 := (step_val last_ne.symm).trans (zero_add _)

def Mild (u : K) := |u-1| ≤ light

namespace Mild

variable {u : K}

lemma one : Mild 1 := by unfold Mild; simp

lemma box (m : Mild u) : Box (const u) :=
  ⟨.const _, fun _ => m.trans (by gscale [light_pos, tiny])⟩

lemma fine (m : Mild u) : Fine (ghost u) :=
  ⟨(LiftsOn.id.site_eq (.const 0)).if_then_else (.const _) (.const _),
    by rw [ghost, ite_eq_left rfl]; constructor <;> karith [light_pos],
    fun i hi => by rw [ghost, ite_eq_right hi]; exact m⟩

lemma uniform (m : Mild u) (i : Site) (hi : i ≠ 0) :
    B (const u) (ghost u) i = B (const u) (ghost u) first ∧
    P (const u) (ghost u) i = P (const u) (ghost u) first := by
  let e := rot first ((i : K)-1)
  have ok : SpinOK first ((i : K)-1) :=
    ⟨i.int.sub .one, sub_nonneg.mpr (Site.coe_ge_one hi), by karith [first_val, i.le_N]⟩
  have z : e 0 = 0 := ite_eq_left ((all_sites first).lt_of_ne first_ne.symm)
  have g := m.box
  have per := g.period
  rw [total_const] at per
  have nz {j} (hj : j ≠ 0) : e j ≠ 0 := by
    rw [← z]; exact ok.perm.injective.ne hj
  have see {j} (hj : j ≠ 0) : obs (Q (const u) i - Q (const u) (e j))
      (Q (const u) first - Q (const u) j) := by
    have low : first ≤ j := Site.coe_le_coe.mp (first_val.trans_le (Site.coe_ge_one hj))
    apply obs_period
    rw [Q_const _ hi, Q_const _ (nz hj), Q_const _ first_ne, Q_const _ hj]
    unfold e; rw [(ok.address low).2, first_val]
    split
    · left; karith
    · right; left; karith [per]
  have transfer {f g : Vec} (l : Lifts f) (ag : ∀ j, j ≠ 0 → f (e j) = g j) :
      mass (fun j => ghost u j * f j) = mass (fun j => ghost u j * g j) := by
    refine (integral_siteZ_reindex _ ok.perm (m.fine.lifts.mul l) ok.lifts).symm.trans ?_
    apply m_congr; intro j
    change ghost u (e j) * f (e j) = _
    by_cases hj : j = 0
    · simp [hj, z, ghost]
    · rw [ag j hj, ghost, ite_eq_right (nz hj), ghost, ite_eq_right hj]
  constructor
  · exact transfer (g.lift_cot (.const _) .id) fun _ h => congrArg (_ * ·) (see h).1
  · rw [P, P, transfer (g.lift_kernel i) (g := kernel _ first) (fun _ h => (see h).2)]
    rw [show ghost u i = ghost u first from by simp [ghost, hi, first_ne]]

lemma ghost_root (m : Mild u) : Root (const u) (ghost u) 0 := by
  refine ⟨m.box, m.fine.rest, (total_const _).trans (m_ghost _).symm, fun i => ?_⟩
  have h := m.box.B_rev m.fine i
  rw [mirror_ghost, show reverse (const u) = const u from rfl] at h
  rw [Pi.zero_apply]
  by_cases hi : i = 0
  · subst i; rw [Site.flip_zero] at h; karith [h]
  karith [h, (m.uniform i hi).1, (m.uniform i.flip (Site.flip_ne hi)).1]

end Mild

lemma preservation (g : Box x) (h : Load σ b) (i : Site) : |T σ b x i - 1| ≤ η := by
  have r := Mild.one.ghost_root
  have nn : 0 ≤ η := by gscale
  have d : Drift x (const 1) i η :=
    ⟨g, r.toBox, nn, fun j => (g.close j).trans (by gscale [w_lower i j])⟩
  have p : Match σ b (ghost 1) 0 i η := by
    refine ⟨h, r.load, nn, fun j => ?_, fun j => ?_⟩
    · by_cases hj : j = 0
      · subst j; rw [ghost, ite_eq_left rfl, sub_zero]
        gscale [h.primary, tiny, light_pos, w_lower i 0]
      · rw [ghost, ite_eq_right hj]; gscale [h.ordinary j hj, tiny, light_pos, w_lower i j]
    · rw [Pi.zero_apply, sub_zero]
      gscale [h.small j, tiny, light_pos, w_lower i j, N_pos]
  have := contraction d p
  rw [r.fixed] at this
  exact this.trans (by gscale [shrink_nn, shrink_lt])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gas
