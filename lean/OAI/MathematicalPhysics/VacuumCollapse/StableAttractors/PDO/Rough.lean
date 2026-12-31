module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Time
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Regularize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.TimeRules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl.Smoothing -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Calculus for rough symbols

In particular existence and uniqueness of representatives. Algebra compatibility plus the
sharpened remainder estimates (`Compose`) means the rules of formal symbolic calculus with raw
symbols give correct results through any fixed order, provided the initial representation
depth is sufficiently high for that order. For example:

* Compute the order `N` remainder bound for composition using `compRem_of` in
  `Compose`. The `lift` field guarantees the sharpened orders needed in that
  theorem (provided depth `r ≥ N`).
* Calculate the term at `j < N` on raw symbols. By the explicit formula
  (`compTerm`), differentiation rule (`Rep.pd`), algebra rules (e.g. `Rep.mul`)
  and induction on `j`, this relates to the corresponding term on
  representatives through depth `r - j`. Hence uniqueness to the corresponding
  lower order.

`Rep` track these calculations for symbols; `TRep` for time-dependence. The existence
results at the end use the work in `Smoothing` (smoothing with variable-width
moment-preserving kernels).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO

set_option autoImplicit false

public section
noncomputable section

open Gauge RuleAux TimeAux Impl.Smooth -- internal

open Torus
open scoped Accelerate FastAdditive
open scoped Matrix.Norms.Elementwise ComplexConjugate

variable {d : ℕ}

namespace Bridge
open scoped Dominance Price
variable {B : Bridge d} {T : Clock} {q q' : ℕ∞} {r r' : ℕ} {m n : ℝ} {s t : ℋ ℝ}
  {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma sharp_cost (B : Bridge d) (i) : B.sharp.cost i ≤ B.cost i := /-impl-/ by
  price only [B.gap_pos, B.gap_le i]

lemma gap_deg (B : Bridge d) (w : List (Letter d)) :
    B.gap * w.length ≤ B.deg w - B.sharp.deg w := /-impl-/ by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.length_cons, Rates.deg_cons]
    price only [ih, B.gap_le i]

/-! ## Basic rules -/

section
variable {a a' b b' : ℋ (Symb d E)}

lemma Rep.smooth (ha : B.Rep r m s a a') : B.S m s a' := /-impl-/ by
  simpa using ha.lift [] (by simp)

lemma Rep.val (ha : B.Rep r m s a a') (z : ℋ (X d × X d)) :
    B.g.Dom (a' z - a z) (s * B.L z.2 ^ (m - B.gap * r)) := /-impl-/ by
  simpa using ha.close [] (by simp) z

lemma Rep.congr (ha : B.Rep r m s a a') (h : Ev (a = b)) (h' : Ev (a' = b')) :
    B.Rep r m s b b' := /-impl-/ by
  refine ⟨ha.rough.congr h, fun w hw => (ha.lift w hw).congr ?_, fun w hw z =>
    (ha.close w hw z).congr ?_⟩
  · evt [h']; rw [h']
  · evt [h, h']; rw [h, h']

lemma Rep.lower (ha : B.Rep r m s a a') (h : r' ≤ r) : B.Rep r' m s a a' := /-impl-/ by
  refine ⟨ha.rough.lower (by exact_mod_cast h), fun w hw => ha.lift w (hw.trans h),
    fun w hw z => (ha.close w (hw.trans h) z).trans ?_⟩
  dominance only [h, B.gap_pos, B.one_le_L z.2]

lemma Rep.refl (ha : B.raw.S m s a) : B.Rep r m s a a := /-impl-/ by
  refine ⟨ha.lower le_top, fun w _ => ?_, fun _ _ _ => by simp only [sub_self]; exact Dom.zero⟩
  exact (ha.pds w).atRates (r := B.toRates) B.sharp_cost

lemma Rep.mono_size (ha : B.Rep r m s a a')
    (h : ∀ ξ : ℋ (X d), B.g.Dom (s * B.L ξ ^ m) (t * B.L ξ ^ n)) :
    B.Rep r n t a a' := /-impl-/ by
  refine ⟨ha.rough.mono_size h, fun w hw => (ha.lift w hw).mono_size (fun ξ => ?_),
    fun w hw z => (ha.close w hw z).trans ?_⟩
  · dominance only [h ξ, B.L_pos ξ]
  · dominance only [h z.2, B.L_pos z.2]

lemma Rep.mono (ha : B.Rep r m s a a') (hm : m ≤ n) (hs : B.g.Dom s t) :
    B.Rep r n t a a' := /-impl-/
  ha.mono_size (fun ξ => by dominance only [hm, hs, B.one_le_L ξ])

lemma Rep.order (ha : B.Rep r m s a a') (hm : m ≤ n) : B.Rep r n s a a' := /-impl-/
  ha.mono hm Dom.refl

lemma Rep.transfer (ha : B.Rep r m s a a') {C : Bridge d}
    (hg : B.g = ordinary ∨ B.g = C.g)
    (hR : C.g.Dom B.R C.R) (hR' : C.g.Dom C.R B.R)
    (h : ∀ i, B.cost i ≤ C.cost i)
    (hs : ∀ i, B.sharp.cost i ≤ C.sharp.cost i)
    (hd : C.gap ≤ B.gap) :
    C.Rep r m s a a' := /-impl-/ by
  have hs' (w : List (Letter d)) : B.sharp.deg w ≤ C.sharp.deg w := by
    induction w with
    | nil => simp
    | cons i _ ih => rw [Rates.deg_cons, Rates.deg_cons]; exact add_le_add (hs i) ih
  refine ⟨ha.rough.transfer hg hR hR' hs, fun w hw =>
    ((ha.lift w hw).transfer hg hR hR' h).order (by price only [hs' w]), fun w hw z => ?_⟩
  have hh := ha.close w hw z
  refine Dom.trans (a := s * B.L z.2 ^ (m + B.sharp.deg w - B.gap * (r - w.length))) ?_ ?_
  · rcases hg with hg|hg <;> rw [hg] at hh
    · exact Dom.of_ordinary hh
    · exact hh
  have hle : m + B.sharp.deg w - B.gap * (r - w.length) ≤
      m + C.sharp.deg w - C.gap * (r - w.length) := by price only [hw, hd, hs' w]
  dominance only [dom_L hR z.2, dom_L hR' z.2, hle, B.one_le_L z.2, C.one_le_L z.2]

/-- After differentiation, depth reduces accordingly, and order changes according
to the sharp rates. -/
lemma Rep.pds (ha : B.Rep r m s a a') (w : List (Letter d))
    (h : r' + w.length ≤ r) :
    B.Rep r' (m + B.sharp.deg w) s (pds w a) (pds w a') := /-impl-/ by
  have hh (v : List (Letter d)) (hv : v.length ≤ r') : (v ++ w).length ≤ r := by
    rw [List.length_append]; omega
  refine ⟨ha.rough.pds' w (by exact_mod_cast h), fun v hv => ?_, fun v hv z => ?_⟩
  · have hv' := ha.lift _ (hh v hv)
    simp only [pds_append, Rates.deg_append] at hv'
    exact hv'.order (by price only)
  · have hv' := ha.close _ (hh v hv) z
    simp only [pds_append, Rates.deg_append, List.length_append] at hv'
    refine hv'.trans ?_
    dominance only [B.one_le_L z.2, h, B.gap_pos]

lemma Rep.pd (ha : B.Rep (r + 1) m s a a') (i : Letter d) :
    B.Rep r (m + B.sharp.cost i) s (pd i a) (pd i a') := /-impl-/ by
  simpa using! ha.pds [i] (le_refl _)

/-- Uniqueness modulo lower order. At positive depth the difference and its first
derivatives are estimated by the close-values bound and induction respectively. -/
lemma Rep.unique (ha : B.Rep r m s a a') (hb : B.Rep r m s a b') :
    B.S (m - B.gap * r) s (a' - b') := /-impl-/ by
  induction r generalizing m a a' b' with
  | zero => simpa using ha.smooth.sub hb.smooth
  | succ r ih =>
    have h := ha.smooth.sub hb.smooth
    refine Plan.S.of_pd (k := ⊤) h.per (h.diff le_top) (fun z => ?_) (fun i => ?_)
    · exact ((ha.val z).sub (hb.val z)).congr (Ev.all (sub_sub_sub_cancel_right ..))
    · refine ((ih (ha.pd i) (hb.pd i)).order (by price only [B.gap_le i])).congr ?_
      evt [ha.smooth.diff le_top, hb.smooth.diff le_top] with fa fb
      exact funext (fun z => (pd_sub _ (fa z) (fb z)).symm)

lemma Rep.zero : B.Rep r m s (0 : ℋ (Symb d E)) 0 := /-impl-/
  Rep.refl Plan.S.zero

-- begin internal

private lemma make_rep (ha : B.raw.S m s a r) (ha' : B.S m s a')
    (hv : ∀ z : ℋ (X d × X d), B.g.Dom (a' z - a z) (s * B.L z.2 ^ (m - B.gap * r)))
    (hp : ∀ r₀, r = r₀ + 1 → ∀ i, B.Rep r₀ (m + B.sharp.cost i) s (pd i a) (pd i a')) :
    B.Rep r m s a a' := by
  suffices h : ∀ w : List (Letter d), w.length ≤ r →
      B.S (m + B.sharp.deg w) s (pds w a') ∧
      ∀ z : ℋ (X d × X d), B.g.Dom (pds w a' z - pds w a z)
        (s * B.L z.2 ^ (m + B.sharp.deg w - B.gap * (r - w.length))) from
    ⟨ha, fun w hw => (h w hw).1, fun w hw => (h w hw).2⟩
  intro w hw
  cases w using List.reverseRecOn with
  | nil => simpa using! And.intro ha' hv
  | append_singleton w i =>
    cases r with
    | zero => simp at hw
    | succ r =>
      have hw' : w.length ≤ r := by simpa using hw
      simp only [Rates.deg_append, pds_append, Rates.deg_cons, Rates.deg_nil,
        add_zero, List.length_append, List.length_singleton, Nat.cast_succ,
        add_sub_add_right_eq_sub]
      rw [add_comm (B.sharp.deg w), ← add_assoc]
      exact ⟨(hp r rfl i).lift w hw', (hp r rfl i).close w hw'⟩

-- end internal

lemma Rep.map (ha : B.Rep r m s a a') (L : E →L[ℝ] F) :
    B.Rep r m s (fun z => L (a z)) (fun z => L (a' z)) := /-impl-/ by
  refine ⟨ha.rough.map L, fun w hw => ((ha.lift w hw).map L).congr ?_,
    fun w hw z => ((ha.close w hw z).clm L).congr ?_⟩
  · evt [ha.smooth.cAt w.length le_top] with g
    exact funext (fun z => (pds_clm L w (g z)).symm)
  · evt [ha.smooth.cAt w.length le_top, ha.rough.cAt w.length (by exact_mod_cast hw)] with g h
    rw [pds_clm L w (g z), pds_clm L w (h z), map_sub]

lemma Rep.neg (ha : B.Rep r m s a a') : B.Rep r m s (-a) (-a') := /-impl-/
  ha.map (-.id ..)

lemma Rep.add (ha : B.Rep r m s a a') (hb : B.Rep r m s b b') :
    B.Rep r m s (a + b) (a' + b') := /-impl-/ by
  refine ⟨ha.rough.add hb.rough, fun w hw => ((ha.lift w hw).add (hb.lift w hw)).congr ?_,
    fun w hw z => ((ha.close w hw z).add (hb.close w hw z)).congr ?_⟩
  · evt [ha.smooth.cAt w.length le_top, hb.smooth.cAt w.length le_top] with g h
    exact funext (fun z => (pds_add w (g z) (h z)).symm)
  · have hw' : (w.length : ℕ∞) ≤ r := by exact_mod_cast hw
    evt [ha.smooth.cAt w.length le_top, hb.smooth.cAt w.length le_top,
      ha.rough.cAt _ hw', hb.rough.cAt _ hw'] with g' h' g h
    change _ = StableAttractors.pds w (fun y => a' y + b' y) z - StableAttractors.pds w (fun y => a y + b y) z
    rw [pds_add w (g z) (h z), pds_add w (g' z) (h' z)]
    abel

lemma Rep.sub (ha : B.Rep r m s a a') (hb : B.Rep r m s b b') :
    B.Rep r m s (a - b) (a' - b') := /-impl-/ by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

lemma Rep.sum {ι : Type} {u : Finset ι} {a a' : ℋ (ι → Symb d E)}
    (h : ∀ i ∈ u, B.Rep r m s (a i) (a' i)) :
    B.Rep r m s (∑ i ∈ u, a i) (∑ i ∈ u, a' i) := /-impl-/ by
  rw [← Finset.sum_fn, ← Finset.sum_fn]
  exact sum_induction₂ (B.Rep r m s) Rep.add Rep.zero h

/-- Proof also by differentiating at positive depth and applying the result at
one lower depth. -/
lemma Rep.bilin (ha : B.Rep r m s a a') {b b' : ℋ (Symb d F)}
    (hb : B.Rep r n t b b') (L : E →L[ℝ] F →L[ℝ] G) :
    B.Rep r (m + n) (s * t)
      (fun z => L (a z) (b z)) (fun z => L (a' z) (b' z)) := /-impl-/ by
  induction r using Nat.strong_induction_on generalizing m n a a' b b' with
  | h r ih =>
    refine make_rep (ha.rough.bilin hb.rough L) (ha.smooth.bilin hb.smooth L) (fun z => ?_) ?_
    · have h₁ := (ha.val z).bilinear (hb.smooth.val z) L
      have h₂ := (ha.rough.val z).bilinear (hb.val z) L
      change B.g.Dom _ (s * B.L z.2 ^ m * _) at h₂
      refine ((h₁.trans ?_).add (h₂.trans ?_)).congr ?_
      · dominance only [B.L_pos z.2]
      · dominance only [B.L_pos z.2]
      · apply Ev.all
        intro
        simp only [map_sub, sub_apply]
        abel
    · rintro r₀ rfl i
      have low : r₀ ≤ r₀ + 1 := Nat.le_succ _
      have h₁ := ih r₀ (by omega) (ha.pd i) (hb.lower low)
      have h₂ := ih r₀ (by omega) (ha.lower low) (hb.pd i)
      refine ((h₁.order (by price only)).add (h₂.order (by price only))).congr ?_ ?_
      · have h : 1 ≤ ((r₀ + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.zero_lt_succ _
        evt [ha.rough.diff h, hb.rough.diff h] with g f
        exact funext (fun z => (pd_bilinear L i (g z) (f z)).symm)
      · evt [ha.smooth.diff le_top, hb.smooth.diff le_top] with g f
        exact funext (fun z => (pd_bilinear L i (g z) (f z)).symm)

section
variable {𝕜 : Type} [RCLike 𝕜]

lemma Rep.smul [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    {c c' : ℋ (Symb d 𝕜)} (hc : B.Rep r n t c c') (ha : B.Rep r m s a a') :
    B.Rep r (n + m) (t * s)
      (fun z => c z • a z) (fun z => c' z • a' z) := /-impl-/
  hc.bilin ha (.lsmul ℝ 𝕜)

lemma Rep.const_smul [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (ha : B.Rep r m s a a') (c : 𝕜) : B.Rep r m s (c • a) (c • a') := /-impl-/
  ha.map ((ContinuousLinearMap.lsmul ℝ 𝕜) c)

lemma Rep.mul {a a' b b' : ℋ (Symb d 𝕜)}
    (ha : B.Rep r m s a a') (hb : B.Rep r n t b b') :
    B.Rep r (m + n) (s * t) (a * b) (a' * b') := /-impl-/
  ha.bilin hb (.mul ℝ 𝕜)

end

section
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {a a' : ℋ (Symb d (Matrix ι κ ℂ))} {b b' : ℋ (Symb d (Matrix κ ν ℂ))}

lemma Rep.mat_mul (ha : B.Rep r m s a a') (hb : B.Rep r n t b b') :
    B.Rep r (m + n) (s * t)
      (fun z => a z * b z) (fun z => a' z * b' z) := /-impl-/
  ha.bilin hb mulM

lemma Rep.entry (ha : B.Rep r m s a a') (i : ι) (j : κ) :
    B.Rep r m s (entry a i j) (entry a' i j) := /-impl-/
  ha.map (getM i j)

lemma Rep.of_entry
    (h : ∀ i j, B.Rep r m s (PDO.entry a i j) (PDO.entry a' i j)) :
    B.Rep r m s a a' := /-impl-/ by
  have hall : B.Rep r m s (∑ i, ∑ j, fun z => putM i j (a z i j))
      (∑ i, ∑ j, fun z => putM i j (a' z i j)) :=
    Rep.sum fun i _ => Rep.sum fun j _ => (h i j).map (putM i j)
  apply hall.congr <;> apply Ev.all <;> intro <;> funext z <;>
    simp only [Finset.sum_apply, sum_putM]

end

end

/-! ## Time-dependent -/

section
open scoped EO
variable {a a' b b' : ℋ (ℝ → Symb d E)}

lemma TRep.lower_time (ha : B.TRep T q r m s a a') (h : q' ≤ q) :
    B.TRep T q' r m s a a' := /-impl-/
  ⟨ha.rough.lower h, ha.smooth.lower h, fun j hj => ha.rep j (hj.trans h)⟩

lemma TRep.of_lower_time (ha : ∀ j : ℕ, j ≤ q → B.TRep T j r m s a a') :
    B.TRep T q r m s a a' := /-impl-/
  ⟨.of_lower (fun j hj => (ha j hj).rough), .of_lower (fun j hj => (ha j hj).smooth),
    fun j hj => (ha j hj).rep j le_rfl⟩

lemma TRep.eval (ha : B.TRep T q r m s a a') (t : ℋ ℝ) (ht : Ev (t ∈ T.dom)) :
    B.Rep r m s (a t) (a' t) := /-impl-/ by
  simpa [PDO.dts] using ha.rep 0 (by simp) t ht

lemma TRep.dts (ha : B.TRep T q r m s a a') (j : ℕ) (h : q' + j ≤ q) :
    B.TRep T q' r (m + j * T.cost) (s * T.scale ^ j) (dts j a) (dts j a') := /-impl-/ by
  refine ⟨ha.rough.dts j h, ha.smooth.dts j h, fun i hi u hu => ?_⟩
  simp only [dts_add_order]
  have hh := ha.rep (i + j) (by enat_omega) u hu
  rw [Nat.cast_add, add_mul, add_comm (_ * _), ← add_assoc] at hh
  simpa only [pow_add, mul_comm, mul_left_comm, mul_assoc] using hh

lemma TRep.dt (ha : B.TRep T q r m s a a') (h : q' + 1 ≤ q) :
    B.TRep T q' r (m + T.cost) (s * T.scale) (dt a) (dt a') := /-impl-/ by
  simpa [PDO.dts] using ha.dts 1 (q' := q') (by simpa)

lemma Rep.ts {a a' : ℋ (Symb d E)} (ha : B.Rep r m s a a') :
    B.TRep T q r m s (fun _ => a) (fun _ => a') := /-impl-/ by
  refine ⟨ha.rough.ts, ha.smooth.ts, fun j _ u _ => ?_⟩
  cases j with
  | zero => simpa [dts] using ha
  | succ j =>
    have he (n : ℕ) (b : Symb d E) : dts (n + 1) (fun _ => b) = 0 := by
      induction n with
      | zero => funext x y; simp [dts, dt]
      | succ n ih => rw [dts, ih]; funext x y; simp [dt]
    simp only [he, Pi.zero_apply]
    exact Rep.zero

lemma TRep.base (ha : B.raw.TS T 0 m s a r) (ha' : B.TS T 0 m s a')
    (h : ∀ t : ℋ ℝ, Ev (t ∈ T.dom) → B.Rep r m s (a t) (a' t)) :
    B.TRep T 0 r m s a a' := /-impl-/ by
  refine ⟨ha, ha', fun j hj u hu => ?_⟩
  have hz : j = 0 := by simpa using hj
  simpa [hz, PDO.dts] using h u hu

lemma TRep.congr (ha : B.TRep T q r m s a a') (h : Ev (Set.EqOn a b T.dom))
    (h' : Ev (Set.EqOn a' b' T.dom)) :
    B.TRep T q r m s b b' := /-impl-/ by
  refine ⟨ha.rough.congr h, ha.smooth.congr h', fun j hj u hu =>
    (ha.rep j hj u hu).congr ?_ ?_⟩
  · evt [h, hu, T.isOpen] with h hu ho
    exact eqOn_dts ho h j hu
  · evt [h', hu, T.isOpen] with h' hu ho
    exact eqOn_dts ho h' j hu

lemma TRep.succ (ha : B.TRep T 0 r m s a a')
    (hb : B.TRep T q r (m + T.cost) (s * T.scale) b b')
    (h : Ev (∀ t ∈ T.dom, ∀ z, HasDerivAt (a · z) (b t z) t))
    (h' : Ev (∀ t ∈ T.dom, ∀ z, HasDerivAt (a' · z) (b' t z) t)) :
    B.TRep T (q + 1) r m s a a' := /-impl-/ by
  have hb' : B.TRep T q r (m + T.cost) (s * T.scale) (PDO.dts 1 a) (PDO.dts 1 a') :=
    hb.congr ((Step.eq h).mono fun he => he.symm) ((Step.eq h').mono fun he => he.symm)
  refine ⟨ha.rough.succ hb.rough h, ha.smooth.succ hb.smooth h', ?_⟩
  rintro (_|j) hj u hu
  · exact ha.rep _ (by simp) u hu
  rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * _), ← add_assoc]
  simpa only [dts_add_order, pow_succ, mul_comm, mul_left_comm, mul_assoc]
    using hb'.rep j (by enat_omega) u hu

lemma TRep.lower (ha : B.TRep T q r m s a a') (h : r' ≤ r) : B.TRep T q r' m s a a' := /-impl-/
  ⟨ha.rough.lower_phase (by exact_mod_cast h), ha.smooth,
    fun j hj u hu => (ha.rep j hj u hu).lower h⟩

lemma TRep.refl (ha : B.raw.TS T q m s a) : B.TRep T q r m s a a := /-impl-/
  ⟨ha.lower_phase le_top, ha.atRates (r := B.toRates) B.sharp_cost,
    fun j hj u hu => Rep.refl (ha.symbol j hj u hu)⟩

lemma TRep.mono_size (ha : B.TRep T q r m s a a')
    (h : ∀ ξ : ℋ (X d), B.g.Dom (s * B.L ξ ^ m) (t * B.L ξ ^ n)) :
    B.TRep T q r n t a a' := /-impl-/
  ⟨ha.rough.mono_size h, ha.smooth.mono_size h, fun j hj u hu =>
    (ha.rep j hj u hu).mono_size (fun ξ => by dominance only [h ξ, B.L_pos ξ])⟩

lemma TRep.mono (ha : B.TRep T q r m s a a') (hm : m ≤ n) (hs : B.g.Dom s t) :
    B.TRep T q r n t a a' := /-impl-/
  ha.mono_size (fun ξ => by dominance only [hm, hs, B.one_le_L ξ])

lemma TRep.order (ha : B.TRep T q r m s a a') (hm : m ≤ n) : B.TRep T q r n s a a' := /-impl-/
  ha.mono hm Dom.refl

lemma TRep.transfer (ha : B.TRep T q r m s a a') {C : Bridge d}
    (hg : B.g = ordinary ∨ B.g = C.g)
    (hR : C.g.Dom B.R C.R) (hR' : C.g.Dom C.R B.R)
    (h : ∀ i, B.cost i ≤ C.cost i)
    (hs : ∀ i, B.sharp.cost i ≤ C.sharp.cost i)
    (hd : C.gap ≤ B.gap) :
    C.TRep T q r m s a a' := /-impl-/
  ⟨ha.rough.transfer hg hR hR' hs, ha.smooth.transfer hg hR hR' h,
    fun j hj u hu => (ha.rep j hj u hu).transfer hg hR hR' h hs hd⟩

lemma TRep.pds (ha : B.TRep T q r m s a a') (w : List (Letter d))
    (h : r' + w.length ≤ r) :
    B.TRep T q r' (m + B.sharp.deg w) s
      (fun t => pds w (a t)) (fun t => pds w (a' t)) := /-impl-/ by
  have hrep (j : ℕ) (hj : j ≤ q) (u : ℋ ℝ) (hu : Ev (u ∈ T.dom)) :
      B.Rep r' (m + B.sharp.deg w + j * T.cost) (s * T.scale ^ j)
        (PDO.dts j (fun t => StableAttractors.pds w (a t)) u) (PDO.dts j (fun t => StableAttractors.pds w (a' t)) u) := by
    rw [add_right_comm]
    refine ((ha.rep j hj u hu).pds w h).congr ?_ ?_
    · evt [hu, ha.rough.dts_pds j hj w (by enat_omega)] with hu he
      exact (he hu).symm
    · evt [hu, ha.smooth.dts_pds j hj w le_top] with hu he
      exact (he hu).symm
  exact ⟨ha.rough.pds' w (by exact_mod_cast h),
    .of_time (ha.smooth.pds w).time (fun j hj u hu => (hrep j hj u hu).smooth), hrep⟩

lemma TRep.pd (ha : B.TRep T q (r + 1) m s a a') (i : Letter d) :
    B.TRep T q r (m + B.sharp.cost i) s (fun t => pd i (a t)) (fun t => pd i (a' t)) := /-impl-/ by
  simpa using! ha.pds [i] (le_refl _)

/-- Uniqueness, by applying the static uniqueness after each time derivative. -/
lemma TRep.unique (ha : B.TRep T q r m s a a') (hb : B.TRep T q r m s a b') :
    B.TS T q (m - B.gap * r) s (a' - b') := /-impl-/ by
  have hs (j : ℕ) (hj : (j + 1 : ℕ) ≤ q) :
      Step T (PDO.dts j a' - PDO.dts j b') (PDO.dts (j + 1) a' - PDO.dts (j + 1) b') := by
    evt [step_dts ha.smooth j hj, step_dts hb.smooth j hj] with h g
    exact fun t ht z => (h t ht z).sub (g t ht z)
  refine .of_time (ha.smooth.sub hb.smooth).time fun j hj t ht => ?_
  refine (((ha.rep j hj t ht).unique (hb.rep j hj t ht)).order (by price only)).congr ?_
  evt [ht, chain_dts (fun j => PDO.dts j a' - PDO.dts j b') hs j hj] with ht he
  exact (he ht).symm

lemma TRep.zero : B.TRep T q r m s (0 : ℋ (ℝ → Symb d E)) 0 := /-impl-/
  Rep.zero.ts

-- begin internal

private lemma make_trep
    (A D : ℕ → ℋ (ℝ → Symb d E))
    (ha : B.raw.TS T q m s (A 0) r) (hb : B.TS T q m s (D 0))
    (h : ∀ j : ℕ, j ≤ q → ∀ u : ℋ ℝ, Ev (u ∈ T.dom) →
      B.Rep r (m + j * T.cost) (s * T.scale ^ j) (A j u) (D j u))
    (h₁ : ∀ j : ℕ, (j + 1 : ℕ) ≤ q → Step T (A j) (A (j + 1)))
    (h₂ : ∀ j : ℕ, (j + 1 : ℕ) ≤ q → Step T (D j) (D (j + 1))) :
    B.TRep T q r m s (A 0) (D 0) := by
  refine ⟨ha, hb, fun j hj u hu => (h j hj u hu).congr ?_ ?_⟩
  · evt [hu, chain_dts A h₁ j hj] with hu he
    exact (he hu).symm
  · evt [hu, chain_dts D h₂ j hj] with hu he
    exact (he hu).symm

-- end internal

lemma TRep.map (ha : B.TRep T q r m s a a') (L : E →L[ℝ] F) :
    B.TRep T q r m s (fun t z => L (a t z)) (fun t z => L (a' t z)) := /-impl-/
  make_trep
    (fun j => fun t z => L (PDO.dts j a t z)) (fun j => fun t z => L (PDO.dts j a' t z))
    (ha.rough.map L) (ha.smooth.map L)
    (fun j hj t ht => (ha.rep j hj t ht).map L)
    (fun j hj => (step_dts ha.rough j hj).map L)
    (fun j hj => (step_dts ha.smooth j hj).map L)

lemma TRep.neg (ha : B.TRep T q r m s a a') : B.TRep T q r m s (-a) (-a') := /-impl-/
  ha.map (-.id ..)

lemma TRep.add (ha : B.TRep T q r m s a a') (hb : B.TRep T q r m s b b') :
    B.TRep T q r m s (a + b) (a' + b') := /-impl-/
  make_trep
    (fun j => PDO.dts j a + PDO.dts j b) (fun j => PDO.dts j a' + PDO.dts j b')
    (ha.rough.add hb.rough) (ha.smooth.add hb.smooth)
    (fun j hj t ht => (ha.rep j hj t ht).add (hb.rep j hj t ht))
    (fun j hj => (step_dts ha.rough j hj).add (step_dts hb.rough j hj))
    (fun j hj => (step_dts ha.smooth j hj).add (step_dts hb.smooth j hj))

lemma TRep.sub (ha : B.TRep T q r m s a a') (hb : B.TRep T q r m s b b') :
    B.TRep T q r m s (a - b) (a' - b') := /-impl-/ by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

lemma TRep.sum {ι : Type} {u : Finset ι} {a a' : ℋ (ι → ℝ → Symb d E)}
    (h : ∀ i ∈ u, B.TRep T q r m s (a i) (a' i)) :
    B.TRep T q r m s (∑ i ∈ u, a i) (∑ i ∈ u, a' i) := /-impl-/ by
  rw [← Finset.sum_fn, ← Finset.sum_fn]
  exact sum_induction₂ (B.TRep T q r m s) TRep.add TRep.zero h

lemma TRep.bilin (ha : B.TRep T q r m s a a') {b b' : ℋ (ℝ → Symb d F)}
    (hb : B.TRep T q r n t b b') (L : E →L[ℝ] F →L[ℝ] G) :
    B.TRep T q r (m + n) (s * t)
      (fun t z => L (a t z) (b t z)) (fun t z => L (a' t z) (b' t z)) := /-impl-/ by
  apply of_lower_time
  intro j hj
  replace ha := ha.lower_time hj
  replace hb := hb.lower_time hj
  clear hj
  induction j generalizing m n s t a a' b b' with
  | zero =>
    exact base (ha.rough.bilin hb.rough L) (ha.smooth.bilin hb.smooth L)
      (fun u hu => (ha.eval u hu).bilin (hb.eval u hu) L)
  | succ j ih =>
    rw [Nat.cast_succ] at ha hb ⊢
    have low : (j : ℕ∞) ≤ j + 1 := by enat_omega
    have one : (1 : ℕ∞) ≤ j + 1 := by enat_omega
    have ha₀ := ha.lower_time low
    have hb₀ := hb.lower_time low
    have h₀ := ih ha₀ hb₀
    have h₁ := ih (ha.dt le_rfl) hb₀
    have h₂ := ih ha₀ (hb.dt le_rfl)
    refine (h₀.lower_time (by simp)).succ ((h₁.mono ?_ ?_).add (h₂.mono ?_ ?_))
      (Step.bilin (ha.rough.hasDeriv one) (hb.rough.hasDeriv one) L)
      (Step.bilin (ha.smooth.hasDeriv one) (hb.smooth.hasDeriv one) L) <;> dominance only

section
variable {𝕜 : Type} [RCLike 𝕜]

lemma TRep.smul [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    {c c' : ℋ (ℝ → Symb d 𝕜)} (hc : B.TRep T q r n t c c') (ha : B.TRep T q r m s a a') :
    B.TRep T q r (n + m) (t * s)
      (fun t z => c t z • a t z) (fun t z => c' t z • a' t z) := /-impl-/
  hc.bilin ha (.lsmul ℝ 𝕜)

lemma TRep.const_smul [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (ha : B.TRep T q r m s a a') (c : 𝕜) : B.TRep T q r m s (c • a) (c • a') := /-impl-/
  ha.map ((ContinuousLinearMap.lsmul ℝ 𝕜) c)

lemma TRep.mul {a a' b b' : ℋ (ℝ → Symb d 𝕜)}
    (ha : B.TRep T q r m s a a') (hb : B.TRep T q r n t b b') :
    B.TRep T q r (m + n) (s * t) (a * b) (a' * b') := /-impl-/
  ha.bilin hb (.mul ℝ 𝕜)

end

section
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {a a' : ℋ (ℝ → Symb d (Matrix ι κ ℂ))} {b b' : ℋ (ℝ → Symb d (Matrix κ ν ℂ))}

lemma TRep.mat_mul (ha : B.TRep T q r m s a a') (hb : B.TRep T q r n t b b') :
    B.TRep T q r (m + n) (s * t)
      (fun t z => a t z * b t z) (fun t z => a' t z * b' t z) := /-impl-/
  ha.bilin hb mulM

lemma TRep.entry (ha : B.TRep T q r m s a a') (i : ι) (j : κ) :
    B.TRep T q r m s (fun t => entry (a t) i j) (fun t => entry (a' t) i j) := /-impl-/
  ha.map (getM i j)

lemma TRep.of_entry
    (h : ∀ i j, B.TRep T q r m s (fun t => PDO.entry (a t) i j) (fun t => PDO.entry (a' t) i j)) :
    B.TRep T q r m s a a' := /-impl-/ by
  have hall : B.TRep T q r m s (∑ i, ∑ j, fun t z => putM i j (a t z i j))
      (∑ i, ∑ j, fun t z => putM i j (a' t z i j)) :=
    TRep.sum fun i _ => TRep.sum fun j _ => (h i j).map (putM i j)
  apply hall.congr <;> apply Ev.all <;> intro _ _ _ <;> funext z <;>
    simp only [Finset.sum_apply, sum_putM]

end

end

/-! ## Regularization -/

variable [CompleteSpace E]

/-- Existence of representative. -/
lemma rep_regularize {a : ℋ (Symb d E)} (ha : B.raw.S m s a r) :
    B.Rep r m s a (regularize r B.sharp B.gap B.R a) := /-impl-/
  reg_rep B.gap_deg ha

/-- Existence with time dependence. -/
lemma trep_regularize {a : ℋ (ℝ → Symb d E)} (ha : B.raw.TS T q m s a r) :
    B.TRep T q r m s a (fun t => regularize r B.sharp B.gap B.R (a t)) := /-impl-/ by
  have hs : B.TS T q m s (fun t => reg B r (a t)) := by
    refine tower (fun j => fun t => reg B r (dts j a t)) (fun j hj => ?_) (chain ha)
    refine base_of_time (fun t ht => (rep_regularize (ha.symbol j hj t ht)).smooth) ?_
    evt [B.one_le_R, ha.joint j hj [] (by simp)] with hR hd
    exact reg_cont_time hR r hd
  exact make_trep (fun j => dts j a) (fun j => fun t => reg B r (dts j a t))
    ha hs (fun j hj t ht => rep_regularize (ha.symbol j hj t ht)) (step_dts ha) (chain ha)

omit [CompleteSpace E] in
lemma dts_regularize {a : ℋ (ℝ → Symb d E)} (ha : B.raw.TS T q m s a r)
    (j : ℕ) (hj : j ≤ q) :
    Ev (∀ t ∈ T.dom,
      dts j (fun v => regularize r B.sharp B.gap B.R (a v)) t =
        regularize r B.sharp B.gap B.R (dts j a t)) := /-impl-/ by
  have he := chain_dts (fun k => fun t => reg B r (dts k a t)) (chain ha) j hj
  exact he.mono (fun h _ ht => h ht)

end Bridge

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {r : ℕ} {sharp : Rates d} {gap R : ℝ} {a b : Symb d E}

variable [CompleteSpace E] [CompleteSpace F]

lemma regularize_map (hR : 1 ≤ R) (ha : Continuous a) (L : E →L[ℝ] F) :
    regularize r sharp gap R (fun z => L (a z)) =
      fun z => L (regularize r sharp gap R a z) := /-impl-/
  map_exact _ _ _ hR ha L

omit [CompleteSpace E] in
lemma regularize_add (hR : 1 ≤ R) (ha : Continuous a) (hb : Continuous b) :
    regularize r sharp gap R (a + b) =
      regularize r sharp gap R a + regularize r sharp gap R b := /-impl-/
  add_exact _ _ _ hR ha hb

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO
