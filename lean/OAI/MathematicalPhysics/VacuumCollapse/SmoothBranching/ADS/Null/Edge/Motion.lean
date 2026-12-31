module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIBlocks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRawBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootRunAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsExpose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge.Note
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Sector estimate: reading through the ray frame

* Specialize the demodulation calculus to scalar components of our
  fields. In `Speak`, one such signal is understood by its post on the
  ray labels, and `Track` includes its first derivatives, by the
  natural multiplier rule on the covector. We use this rule to
  insert vector fields. At power-separated scales and for fields
  supported in the corresponding time window,
  `Speak.echo_iff` equates signal and post L² estimates.
* Apply ordinary slot estimates. In a band, the manifest records
  estimates on the state, phase, and connection, as well as
  corresponding post formulas in the non-breach regime
  (`Permit.manifest`).
* Combine these. A masked row with good regularity is eligible to
  use in a bill. To obtain the power gain it suffices to see
  this in the post. We formulate this for use with cancellations
  in `bill_sector`.
* Application: outside both stripes. Assuming some geometry
  (`Off`), see a power gain there for regular slots.
  Indeed the Z derivatives of the signals are small by width
  and interpolation as in `Spin`; so we see smallness for the
  corresponding post multiplied by the Z component of the covector.
  Off both stripes, this is elliptic.
* `Fare`/`Taxi` charge field magnitudes / connections, in the
  normalization of the pair and cubic estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped FilterAll Ultra.Grow

section

open Filter MeasureTheory
open Ultra Gauge Years RM Micro Leak Leak.Rays Front Action
open scoped Matrix Matrix.Norms.Elementwise ContDiff

/-! ## Envelope for ray amplitudes -/

abbrev Letter [RakePt] (p R u : ℝ) := Fin (rake p R u).n
abbrev HLetter [RakeData] (p R u : Hy ℝ) := [UIdx] → Letter p R u
abbrev Postcard [RakePt] (p R u : ℝ) := ℝ → Sense → Letter p R u → ℂ
abbrev Post [RakeData] (p R u : Hy ℝ) := [UIdx] → Postcard p R u

abbrev postvol (R u : ℝ) := volume.restrict (dTime R u)

section
variable [RakePt] {p R u : ℝ}

abbrev box (a : Postcard p R u) : Mail p R u Unit := fun t s j _ => a t s j

lemma post_mem {a : Postcard p R u} (h : ContinuousOn (box a) (dTime R u)) (s j) :
    MemLp (fun t => a t s j) 2 (postvol R u) := by
  have k : ContinuousOn (fun t => a t s j) (dTime R u) :=
    continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp h s) j) ()
  have c := isCompact_dTime R u
  rw [← integrable_norm_rpow_iff (k.aestronglyMeasurable c.measurableSet) (by norm_num) (by norm_num),
    ENNReal.toReal_ofNat]
  simp only [Real.rpow_ofNat]
  exact (k.norm.pow 2).integrableOn_compact c

lemma box_energy {a : Postcard p R u} (h : ContinuousOn (box a) (dTime R u)) :
    ‖dRead (box a) (box a)‖ =
      ∑ s, ∑ j, lpNorm (fun t => a t s j) 2 (postvol R u) ^ 2 := by
  have z (s j) := post_mem h s j
  simp only [dRead, dotProduct, Fintype.sum_unique, Pi.star_apply, box, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, integral_complex_ofReal,
    Complex.norm_real, lpNorm_two_sq_integral (z _ _).aestronglyMeasurable]
  have g (s j) : Integrable (fun t => ‖a t s j‖^2) (postvol R u) :=
    by apply MemLp.integrable_norm_pow _ (by decide); simpa using z s j
  rw [Real.norm_of_nonneg (integral_nonneg (by intro; positivity)), integral_finsetSum]
  · exact Finset.sum_congr rfl fun s _ => integral_finsetSum _ fun j _ => g s j
  · exact fun s _ => integrable_finsetSum _ fun j _ => g s j

end
lemma sq_mass {ι : Hy (Type*)} [∀ [UIdx], Fintype ι] [∀ [UIdx], Nonempty ι]
    (b : Budget) (f g : [UIdx] → ι → ℝ)
    (h : ∀ j : [UIdx] → ι, f j ≲[b] g j) :
    ∑ j, f j ^ 2 ≲[b] ∑ j, g j ^ 2 := by
  obtain ⟨c,k,_,p⟩ := b.uniform (fun _ => True) (fun j => f j ^ 2) (fun j => g j ^ 2)
    fun j _ => by ugrow [h j]
  apply b.of_at k
  filter_upwards [p] with _ p
  simp only [forall_true_left, abs_pow, sq_abs] at p
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => p _
lemma whisper {ι : Type*} {l : Finset ι} {g : Hy (ι → ℝ)} {b : Budget} {a : Hy ℝ}
    (h : ∀ i ∈ l, g i ≲[b] a) : (∑ i ∈ l, g i) ≲[b] a := by
  classical
  induction l using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using Budget.Bound.zero (x := a) (b := b)
  | @insert i l hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun i w => h i (Finset.mem_insert_of_mem w))

lemma softer {ι : Type*} [Fintype ι] {g : Hy (ι → ℝ)} {b : Budget} {a : Hy ℝ}
    (h : ∀ i, g i ≲[b] a) : (∑ i, g i) ≲[b] a := whisper fun i _ => h i

variable [Request] [Design] [Scene] {p R u C A : Hy ℝ}

abbrev Wind (R u : Hy ℝ) {E : Type*} [NormedAddCommGroup E] :=
  GBound faint.Bound (L2 (postvol R u)) (E := ℝ → E)

omit [Request] [Design] [Scene] in
lemma dTime_major (R u : Hy ℝ) :
    Major (postvol R u) fun t _ => Ev (t ∈ dTime R u) :=
  Major.restrict_mem (.of_forall (isCompact_dTime ..).measurableSet)

variable [RakeData]

/-- ℓ² of time-L² via envelopes. -/
def Air (a : Post p R u) (C : Hy ℝ) :=
  ∀ s : Sense, ∃ d : [UIdx] → Letter p R u → ℝ,
    (∑ j, d j ^ 2 ≲[faint] C^2) ∧ ∀ j : HLetter p R u, Wind R u (fun t => a t s j) (d j)

variable {a b : Post p R u}

lemma air_iff [RakePositive] (h : Ev (ContinuousOn (box a) (dTime R u))) :
    Air a C ↔ ‖dRead (box a) (box a)‖ ≲[faint] C^2 := by
  let : ∀ [UIdx], Nonempty (Letter p R u) := by intros; exact ⟨⟨0, RakePositive.pos ..⟩⟩
  constructor
  · intro ha
    refine (Budget.Bound.of_ev_eq (h.mono box_energy)).trans (softer fun s => ?_)
    obtain ⟨d,k,x⟩ := ha s
    exact (sq_mass faint _ d (fun j => (x j).llpNorm)).trans k
  · intro k s
    refine ⟨(fun j => lpNorm (fun t => a t s j) 2 (postvol R u)),
      Budget.Bound.trans ?_ k, fun j =>
      GBound.lof_lpNorm (h.mono fun h => post_mem h s j) .rfl⟩
    refine .of_le (.of_forall (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_
    filter_upwards [h] with _ h
    rw [box_energy h]
    exact Finset.single_le_sum (f := fun s => ∑ j, lpNorm (fun t => a t s j) 2 (postvol R u)^2)
      (by intros; positivity) (Finset.mem_univ s)

lemma Air.trans (h : Air a A) (k : A ≲[faint] C) : Air a C := by
  intro s
  obtain ⟨d,m,p⟩ := h s
  exact ⟨d,m.trans (by ugrow [k]),p⟩

lemma air_dom {ι : Type*} [Fintype ι] (g : [UIdx] → ι → Postcard p R u)
    (h : ∀ i, Air (g i) C)
    (dom : ∀ s (j : HLetter p R u) (t : Hy ℝ), Ev (t ∈ dTime R u) →
      ‖a t s j‖ ≲[faint] A * ∑ i, ‖g i t s j‖) :
    Air a (A*C) := by
  intro s
  choose d m w using fun i => h i s
  let D : [UIdx] → Letter p R u → ℝ := fun j => √(∑ i, d i j ^ 2)
  refine ⟨fun j => A * D j, ?_, fun j => ?_⟩
  · simp only [mul_pow, D, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg (_:ℝ))),
      ← Finset.mul_sum]
    refine .mul .rfl ?_
    exact Budget.Bound.trans (.of_ev_eq (.of_forall Finset.sum_comm)) (softer m)
  · apply gbound_major_two.mpr
    majorize [Major.all (fun i => (w i j).major), dTime_major R u] with t z v ht
    have l : (∑ i, ‖g i t s j‖) ≲[faint] D j * z := by
      refine softer (fun i => (v i).trans (.mul ?_ .rfl))
      have e : Ev (d i j ^ 2 ≤ ∑ i, d i j ^ 2) :=
        .of_forall (Finset.single_le_sum (f := fun i => d i j ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      unfold D
      ugrow [e]
    ugrow [dom s j t ht, l]

abbrev payload [Period] [RakePt] (p R u : ℝ) (x : RunField) :=
  rawMail p R u (wavePart x)

section
variable [Kit] [AlphaAPI]

lemma air_raw {x : Hy RunField} (hx : Modest x) (sc : RakeScale p R)
    (h : ∀ s (j : HLetter p R u), Major (postvol R u) fun t z =>
      ‖a t s j‖ ≲[faint] C * z * ‖payload p R u x t s j‖) : Air a C := by
  obtain ⟨c,k,cap⟩ := hx.coeff_max sc u
  let d : [UIdx] → Letter p R u → ℝ := fun j => √(∑ i, c (j,i) ^ 2)
  intro s
  refine ⟨fun j => C * d j, ?_, fun j => ?_⟩
  · have k' : √(∑ j, ∑ i, c (j,i)^2) ≲[faint] 1 :=
      Budget.Bound.trans (.of_ev_eq (.of_forall
        (congrArg Real.sqrt (Fintype.sum_prod_type (fun x => c x ^ 2)).symm))) k
    simp only [d, mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg (_:ℝ))),
      ← Finset.mul_sum]
    have pos : Ev (0 ≤ ∑ j, ∑ i, c (j,i)^2) :=
      .of_forall (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ugrow [k', pos]
  · apply gbound_major_two.mpr
    majorize [h s j, dTime_major R u] with t z v ht
    have l : Ev (‖payload p R u x t s j‖ ≤ d j) := by
      filter_upwards [cap, ht] with _ f g
      have pos : 0 ≤ d j := Real.sqrt_nonneg _
      rw [pi_norm_le_iff_of_nonneg pos]
      intro i
      rw [payload, rawMail]
      split
      · refine (f t (dTime_sub g) (j,i)).trans (Real.le_sqrt_of_sq_le ?_)
        exact Finset.single_le_sum (f := fun i => c (j,i)^2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)
      · rw [norm_zero]
        exact pos
    ugrow [v, l]

end
/-! ## Reading a scalar signal -/

def Speak (p R u A : Hy ℝ) (f : Signal) (a : Post p R u) :=
  ∃ x : Hy (CField Unit), Ev (noteFn x () = f) ∧ Demod p R u A x (box a)

/-- Temporal support. -/
def Windowed (R u : Hy ℝ) (f : Signal) :=
  Ev (∀ z, f z ≠ 0 → arc z.1 u ≤ 0.001 * R)

omit [RakeData] in
lemma echo_one [BaseAPI] {x : Hy (CField Unit)} {f : Signal} (lit : Ev (Lit x))
    (k : Ev (noteFn x () = f)) :
    Echo faint f C ↔ wnorm 1 x ≲[faint] C := by
  constructor
  · intro e
    have m := lit.mono Lit.rep
    refine ((gbound_iff_rep m).mp (e.lle ?_)).norm
    filter_upwards [k] with _ k z
    rw [← k, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun _ => le_rfl
  · intro b
    have w := RBall.iff.mpr ⟨lit.mono Lit.fits, b⟩
    exact (note_echo w ()).lle (k.mono fun k _ => by rw [k])

namespace Speak

variable {f g : Signal}

lemma congr_left (h : Speak p R u A f a) (k : Ev (f = g)) : Speak p R u A g a :=
  let ⟨x,e,d⟩ := h; ⟨x, filter_all _ => Eq.trans ¡e ¡k, d⟩

lemma scale (h : Speak p R u A f a) : RakeScale p R :=
  let ⟨_,_,d⟩ := h; d.scale
variable [Stage] [DemodAPI]

lemma echo_iff [BaseAPI] [TimeAPI] [RakePositive] (h : Speak p R u A f a)
    (supp : Windowed R u f) (gap : A^2 * √(R/p) ≲[faint] C^2) :
    Echo faint f C ↔ Air a C := by
  obtain ⟨x,k,d⟩ := h
  rw [echo_one d.lit k, air_iff d.cont]
  have eq : Ev (‖dPair R u x x‖ = wnorm 1 x ^ 2) := by
    filter_upwards [k,d.lit,d.scale.R_le,supp] with _ k l r s
    have a : DSupp R u x := fun z nz => s z (by
      rw [← k]
      exact fun e => nz (funext fun _ => e))
    rw [l.dPair_eq l r (.inl a), l.fits.pair_self,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have err := (d.pair_est d).trans (by simpa only [sq] using gap)
  constructor
  · intro m
    rcases fork faint (dRead (box a) (box a)) (dPair R u x x) with e|e
    · exact e.trans (by simpa only [sq, norm_sub_rev] using err)
    · ugrow [m,e,eq]
  · intro m
    rcases fork faint (dPair R u x x) (dRead (box a) (box a)) with e|e
    · ugrow [e.trans err, eq]
    · ugrow [e.trans m, eq]

lemma trans (h : Speak p R u A f a) (k : A ≲[faint] C) :
    Speak p R u C f a :=
  let ⟨x,e,d⟩ := h; ⟨x,e,d.mono k⟩
lemma congr (h : Speak p R u A f a) (l : Ev (f = g)) (r : Ev (a = b)) :
    Speak p R u A g b :=
  let ⟨x,k,d⟩ := h.congr_left l
  ⟨x,k,d.congr (.of_forall rfl) (r.mono fun h _ _ => congrFun (congrArg box h) _)⟩

lemma add (h : Speak p R u A f a) (k : Speak p R u A g b) :
    Speak p R u A (f + g) (a + b) := by
  obtain ⟨_,r,d⟩ := h
  obtain ⟨_,s,e⟩ := k
  refine ⟨_, ?_, d.add e⟩
  filter_upwards [r,s] with _ r s
  ext1; simp [← r, ← s, noteFn]

lemma smul (h : Speak p R u A f a) (c : Hy ℂ) :
    Speak p R u (‖c‖ * A) (c • f) (c • a) := by
  obtain ⟨_,r,d⟩ := h
  refine ⟨_, ?_, d.smul c⟩
  filter_upwards [r] with _ r
  ext1; simp [← r, noteFn]

lemma zero (h : Speak p R u A f a) :
    Speak p R u A 0 0 := by
  simpa only [zero_smul] using (h.smul 0).trans (C := A) (by
    simp only [norm_zero, zero_mul]; exact .zero)
lemma sum {ι : Type*} [Nonempty ι] [Fintype ι] (f : Hy (ι → ESU → ℂ))
    (a : [UIdx] → ι → Postcard p R u)
    (h : ∀ i, Speak p R u A (f i) (a i)) :
    Speak p R u A (fun z => ∑ i, f i z) (fun t s j => ∑ i, a i t s j) := by
  classical
  generalize (Finset.univ : Finset ι) = l
  induction l using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact (h (Classical.ofNonempty)).zero
  | @insert i l hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Speak
end

section

open Filter MeasureTheory
open Ultra Gauge Years RM Micro Leak Leak.Rays Front Action
open scoped Matrix Matrix.Norms.Elementwise ContDiff
variable {I J : Type} [Fintype I] [Fintype J]

lemma seeMul [Period] [BaseAPI] {x : CField I} (hx : Lit x) {m : ESU → Matrix J I ℂ}
    (hp : Per m) (hc : Continuous m) :
    toFn (matrixOp m x) = fun z => m z *ᵥ toFn x z := by
  let k := hx.rep.mat hp (memLp_cylVol hc)
  rw [← k.coeff_eq]
  exact toFn_coeff k.per (hc.matrix_mulVec hx.cont)

variable [Request] [Design] [Scene] {p R u A C : Hy ℝ} {f g : Signal}

structure Film (R C : Hy ℝ) {E : Type} [NormedAddCommGroup E] (m : Hy (ESU → E)) : Prop where
  per : Ev (Per m)
  cont : Ev (Continuous m)
  price (z : Hy ESU) : ‖m z‖ ≲[faint] C
  lip (y z : Hy ESU) : ‖m y - m z‖ ≲[faint] C * dist y z / R

namespace Film

variable {E : Type} [NormedAddCommGroup E] {m : Hy (ESU → E)}

lemma trans (h : Film R A m) (k : A ≲[faint] C) : Film R C m where
  per := h.per
  cont := h.cont
  price z := (h.price z).trans k
  lip y z := by ugrow [h.lip y z, k]

lemma const {c : Hy E} (k : ‖c‖ ≲[faint] C) : Film R C (fun _ => c) where
  per := .of_forall fun _ => rfl
  cont := .of_forall continuous_const
  price _ := k
  lip _ _ := by simp only [sub_self, norm_zero]; exact .zero
end Film

omit [Request] [Design] [Scene] in
lemma price_pi {E : Type} [NormedAddCommGroup E] {b : Budget}
    {x : Hy (I → E)} (h : ∀ i, ‖x i‖ ≲[b] A) : ‖x‖ ≲[b] A := by
  apply Budget.Bound.trans _ (softer h)
  apply Budget.Bound.of_le (.of_forall (norm_nonneg _))
  apply Ev.of_forall
  intro
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  exact Finset.single_le_sum (f := fun i => ‖x i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

omit [Request] [Design] [Scene] in
lemma price_matrix {E : Type} [NormedAddCommGroup E] {b : Budget}
    {x : Hy (Matrix J I E)} (h : ∀ j i, ‖x j i‖ ≲[b] A) : ‖x‖ ≲[b] A :=
  price_pi (fun j => price_pi (h j))

lemma Film.matrix {m : Hy (ESU → Matrix J I ℂ)}
    (h : ∀ j i, Film R C (fun z => m z j i)) : Film R C m where
  per := by
    have k : Ev (∀ j i, Per (fun z => m z j i)) :=
      eventually_all.mpr fun j => eventually_all.mpr fun i => (h j i).per
    exact k.mono fun k z => Matrix.ext fun j i => k j i z
  cont := by
    have k : Ev (∀ j i, Continuous (fun z => m z j i)) :=
      eventually_all.mpr fun j => eventually_all.mpr fun i => (h j i).cont
    exact k.mono fun k => continuous_matrix k
  price z := price_matrix fun j i => (h j i).price z
  lip y z := price_matrix fun j i => (h j i).lip y z
lemma Film.patch {m : Hy (ESU → Matrix J I ℂ)} (h : Film R C m) : PatchLip R C m :=
  ⟨h.per,h.price,h.lip⟩

variable [RakeData] [Stage] [DemodAPI] [BaseAPI]

lemma speak_row {x : Hy (CField I)} {a : HMail p R u I}
    (d : Demod p R u A x a) (m : Hy (ESU → Matrix Unit I ℂ)) (k : Film R C m) :
    Speak p R u (C*A) (fun z => (m z *ᵥ toFn x z) ())
      (fun t s j => (m ((rake p R u).site t s j) *ᵥ a t s j) ()) :=
  ⟨_, filter_all _ => funext fun z => congrFun (congrFun (seeMul ¡d.lit ¡k.per ¡k.cont) z) (),
    d.multiplier k.patch⟩

lemma speak_coord {x : Hy (CField I)} {a : HMail p R u I}
    (d : Demod p R u A x a) (i : I) :
    Speak p R u A (noteFn x i) (fun t s j => a t s j i) := by
  classical
  let M : Matrix Unit I ℂ := .of fun _ j => if j = i then 1 else 0
  have e (v) : (M *ᵥ v) () = v i := by simp [Matrix.mulVec, dotProduct, M]
  simpa only [e,one_mul] using speak_row d (fun _ => M)
    (Film.const (C := 1) (faint.bound_one.mpr (faint.const _)))

abbrev pickup [RakePt] {p R u : ℝ} (f : ESU → ℂ) : Postcard p R u :=
  fun t s j => f ((rake p R u).site t s j)
lemma Speak.mul {a : Post p R u} (h : Speak p R u A f a) (k : Film R C g) :
    Speak p R u (C*A) (g*f) (pickup g * a) := by
  obtain ⟨_,e,d⟩ := h
  refine (speak_row d (fun z => .of fun _ _ => g z) (Film.matrix fun _ _ => k)).congr ?_ ?_
  · filter_upwards [e] with _ e
    ext1
    simp [← e, Matrix.mulVec, dotProduct, noteFn]
  · apply Ev.of_forall
    intros
    ext t s j
    simp [Matrix.mulVec, dotProduct, box, pickup]

/-! ## Tracking first derivatives -/

def skew [StagePt] [RakePt] {p R u : ℝ} (i : Fin 4) : Postcard p R u :=
  fun t s j => Complex.I * ((rake p R u).cov t s j i : ℂ)

structure Track (p R u : Hy ℝ) (f : Signal) (a : Post p R u) : Prop where
  voice : Speak p R u 1 f a
  frame (i : Fin 4) : Speak p R u p (Ederiv i f) (skew i * a)

/-- Localization of vector field derivatives; no derivative on the coefficient. -/
abbrev spur (m : ESU → ℂ) (X : ESU → V 4) (f : ESU → ℂ) (z : ESU) : ℂ :=
  m z * ∑ i, X z i • Ederiv i f z

def spin [StagePt] [RakePt] {p R u : ℝ} (X : ESU → V 4) : Postcard p R u :=
  fun t s j => Complex.I *
    (↑(X ((rake p R u).site t s j) ⬝ᵥ (rake p R u).cov t s j) : ℂ)
lemma Track.spur {a : Post p R u} (h : Track p R u f a)
    {m : Signal} {X : Hy (ESU → V 4)}
    (k : ∀ i, Film R C (fun z => m z * X z i)) :
    Speak p R u (C*p) (spur m X f) (pickup m * spin X * a) := by
  refine (Speak.sum _ _ (fun i => (h.frame i).mul (k i))).congr ?_ ?_
  · apply Ev.of_forall
    intro
    ext1
    simp [Edge.spur, Finset.mul_sum, mul_assoc, Complex.real_smul]
  · apply Ev.of_forall
    intro
    ext t s j
    simp [pickup, spin, skew, dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring

end
section

open Filter MeasureTheory
open Ultra Gauge Years RM Micro Leak Leak.Rays Front Action
open scoped Matrix Matrix.Norms.Elementwise ContDiff

variable {I J : Type} [Fintype I] [Fintype J]
variable [Request] [Design] [Scene] [Kit]

abbrev Fine (Q : Hy ℝ) (x : Hy RunField) : Prop :=
  Bw (N^20) Q x

/-- Scales and ordinary slot. -/
structure Permit (p Q : Hy ℝ) (x : Hy RunField) : Prop extends Modest x where
  breach : Breach Q x .plain
  lower : Ev (1 ≤ p)
  main : Ev (1 ≤ Q)
  top : Ev (Q < overflow)
  poly : p ≲[coarse] 1

def Opened (p : Hy ℝ) (x : Hy RunField) (y : Hy (CField I)) :=
  ∃ O : Hy (COp RawIx I), Topper p O ∧ Ev (O (injectPair x) = y)

structure Chosen (p : Hy ℝ) (x : Hy RunField) (y : Hy (CField I))
    (a : Hy (FSym RawIx I)) : Prop where
  selected : ∃ O : Hy (COp RawIx I), Selector p O a ∧ Ev (O (injectPair x) = y)
  bright : Bright y

/-- Extracting one of the fields from the slot. -/
structure Relay (p Q : Hy ℝ) (x : Hy RunField) (y : Hy (CField I))
    (a : Hy (FSym RawIx I)) (pay : Bool) : Prop where
  opened : Opened p x y
  choose : Ev (p ≤ Q) → Chosen p x y a
  payder : pay → ∀ j : Fin 4, Opened p x (p⁻¹ • frameOp j y)

variable {p Q R u : Hy ℝ} {x : Hy RunField} {y : Hy (CField I)}
  {a : Hy (FSym RawIx I)} {pay : Bool}

lemma Permit.pos (hx : Permit p Q x) : Ev (0 < p) :=
  hx.lower.mono (lt_of_lt_of_le one_pos)

omit [Kit] in
lemma Bright.station [StationAPI] {r : ℝ} {T : PerOp I J}
    (h : Bright y) (s : Station r T) : Bright (T y) :=
  h.process (.of_forall fun _ h i => (s.maps i).ap (h _))

lemma Chosen.opened (h : Chosen p x y a) : Opened p x y :=
  let ⟨_,s,e⟩ := h.selected; ⟨_,s.toTopper,e⟩

lemma Opened.fine [RoughAPI] [BandAPI] [RunAPI]
    (h : Opened p x y) (f : Fine Q x) : Bw (N^20) Q y :=
  let ⟨_,s,e⟩ := h
  ((f.rough₁ (rough_injectPair.mono_budget faint.base_le)).rough₁
    (s.rough.mono_budget faint.base_le)).congr e
def tip (p : ℝ) (j : Fin 4) (a : FSym RawIx I) : FSym RawIx I :=
  fun z ξ => (Complex.I * ξ j / p) • a z ξ

lemma Chosen.frame [KitSym] [RawKit] [ExtractionBandsAPI] [StationAPI] [BaseAPI]
    (h : Chosen p x y a) (j : Fin 4) :
    Chosen p x (p⁻¹ • frameOp j y) (tip p j a) := by
  obtain ⟨_,s,e⟩ := h.selected
  refine ⟨⟨_,s.frame j,?_⟩, (h.bright.station (station_frameOp j)).rsmul _⟩
  filter_upwards [e] with _ e
  rw [MatOp.smul_ap, (rowFin_frameOp j).mul_ap, e]

omit [Request] [Design] [Scene] [Kit] in
lemma half_real (r : ℝ) : r ^ (0.5 : ℝ) = √r := by rw [Real.sqrt_eq_rpow]; norm_num

section
variable [RoughAPI] [BandAPI] [RunAPI]

lemma Opened.dark (h : Opened p x y) (hx : Permit p Q x) (hi : Ev (Q < p)) :
    Held (N^20) Q √Q (Fine Q x) y ∧ OBall faint 1 y 1 := by
  have k : Q ≲[faint] p := .of_le (hx.main.mono (zero_le_one.trans ·)) (hi.mono le_of_lt)
  obtain ⟨_,s,e⟩ := h
  have m := hx.breach.price s k
  refine ⟨⟨?_, fun t => ?_, Opened.fine ⟨_,s,e⟩⟩, m.l2.congr e⟩
  · exact (m.temp_one.congr e).fits
  · simpa only [mul_one,half_real] using
      (m.slice t).congr (e.mono fun e => congrArg (atTime · t) e)
end

omit [Fintype I] [Kit] in
lemma inflate {C : Hy ℝ} {r : Prop} (hp : Ev (0 < p)) (poly : p ≲[coarse] 1)
    (h : Held (N ^ 20) Q C r (p⁻¹ • y)) :
    Held (N^20) Q (C*p) r y :=
  ((h.rsmul poly).congr (hp.mono fun hp => smul_inv_smul₀ hp.ne' y)).trans (by ugrow [])

variable [Stage] [KitSym]

section
variable [SlotAPI] [RoughAPI] [BandAPI] [RunAPI] [BaseAPI] [TimeAPI]

lemma Chosen.day (h : Chosen p x y a) (hx : Permit p Q x) :
    Held (N^20) Q √p (Fine Q x) y ∧ OBall faint 1 y √p ∧
    ∀ z : Hy ESU, ‖toFn y z‖ ≲[faint] p^2 := by
  obtain ⟨_,s,e⟩ := h.selected
  have m := (hx.price s hx.poly .plain).congr e
  simp only [half_real] at m
  exact ⟨⟨h.bright.temp,
    fun t => RBall.iff.mpr ⟨m.lit.mono (fun l => (l.slice t).fits),m.slice t⟩, h.opened.fine⟩,
    RBall.iff.mpr ⟨h.bright.fit,m.l2⟩,m.point⟩
lemma Relay.stay [RawKit] [Angular] [Stripe] [SpectralAPI] [ZAPI] [StationAPI]
    [ExtractionBandsAPI] (h : Relay p Q x y a pay) (hx : Permit p Q x) (i : I) :
    Stay p Q pay (Fine Q x) (noteFn y i) := by
  by_cases k : Ev (p ≤ Q)
  · have d := h.choose k
    obtain ⟨g,l,w⟩ := d.day hx
    exact bright_stay k hx.lower d.bright g
      (fun j => inflate hx.pos hx.poly ((d.frame j).day hx).1) l w i
  have hi := (ev_not.mpr k).mono lt_of_not_ge
  obtain ⟨g,l⟩ := h.opened.dark hx hi
  exact dark_stay hi hx.main g
    (fun w j => inflate hx.pos hx.poly ((h.payder w j).dark hx hi).1) l i

end

/-! ## The post for each signal -/

def route [StagePt] (p : ℝ) (a : FSym RawIx I) : FSym WaveIx I :=
  fun z ξ => (√p)⁻¹ • (a z ξ * stageSym symU z ξ)

abbrev flyer [Period] [RakePt] [StagePt] (p R u : ℝ) (a : FSym RawIx I)
    (x : RunField) : Mail p R u I :=
  carry (route p a) (payload p R u x)

abbrev card [Period] [RakePt] [StagePt] (p R u : ℝ) (a : FSym RawIx I)
    (x : RunField) (i : I) : Postcard p R u :=
  fun t s j => flyer p R u a x t s j i
variable [RakeData] [ExposeAPI] [DemodAPI]

lemma Chosen.fly (h : Chosen p x y a) (hx : Permit p Q x)
    (sc : RakeScale p R) (u : Hy ℝ) :
    Demod p R u 1 ((√p)⁻¹ • y) (flyer p R u a x) := by
  obtain ⟨_,s,e⟩ := h.selected
  have near : Ev (p ∈ Set.Icc (p/8) (8*p)) := by
    filter_upwards [hx.pos] with _ hp
    constructor <;> linarith only [hp]
  have d := (hx.demod sc u near s .plain).smul (Complex.ofReal (√p)⁻¹)
  simp only [Complex.coe_smul, Complex.norm_real, Real.norm_eq_abs] at d
  refine (d.mono (by ugrow [])).congr (e.mono fun h => congrArg ((√p)⁻¹ • ·) h) ?_
  apply Ev.of_forall
  intro _ t _
  ext s j i
  simp [flyer, Turn.send, carry, route, Matrix.smul_mulVec,
    Turn.waveSym, Turn.baseSym, payload]

omit [Request] [Design] [Scene] [Kit] [Stage] [KitSym] [RakeData] [ExposeAPI] [DemodAPI] in
lemma see_frame [Period] [BaseAPI] {y : CField I} (b : ∀ s, Fits (full s) y)
    (j : Fin 4) (i : I) :
    noteFn (frameOp j y) i = Ederiv j (noteFn y i) := by
  unfold noteFn
  rw [← Ederiv_toFn (b 4)]
  exact funext fun _ => (frD_apply _ (cm_toFn_infty b).one.cmAt i j).symm
lemma Chosen.track [BaseAPI] [StationAPI] [RawKit] [ExtractionBandsAPI]
    (h : Chosen p x y a) (hx : Permit p Q x) (sc : RakeScale p R) (i : I) (u : Hy ℝ) :
    Track p R u (thin p (noteFn y i)) (card p R u a x i) := by
  simp only [thin_noteFn]
  refine ⟨speak_coord (h.fly hx sc u) i, fun j => ?_⟩
  have d := ((h.frame j).fly hx sc u).smul (Complex.ofReal p)
  simp only [Complex.coe_smul, Complex.norm_real, Real.norm_eq_abs, mul_one] at d
  refine ((speak_coord d i).trans (by ugrow [])).congr ?_ ?_
  · filter_upwards [hx.pos,h.bright.rsmul (√p)⁻¹] with _ hp b
    rw [← see_frame b, LinearMap.map_smul_of_tower, smul_comm, smul_inv_smul₀ hp.ne']
  · filter_upwards [hx.pos] with _ hp
    have z : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    ext t s k
    simp only [Pi.smul_apply, flyer, carry, route, tip, Matrix.smul_mul, Matrix.smul_mulVec,
      card, skew, Pi.mul_apply, Complex.real_smul, smul_eq_mul]
    field_simp
end

section

open Filter MeasureTheory
open Ultra Gauge Years RM Micro Leak Leak.Rays Front Action
open scoped Matrix Matrix.Norms.Elementwise ContDiff

def phaseSym [KitSym] (p : ℝ) : FSym RawIx Ix.Phase :=
  fun z ξ => emptySym symPhase0 z ξ * cutSym p z ξ

def connSym [KitSym] (p : ℝ) : FSym RawIx Ix.a :=
  fun z ξ => p • (emptySym symConn z ξ * cutSym p z ξ)

variable [Request] [Design] [Scene] [Kit] {p Q : Hy ℝ} {x : Hy RunField}

lemma Permit.lower_cut (hx : Permit p Q x) (k : Ev (p ≤ Q)) :
    Ev (cut p = cutTop p) := by
  filter_upwards [k,hx.top] with _ k t
  rw [cutTop, ite_eq_right (lt_of_le_of_lt k t).ne]
namespace Permit
variable [CutAPI]

lemma bright (hx : Permit p Q x) (k : Ev (p ≤ Q)) :
    Bright (band p x) := by
  filter_upwards [hx.lower,hx.lower_cut k] with _ hp e s
  rw [band, ← e]
  exact ((cut_laws hp).finite.ap _).fits _

lemma relay_state [BandsAPI] (hx : Permit p Q x) :
    Relay p Q x (band p x) (cutSym p) false where
  opened := ⟨_, BandsAPI.top hx.lower, .of_forall rfl⟩
  choose k :=
    ⟨⟨_, BandsAPI.cut hx.lower, (hx.lower_cut k).mono (by intro _ e; rw [band,e])⟩,
      hx.bright k⟩
  payder := by simp

variable [RunAPI] [RoughAPI] [StationAPI]

lemma attach {I : Type} [Fintype I] {T : PerOp RawIx I}
    (hx : Permit p Q x) (s : Station 0 T) :
    Ev ((T ⊚ cutTop p) (injectPair x) = T (band p x)) := by
  have fit := Conorm.l2 (rough_injectPair.ready.ap hx.motif.conorm)
  filter_upwards [hx.lower,fit] with _ hp f
  have m : MMaps 1 1 T := by simpa using s.maps 0
  exact m.mul_ap ⟨_, (top_laws hp).mbd⟩ f

variable [KitSym] [RawKit] [RawStation] [BandsAPI] [ExtractionBandsAPI]

lemma relay_phase (hx : Permit p Q x) :
    Relay p Q x (projectPhase (band p x)) (phaseSym p) false where
  opened := ⟨_, (BandsAPI.top hx.lower).top_phase, hx.attach RawStation.phase⟩
  choose k :=
    ⟨⟨_, (BandsAPI.cut hx.lower).phase, by
      filter_upwards [hx.lower_cut k,hx.attach RawStation.phase] with _ e g
      rw [e,g]⟩, (hx.bright k).station RawStation.phase⟩
  payder := by simp

lemma relay_conn [BaseAPI] (hx : Permit p Q x) (pay : Bool) :
    Relay p Q x (p • projectConn (band p x)) (connSym p) pay := by
  have att := hx.attach (RawStation.conn.mono (by norm_num))
  refine ⟨⟨_, (BandsAPI.top hx.lower).top_conn, ?_⟩, fun k =>
      ⟨⟨_, (BandsAPI.cut hx.lower).conn, ?_⟩,
        ((hx.bright k).station RawStation.conn).rsmul _⟩,
    fun _ j => ⟨_, (BandsAPI.top hx.lower).top_frame_conn j, ?_⟩⟩
  · filter_upwards [att] with _ e
    rw [MatOp.smul_ap, e]
  · filter_upwards [att,hx.lower_cut k] with _ e f
    rw [MatOp.smul_ap,f,e]
  · filter_upwards [att,hx.pos] with _ e hp
    rw [(rowFin_frameOp j).mul_ap,e,LinearMap.map_smul_of_tower, inv_smul_smul₀ hp.ne']

end Permit
end

section

open Filter MeasureTheory
open Ultra Gauge Years RM Micro Leak Leak.Rays Front Action
open scoped Matrix Matrix.Norms.Elementwise ContDiff

abbrev rowOf {I : Type*} (f : ESU → I → ℂ) (i : I) (z : ESU) := f z i

section
variable [Request] [Design] [Moment] [KitPt]

def shape (p : ℝ) (x : RunField) : ESU → Arr RawIx :=
  toFn (band p x)

variable [RawKit]

def coat (p : ℝ) (x : RunField) : ESU → Arr Ix.Phase :=
  realizePhase (band p x)

def cord (p : ℝ) (x : RunField) : ESU → Arr Ix.a :=
  toFn (projectConn (band p x))

def cordUp (p : ℝ) (x : RunField) : ESU → Arr Ix.a :=
  p • cord p x

end

set_option backward.isDefEq.respectTransparency.types false in
lemma cord_eq [Period] [RawKit] (x : RawField) (z : ESU) (i : Ix.a) :
    realizePhase x z (.inl i) = toFn (projectConn x) z i := by
  unfold realizePhase toFn
  rw [Modes.fn_def, Modes.fn_def]
  rw [MatOp.run_eq, MatOp.run_eq]
  refine congrArg (fun c => cylWaves.fn₀ c z) ?_
  funext j
  simp only [pr_apply, liftK, liftWith_apply]
  rfl

variable [Request] [Design] [Scene] [RakeData] [KitSym] [Stage] {I : Type}

structure Crew (p Q : Hy ℝ) (x : Hy RunField)
    (f : Hy (ESU → Arr I)) (a : Hy (FSym RawIx I)) (pay : Bool) : Prop where
  stay (i : I) : Stay p Q pay (Fine Q x) (rowOf f i)
  track (k : Ev (p ≤ Q)) {R : Hy ℝ} (sc : RakeScale p R) (i : I) (u : Hy ℝ) :
    Track p R u (thin p (rowOf f i)) (card p R u a x i)
variable {p Q : Hy ℝ} {x : Hy RunField}

section
variable [Kit] [RawKit]

structure Manifest (p Q : Hy ℝ) (x : Hy RunField) : Prop extends Permit p Q x where
  state : Crew p Q x (shape p x) (cutSym p) false
  phase : Crew p Q x (coat p x) (phaseSym p) false
  conn (pay : Bool) : Crew p Q x (cordUp p x) (connSym p) pay
  phase_chosen (k : Ev (p ≤ Q)) :
    Chosen p x (projectPhase (band p x)) (phaseSym p)

variable [Angular] [Stripe] [RunAPI] [RoughAPI] [BandAPI] [ZAPI] [BaseAPI] [TimeAPI]
  [SpectralAPI] [StationAPI] [ExtractionBandsAPI] [SlotAPI] [ExposeAPI] [DemodAPI]

lemma Relay.crew [Fintype I] {y : Hy (CField I)} {a : Hy (FSym RawIx I)} {pay : Bool}
    (h : Relay p Q x y a pay) (hx : Permit p Q x) :
    Crew p Q x (toFn y) a pay :=
  ⟨h.stay hx, fun k _ sc => (h.choose k).track hx sc⟩

lemma Permit.manifest [CutAPI] [BandsAPI] [RawStation]
    (hx : Permit p Q x) : Manifest p Q x :=
  ⟨hx,hx.relay_state.crew hx,hx.relay_phase.crew hx,fun pay => by
      simpa only [LinearMap.map_smul_of_tower, cordUp, cord] using (hx.relay_conn pay).crew hx,
    hx.relay_phase.choose⟩

end
end

section

open Filter MeasureTheory
open Ultra Gauge Years RM Micro Leak Leak.Rays Front Action
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology

/-! ## Billing by reading

For a given patch, consider a row of coefficients indicating a desired
combination of signals. We assume this masked row has:

* support in the patch;
* some regularity (`Coat4` and `Film`);
* a power gain in L², tested via its post.

Then we can charge the combined signal at a discount.
-/

variable [Request] [Design] [Scene] {p Q R δ : Hy ℝ} {c : Hy ESU}

lemma strict_N : 1 ≺[faint] N := by rw [← scaleN.2.2]; exact scaleN.1.one_strict

lemma Space.scale (h : Space c R δ Q) (hp : Ev (0 < p)) (poly : p ≲[coarse] 1)
    (l : LitBand δ R p) : RakeScale p R := by
  unfold LitBand at l
  exact ⟨hp,h.posR,h.edge.mono Rays.Edge.top,by ugrow [h.small,l,strict_N],poly⟩

def Pads (m χ : Signal) :=
  Ev (∀ z, m z ≠ 0 → χ =ᶠ[𝓝 z] 1)

omit [Request] [Design] [Scene] in
lemma Pads.plug {m χ : Signal} (h : Pads m χ) (g : Signal) :
    Ev ((fun z => m z * (χ z * g z)) = m * g) := by
  filter_upwards [h] with _ h
  ext z
  by_cases e : m z = 0
  · simp [e]
  · simp [(h z e).eq_of_nhds]
structure Tint (c : Hy ESU) (R δ : Hy ℝ) (m : Signal) : Prop where
  pads : ∃ χ : Signal, Pigment faint c R 1 χ ∧ Pads m χ
  price (z : Hy ESU) : ‖m z‖ ≲[faint] 1
  film : Film R (1/δ^8) m
  coat {p : Hy ℝ} (l : LitBand δ R p) : Coat4 faint c R p m

variable {pay : Bool} {reg : Prop} {g : Signal}

lemma Here.windowed (h : Here c R g) : Windowed R c.1 g :=
  h.sub.mono fun h z nz => le_trans (le_max_left ..) (h z nz)

variable {ι : Type*} [Nonempty ι] [Fintype ι]

variable [Angular] [Stripe] [ZAPI]

lemma Tint.piece {m : Signal} (k : Tint c R δ m) (b : Space c R δ Q)
    (s : Stay p Q pay reg g) (l : LitBand δ R p) (lo : Ev (p ≤ Q)) :
    Piece4 faint c R tax p pay reg (m * thin p g) := by
  obtain ⟨_,cut,e⟩ := k.pads
  exact ((s.piece lo b.edge (b.high l) cut).coat (k.coat l)).congr (e.plug _)

def blend (m f : ι → ESU → ℂ) : ESU → ℂ :=
  fun z => ∑ i, m i z * f i z

def blendPost [RakePt] {p R u : ℝ} (m : ι → ESU → ℂ)
    (a : ι → Postcard p R u) : Postcard p R u :=
  fun t s j => ∑ i, pickup (m i) t s j * a i t s j
variable {m f : Hy (ι → ESU → ℂ)}

omit [Nonempty ι] in
lemma bill_dark (room : Room c R δ Q) (k : ∀ i, Tint c R δ (m i))
    (s : ∀ i, Stay p Q pay reg (f i)) (tp : Ev (0 < p))
    (high : pay → LitBand δ R p) (cheap : Ev (p ≤ Q) → ¬ LitBand δ R p) :
    Receipt c R p Q pay reg δ (zone c R) (blend m f) := by
  refine Receipt.by_family (fun i => (s i).discount room tp high cheap) fun z _ => ?_
  apply Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sum_le ..)))
  simp only [norm_mul]
  exact softer fun i => ((k i).price z).mul_left (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (Finset.single_le_sum (f := fun i => ‖f i z‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i))))

variable [RakeData] [Stage] [BaseAPI] [TimeAPI] [DemodAPI] [RakePositive]

lemma bill_mix (room : Room c R δ Q) (k : ∀ i, Tint c R δ (m i))
    (s : ∀ i, Stay p Q pay reg (f i)) (tp : Ev (0 < p)) (high : pay → LitBand δ R p)
    (gain : Ev (p ≤ Q) → LitBand δ R p →
      ∃ a : [UIdx] → ι → Postcard p R c.1,
        (∀ i, Speak p R c.1 1 (thin p (f i)) (a i)) ∧
        Air (blendPost m a) (√R * δ^4)) :
    Receipt c R p Q pay reg δ (zone c R) (blend m f) := by
  by_cases case : Ev (p ≤ Q) ∧ LitBand δ R p
  swap
  · exact bill_dark room k s tp high fun l h => case ⟨l,h⟩
  obtain ⟨lo,l⟩ := case
  obtain ⟨a,d,g⟩ := gain lo l
  let v : Signal := blend m (fun i => thin p (f i))
  have sp : Speak p R c.1 (1/δ^8 * 1) v (blendPost m a) :=
    Speak.sum _ _ fun i => (d i).mul (k i).film
  have pc : Piece4 faint c R tax p pay reg v :=
    Piece4.sum fun i _ => (k i).piece room.toSpace (s i) l lo
  refine receipt tp (room.high l) tp .rfl (.of_le (tp.mono le_of_lt) lo)
    ⟨pc.smoke ?_, room.pos, (sp.echo_iff pc.here.windowed ?_).mpr g⟩ ?_
  · have e : Ev (∀ i, Per (m i) ∧ Per (thin p (f i))) :=
      eventually_all.mpr fun i => (k i).film.per.and (s i).per_thin
    exact e.mono fun e z => Finset.sum_congr rfl fun i _ =>
      congrArg₂ (· * ·) ((e i).1 z) ((e i).2 z)
  · unfold LitBand at l
    ugrow [l,tp,room.posR,room.le]
  · intro z _
    exact .of_forall (by intro; simp [v,blend,thin, Finset.smul_sum,mul_left_comm])
/-- Version using a label computation on the raw payload, and
charging an unmasked combination on a sub-region. -/
lemma bill_sector [Kit] [AlphaAPI] {x : Hy RunField} (hx : Permit p Q x)
    (room : Room c R δ Q) {W : Region} (sub : ∀ z : Hy ESU, W z → zone c R z)
    (k : ∀ i, Tint c R δ (m i))
    (s : ∀ i, Stay p Q pay reg (f i))
    (high : pay → LitBand δ R p)
    (eq : ∀ z : Hy ESU, W z → Ev (blend m f z = g z))
    (a : [UIdx] → ι → Postcard p R c.1)
    (d : Ev (p ≤ Q) → RakeScale p R → ∀ i, Track p R c.1 (thin p (f i)) (a i))
    (gain : RakeScale p R → ∀ s (j : HLetter p R c.1),
      Major (postvol R c.1) fun t z =>
        ‖blendPost m a t s j‖ ≲[faint] (√R * δ^4) * z * ‖payload p R c.1 x t s j‖) :
    Receipt c R p Q pay reg δ W g := by
  refine ((bill_mix room k s hx.pos high ?_).restrict sub).cheaper fun z w =>
    .of_ev_eq ((eq z w).mono fun h => congrArg Norm.norm h.symm)
  intro lo l
  have sc := room.scale hx.pos hx.poly l
  exact ⟨a,fun i => (d lo sc i).voice, air_raw hx.toModest sc (gain sc)⟩

end
section
open ADS.Extensions

open _root_.Filter MeasureTheory
open Ultra Gauge Years RM Micro Leak Leak.Rays Front Action
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology

/-! ## Off both stripes

Here we have an ellipticity for the Z tests on the labels,
at cost the inverse stripe aperture. If there is angular width,
we get a discount off both stripes.

We prove this given a mask and lower bound; these geometric
conditions are bundled as `Off`. -/

variable [Request] [Design] [Scene]

/-- To localize Z. -/
structure Gate (c : Hy ESU) (R : Hy ℝ) (m : Signal) : Prop where
  here : Here c R m
  price (z : Hy ESU) : ‖m z‖ ≲[faint] 1
  pad : ∃ χ, Backdrop c R χ ∧ Pads m χ
  film (k : ZIdx) (i : Fin 4) : Film R R (fun z => m z * Z k z i)

variable {c : Hy ESU} {p R δ Q : Hy ℝ} {m g : Signal} {reg : Prop}

lemma Gate.echo [BaseAPI] [Stripe] [ZAPI] [RoughAPI]
    (h : Gate c R m) (e : Ev (Rays.Edge c R)) (r : reg)
    (s : Tone (N^20) 1 reg g) (per : Ev (Per g)) (k : ZIdx) :
    Echo faint (spur m (Z k) g) (√R * N^21) := by
  obtain ⟨χ,b,d⟩ := h.pad
  have pp : Ev (Per (fun z => χ z * g z)) :=
    filter_all _ => fun z => congrArg₂ (· * ·) ((¡b.per) z) ((¡per) z)
  have lo := (s.spot b.toPigment).der_echo e tax_width r pp k
  refine (lo.ldom ?_).trans (by ugrow [])
  intro z
  have eq : Ev (spur m (Z k) g z = m z * vfDer (Z k) (fun z => χ z * g z) z) := by
    filter_upwards [d] with _ d
    by_cases w : m z = 0
    · simp [w, spur]
    have loc : (fun z => χ z * g z) =ᶠ[𝓝 z] g :=
      (d z w).mono fun x h => by simp [h]
    exact congrArg _ (Finset.sum_congr rfl fun i _ =>
      congrArg _ (loc.frD ESU.frame i).eq_of_nhds.symm)
  refine (Budget.Bound.of_ev_eq (eq.mono fun h => congrArg Norm.norm h)).trans ?_
  simp only [norm_mul]
  exact (h.price z).mul_left .rfl
variable [RakeData] [Stage]

structure Escape (c : Hy ESU) (R δ : Hy ℝ) (m : Signal) : Prop where
  tint : Tint c R δ m
  exit {p : Hy ℝ} (sc : RakeScale p R) (s : Sense) (j : HLetter p R c.1) (t : Hy ℝ)
    (ht : Ev (t ∈ dTime R c.1)) (on : Ev (pickup m t s j ≠ 0)) :
    δ^8 * R * p ≲[faint] ∑ k, ‖spin (Z k) t s j‖
  pad : ∃ χ, Gate c R χ ∧ Pads m χ

structure Off (c : Hy ESU) (R δ : Hy ℝ) (W : Region) : Prop where
  sub (z : Hy ESU) : W z → zone c R z
  escape : ∃ m : Signal, Escape c R δ m ∧ (∀ z : Hy ESU, W z → Ev (m z = 1))

variable [Stripe] [BaseAPI] [TimeAPI] [RoughAPI] [ZAPI] [DemodAPI] [RakePositive]

lemma Gate.air {a : Post p R c.1} (room : Space c R δ Q) (l : LitBand δ R p)
    (h : Gate c R m) (r : reg) (s : Tone (N^20) 1 reg g) (per : Ev (Per g))
    (tr : Track p R c.1 g a) (k : ZIdx) :
    Air (pickup m * spin (Z k) * a) (√R * δ^12 * (R*p)) := by
  have supp : Windowed R c.1 (spur m (Z k) g) := by
    filter_upwards [h.here.windowed] with _ hh z nz
    exact hh z fun e => nz (by simp [e,spur])
  unfold LitBand at l
  have hp := tr.voice.scale.p_pos
  have gap : (R*p)^2 * √(R/p) ≲[faint] (√R * δ^12 * (R*p))^2 := by
    ugrow [l, room.le, room.posR, hp]
  exact ((tr.spur (h.film k)).echo_iff supp gap).mp
    ((h.echo room.edge r s per k).trans (by ugrow [room.small, l, tax_N]))

lemma Escape.air {a : Post p R c.1} (h : Escape c R δ m)
    (room : Space c R δ Q) (l : LitBand δ R p)
    (r : reg) (s : Tone (N^20) 1 reg g) (per : Ev (Per g)) (tr : Track p R c.1 g a) :
    Air (pickup m * a) (√R * δ^4) := by
  obtain ⟨χ,y,pad⟩ := h.pad
  refine (air_dom _ (y.air room l r s per tr) (A := 1/(δ^8*R*p)) ?_).trans (by ugrow [])
  intro i j t ht
  simp only [Pi.mul_apply, norm_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  by_cases e : Ev (pickup m t i j = 0)
  · have w : Ev (‖pickup m t i j‖ = 0) := e.mono (norm_eq_zero.mpr)
    ugrow [w]
  have nz := ev_not.mpr e
  have w : Ev (‖pickup χ t i j‖ = 1) :=
    filter_all _ => Eq.trans (congrArg Norm.norm ((¡pad) _ ¡nz).eq_of_nhds) norm_one
  have cheap : ‖pickup m t i j‖ ≲[faint] 1 := h.tint.price _
  ugrow [h.exit tr.voice.scale i j t ht nz, w, cheap, room.pos, room.posR, tr.voice.scale.p_pos]
lemma Crew.off {I : Type} [KitSym] [Kit] [Angular]
    {x : Hy RunField} {f : Hy (ESU → Arr I)} {a : Hy (FSym RawIx I)} {pay : Bool}
    (k : Crew p Q x f a pay) (hx : Permit p Q x)
    {W : Region} (e : Off c R δ W)
    (room : Room c R δ Q) (high : pay → LitBand δ R p) (r : Fine Q x) (i : I) :
    Receipt c R p Q pay (Fine Q x) δ W (rowOf f i) := by
  obtain ⟨m,h,hm⟩ := e.escape
  refine ((bill_mix room (fun (_ : Unit) => h.tint) (fun _ => k.stay i) hx.pos high ?_).restrict
    e.sub).cheaper fun z w => .of_ev_eq ?_
  · intro lo l
    have tr := k.track lo (room.scale hx.pos hx.poly l) i c.1
    refine ⟨_, fun _ => tr.voice, ?_⟩
    unfold blendPost
    simp only [Fintype.sum_unique]
    exact h.air room.toSpace l r ((k.stay i).tone lo) (k.stay i).per_thin tr
  · filter_upwards [hm z w] with _ k
    simp [blend,k]

end

open Filter MeasureTheory
open Ultra Gauge Years RM Micro Leak Leak.Rays Front Action
open scoped Matrix Matrix.Norms.Elementwise ContDiff

/-! ## Paying out the receipts

A `Fare` or `Taxi` goes directly into cubic or pair estimates, in
the normalization there. -/

variable [Request] [Design] [Scene]

def Fare (c : Hy ESU) (R Q : Hy ℝ) (x : Hy RunField) (d : Hy ℝ) (W : Region) (f : Bill) :=
  Note c R tax false (Fine Q x) d W (fun z => (√Q)⁻¹ * f z)

def Taxi (c : Hy ESU) (R Q : Hy ℝ) (x : Hy RunField) (d : Hy ℝ) (W : Region) (f : Bill) :=
  Note c R tax true (Fine Q x) d W (fun z => R * f z)

variable {c : Hy ESU} {R Q p δ a b d : Hy ℝ} {x y z : Hy RunField} {U V W : Region} {f g h : Bill}

lemma Fare.add (m : Fare c R Q x d W f) (n : Fare c R Q x d W g) :
    Fare c R Q x d W (fun z => f z + g z) := by
  unfold Fare; simp only [mul_add]; exact Note.add m n

lemma Fare.cheaper (m : Fare c R Q x d W f) (k : ∀ z : Hy ESU, W z → g z ≲[faint] f z) :
    Fare c R Q x d W g :=
  Note.cheaper m (fun z w => .mul .rfl (k z w))

lemma Fare.restrict (m : Fare c R Q x d W f) (sub : ∀ z : Hy ESU, V z → W z) :
    Fare c R Q x d V f :=
  Note.shrink m sub
section
variable [Angular]

lemma Taxi.pair (m : Taxi c R Q x a U f) (n : Fare c R Q y b V g)
    (s : Space c R δ Q) (r : Fine Q x ∨ Fine Q y)
    (ha : a ≲[faint] 1) (hb : b ≲[faint] 1) :
    Major cylVol (fun w t =>
      U w → V w → f w * g w ≲[faint] √(Q/R) * N^21 * a*b*t) := by
  majorize [Note.pair s.edge m n r tax_pos tax_min ha hb] with w t i u v
  have j := i u v
  unfold tax at j
  ugrow [j,s.posQ,s.posR]

lemma Taxi.triple (m : Taxi c R Q x a U f) (n : Fare c R Q y b V g) (l : Fare c R Q z d W h)
    (s : Space c R δ Q) (r : Fine Q x ∨ Fine Q y ∨ Fine Q z)
    (ha : a ≲[faint] 1) (hb : b ≲[faint] 1) (hd : d ≲[faint] 1) :
    Major cylVol (fun w t =>
      U w → V w → W w → f w * g w * h w ≲[faint] Q * N^21 * a*b*d*t^2) := by
  majorize [Note.triple s.edge m n l r tax_pos tax_min ha hb hd] with w t i u v e
  have j := i u v e
  unfold tax at j
  ugrow [j,s.posQ,s.posR]
end
variable {I : Type} [Fintype I] {G : Hy (ESU → Arr I)}

lemma Receipt.fare {t : Signal} (r : Receipt c R p Q false (Fine Q x) d W t) :
    Fare c R Q x d W (fun z => ‖t z‖) := r

lemma Receipt.taxi {t : Signal} (r : Receipt c R p Q true (Fine Q x) d W t)
    (hp : Ev (0 < p)) (le : ∀ z : Hy ESU, W z → p * f z ≲[faint] ‖t z‖) :
    Taxi c R Q x d W f :=
  Note.cheaper r (fun z w => by simp only [due, ↓reduceIte]; ugrow [le z w,hp])

lemma Receipt.vector {pay : Bool}
    (r : ∀ i, Receipt c R p Q pay (Fine Q x) d W (rowOf G i)) :
    Note c R tax pay (Fine Q x) d W (fun z => due pay R p Q * ‖G z‖) :=
  (Receipt.invoice r).cheaper fun z _ => .mul .rfl <| price_pi fun i =>
    .of_le (.of_forall (norm_nonneg _)) (.of_forall
      (Finset.single_le_sum (f := fun j => ‖G z j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)))

lemma Receipt.vector_fare
    (r : ∀ i, Receipt c R p Q false (Fine Q x) d W (rowOf G i)) :
    Fare c R Q x d W (fun z => ‖G z‖) :=
  Receipt.vector r
lemma Receipt.cable [Kit] [RawKit] (hp : Ev (0 < p))
    (r : ∀ i, Receipt c R p Q true (Fine Q x) d W (rowOf (cordUp p x) i)) :
    Taxi c R Q x d W (fun z => ‖cord p x z‖) :=
  (Receipt.vector r).cheaper fun _ _ => by
    simp only [due, cordUp, ↓reduceIte, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    ugrow [hp]

abbrev load [Moment] [KitPt] [RawKit] (p : ℝ) (x : RunField) : ESU → ℝ :=
  fieldMag p (band p x)

omit [Scene] in
lemma load_eq [Moment] [KitPt] [RawKit] {p : ℝ} (hp : 0 ≤ p) (x : RunField) (z : ESU) :
    load p x z = ‖shape p x z‖ + ‖coat p x z‖ + ‖cordUp p x z‖ := by
  simp only [cordUp, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hp]
  rfl

lemma Receipt.load [Kit] [RawKit] (hp : Ev (0 < p))
    (r : ∀ i, Receipt c R p Q false (Fine Q x) d W (rowOf (shape p x) i))
    (s : ∀ i, Receipt c R p Q false (Fine Q x) d W (rowOf (coat p x) i))
    (t : ∀ i, Receipt c R p Q false (Fine Q x) d W (rowOf (cordUp p x) i)) :
    Fare c R Q x d W (load p x) :=
  (((Receipt.vector_fare r).add (Receipt.vector_fare s)).add (Receipt.vector_fare t)).cheaper
    fun _ _ => .of_ev_eq (hp.mono fun h => load_eq h.le _ _)
variable [KitSym] [RakeData] [Stage]

namespace Manifest

variable [Kit] [RawKit] [Angular] [Stripe] [ZAPI]

lemma fare (h : Manifest p Q x) (b : Room c R δ Q) :
    Fare c R Q x 1 (zone c R) (load p x) :=
  Receipt.load h.pos (fun i => (h.state.stay i).cash h.pos b)
    (fun i => (h.phase.stay i).cash h.pos b) (fun i => ((h.conn false).stay i).cash h.pos b)

lemma taxi (h : Manifest p Q x) (b : Room c R δ Q) :
    Taxi c R Q x 1 (zone c R) (fun z => ‖cord p x z‖) :=
  Receipt.cable h.pos (fun i => ((h.conn true).stay i).cash h.pos b)

variable [BaseAPI] [TimeAPI] [RoughAPI] [DemodAPI] [RakePositive]

lemma off_fare (h : Manifest p Q x) (b : Room c R δ Q) (e : Off c R δ W)
    (r : Fine Q x) :
    Fare c R Q x δ W (load p x) :=
  Receipt.load h.pos (h.state.off h.toPermit e b (by simp) r)
    (h.phase.off h.toPermit e b (by simp) r)
    ((h.conn false).off h.toPermit e b (by simp) r)

lemma off_taxi (h : Manifest p Q x) (b : Room c R δ Q) (e : Off c R δ W)
    (hi : LitBand δ R p) (r : Fine Q x) :
    Taxi c R Q x δ W (fun z => ‖cord p x z‖) :=
  Receipt.cable h.pos ((h.conn true).off h.toPermit e b (fun _ => hi) r)

end Manifest
/-! ### Global bounds -/

omit [KitSym] [Stage] [RakeData] in
lemma echo_row (h : ∀ i, Echo faint (rowOf G i) a) :
    G ≲g[faint,L2 cylVol] a :=
  gbound_major_two.mpr ((Major.all (fun i => (h i).major)).mono fun _ _ k => price_pi k)

namespace Crew

variable {pay : Bool} {s : Hy (FSym RawIx I)}

lemma price (h : Crew p Q x G s pay) : G ≲g[faint,L2 cylVol] √p :=
  echo_row fun i => (h.stay i).price

lemma breach (h : Crew p Q x G s pay) (k : Ev (Q < p)) : G ≲g[faint,L2 cylVol] 1 :=
  echo_row fun i => (h.stay i).breach k

lemma echo (h : Crew p Q x G s pay) (k : Ev (1 ≤ Q)) : G ≲g[faint,L2 cylVol] √Q :=
  echo_row fun i => (h.stay i).echo k

lemma meas (h : Crew p Q x G s pay) : Ev (AEStronglyMeasurable G cylVol) :=
  (eventually_all.mpr fun i => (h.stay i).meas).mono fun _ e =>
    (AEMeasurable.of_eval fun i => (e i).aemeasurable).aestronglyMeasurable

end Crew

lemma Manifest.cord_price [Kit] [RawKit] (h : Manifest p Q x) :
    cord p x ≲g[faint,L2 cylVol] 1 := by
  majorize₂ [(h.conn true).price] with z _ k
  simp only [cordUp, Pi.smul_apply, norm_smul, Real.norm_eq_abs] at k
  ugrow [k,h.lower]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge
