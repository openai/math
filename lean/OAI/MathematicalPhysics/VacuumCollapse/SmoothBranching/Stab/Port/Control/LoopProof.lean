module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Loop
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Proof for the smooth feedback loop

We prove the loop criterion of `Loop`. See Hk4 with [V] I5.

1. Bootstrapping beyond low control to all orders with budget losses.
2. Solving at fixed ordinary parameters with low estimates. Eliminate
   all unknowns apart from averaged readings and state. Do this by
   Picard, using the same bootstrap for smoothness.
3. Close the remaining finite system using the ideal scalar criterion
   to prove a priori bounds.

The proof uses the narrow-gain regime with small self bias. We work
directly on smooth profiles (no Banach space completions). The
point is to use only **weak** emitted-density estimates and time-locality
till we already know that the inputs are controlled. In particular
devices are allowed to lose derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open Ultra MeasureTheory Set
open scoped ContDiff FastInstances

variable {b : Budget}
variable {I J : Type}
variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

open Loop

@[expose] public section

/-! ## Tameness tools -/

private lemma bmul {x y : Hy ℝ} (hx : x ≲[b] 1) (hy : y ≲[b] 1) :
    x*y ≲[b] 1 :=
  (hx.mul hy).trans (.of_ev_eq (.of_forall (one_mul _)))

private lemma bone : 1*1 ≲[b] 1 := bmul .rfl .rfl

private lemma bconst (x : ℝ) : x ≲[b] 1 := b.bound_one.mpr (b.const x)

lemma unifBound {p : Hy (I → Prop)} (f : Hy (I → ℝ))
    (h : ∀ i : Hy I, Ev (p i) → f i ≲[b] 1) :
    ∃ A : Hy ℝ, A ≲[b] 1 ∧ Ev (0 < A) ∧ Ev (∀ i, p i → f i ≤ A) := by
  cases isEmpty_or_nonempty I
  · exact ⟨1, .rfl, .of_forall one_pos, .of_forall fun i => isEmptyElim i⟩
  obtain ⟨A, ha, hp, h⟩ := b.uniform p f (fun _ => 1) h
  refine ⟨A, b.bound_one.mpr ha, hp, h.mono fun h i hi => (le_abs_self _).trans ?_⟩
  simpa only [abs_one, mul_one] using h i hi

private lemma allJet (k : ℕ) {f : Hy (X → Y)} (d : Ev (ContDiff ℝ ∞ f))
    {x : Hy X} {A : Hy ℝ} (a : A ≲[b] 1) (h : Ev (jnorm k f x ≤ A)) :
    JetAt b k 1 f x :=
  ⟨d.mono fun d => d.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top),
    .trans (.of_le (.of_forall (jnorm_nonneg ..)) h) a⟩

namespace Tame
variable {f g : Hy (X → Y)}

lemma of_eq (hf : Tame b f) (e : Ev (g = f)) : Tame b g :=
  ⟨(hf.cd.and e).mono fun ⟨d, h⟩ => h.symm ▸ d,
    fun x => (hf.jets x).congr (e.mono fun h => h.eventuallyEq)⟩

lemma zero : Tame b (fun _ : X => (0 : Y)) :=
  ⟨.of_forall contDiff_const, fun _ => .zero⟩

lemma add (hf : Tame b f) (hg : Tame b g) : Tame b (f + g) :=
  ⟨(hf.cd.and hg.cd).mono fun ⟨h, h'⟩ => h.add h', fun x => (hf.jets x).add (hg.jets x)⟩

lemma sub (hf : Tame b f) (hg : Tame b g) : Tame b (f - g) :=
  ⟨(hf.cd.and hg.cd).mono fun ⟨h, h'⟩ => h.sub h', fun x => (hf.jets x).sub (hg.jets x)⟩

lemma map (hf : Tame b f) (L : Y →L[ℝ] Z) : Tame b (fun x => L (f x)) :=
  ⟨hf.cd.mono fun h => L.contDiff.comp h, fun x => (hf.jets x).map L⟩

lemma scale (hf : Tame b f) {c : Hy ℝ} (hc : c ≲[b] 1) : Tame b (c • f) :=
  ⟨hf.cd.mono fun h => h.const_smul c, fun x => ((hf.jets x).const_smul hc).mono bone⟩

lemma cscale {v : Hy (X → ℂ)} (hv : Tame b v) {c : Hy ℂ} (hc : ‖c‖ ≲[b] 1) :
    Tame b (c • v) :=
  ⟨hv.cd.mono fun h => h.const_smul c, fun x =>
    ((AllJetAt.const hc).mul (hv.jets x)).mono bone⟩

/-- Composing on jets: a constant translation in the argument needn't be bounded. -/
lemma eval (hf : Tame b f) {g : Hy (Z → X)} {x : Hy Z} (c : Hy X)
    (hg : AllJetAt b 1 (fun z => g z - c) x) :
    AllJetAt b 1 (fun z => f (g z)) x :=
  (hf.jets _).comp_centered (f := g) ((hg.sub (AllJetAt.const hg.val)).congr
    (.of_forall (.of_forall fun _ => (sub_sub_sub_cancel_right ..).symm)))

private lemma grid {p : Hy (I → Prop)} (v : Hy (I → X → Y))
    (h : ∀ i : Hy I, Ev (p i) → Tame b (v i)) (k : ℕ) :
    ∃ A : Hy ℝ, A ≲[b] 1 ∧ Ev (0 < A) ∧ Ev (∀ i, p i →
      ContDiff ℝ ∞ (v i) ∧ ∀ x, jnorm k (v i) x ≤ A) := by
  obtain ⟨A, a, hp, hb⟩ := unifBound (p := fun w : I × X => p w.1)
    (fun w => jnorm k (v w.1) w.2) (fun w hw => ((h _ hw).jets _ k).bound)
  refine ⟨A, a, hp, ev_forall.mpr fun i => ev_imp.mpr fun hi => (h i hi).cd.and ?_⟩
  exact (hi.and hb).mono fun ⟨hi, b⟩ x => b (i, x) hi

lemma cap (hf : Tame b f) (k : ℕ) :
    ∃ A : Hy ℝ, A ≲[b] 1 ∧ Ev (0 < A) ∧ Ev (∀ x, jnorm k f x ≤ A) := by
  obtain ⟨A, a, p, h⟩ := unifBound (p := fun _ => True) (jnorm k f) fun x _ => (hf.jets x k).bound
  exact ⟨A, a, p, h.mono fun h x => h x trivial⟩

section
variable {v : Hy (X → ℂ)}

lemma flat (h : Tame b v) (k : ℕ) :
    ∃ A : Hy ℝ, A ≲[b] 1 ∧ Ev (Flat k v A) := by
  obtain ⟨A, a, -, hv⟩ := h.cap k
  exact ⟨A, a, (h.cd.and hv).mono fun ⟨d, h⟩ => ⟨d, h⟩⟩

lemma of_flat (h : ∀ k, ∃ A : Hy ℝ, A ≲[b] 1 ∧ Ev (Flat k v A)) :
    Tame b v := by
  have d : Ev (ContDiff ℝ ∞ v) := by
    obtain ⟨_, _, hv⟩ := h 0
    exact hv.mono fun h => h.cd
  refine ⟨d, fun x k => ?_⟩
  obtain ⟨A, a, hv⟩ := h k
  exact allJet k d a (hv.mono fun h => h.bound x)

lemma sum {s : Hy (Finset I)} (hs : Nat.cast s.card ≲[b] 1)
    {v : Hy (I → X → ℂ)} (h : ∀ i : Hy I, Ev (i ∈ s) → Tame b (v i)) :
    Tame b (∑ i ∈ s, v i) := by
  refine of_flat fun k => ?_
  obtain ⟨A, a, -, hv⟩ := grid _ h k
  exact ⟨_, bmul hs a, hv.mono fun g => Flat.sum_card fun i hi => ⟨(g i hi).1, (g i hi).2⟩⟩

lemma std {v : X → ℂ} (h : SmoothB v) : Tame b (fun x => v x) := by
  refine of_flat fun k => ?_
  obtain ⟨A, hA⟩ := h.flat k
  exact ⟨_, bconst A, .of_forall hA⟩

end
end Tame

namespace Loop

variable {y : Hy Strip}

def Mild (b : Budget) (y : Hy Strip) : Prop :=
  ∃ A : Hy ℝ, A ≲[b] 1 ∧ Ev (Soft y A)

lemma mild_of_tame (hy : Tame b y) : Mild b y := by
  obtain ⟨A, a, h⟩ := hy.flat 3
  exact ⟨A, a, h.mono fun h => h.soft⟩

lemma Mild.cd (hy : Mild b y) : Ev (ContDiff ℝ ∞ y) := by
  obtain ⟨_, _, h⟩ := hy
  exact h.mono fun h => h.cd

lemma diff_jet (x : Hy X) : AllJetAt b 1 (fun z => z - x) x := by
  have h : ‖-x+x‖ ≲[b] 1 :=
    .trans (.of_ev_eq (.of_forall (show ‖-x+x‖ = 0 from by rw [neg_add_cancel, norm_zero])))
      (bconst 0)
  exact ((AllJetAt.id h).comp_add_left (-x)).congr
    (.of_forall (.of_forall fun _ => sub_eq_neg_add ..))

private lemma retime {f : Hy (Desk → ℝ)} (hf : Tame b f) {c : Hy ℝ} (hc : c ≲[b] 1) :
    Tame b (fun l : Desk => f (c*l.1, l.2)) := by
  refine ⟨hf.cd.mono fun d => d.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd),
    fun x => ?_⟩
  have h := diff_jet (b := b) x
  exact hf.eval (c*x.1, x.2) ((((h.fst.const_smul hc).mono bone).prodMk h.snd).congr
    (.of_forall (.of_forall fun l => Prod.ext (mul_sub c l.1 x.1).symm rfl)))

variable {u : Hy Jack}

namespace Jack.Tamed
variable (h : Jack.Tamed b u)
include h

private lemma width : u.δ ≲[b] 1 :=
  .of_le (h.ready.mono fun ⟨_, h⟩ => h.pos.le) (h.ready.mono fun ⟨_, h⟩ => h.width)

lemma emission_real {f : Hy (Desk → ℝ)} (hf : Tame b f) :
    Tame b (u.emitReal f) := by
  have hc : u.h ^ 4 ≲[b] 1 :=
    (h.strength.pow 4).trans (bconst _)
  refine ((retime ((h.device (retime hf h.width)).scale hc) h.inv).scale h.inv).of_eq
    (.of_forall (funext fun l => ?_))
  rw [emitReal, div_eq_inv_mul, div_eq_inv_mul]
  rfl

lemma emission (hy : Tame b y) : Tame b (u.emit y) := by
  refine (((h.emission_real (hy.map Complex.reCLM)).map Complex.ofRealCLM).add
    (((h.emission_real (hy.map Complex.imCLM)).map Complex.ofRealCLM).cscale
      (bconst ‖Complex.I‖))).of_eq (.of_forall (funext fun l => ?_))
  rw [emit, Complex.mk_eq_add_mul_I, mul_comm]
  rfl

/-- Fixed cutoffs: any order using low inputs only. -/
lemma bulk {S : Hy Cross} (hy : Mild b y) (hs : Tame b S) (T : Hy (Set ℝ)) :
    Tame b (u.part T S y) := by
  obtain ⟨_, a, m⟩ := hy
  refine Tame.of_flat fun k => ?_
  obtain ⟨_, c, g⟩ := hs.flat (3+k)
  refine ⟨_, (bmul (bmul h.gain.abs a) c).add
    (bmul (bmul (bmul ((bconst 8).add h.gain.abs) (bconst 1)) a) c), ?_⟩
  filter_upwards [h.ready, m, g] with i ⟨_, r⟩ hy hs
  exact r.flat_part T hy hs (u.peak_soft hy)

lemma blurred {S : Hy Cross} (hy : Mild b y) (hs : Tame b S) (T : Hy (Set ℝ)) :
    Tame b (u.blur T S y) := by
  obtain ⟨_, a, m⟩ := hy
  refine Tame.of_flat fun k => ?_
  obtain ⟨_, c, g⟩ := hs.flat (3+k)
  refine ⟨_, bmul (bmul (bmul ((bconst 8).add h.gain.abs) (bconst 1)) a) c, ?_⟩
  filter_upwards [h.ready, m, g] with i ⟨_, r⟩ hy hs
  exact r.flat_blur T hy hs

end Jack.Tamed

/-! ## The short remainder -/

private lemma jet_block [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] {Q : Set Y}
    {f : Hy (X → Y → ℂ)} {x : Hy X} (hQ : IsCompact Q)
    (h : ∀ y : Hy Y, Ev (y ∈ Q) → AllJetAt b 1 (Function.uncurry f) (x, y)) :
    AllJetAt b 1 (fun z => ∫ y in Q, f z y ∂μ) x :=
  (AllJetAt.setIntegral_compact (K := Q) (.of_forall fun {_} => hQ) h).mono (bconst _)

private lemma tame_chord {S : Hy Cross} {Z : Hy Strip} {d : Hy ℝ}
    (hs : Tame b S) (hz : Tame b Z) (s : Ev (Source Z d)) :
    Tame b (fun x : Desk × ℝ => chord (fun p => S (x.1, p)) Z x.2) := by
  refine ⟨(s.and hs.cd).mono fun ⟨s, d⟩ => s.cd_chord d, fun x => ?_⟩
  have j : AllJetAt b 1 (fun z : Desk × ℝ =>
      ∫ w in disk, S (z.1, (z.2, w))*Z (z.2, w)) x := by
    refine jet_block disk_compact fun w _ => ?_
    have h := diff_jet (b := b) (X := (Desk × ℝ) × V 2) (x, w)
    have g := h.fst.snd.prodMk h.snd
    have j₁ : AllJetAt b 1 (fun z => S (z.1.1, (z.1.2, z.2))) (x, w) :=
      hs.eval (x.1, (x.2, w)) (h.fst.fst.prodMk g)
    have j₂ : AllJetAt b 1 (fun z => Z (z.1.2, z.2)) (x, w) :=
      hz.eval (x.2, w) g
    exact (j₁.mul j₂).mono bone
  exact j.congr (s.mono fun h => .of_forall fun z => h.chord_disk _ _)

namespace Jack.Tamed

private lemma slope_zero (h : Jack.Tamed b u) (hy : Tame b y) (x : Hy Desk) :
    AllJetAt b 1 (u.slope x.1 0 y) x := by
  have s : Ev (Source (u.emit y) u.δ) :=
    (h.ready.and hy.cd).mono fun ⟨⟨_, r⟩, d⟩ => r.source d
  have tc := tame_chord h.S (h.emission hy) s
  refine jet_block isCompact_Icc fun s hs => ?_
  have bs : ‖s‖ ≲[b] 1 := by
    refine .of_le (.of_forall (norm_nonneg _)) (hs.mono fun h => ?_)
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have j := diff_jet (b := b) (X := Desk × ℝ) (x, s)
  have js : AllJetAt b 1 (fun z => z.2) (x, s) :=
    (j.snd.add (AllJetAt.const bs)).congr
      (.of_forall (.of_forall fun z => (sub_add_cancel z.2 s).symm))
  have m := (j.fst.fst.mul js).mono bone
  have hj : AllJetAt b 1 (fun z : Desk × ℝ =>
      chord (fun p => u.S (z.1, p)) (u.emit y) ((z.1.1-x.1)*z.2+x.1)) (x, s) := by
    refine tc.eval (g := fun z => (z.1, (z.1.1-x.1)*z.2+x.1)) (x, x.1)
      ((j.fst.prodMk m).congr (.of_forall (.of_forall fun z => ?_)))
    exact Prod.ext rfl (add_sub_cancel_right ((z.1.1-x.1)*z.2) x.1)
  exact hj.congr (.of_forall (.of_forall fun z => by
    simp only [Function.uncurry, pow_zero, one_smul]))

/-- Moving cutoff preserves full control. -/
lemma echoed (h : Jack.Tamed b u) (hy : Tame b y) : Tame b (u.echo y) := by
  have d := h.ready.and hy.cd
  refine ⟨d.mono (fun ⟨⟨_, r⟩, d⟩ => r.cd_echo d), fun x => ?_⟩
  have ta := h.bulk (mild_of_tame hy) h.S (Iio x.1)
  have js := ((diff_jet x).fst.smul (h.slope_zero hy x)).mono bone
  refine ((ta.jets x).add js).congr (d.mono fun ⟨⟨_, r⟩, d⟩ => ?_)
  refine .of_forall fun l => ?_
  rw [u.echo_eq x.1, r.short_eq d, Pi.add_apply, factor, pow_one]
  rfl

private lemma tame_short (h : Jack.Tamed b u) (hy : Tame b y) (a : Hy ℝ) :
    Tame b (u.short a y) :=
  (h.echoed hy).sub (h.bulk (mild_of_tame hy) h.S (Iio a))

end Jack.Tamed

/-! ## Bootstrap

Suppose each y in a class is controlled at low order, and given,
modulo tame terms, by echo of another member of the class. Then each
is tame. We prove successively that at any given time each is tame
modulo a first order term, then modulo a second order term, etc.
-/

namespace Jack

private def Stage (b : Budget) (a : Hy ℝ) (k : ℕ) (y : Hy Strip) : Prop :=
  ∃ v w : Hy Strip, Tame b v ∧ Ev (ContDiff ℝ ∞ w) ∧ Ev (y = v + factor a k w)

private lemma stage_zero (hy : Mild b y) (a : Hy ℝ) : Stage b a 0 y :=
  ⟨0, y, Tame.zero, hy.cd, .of_forall (by intro; rw [factor_zero, zero_add])⟩

private lemma finish (hy : Mild b y) (s : ∀ a k, Stage b a k y) : Tame b y := by
  refine ⟨hy.cd, fun x k => ?_⟩
  obtain ⟨v, w, t, d, e⟩ := s x.1 (k+1)
  refine allJet k hy.cd (t.jets x k).bound ?_
  filter_upwards [t.cd, d, e] with i dv dw e
  rw [e]
  exact factor_bound dv dw x k

private lemma step (h : Jack.Tamed b u) {z v : Hy Strip} (hz : Mild b z)
    (tv : Tame b v) (e : Ev (y = v + u.echo z))
    {a : Hy ℝ} {k : ℕ} (s : Stage b a k z) :
    Stage b a (k+1) y := by
  obtain ⟨h₀, w, t, d, hs⟩ := s
  refine ⟨_, u.slope a k w,
    tv.add ((h.bulk hz h.S (Iio a)).add (h.tame_short t a)),
    (h.ready.and d).mono (fun ⟨⟨_, r⟩, d⟩ => r.cd_slope d _ _), ?_⟩
  filter_upwards [h.ready, e, t.cd, d, hs] with i ⟨_, r⟩ e dt dw hs
  rw [e, u.echo_eq a, hs, r.short_add dt (cd_factor dw ..),
    r.short_factor dw, add_assoc, add_assoc]

lemma Tamed.boot (h : Jack.Tamed b u) (run : I → Hy Strip)
    (m : ∀ i, Mild b (run i))
    (s : ∀ i, ∃ j, ∃ v : Hy Strip, Tame b v ∧ Ev (run i = v + u.echo (run j))) (i : I) :
    Tame b (run i) := by
  refine finish (m i) fun a k => ?_
  induction k generalizing i with
  | zero => exact stage_zero (m i) _
  | succ k ih =>
    obtain ⟨j, v, t, e⟩ := s i
    exact step h (m j) t e (ih j)

lemma Tamed.bootstrap (h : Jack.Tamed b u) (m : Mild b y)
    {v : Hy Strip} (t : Tame b v) (e : Ev (y = v + u.echo y)) :
    Tame b y :=
  h.boot (fun _ : Unit => y) (fun _ => m) (fun _ => ⟨(), v, t, e⟩) ()

/-! ## A standard jack is tame -/

private lemma resize {L : Device} {r C : ℝ} (nice : L.Nice r) {m k : ℕ}
    (cost : ∀ y : Desk → ℝ, ContDiff ℝ ∞ y →
      (∀ x, jnorm m y x ≤ 1) → ∀ x, jnorm k (L y) x ≤ C)
    {A : ℝ} (ha : 0 < A) {f : Desk → ℝ} (d : ContDiff ℝ ∞ f)
    (hf : ∀ x, jnorm m f x ≤ A) (x : Desk) :
    jnorm k (L f) x ≤ A*C := by
  have h : ∀ x, jnorm m (A⁻¹ • f) x ≤ 1 := by
    intro x
    rw [jnorm_const_smul _ (d.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      norm_inv, Real.norm_of_nonneg ha.le, inv_mul_le_iff₀ ha, mul_one]
    exact hf x
  have g := cost (A⁻¹ • f) (d.const_smul A⁻¹) h x
  rwa [nice.smul d,
    jnorm_const_smul _ ((nice.cd d).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
    norm_inv, Real.norm_of_nonneg ha.le, inv_mul_le_iff₀ ha] at g

lemma Ready.std {u : Jack} {M : ℝ} (h : u.Ready M 1) :
    Jack.Tamed b (fun {_} => u) := by
  refine ⟨.of_forall ⟨_, h⟩, bconst _, bconst _, bconst _,
    Tame.std h.regular.toSmoothB, ?_⟩
  intro f t
  have d : Ev (ContDiff ℝ ∞ (u.L f)) := t.cd.mono fun d => h.nice.cd d
  refine ⟨d, fun x k => ?_⟩
  obtain ⟨m, C, c⟩ := h.nice.cost k
  obtain ⟨A, a, p, g⟩ := t.cap m
  refine allJet k d (bmul a (bconst C)) ?_
  filter_upwards [p, t.cd, g] with i p d g
  exact resize h.nice c p d g x

/-- High bootstrap for one jack in isolation. -/
lemma Tamed.solve {B : Hy ℝ} (tu : Jack.Tamed b u)
    (g : Ev (u.Good B)) (c : B ≲[b] 1)
    {f : Hy Strip} (hf : Ev (SmoothB f)) (tf : Tame b f) :
    ∃ y : Hy Strip, Ev (u.Plays f y) ∧ Tame b y ∧ Tame b (u.emit y) := by
  obtain ⟨A, a, h⟩ := mild_of_tame tf
  have ex : Ev (∃ y, u.Plays f y ∧ Low y (B*A)) := by
    filter_upwards [g, hf, h] with i g d h
    exact g _ _ d h.low
  obtain ⟨y, p⟩ := ev_exists.mp ex
  have m : Mild b y := ⟨_, bmul c a, p.mono fun ⟨p, h⟩ => ⟨p.cd, h⟩⟩
  have t := tu.bootstrap m tf (p.left.mono fun p => p.eqn)
  exact ⟨y, p.left, t, tu.emission t⟩

end Jack

private lemma tame_sum {s : Finset J} {v : Hy (J → Strip)}
    (h : ∀ j ∈ s, Tame b (v j)) :
    Tame b (∑ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Tame.zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

namespace Board
variable [Fintype J]
variable {a : Hy (Board I J)} {B : Hy ℝ} {f : Hy (I → Strip)} {r : Hy (J → ℂ)}

private lemma tame_bound (tf : ∀ i : Hy I, Ev (i ∈ a.active) → Tame b (f i))
    (tr : ‖r‖ ≲[b] 1) :
    ∃ A : Hy ℝ, A ≲[b] 1 ∧ Ev (a.Bound f r A) := by
  obtain ⟨A, c, p, h⟩ := Tame.grid _ tf 3
  refine ⟨_, c.add tr, ?_⟩
  filter_upwards [p, h] with n p h
  refine ⟨fun i hi => ?_, le_add_of_nonneg_left p.le⟩
  have g : Flat 3 (f i) A := ⟨(h i hi).1, (h i hi).2⟩
  exact g.soft.low.mono (le_add_of_nonneg_right (norm_nonneg _))

/-- High bootstrap for a board. -/
lemma Tamed.solve (ta : Board.Tamed b a)
    (g : Ev (∃ η, a.Good B η))
    (c : B ≲[b] 1)
    {f : Hy (I → Strip)} (hf : Ev (a.Data f))
    (tf : ∀ i : Hy I, Ev (i ∈ a.active) → Tame b (f i))
    {r : Hy (J → ℂ)} (tr : ‖r‖ ≲[b] 1) :
    ∃ (y : Hy (I → Strip)) (q : Hy (J → ℂ)),
      Ev (a.Plays f r y q) ∧ ‖q‖ ≲[b] 1 ∧
      ∀ i : Hy I, Ev (i ∈ a.active) → Tame b (y i) ∧ Tame b (a.emits y i) := by
  obtain ⟨A, d, h⟩ := tame_bound tf tr
  have ex : Ev (∃ y q, a.Plays f r y q) :=
    (g.and hf).mono fun ⟨⟨_, g⟩, d⟩ => g.solve _ _ d
  obtain ⟨y, ey⟩ := ev_exists.mp ex
  obtain ⟨q, p⟩ := ev_exists.mp ey
  have ba : Ev (a.Bound y q (B*A)) := by
    filter_upwards [g, p, hf, h] with n ⟨_, g⟩ p d h
    exact g.cost p d h
  have cq : ‖q‖ ≲[b] 1 :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (ba.mono fun h => h.2)) (bmul c d)
  have m (i : Hy I) (hi : Ev (i ∈ a.active)) : Mild b (y i) := by
    refine ⟨_, bmul c d, ?_⟩
    filter_upwards [p, ba, hi] with n p b h
    exact ⟨p.cd i h, b.1 i h⟩
  refine ⟨y, q, p, cq, fun i hi => ?_⟩
  have tu := ta.jack i hi
  suffices t : Tame b (y i) from ⟨t, tu.emission t⟩
  have tc : Tame b (∑ j, q j • a.C i j) :=
    tame_sum fun j _ => (ta.C i hi j).cscale
      (.trans (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (norm_le_pi_norm q j))) cq)
  have tk : Tame b (∑ k ∈ a.active, sent (a.K i k) (a.emits y k)) :=
    Tame.sum ta.card fun k hk =>
      (ta.jack k hk).bulk (m k hk) (ta.K i k hi hk) univ
  exact tu.bootstrap (m i hi) (((tf i hi).add tc).add tk)
    ((p.and hi).mono fun ⟨p, hi⟩ => p.loop i hi)

end Board

end Loop

end

namespace Loop
open Filter Topology

/-! ## Picard with smooth limit, via bootstrap

Eliminate all unknowns apart from averaged readings and finite state, by
a contraction in a reweighted low norm. It's only the peak of the scalar
eye response that is needed in addition to the angular low norm; no
weighting in time is necessary here because the duty is so narrow and
the scalar self bias is small.
-/

def limit (v : Hy Strip) : Strip := fun l => limUnder uf (fun _ => v l)

section
open SmoothBranching.Extensions
variable {v : Hy Strip}

lemma tends (h : Tame .base v) (k : ℕ) (l : Desk) :
    TendsCAt k uf (@v) (limit v) l := by
  obtain ⟨_, a, H⟩ := h.flat (k+1)
  obtain ⟨C, -, g⟩ := Budget.bound_base.mp a
  refine TendsCAt.ascoli (B := C) ?_
  refine (tendsto_fst.eventually (H.and g)).mono fun x ⟨p, hx⟩ => ?_
  rw [abs_one, mul_one] at hx
  exact ⟨p.cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top), (p.bound x.2).trans ((le_abs_self _).trans hx)⟩

lemma cd_limit (h : Tame .base v) : ContDiff ℝ ∞ (limit v) :=
  contDiff_infty.mpr fun k => contDiff_iff_contDiffAt.mpr fun l => (tends h k l).contDiffAt

lemma soft_limit (h : Tame .base v) {z : Strip} (d : ContDiff ℝ ∞ z)
    {A : ℝ} (s : Ev (Soft (v - z) A)) : Soft (limit v - z) A := by
  refine ⟨(cd_limit h).sub d, fun t w => ?_⟩
  have tc := (tends h 3 (t, w)).sub (d.contDiffAt.of_le (by decide)).tendsCAt
  have jt := (((tendsCAt_fixed (c := t)).prodMk tendsCAt_id).andThen tc).tendsto_jnorm le_rfl
  exact le_of_tendsto ((jt.comp (tendsto_id.prodMk tendsto_const_nhds)))
    (s.mono fun H => H.low t w)

end

variable {n : ℕ} {M ε A B : ℝ}

/-! ### Solving for the profiles

The `Board.Fix` problem leaves open all finite scalar conditions;
we later specialize to a particular form for them. Only the active
set, jacks and K of the board are used in this profile equation.

Given stability in the sense of `Board.Stable` (small widths
based only on certain low costs and active count), we have
existence (`Stable.exists_fix`), linearity (`fix_add`, `fix_smul`)
and a low estimate (`fix_cost`).
-/
@[expose] public section

/-- Reweighting. -/
def N (M : ℝ) : ℝ := 1 + 4*M^2
def G (n : ℕ) (M : ℝ) : ℝ := (n+1)*D M

lemma one_N : 1 ≤ N M := le_add_of_nonneg_right (by positivity)
lemma N_pos : 0 < N M := zero_lt_one.trans_le one_N

lemma G_nonneg (hM : 0 ≤ M) : 0 ≤ G n M :=
  mul_nonneg (by positivity) (D_nonneg hM)

/-- Upper width bound for Picard. -/
def ceiling (n : ℕ) (M : ℝ) : ℝ := min 1 ((1/4)/(G n M * N M + 1))

lemma ceiling_pos (hM : 0 ≤ M) : 0 < ceiling n M := by
  have := G_nonneg (n := n) hM
  have := N_pos (M := M)
  unfold ceiling
  positivity

lemma ceiling_le : ceiling n M ≤ 1 := min_le_left ..

end

namespace Board

@[expose] public section
variable (a : Board I J)

structure Tender (y : I → Strip) (A : ℝ) : Prop where
  nn : 0 ≤ A
  soft (i : I) : i ∈ a.active → Soft (y i) A

def Fair (y : I → Strip) : Prop := ∃ A, a.Tender y A

/-- Whole error response in the reduced profile problem. -/
def mist (y : I → Strip) (i : I) : Strip :=
  (∑ k ∈ a.active, (a.jack k).blur univ (a.K i k) (y k)) +
    (a.jack i).echo (y i)

structure Fix (f y : I → Strip) : Prop where
  fair : a.Fair y
  eqn (i : I) : i ∈ a.active → y i = f i + a.mist y i

structure Stable (n : ℕ) (M ε : ℝ) : Prop extends Ready a M ε where
  one : 1 ≤ M
  eps : 0 < ε
  card : a.active.card ≤ n
  small : ε ≤ ceiling n M

end

variable {a : Board I J} {f g y z : I → Strip}

public section

namespace Tender

lemma fair (h : a.Tender y A) : a.Fair y := ⟨_, h⟩

lemma zero : a.Tender 0 0 := ⟨le_rfl, fun _ _ => Soft.zero⟩

lemma mono (h : a.Tender y A) (hab : A ≤ B) : a.Tender y B :=
  ⟨h.nn.trans hab, fun i hi => (h.soft i hi).mono hab⟩

lemma add (h : a.Tender y A) (k : a.Tender z B) : a.Tender (y+z) (A+B) :=
  ⟨add_nonneg h.nn k.nn, fun i hi => (h.soft i hi).add (k.soft i hi)⟩

lemma smul (h : a.Tender y A) (c : ℂ) : a.Tender (c • y) (‖c‖ * A) :=
  ⟨mul_nonneg (norm_nonneg _) h.nn, fun i hi => (h.soft i hi).smul c⟩

end Tender

lemma Fair.zero : a.Fair 0 := Tender.zero.fair

lemma Fair.cd (hy : a.Fair y) (i) (hi : i ∈ a.active) : ContDiff ℝ ∞ (y i) := by
  obtain ⟨_, hy⟩ := hy
  exact (hy.soft i hi).cd

lemma Fair.add (hy : a.Fair y) (hz : a.Fair z) : a.Fair (y+z) := by
  obtain ⟨_, hy⟩ := hy
  obtain ⟨_, hz⟩ := hz
  exact (hy.add hz).fair

lemma Fair.smul (hy : a.Fair y) (c : ℂ) : a.Fair (c • y) := by
  obtain ⟨_, hy⟩ := hy
  exact (hy.smul c).fair

lemma Data.fair (hf : a.Data f) : a.Fair f := by
  choose! A hA using fun i hi => (hf i hi).soft
  refine ⟨∑ i ∈ a.active, A i, Finset.sum_nonneg (fun i hi => (hA i hi).nn), ?_⟩
  exact fun i hi => (hA i hi).mono (Finset.single_le_sum (fun j hj => (hA j hj).nn) hi)

end

structure Smart (a : Board I J) (M : ℝ) (y : I → Strip) (A : ℝ) : Prop where
  nn : 0 ≤ A
  tender : a.Tender y (N M * A)
  peak (i : I) : i ∈ a.active → (a.jack i).Peak (y i) A

lemma Tender.smart (hy : a.Tender y A) : Smart a M y A :=
  ⟨hy.nn, hy.mono (le_mul_of_one_le_left hy.nn one_N),
    fun i hi => (a.jack i).peak_soft (hy.soft i hi)⟩

namespace Smart

lemma mono (hy : Smart a M y A) (hab : A ≤ B) : Smart a M y B :=
  ⟨hy.nn.trans hab, hy.tender.mono (mul_le_mul_of_nonneg_left hab N_pos.le),
    fun i hi t ht => (hy.peak i hi t ht).trans hab⟩

lemma congr (hy : Smart a M y A) (e : ∀ i ∈ a.active, z i = y i) :
    Smart a M z A :=
  ⟨hy.nn, ⟨hy.tender.nn, fun i hi => (e i hi).symm ▸ hy.tender.soft i hi⟩,
    fun i hi => (e i hi).symm ▸ hy.peak i hi⟩

lemma add (hy : Smart a M y A) (hz : Smart a M z B) : Smart a M (y+z) (A+B) := by
  refine ⟨add_nonneg hy.nn hz.nn, ?_, ?_⟩
  · rw [mul_add]
    exact hy.tender.add hz.tender
  · intro i hi t ht
    rw [Pi.add_apply, eyeAt_add (hy.tender.fair.cd i hi) (hz.tender.fair.cd i hi)]
    exact (norm_add_le ..).trans (add_le_add (hy.peak i hi t ht) (hz.peak i hi t ht))

end Smart

namespace Stable

variable (h : a.Stable n M ε)
include h

lemma nn : 0 ≤ M := zero_le_one.trans h.one
lemma unit : ε ≤ 1 := h.small.trans ceiling_le

lemma mist_add (hy : a.Fair y) (hz : a.Fair z) (i) (hi : i ∈ a.active) :
    a.mist (y+z) i = a.mist y i + a.mist z i := by
  simp only [mist, Pi.add_apply]
  rw [add_add_add_comm _ ((a.jack i).echo (y i)), ← Finset.sum_add_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun k hk => ?_)
    ((h.jack i hi).echo_add (hy.cd i hi) (hz.cd i hi))
  exact (h.jack k hk).blur_add _ (hy.cd k hk) (hz.cd k hk) (h.K i hi k hk).cd

lemma mist_smul (hy : a.Fair y) (c : ℂ) (i) (hi : i ∈ a.active) :
    a.mist (c • y) i = c • a.mist y i := by
  simp only [mist, Pi.smul_apply, smul_add, Finset.smul_sum]
  exact congrArg₂ _ (Finset.sum_congr rfl fun k hk =>
    (h.jack k hk).blur_smul _ _ (hy.cd k hk) c) ((h.jack i hi).echo_smul (hy.cd i hi) c)

lemma mist_sub (hyz : a.Fair (y-z)) (hz : a.Fair z) (i) (hi : i ∈ a.active) :
    a.mist y i - a.mist z i = a.mist (y-z) i := by
  rw [sub_eq_iff_eq_add, ← h.mist_add hyz hz i hi, sub_add_cancel]

public lemma fix_add (hy : a.Fix f y) (hz : a.Fix g z) : a.Fix (f+g) (y+z) := by
  refine ⟨hy.fair.add hz.fair, fun i hi => ?_⟩
  rw [Pi.add_apply, Pi.add_apply, h.mist_add hy.fair hz.fair i hi,
    hy.eqn i hi, hz.eqn i hi, add_add_add_comm]

public lemma fix_smul (hy : a.Fix f y) (c : ℂ) : a.Fix (c • f) (c • y) := by
  refine ⟨hy.fair.smul c, fun i hi => ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, h.mist_smul hy.fair c i hi, hy.eqn i hi, smul_add]

lemma mist_bound (hy : a.Tender y A) (i) (hi : i ∈ a.active)
    (hp : (a.jack i).Peak (y i) B) :
    Soft (a.mist y i) (M^2*B + G n M*ε*A) ∧
    (a.jack i).Peak (a.mist y i) (‖(a.jack i).bias‖ * B + G n M*ε*A) := by
  let x := ∑ k ∈ a.active, (a.jack k).blur univ (a.K i k) (y k)
  have hx : Soft x (n * (Loop.D M*ε*A)) :=
    (Flat.sum_card (fun k hk =>
      (h.jack k hk).blur_bound (hy.soft k hk) (h.K i hi k hk))).soft.mono
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.card)
        (mul_nonneg (mul_nonneg (D_nonneg h.nn) h.eps.le) hy.nn))
  have he : Soft ((a.jack i).echo (y i)) (M^2*B + Loop.D M*ε*A) :=
    ⟨(h.jack i hi).cd_echo (hy.soft i hi).cd, (h.jack i hi).low_echo (hy.soft i hi) hp⟩
  have eq (c : ℝ) : c + G n M*ε*A = n * (Loop.D M*ε*A) + (c + Loop.D M*ε*A) := by
    unfold G
    ring
  rw [eq, eq]
  refine ⟨hx.add he, fun t ht => ?_⟩
  rw [mist, eyeAt_add hx.cd he.cd]
  exact (norm_add_le ..).trans (add_le_add (hx.eyeAt_le t)
    ((h.jack i hi).peak_echo (hy.soft i hi) hp t ht))

lemma small_error (ha : 0 ≤ A) :
    G n M*ε*(N M*A) ≤ 1/4 * A := by
  have hG := G_nonneg (n := n) h.nn
  have := N_pos (M := M)
  have p : ε * (G n M * N M + 1) ≤ 1/4 :=
    (le_div_iff₀ (by positivity)).mp (h.small.trans (min_le_right ..))
  rw [← mul_assoc, mul_comm (G n M), mul_assoc ε]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) h.eps.le).trans p) ha

lemma contract (hy : Smart a M y A) : Smart a M (a.mist y) (1/2 * A) := by
  have ha := hy.nn
  have hh (i) (hi : i ∈ a.active) := h.mist_bound hy.tender i hi (hy.peak i hi)
  refine ⟨by positivity, ⟨mul_nonneg N_pos.le (by positivity), fun i hi =>
    (hh i hi).1.mono ?_⟩, fun i hi t ht => ((hh i hi).2 t ht).trans ?_⟩
  · refine (add_le_add le_rfl (h.small_error ha)).trans ?_
    rw [← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold N; linarith [sq_nonneg M]) ha
  · refine (add_le_add (mul_le_mul_of_nonneg_right (h.jack i hi).small ha)
      (h.small_error ha)).trans ?_
    exact le_of_eq (by ring)

/-- Low a priori estimate for the profile subproblem. -/
public lemma fix_cost (hy : a.Fix f y) (hf : a.Tender f A) :
    a.Tender y (N M * (2*A)) := by
  obtain ⟨B, hb⟩ := hy.fair
  have s (k : ℕ) : Smart a M y (2*A + (1/2)^k * B) := by
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      exact hb.smart.mono (le_add_of_nonneg_left (mul_nonneg (by norm_num) hf.nn))
    | succ k ih =>
      exact ((hf.smart.add (h.contract ih)).congr hy.eqn).mono (le_of_eq (by ring))
  refine ⟨mul_nonneg N_pos.le (mul_nonneg (by norm_num) hf.nn),
    fun i hi => ⟨hy.fair.cd i hi, fun t w => ?_⟩⟩
  have r : Tendsto (fun k : ℕ => (1/2 : ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [zero_mul, add_zero] using ge_of_tendsto
    (((r.mul_const B).const_add (2*A)).const_mul (N M))
    (.of_forall fun k => ((s k).tender.soft i hi).low t w)

end Stable

/-! ### Existence -/

def pic (a : Board I J) (f : I → Strip) : ℕ → I → Strip
  | 0 => 0
  | t+1 => f + a.mist (a.pic f t)

namespace Stable
variable (h : a.Stable n M ε)
include h

lemma smart_pic (hf : a.Tender f A) (k : ℕ) :
    Smart a M (a.pic f k) (2*A) := by
  induction k with
  | zero =>
    rw [pic]
    exact Tender.zero.smart.mono (mul_nonneg (by norm_num) hf.nn)
  | succ k ih =>
    rw [pic]
    exact (hf.smart.add (h.contract ih)).mono (le_of_eq (by ring))

lemma gap (hf : a.Tender f A) (j k : ℕ) (hjk : j ≤ k) :
    Smart a M (a.pic f k - a.pic f j) ((1/2)^j * (2*A)) := by
  induction j generalizing k with
  | zero =>
    rw [pic, sub_zero, pow_zero, one_mul]
    exact h.smart_pic hf _
  | succ j ih =>
    obtain _|k := k
    · omega
    have g := ih k (Nat.le_of_succ_le_succ hjk)
    rw [pic, pic, add_sub_add_left_eq_sub, pow_succ', mul_assoc]
    exact (h.contract g).congr (h.mist_sub g.tender.fair (h.smart_pic hf j).tender.fair)

/-- Picard iterates at infinite index are tame by the same bootstrap
as the one used for high parameter estimates. -/
lemma tame_pic (hf : a.Data f) (i) (hi : i ∈ a.active) :
    Tame .base (a.pic f UIdx.index i) := by
  obtain ⟨A, ha⟩ := hf.fair
  have m (j) (hj : j ∈ a.active) (k : Hy ℕ) : Mild .base (a.pic f k j) :=
    ⟨_, bconst _, .of_forall ((h.smart_pic ha k).tender.soft j hj)⟩
  have t (j) (hj : j ∈ a.active) : Jack.Tamed .base (a.jack j) :=
    ((h.jack j hj).weaken h.unit).std
  let D := {k : Hy ℕ // ∀ n, Ev (n ≤ k)}
  refine (t i hi).boot (fun k : D => a.pic f k.1 i) (fun k => m i hi k.1) ?_
    ⟨UIdx.index, ev_index⟩
  intro k
  let p : Hy ℕ := k.1 - 1
  refine ⟨⟨p, fun n => (k.2 (n+1)).mono fun g => Nat.le_sub_one_of_lt g⟩,
    f i + ∑ j ∈ a.active, (a.jack j).blur univ (a.K i j) (a.pic f p j),
    (Tame.std (hf i hi)).add (tame_sum fun j hj =>
      (t j hj).blurred (m j hj p) (Tame.std (h.K i hi j hj).toSmoothB) univ), ?_⟩
  filter_upwards [k.2 1] with u hu
  exact (congrArg (fun n => a.pic f n i) (Nat.sub_add_cancel hu).symm).trans
    (by rw [pic, Pi.add_apply, mist, ← add_assoc])

omit h in
lemma point_bound {y : Strip} (h : Soft y A) (l : Desk) : ‖y l‖ ≤ A :=
  (norm_le_jnorm 3 (fun w => y (l.1, w)) l.2).trans (h.low ..)

omit h in
lemma close {r : ℕ → ℝ} (dr : Tendsto r atTop (𝓝 0))
    {z : ℂ} {v : ℕ → ℂ} (d : ∀ j, ‖z - v j‖ ≤ r j) :
    Tendsto v atTop (𝓝 z) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun j => (norm_sub_rev ..).le.trans (d j)) dr)

lemma exists_pic (hf : a.Data f) :
    ∃ y, a.Fix f y ∧ ∀ i ∈ a.active, ∀ l,
      Tendsto (fun j => a.pic f j i l) atTop (𝓝 (y i l)) := by
  obtain ⟨A, ha⟩ := hf.fair
  let y := fun i => limit (a.pic f UIdx.index i)
  let r (j : ℕ) := N M * ((1/2)^j * (2*A))
  have d (j) : a.Tender (y - a.pic f j) (r j) :=
    ⟨(h.gap ha j j le_rfl).tender.nn,
      fun i hi => soft_limit (h.tame_pic hf i hi)
        ((h.smart_pic ha j).tender.fair.cd i hi)
        ((ev_index j).mono fun hj => (h.gap ha _ _ hj).tender.soft i hi)⟩
  have dr : Tendsto r atTop (𝓝 0) := by
    have t : Tendsto (fun j : ℕ => (1/2 : ℝ)^j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_mul, mul_zero] using (t.mul_const (2*A)).const_mul (N M)
  have lim (i) (hi : i ∈ a.active) (l) :
      Tendsto (fun j => a.pic f j i l) atTop (𝓝 (y i l)) :=
    close dr fun j => point_bound ((d j).soft i hi) l
  refine ⟨y, ⟨?_, fun i hi => funext fun l => ?_⟩, lim⟩
  · simpa only [pic, sub_zero] using (d 0).fair
  apply tendsto_nhds_unique ((lim i hi l).comp (tendsto_add_atTop_nat 1))
  refine close (r := fun j => N M * (1/2 * r j)) ?_ ?_
  · simpa only [mul_zero] using (dr.const_mul (1/2)).const_mul (N M)
  · intro j
    rw [Function.comp_apply, pic, ← Pi.sub_apply, Pi.add_apply, add_sub_add_left_eq_sub,
      h.mist_sub (d j).fair (h.smart_pic ha j).tender.fair i hi]
    exact point_bound ((h.contract (d j).smart).tender.soft i hi) l

public lemma exists_fix (hf : a.Data f) : ∃ y, a.Fix f y := by
  obtain ⟨y, hy, -⟩ := h.exists_pic hf
  exact ⟨y, hy⟩

end Stable

end Board

/-! ### In particular, self without cross interactions -/

def solo (u : Jack) : Board Unit Unit where
  active := {()}
  jack _ := u
  K _ _ := 0
  C _ _ := 0
  E _ _ := 0
  D _ _ := 0

lemma solo_stable (hM : 1 ≤ M) {u : Jack} (h : u.Ready M (ceiling 1 M)) :
    (solo u).Stable 1 M (ceiling 1 M) where
  jack := fun _ _ => h
  K := fun _ _ _ _ => Regular.zero h.nn
  C := fun _ _ _ => Regular.zero h.nn
  E := fun _ _ _ => Regular.zero h.nn
  one := hM
  eps := h.eps
  card := by simp [solo]
  small := le_rfl

lemma solo_mist (u : Jack) (y : Unit → Strip) :
    (solo u).mist y () = u.echo (y ()) := by
  simp only [Board.mist, solo, Finset.sum_singleton, Jack.blur_zero_K, zero_add]

lemma solo_threshold (hM : 1 ≤ M) :
    ∃ ε B : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < B ∧ ∀ u : Jack, u.Ready M ε → u.Good B := by
  refine ⟨ceiling 1 M, N M * 2, ceiling_pos (zero_le_one.trans hM),
    ceiling_le, mul_pos N_pos (by norm_num), ?_⟩
  intro u h f A df lf
  have g := solo_stable hM h
  let v : Unit → Strip := fun _ => f
  have sf : Soft f A := ⟨df.cd, lf⟩
  have tv : (solo u).Tender v A := ⟨sf.nn, fun _ _ => sf⟩
  have mem : () ∈ (solo u).active := Finset.mem_singleton_self _
  obtain ⟨y, p, lim⟩ := g.exists_pic (f := v) (fun _ _ => df)
  have t := (g.fix_cost p tv).soft () mem
  rw [mul_assoc]
  refine ⟨y (), ⟨t.cd, (p.eqn () mem).trans (by rw [solo_mist]; rfl), ?_⟩, t.low⟩
  intro s hs
  apply h.emit_past t.cd
  have past (j) : ∀ l ∈ duty u.δ u.r, l.1 ≤ s → (solo u).pic v j () l = 0 := by
    induction j with
    | zero => rw [Board.pic]; exact fun _ _ _ => rfl
    | succ j ih =>
      have d := (g.smart_pic tv j).tender.fair.cd () mem
      intro l hl hls
      rw [Board.pic, Pi.add_apply, solo_mist, Pi.add_apply, h.echo_past d ih l hls, add_zero]
      exact hs l hl hls
  intro l hl hls
  exact isClosed_singleton.mem_of_tendsto (lim () mem l)
    (.of_forall fun j => past j l hl hls)

/-! ## Closing on the finite-dimensional unknowns

For putative averaged readings x, state q, our loop is reduced by the
profile solution. The remaining equation is that the averages are as
claimed and the state rows match r: a square finite-dimensional system.
-/

namespace Board
variable [Fintype J]

section
variable (a : Board I J)

def shape (x : I → ℂ) (q : J → ℂ) (i : I) : Strip :=
  (∑ j, q j • a.C i j) +
    (∑ k ∈ a.active, ((a.jack k).g * x k) • listen (a.K i k))

abbrev Coin := ({i // i ∈ a.active} → ℂ) × (J → ℂ)

def coin (x : I → ℂ) (q : J → ℂ) : Coin a := (fun i => x i, q)

def due (y : I → Strip) (x : I → ℂ) (q : J → ℂ) : Coin a :=
  (fun i => x i - (a.jack i).avg (y i),
    fun j => a.row q j - (∑ i ∈ a.active, push (a.E j i) (a.emits y i)))

structure Trial (f y : I → Strip) (x : I → ℂ) (q : J → ℂ) (c : Coin a) : Prop where
  fixed : a.Fix (f + a.shape x q) y
  value : a.due y x q = c

end

variable {a : Board I J} {f g y z : I → Strip} {x x' : I → ℂ}
  {q q' r : J → ℂ} {c c' : Coin a}

lemma norm_coin : ‖a.coin x q‖ = a.size x q := rfl

lemma Trial.avg (s : a.Trial f y x q (0, r)) (i) (hi : i ∈ a.active) :
    x i = (a.jack i).avg (y i) :=
  sub_eq_zero.mp (congrFun (congrArg Prod.fst s.value) ⟨i, hi⟩)

lemma Trial.edge (s : a.Trial f y x q (0, r)) (j) :
    a.row q j - (∑ i ∈ a.active, push (a.E j i) (a.emits y i)) = r j :=
  congrFun (congrArg Prod.snd s.value) j

lemma split_rhs (e : ∀ i ∈ a.active, x i = (a.jack i).avg (y i)) (i) :
    f i + (∑ j, q j • a.C i j) +
      (∑ k ∈ a.active, sent (a.K i k) (a.emits y k)) +
      early (a.jack i).S (a.emits y i) =
    (f + a.shape x q) i + a.mist y i := by
  rw [Pi.add_apply, shape, mist, ← add_assoc, ← add_assoc]
  conv_rhs => rw [add_assoc (f i + _), ← Finset.sum_add_distrib]
  refine congrArg₂ _ (congrArg _ (Finset.sum_congr rfl fun k hk => ?_)) rfl
  rw [e k hk]
  exact Jack.sent_eq ..

lemma plays_iff : a.Plays f r y q ↔ ∃ x, a.Trial f y x q (0, r) := by
  constructor
  · intro p
    refine ⟨fun i => (a.jack i).avg (y i), ⟨?_, fun i hi =>
      (p.loop i hi).trans (split_rhs (fun _ _ => rfl) i)⟩, ?_⟩
    · obtain ⟨A, hy, hq⟩ := p.bounded
      exact ⟨A, (norm_nonneg _).trans hq, fun i hi => ⟨p.cd i hi, hy i hi⟩⟩
    · exact Prod.ext (funext fun _ => sub_self _) (funext p.edge)
  · rintro ⟨x, s⟩
    refine ⟨s.fixed.fair.cd, ?_, fun i hi =>
      (s.fixed.eqn i hi).trans (split_rhs s.avg i).symm, s.edge⟩
    obtain ⟨A, h⟩ := s.fixed.fair
    exact ⟨max A ‖q‖, fun i hi => (h.soft i hi).low.mono (le_max_left ..), le_max_right ..⟩

namespace Stable
variable (h : a.Stable n M ε)
include h

lemma trial_add (s : a.Trial f y x q c) (t : a.Trial g z x' q' c') :
    a.Trial (f+g) (y+z) (x+x') (q+q') (c+c') := by
  have sh : a.shape (x+x') (q+q') = a.shape x q + a.shape x' q' := by
    funext i
    simp only [Pi.add_apply, shape, mul_add, add_smul, Finset.sum_add_distrib]
    exact add_add_add_comm ..
  constructor
  · rw [sh, add_add_add_comm]
    exact h.fix_add s.fixed t.fixed
  rw [← s.value, ← t.value]
  refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun j => ?_)
  · simp only [due, Prod.fst_add, Pi.add_apply, Jack.avg]
    rw [(h.jack i hi).avgOn_add _ (s.fixed.fair.cd i hi) (t.fixed.fair.cd i hi),
      add_sub_add_comm]
  · simp only [due, Prod.snd_add, Pi.add_apply, row, mul_add, Finset.sum_add_distrib]
    rw [← add_sub_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
    have d := s.fixed.fair.cd i hi
    have d' := t.fixed.fair.cd i hi
    rw [emits, Pi.add_apply, (h.jack i hi).emit_add d d']
    exact ((h.jack i hi).source d).pushOn_add ((h.jack i hi).source d') (h.E j i hi).cd _

lemma trial_scale (s : a.Trial f y x q c) (w : ℂ) :
    a.Trial (w • f) (w • y) (w • x) (w • q) (w • c) := by
  have sh : a.shape (w • x) (w • q) = w • a.shape x q := by
    funext i
    simp only [Pi.smul_apply, shape, smul_eq_mul, mul_left_comm _ w, smul_add, Finset.smul_sum,
      smul_smul]
  constructor
  · rw [sh, ← smul_add]
    exact h.fix_smul s.fixed w
  rw [← s.value]
  refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun j => ?_)
  · simp only [due, Prod.smul_fst, Pi.smul_apply, Jack.avg, Jack.avgOn_smul _ _ (s.fixed.fair.cd i hi),
      smul_eq_mul, mul_sub]
  · simp only [due, Prod.smul_snd, Pi.smul_apply, row, smul_eq_mul, mul_sub, Finset.mul_sum,
      mul_left_comm _ w]
    refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
    rw [emits, Pi.smul_apply, (h.jack i hi).emit_smul (s.fixed.fair.cd i hi)]
    exact pushOn_smul ..

lemma trial_smul (s : a.Trial f y x q (0, r)) (w : ℂ) :
    a.Trial (w • f) (w • y) (w • x) (w • q) (0, w • r) := by
  simpa only [Prod.smul_mk, smul_zero] using h.trial_scale s w

lemma trial_exists (hf : a.Data f) (x : I → ℂ) (q : J → ℂ) :
    ∃ y c, a.Trial f y x q c := by
  have d : a.Data (f + a.shape x q) := by
    intro i hi
    exact (hf i hi).add
      ((SmoothB.sum fun j _ => (h.C i hi j).toSmoothB.smul _).add
        (SmoothB.sum fun k hk => (h.K i hi k hk).toSmoothB.heard.smul _))
  obtain ⟨y, hy⟩ := h.exists_fix d
  exact ⟨y, _, hy, rfl⟩

end Stable

lemma square {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (R : E → E → Prop)
    (add : ∀ {x y x' y'}, R x y → R x' y' → R (x+x') (y+y'))
    (scale : ∀ {x y}, R x y → ∀ c : ℂ, R (c • x) (c • y))
    (total : ∀ x, ∃ y, R x y)
    (inj : ∀ x, R x 0 → x = 0)
    (y : E) : ∃ x, R x y := by
  have z : R 0 0 := by
    obtain ⟨_, h⟩ := total 0
    simpa only [zero_smul] using scale h 0
  let W : Submodule ℂ (E × E) :=
    { carrier := {z | R z.1 z.2}
      zero_mem' := z
      add_mem' := fun ha hb => add ha hb
      smul_mem' := fun c _ h => scale h c }
  let p := (LinearMap.fst ℂ E E).comp W.subtype
  let q := (LinearMap.snd ℂ E E).comp W.subtype
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨y, h⟩ := total x
    exact ⟨⟨(x, y), h⟩, rfl⟩
  have hq : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨x, y⟩, h⟩ (rfl : y = 0)
    obtain rfl := inj x h
    rfl
  have rank := le_antisymm (LinearMap.finrank_le_finrank_of_injective hq)
    (LinearMap.finrank_le_finrank_of_surjective hp)
  obtain ⟨⟨⟨x, y'⟩, h⟩, e⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp hq y
  obtain rfl : y' = y := e
  exact ⟨x, h⟩

omit [Fintype J] in
lemma encode_surj (s : Coin a) : ∃ x q, a.coin x q = s := by
  classical
  refine ⟨fun i => if h : i ∈ a.active then s.1 ⟨i, h⟩ else 0, s.2, ?_⟩
  exact Prod.ext (funext fun ⟨_, hi⟩ => dite_eq_left hi) rfl

lemma Stable.onto (h : a.Stable n M ε)
    (inj : ∀ {y x q}, a.Trial 0 y x q 0 → a.coin x q = 0)
    (hf : a.Data f) (r : J → ℂ) :
    ∃ y q, a.Plays f r y q := by
  obtain ⟨y, c, t⟩ := h.trial_exists hf 0 0
  let R := fun s c => ∃ x q y, a.Trial 0 y x q c ∧ a.coin x q = s
  have e : ∃ s, R s ((0, r)-c) := by
    refine square R ?_ ?_ ?_ ?_ _
    · rintro _ _ _ _ ⟨_, _, _, t₁, rfl⟩ ⟨_, _, _, t₂, rfl⟩
      have u := h.trial_add t₁ t₂
      rw [zero_add] at u
      exact ⟨_, _, _, u, rfl⟩
    · rintro _ _ ⟨_, _, _, t, rfl⟩ w
      have u := h.trial_scale t w
      rw [smul_zero] at u
      exact ⟨_, _, _, u, rfl⟩
    · intro s
      obtain ⟨x, q, rfl⟩ := encode_surj s
      obtain ⟨_, _, t⟩ := h.trial_exists (f := 0) (fun _ _ => SmoothB.zero) x q
      exact ⟨_, _, _, _, t, rfl⟩
    · rintro _ ⟨_, _, _, t, rfl⟩
      exact inj t
  obtain ⟨_, _, _, _, t', -⟩ := e
  have u := h.trial_add t' t
  rw [zero_add, sub_add_cancel] at u
  exact ⟨_, _, plays_iff.mpr ⟨_, u⟩⟩

/-! ### Estimates for the finite closure

Normalize such that the state and putative readings are of norm
one, if they are disproportionately large compared with the data.
Then the actual solution yields an approximate homogeneous trial in
the ideal system. In this same regime, without the smallness assumption
on the finite-state data, we can compare inhomogeneous transfers.
-/

def H (n : ℕ) (M : ℝ) : ℝ := n * (M + M*M)
def L (n : ℕ) (M : ℝ) : ℝ := N M * (2 * (1 + H n M))

lemma H_nn (hm : 0 ≤ M) : 0 ≤ H n M := by unfold H; positivity

lemma one_L (hm : 0 ≤ M) : 1 ≤ L n M :=
  one_le_mul_of_one_le_of_one_le one_N
    (one_le_mul_of_one_le_of_one_le (by norm_num) (le_add_of_nonneg_right (H_nn hm)))

structure Prepared (a : Board I J) (n : ℕ) (M ε τ d : ℝ) : Prop extends a.Stable n M ε where
  rows : Fintype.card J ≤ n
  strong : a.Strong τ
  pos : 0 < d
  tiny : d ≤ 1
  gap : 4*d ≤ τ
  noise : H n M * d⁻¹ * ε + G n M * ε * (L n M * d⁻¹) ≤ d

namespace Prepared
variable {τ d : ℝ} (p : a.Prepared n M ε τ d)
include p

lemma one_inv : 1 ≤ d⁻¹ := (one_le_inv₀ p.pos).mpr p.tiny

lemma flat (b : a.size x q ≤ A) (i) (hi : i ∈ a.active) :
    Flat 3 (a.shape x q i) (H n M * A) := by
  obtain ⟨bx, bq⟩ := max_le_iff.mp b
  have m := p.toStable.nn
  have := (norm_nonneg _).trans bq
  have hc (j : J) : Flat 3 (q j • a.C i j) (A*M) :=
    (((p.C i hi j).flat.down (by decide)).smul _).mono
      (mul_le_mul_of_nonneg_right ((norm_le_pi_norm q _).trans bq) m)
  have hk (k) (h : k ∈ a.active) :
      Flat 3 (((a.jack k).g * x k) • listen (a.K i k)) (M*A*M) := by
    refine ((p.K i hi k h).heard.smul _).mono (mul_le_mul_of_nonneg_right ?_ m)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (p.jack k h).gain ((norm_le_pi_norm _ ⟨k, h⟩).trans bx)
      (norm_nonneg _) m
  refine ((Flat.sum_card fun j _ => hc j).add (Flat.sum_card hk)).mono ?_
  rw [show H n M * A = n*(A*M) + n*(M*A*M) by unfold H; ring]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p.rows) (by positivity))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p.card) (by positivity))

lemma signal_eq (x : I → ℂ) (q : J → ℂ) (i) (hi : i ∈ a.active) :
    eye (a.shape x q i) = a.signal x q i := by
  let c (j : J) := q j • a.C i j
  let m k := (a.jack k).g * x k
  let v k := m k • listen (a.K i k)
  have hc (j) (_ : j ∈ Finset.univ) : SmoothB (c j) :=
    (p.C i hi j).toSmoothB.smul _
  have hv (k) (h : k ∈ a.active) : SmoothB (v k) :=
    (p.K i hi k h).toSmoothB.heard.smul _
  have e : eye (a.shape x q i) = eye (∑ j, c j) + eye (∑ k ∈ a.active, v k) :=
    eyeAt_add (SmoothB.sum hc).cd (SmoothB.sum hv).cd _
  rw [e, eye_sum (fun j h => (hc j h).cd), eye_sum (fun k h => (hv k h).cd)]
  exact congrArg₂ _
    (Finset.sum_congr rfl fun j _ => (eyeAt_smul (p.C i hi j).cd (q j) 0).trans (mul_comm ..))
    (Finset.sum_congr rfl fun k h =>
      (eyeAt_smul (p.K i hi k h).heard.cd (m k) 0).trans (mul_comm ..))

lemma cost (s : a.Trial f y x q c) (hf : a.Tender f A) (b : a.size x q ≤ A) :
    a.Tender y (L n M * A) := by
  have t : a.Tender (a.shape x q) (H n M * A) :=
    ⟨mul_nonneg (H_nn p.toStable.nn) hf.nn, fun i hi => (p.flat b i hi).soft⟩
  exact (p.toStable.fix_cost s.fixed (hf.add t)).mono (le_of_eq (by unfold L; ring))

omit p [Fintype J] in
lemma reabsorb {v g P : ℝ} (hv : 0 ≤ v) (hg : 0 ≤ g) (hg' : g ≤ 1/4)
    (hd : 0 < d) (h : 0 ≤ P) (hp : P ≤ g * P + 2*d + v) :
    g*P + 2*d ≤ 2*g*v + 4*d := by
  have P' : P ≤ 2 * (v + 2*d) := by
    linarith [mul_le_mul_of_nonneg_right hg' h]
  linarith [mul_le_mul_of_nonneg_left P' hg, mul_le_mul_of_nonneg_right hg' hd.le]

lemma receipt (s : a.Trial f y x q (0, r))
    (hf : a.Tender f d) (hy : a.Tender y (L n M * d⁻¹)) (b : a.size x q ≤ d⁻¹)
    (i) (hi : i ∈ a.active) :
    ‖x i - a.signal x q i‖ ≤ 2 * ‖(a.jack i).bias‖ * ‖a.signal x q i‖ + 4*d := by
  have j := p.jack i hi
  have dy := hy.fair.cd i hi
  have flat := p.flat b i hi
  obtain ⟨t, ht, hp⟩ := j.peak_max dy
  obtain ⟨ds, pk⟩ := p.toStable.mist_bound hy i hi hp
  let g := ‖(a.jack i).bias‖
  let P := ‖eyeAt (y i) t‖
  have gap (t') (ht' : |t'| ≤ (a.jack i).δ) :
      ‖eyeAt (y i) t' - a.signal x q i‖ ≤ g*P + 2*d := by
    have df := hf.soft i hi
    rw [← p.signal_eq x q i hi, s.fixed.eqn i hi, Pi.add_apply, eyeAt_add,
      eyeAt_add df.cd flat.cd, add_sub_right_comm, add_sub_assoc]
    · refine ((norm_add_le ..).trans (add_le_add
        ((norm_add_le ..).trans (add_le_add (df.eyeAt_le t')
          ((flat.eyeAt_lip t').trans
            (mul_le_mul_of_nonneg_left (ht'.trans j.width) flat.nn)))) (pk t' ht'))).trans ?_
      unfold g P
      linarith only [p.noise]
    · exact df.cd.add flat.cd
    · exact ds.cd
  have radius := (norm_le_norm_sub_add (eyeAt (y i) t) _).trans
    (add_le_add (gap t ht) le_rfl)
  rw [s.avg i hi]
  exact (j.avg_sub_le dy gap).trans
    (reabsorb (norm_nonneg _) (norm_nonneg _) j.small p.pos (norm_nonneg _) radius)

lemma compare (s : a.Trial f y x q (0, r)) (hf : a.Tender f d)
    (b : a.size x q ≤ d⁻¹) (r' : J → ℂ) (hr : ‖r - r'‖ ≤ d) (h : 4*d ≤ B) :
    a.Approx B r' x q := by
  have hy := p.cost s (hf.mono (p.tiny.trans p.one_inv)) b
  refine ⟨fun i hi => (p.receipt s hf hy b i hi).trans (add_le_add le_rfl h), fun j => ?_⟩
  let fee := Loop.D M * ε * (L n M * d⁻¹)
  have err (i) (hi : i ∈ a.active) :
      ‖push (a.E j i) (a.emits y i) - eye (a.E j i) * ((a.jack i).g * x i)‖ ≤ fee := by
    rw [s.avg i hi]
    exact (p.jack i hi).err_bound (hy.soft i hi) (p.E j i hi)
  rw [sub_eq_iff_eq_add.mp (s.edge j), add_sub_assoc, ← Finset.sum_sub_distrib,
    add_sub_right_comm]
  refine (norm_add_le ..).trans ((add_le_add (b := d) ?_ (norm_sum_le_of_le _ err)).trans ?_)
  · exact (norm_le_pi_norm (r-r') j).trans hr
  rw [Finset.sum_const, nsmul_eq_mul]
  have sum : (a.active.card : ℝ)*fee ≤ d := by
    have m := p.toStable.nn
    have hf0 : 0 ≤ fee := mul_nonneg (mul_nonneg (D_nonneg m) p.eps.le) hy.nn
    refine (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr p.card).trans (le_add_of_nonneg_right zero_le_one)) hf0).trans ?_
    unfold fee
    rw [← mul_assoc, ← mul_assoc _ _ ε]
    exact (le_add_of_nonneg_left (mul_nonneg
      (mul_nonneg (H_nn m) (inv_nonneg.mpr p.pos.le)) p.eps.le)).trans p.noise
  linarith only [sum, h, p.pos]

lemma smaller (s : a.Trial f y x q (0, r)) (hf : a.Tender f d) (hr : ‖r‖ ≤ d) :
    a.size x q ≠ 1 := by
  intro eq
  exact p.strong x q eq
    (p.compare s hf (eq.le.trans p.one_inv) 0 (by rwa [sub_zero]) p.gap)

lemma size_bound (s : a.Trial f y x q (0, r)) (hf : a.Tender f A) (hr : ‖r‖ ≤ A) :
    a.size x q ≤ d⁻¹ * A := by
  by_contra! g
  have pos := (mul_nonneg (inv_nonneg.mpr p.pos.le) hf.nn).trans_lt g
  let w := Complex.ofReal (a.size x q)⁻¹
  have hw : ‖w‖ = (a.size x q)⁻¹ :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (inv_nonneg.mpr pos.le))
  have hw' : ‖w‖*A ≤ d := by
    rw [hw, inv_mul_le_iff₀ pos, mul_comm, ← inv_mul_le_iff₀ p.pos]
    exact g.le
  have hd : ‖w • r‖ ≤ d := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans hw'
  apply p.smaller (p.toStable.trial_smul s w) ((hf.smul w).mono hw') hd
  change ‖w • a.coin x q‖ = 1
  rw [norm_smul, hw, norm_coin, inv_mul_cancel₀ pos.ne']

lemma kernel (s : a.Trial 0 y x q 0) : a.coin x q = 0 := by
  have g := p.size_bound (r := 0) s Tender.zero norm_zero.le
  rwa [mul_zero, ← norm_coin, norm_le_zero_iff] at g

lemma unique (sy : a.Trial f y x q c) (sz : a.Trial f z x' q' c) : q = q' := by
  have s := p.toStable.trial_add sy (p.toStable.trial_scale sz (-1))
  simp only [neg_smul, one_smul, add_neg_cancel] at s
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact congrArg Prod.snd (p.kernel s))

lemma good {η : ℝ} (he : 4*d ≤ η) : a.Good (L n M * d⁻¹) η where
  solve _ r hf := p.toStable.onto p.kernel hf r
  cost {f r y q A} plays df bd := by
    obtain ⟨x, s⟩ := plays_iff.mp plays
    have hf : a.Tender f A := ⟨(norm_nonneg _).trans bd.2, fun i hi => ⟨(df i hi).cd, bd.1 i hi⟩⟩
    have h := hf.mono (le_mul_of_one_le_left hf.nn p.one_inv)
    have g := p.size_bound s hf bd.2
    rw [mul_assoc]
    exact ⟨fun i hi => ((p.cost s h g).soft i hi).low,
      ((le_max_right ..).trans g).trans
        (le_mul_of_one_le_left h.nn (one_L p.toStable.nn))⟩
  transfer plays hr := by
    obtain ⟨x, s⟩ := plays_iff.mp plays
    have g := p.size_bound s (Tender.zero.mono zero_le_one) hr
    rw [mul_one] at g
    exact ⟨x, p.compare s (Tender.zero.mono p.pos.le) g _
      (by rw [sub_self, norm_zero]; exact p.pos.le) he⟩
  unique sy sz := by
    obtain ⟨_, sy⟩ := plays_iff.mp sy
    obtain ⟨_, sz⟩ := plays_iff.mp sz
    exact p.unique sy sz
  smul w sy := by
    obtain ⟨_, sy⟩ := plays_iff.mp sy
    exact plays_iff.mpr ⟨_, p.toStable.trial_smul sy w⟩

end Prepared
end Board

/-! ## Conclusion -/

open Loop.Board in
public theorem proven : API where
  threshold n {M τ η} hM hτ hη := by
    let d := min 1 (min (τ / 4) (η / 4))
    have dp : 0 < d := by unfold d; positivity
    have dτ : d ≤ τ / 4 := (min_le_right ..).trans (min_le_left ..)
    have dη : d ≤ η / 4 := (min_le_right ..).trans (min_le_right ..)
    have m := zero_le_one.trans hM
    have hl : 0 < L n M := zero_lt_one.trans_le (one_L m)
    let C := H n M * d⁻¹ + G n M * (L n M * d⁻¹)
    have c : 0 < C + 1 := by
      have := H_nn (n := n) m
      have := G_nonneg (n := n) m
      unfold C
      positivity
    let ε := min (ceiling n M) (d/(C+1))
    have pos := lt_min (ceiling_pos (n := n) m) (div_pos dp c)
    refine ⟨ε, L n M * d⁻¹, pos, (min_le_left ..).trans ceiling_le, by positivity, ?_⟩
    intro I J _ a card rows ready strong
    apply Prepared.good (τ := τ) (ε := ε) _ (by linarith only [dη])
    refine ⟨⟨ready, hM, pos, card, min_le_left ..⟩, rows, strong, dp, min_le_left ..,
      by linarith only [dτ], ?_⟩
    rw [mul_right_comm _ ε, ← add_mul, mul_comm _ ε]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) pos.le).trans
      ((le_div_iff₀ c).mp (min_le_right ..))
  threshold_self := solo_threshold
  solve := Board.Tamed.solve
  solve_self := Jack.Tamed.solve

end Loop
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Port.Control.Loop.proven

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control
