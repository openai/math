module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult.Chord

/-!
# Normal kernel, locality and error

Kernel still on the full space of layer jumps; we'll repackage compactly
later. Analysis by exact locality in all variables (`EchoCut`) and
freezing the dynamic profile. No symbolic calculus remainders needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side ZoomCalc.ZReel
open ZoomCalc Pack Screen Matrix
open scoped ComplexConjugate

variable [Zoom]

-- Carry common background through the internal analytic lemmas.

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [FourierTheory] [KAreaRender] [KAreaSym] [SpinTheory] [PolarTheory] [KGeom]
set_option linter.unusedSectionVars false
variable [TubeTheory] [MomentTheory] [KPolarAPI]
open Normal Tide

abbrev τ₂ : K := 2 * K.pi
abbrev cτ : KC := (τ₂⁻¹ : K)

/-- Two-sided energy transform of one layer. Time q to be kept as
output coordinate; input q+h*u, test at q+h*b. -/
def reed (a : ℝ) (r : KS3) (i j : Fin 2) (h t : K)
    (x d : XY) (u b : K) (D : Bell) : KC :=
  ∫ᶻ e, ∫ᶻ f, KC.phase (e*b + f*(u - b)) * score a r i j h t x d e f D

/-- Link kernel in radiation coordinates. Output X,
input X + h step where step = (u,t*d), p = (u,d). -/
def lyre (a : ℝ) (r : KS3) (i j : Fin 2) (h : K)
    (χ : Tune) (t : K) (p X : Polar) : KC :=
  cτ * ∫ᶻ b, reed a r i j h t X.2 p.2 p.1 b (χ (X.1 + h*b))

def step (t : K) (p : Polar) : Polar := (p.1, t • p.2)
def land (h t : K) (p X : Polar) : Polar :=
  (X.1 + h*p.1, X.2 + (t*h) • p.2)
lemma land_eq (h t : K) (p X : Polar) : X + h • step t p = land h t p X :=
  Prod.ext rfl (by simp only [Prod.snd_add, Prod.smul_snd, step, land, smul_smul, mul_comm t])

section
variable (a : ℝ) (r : KS3) (i j : Fin 2) (h t : K)
  (x d : XY) (u b : K) (D : Bell) (p X : Polar) (χ : Tune)

lemma reed_add (F) :
    reed a r i j h t x d u b (D + F) =
      reed a r i j h t x d u b D + reed a r i j h t x d u b F := by
  simp only [reed, score_add, mul_add, integralZ_add]

lemma reed_sub (F) :
    reed a r i j h t x d u b (D - F) =
      reed a r i j h t x d u b D - reed a r i j h t x d u b F := by
  rw [eq_sub_iff_add_eq, ← reed_add, sub_add_cancel]

lemma lyre_add (η) :
    lyre a r i j h (χ + η) t p X =
      lyre a r i j h χ t p X + lyre a r i j h η t p X := by
  simp only [lyre, Pi.add_apply, reed_add, integralZ_add, mul_add]

lemma lyre_smul (c : K) :
    lyre a r i j h (c • χ) t p X = (c : KC) * lyre a r i j h χ t p X := by
  simp only [lyre, reed, Pi.smul_apply, score_smul, mul_left_comm _ (c : KC), integralZ_const_mul_c]

lemma lyre_period {n} (hn : IntK n) (q) :
    lyre a r i j h χ t p (q, x + periodX n) = lyre a r i j h χ t p (q, x) := by
  simp only [lyre, reed, score_period a r i j h t _ _ _ _ _ hn]

/-! ## Exact reciprocity and locality -/

lemma reed_reverse :
    reed a r j i h t (x + (t*h) • d) (-d) (-u) (b - u) D = conj (reed a r i j h t x d u b D) := by
  simp only [reed, conj_integralZ]
  zreel [-50*a, -50*a] => [2]
  · zmove
  · intro _ _ n; have k := scroll (right_ne_zero_of_mul n); exact ⟨k.out, k.inp⟩
  · refine integralZ_congr' (fun e _ => integralZ_congr' (fun f _ => ?_))
    rw [map_mul, KC.conj_phase, score_reverse]; congr 2; ring

lemma width_score (e) : Width (50*a) (fun f => score a r i j h t x d e f D) :=
  ⟨by zmove, ⟨_, fun _ n => (scroll n).inp⟩,
    fun _ g k => arc_score _ _ _ _ _ _ _ _ (.const _) g (.const _)
      (fun _ _ => by rw [sub_self]; exact .zero) (fun _ hu => (k _ hu).price)⟩

variable {a r i j h t x d u b D p X χ}

lemma side_cut {e} (n :
    (∫ᶻ f, KC.phase (e*b + f*(u - b)) * score a r i j h t x d e f D) ≠ 0) :
    Price (-50*a) (b - u) := by
  rw [neg_mul]
  refine (width_score a r i j h t x d D e).test (e*b) (fun f => ?_) n
  rw [smul_eq_mul, sub_eq_add_neg (e*b), ← neg_mul, neg_sub, mul_comm f]

lemma reed_side (n : reed a r i j h t x d u b D ≠ 0) :
    Price (-50*a) (b - u) := by
  obtain ⟨_, _, n⟩ := hit n
  exact side_cut n

structure EchoCut (a : ℝ) (d : XY) (u b : K) (D : Bell) : Prop where
  angle : Price (-200*a) d
  time : Price (-50*a) u
  via : Price (-50*a) b
  test : D ≠ 0

lemma echo_cut (n : reed a r i j h t x d u b D ≠ 0) : EchoCut a d u b D := by
  have bp := reed_side ((reed_reverse ..).trans_ne ((map_ne_zero _).mpr n))
  rw [sub_neg_eq_add, sub_add_cancel] at bp
  have up := bp.sub (reed_side n)
  rw [sub_sub_cancel] at up
  obtain ⟨_, _, n⟩ := hit n
  obtain ⟨_, _, n⟩ := hit n
  have k := scroll (right_ne_zero_of_mul n)
  exact ⟨k.angle, up, bp, k.test⟩

lemma lyre_cut (n : lyre a r i j h χ t p X ≠ 0) :
    Price (-50*a) p.1 ∧ Price (-200*a) p.2 := by
  obtain ⟨_, _, k⟩ := hit (right_ne_zero_of_mul n)
  exact ⟨(echo_cut k).time, (echo_cut k).angle⟩

lemma lyre_local {η}
    (he : Price (-50*a) p.1 → ∀ b, Price (-50*a) b → χ (X.1 + h*b) = η (X.1 + h*b)) :
    lyre a r i j h χ t p X = lyre a r i j h η t p X := by
  unfold lyre; apply congrArg
  refine integralZ_congr' (fun b _ => ?_)
  rw [← sub_eq_zero, ← reed_sub]
  by_contra n
  exact (echo_cut n).test (sub_eq_zero.mpr (he (echo_cut n).time _ (echo_cut n).via))

section
variable {A R : Type} [Reps A R] {S : Set A}

@[scoped zmove]
lemma lift_reed {t x d u b D}
    (ht : LiftsOn t S) (hx : LiftsOn x S) (hd : LiftsOn d S)
    (hu : LiftsOn u S) (hb : LiftsOn b S) (hc : LiftsOn D S) :
    LiftsOn (fun y => reed a r i j h (t y) (x y) (d y) (u y) (b y) (D y)) S := by
  unfold reed
  zreel [-50*a, -50*a]
  · zmove [ht, hx, hd, hu, hb, hc]; zside
  · intro _ _ _ _ n; have k := scroll (right_ne_zero_of_mul n); exact ⟨k.out, k.inp⟩

lemma lift_lyre {t p X}
    (hc : Lifts χ)
    (ht : LiftsOn t S) (hp : LiftsOn p S) (hx : LiftsOn X S) :
    LiftsOn (fun y => lyre a r i j h χ (t y) (p y) (X y)) S := by
  unfold lyre
  refine .mul (.const _) ?_
  zreel [-50*a]
  · zmove [ht, hp, hx, hc] <;> zside
  · exact fun _ _ _ _ n => (echo_cut n).via
end

lemma arc_reed {x} (ht : High (200*a) (t*h))
    (hx : Arc x) (m : wiggle x) :
    Arc (fun y => reed a r i j h t (x y) d u b D) := by
  unfold reed
  zreel [-50*a, -50*a]
  · zmove
  · intro _ _ _ _ n; have k := scroll (right_ne_zero_of_mul n); exact ⟨k.out, k.inp⟩
  · exact fun _ _ => (.mul (.const _) (arc_score_row (.const _) hx m (fun _ _ => ht) (.const _)))

lemma hol_lyre (hc : Lifts χ) (ht : High (200*a) (t*h)) (q) :
    Hol (fun y => lyre a r i j h χ t p (q, y)) (disc 0 x) := by
  intro g hg m
  unfold lyre
  refine .mul (.const _) ?_
  zreel [-50*a]
  · intro _ _
    zmove [hc]; zside
  · exact fun _ _ _ _ n => (echo_cut n).via
  · intro _ _
    exact arc_reed ht hg (fun u hu =>
      sub_sub_sub_cancel_right (g u) (g 0) x ▸ High.sub (m hu) (m zero_mem_delta))

lemma lyre_reverse (hc : Lifts χ) :
    lyre a r j i h χ t (-p) (land h t p X) = conj (lyre a r i j h χ t p X) := by
  rw [lyre, lyre, map_mul, cτ, KC.conj_ofK, conj_integralZ, shift (-p.1)]
  · apply congrArg
    simp only [land, Prod.fst_neg, Prod.snd_neg]
    exact integralZ_congr' (fun b _ => by
      rw [neg_add_eq_sub, reed_reverse, mul_sub, add_assoc, add_sub_cancel])
  · zreel [-50*a]
    · zmove [hc]; zside
    · exact fun _ _ n => (echo_cut n).via

/-! ## The static and model kernels -/

lemma cτ_tau (z : KC) : cτ * (τ₂ • z) = z := by
  rw [← peel, smul_eq_mul, ← mul_assoc, cτ, ← KC.ofK_mul, inv_mul_cancel₀, KC.ofK_one, one_mul]
  unfold τ₂
  zprice []

lemma lyre_constant :
    lyre a r i j h (fun _ => D) t p X =
      ∫ᶻ e, KC.phase (e*p.1) * score a r i j h t X.2 p.2 e e D := by
  rw [lyre, shift p.1]
  swap
  · zreel [-50*a]
    · zmove
    · exact fun _ _ n => (echo_cut n).via
  simp only [reed, ← integralZ_const_mul_c (c := cτ)]
  zreel [-50*a, -50*a] => [2]
  · zreel [-50*a]
    · zmove
    · exact fun _ _ _ _ n => (scroll (right_ne_zero_of_mul (right_ne_zero_of_mul n))).inp
  · rintro ⟨b, e⟩ _ n
    rw [integralZ_const_mul_c] at n
    have m := right_ne_zero_of_mul n
    obtain ⟨_, _, k⟩ := hit m
    exact ⟨by simpa using side_cut m, (scroll (right_ne_zero_of_mul k)).out⟩
  refine integralZ_congr' (fun e _ => ?_)
  simp only [integralZ_const_mul_c]
  rw [← cτ_tau (KC.phase _ * _), ← mul_smul_comm, τ₂,
    ← (width_score a r i j h t X.2 p.2 D e).invert e]
  apply congrArg
  simp only [← integralZ_const_mul_c, smul_eq_mul]
  refine integralZ_congr' (fun b _ => integralZ_congr' (fun f _ => ?_))
  rw [← mul_assoc, ← KC.phase_add]; congr 2; ring

lemma lyre_model :
    lyre a r i j 0 χ t p X =
      ∫ᶻ e, KC.phase (e*p.1) * score a r i j 0 t X.2 p.2 e e (χ X.1) :=
  (lyre_local (η := fun _ => χ X.1) (fun _ _ _ => by rw [zero_mul, add_zero])).trans lyre_constant

lemma lyre_single :
    lyre a r i i 0 χ t p X = lyre a r 0 0 0 χ t p X := by
  simp only [lyre_model, score_nil]

lemma price_cτ : Price 0 cτ := by unfold cτ τ₂; zprice []

lemma price_model (ha : 0 < a) (ht : Price 0 t) {q} (hc : Price q χ) :
    Price (q - 10^5*a) (lyre a r i j 0 χ t p X) := by
  rw [lyre_model]
  refine fee (-50*a) (by zmove) (fun _ n => (scroll (right_ne_zero_of_mul n)).inp)
    (fun e => ?_)
  have k := price_score (r := r) (i := i) (j := j) (x := X.2) (d := p.2) (e := e)
    ha (.zero) ht (hc X.1) (.inl rfl)
  zprice [ha, k]

abbrev SmallScale (a : ℝ) := 0 < a ∧ a ≤ 1/10^30

lemma drift_static {q} (ha : SmallScale a) (hh : Price (2 - 2*a) h)
    (ht : Price 0 t) (hc : Price q D) :
    Price (q + 2 - 10^5*a)
      (lyre a r i j h (fun _ => D) t p X - lyre a r i j 0 (fun _ => D) t p X) := by
  simp only [lyre_constant, ← integralZ_sub, ← mul_sub]
  apply fee (-50*a)
  · zmove
  · intro e n
    have k := sub_ne_zero.mp (right_ne_zero_of_mul n)
    by_cases s : score a r i j h t X.2 p.2 e e D = 0
    · exact (scroll (k.symm.trans_eq s)).inp
    · exact (scroll s).inp
  intro e
  have m := radius_change (fun u => score a r i j u t X.2 p.2 e e D)
    (200*a) (q - 10^4*a) (fun b g => arc_score_row b (.const _) (wiggle_const _)
      (fun u hu => by zprice [ht, g u hu]) (by simp only [sub_self, zero_mul]; exact .const _))
    (fun k => price_score ha.1 (by zprice [ha.1, k]) ht hc (.inl rfl))
    (by zprice [ha.2]) hh
  zprice [m, ha.1]

lemma flip_static (ha : SmallScale a) (hh : Price (2 - 2*a) h) (ht : Price 0 t)
    (hc : Price 0 D) (n : i ≠ j) :
    Price (4 - 10^5*a) (lyre a r i j h (fun _ => D) t p X) := by
  rw [lyre_constant]
  refine fee (-50*a) (by zmove) (fun _ n => (scroll (right_ne_zero_of_mul n)).inp) (fun e => ?_)
  have k := price_score_big (r := r) (x := X.2) (d := p.2) (e := e)
    (w := 2 - 202*a) ha.1 (hh.mono (by zprice [ha.2])) ht hc (.inl rfl)
    (by zprice [ha.2]) (fun _ => ⟨n, by zprice [hh], by rw [sub_self]; exact .zero⟩)
  zprice [ha.1, k]

/-! ## Freezing the dynamic term -/

/-- Localized dynamic profile and pole. -/
structure Tremolo (a : ℝ) (τ : K) (χ : Tune) : Prop where
  lift : Lifts χ
  cut {t : K} : χ t ≠ 0 → Price (1 - 500*a) (t - τ)
  arc {g} : Arc g → (∀ u ∈ delta, High (1 + a) (g u - g 0)) → Arc (fun u => χ (g u))
  price : Price (-(10^5)*a) χ
  static (t : K) : (χ t).1.2 = 0

lemma price_reed {q} (ha : 0 < a) (hh : Price 0 h) (ht : Price 0 t)
    (hc : Price q D) (s : D.1.2 = 0) :
    Price (q - 10^5*a) (reed a r i j h t x d u b D) := by
  unfold reed
  zreel [-50*a, -50*a]
  · zmove
  · intro _ _ n; have k := scroll (right_ne_zero_of_mul n); exact ⟨k.out, k.inp⟩
  · exact ⟨trivial, trivial⟩
  · rintro ⟨e, f⟩ _
    have k := price_score (r := r) (i := i) (j := j) (x := x) (d := d) (e := e) (f := f)
      ha hh ht hc (.inr s)
    rw [cardK, Nat.cast_one]
    dsimp only
    zprice [ha, k]

section
variable {τ : K}
  (ha : SmallScale a) (hh : Price (2 - 2*a) h) (m : Tremolo a τ χ)
include ha hh m

lemma freeze (q : K) (hb : Price (-50*a) b) :
    Price (1 - 10^6*a) (χ (q + h*b) - χ q) := by
  have v := radius_change (fun u => χ (q + u)) (1 + a) _
    (fun g k => m.arc (.add (.const _) g) (fun u hu => by
      rw [add_sub_add_left_eq_sub]
      exact (k u hu).sub (k 0 zero_mem_delta)))
    (fun _ => m.price _) (by zprice [ha.2]) (hh.mul hb)
  rw [add_zero] at v
  zprice [v, ha.1]

lemma drift_frozen (ht : Price 0 t) :
    Price (1 - 10^7*a)
      (lyre a r i j h χ t p X - lyre a r i j h (fun _ => χ X.1) t p X) := by
  simp only [lyre, ← mul_sub, ← integralZ_sub, ← reed_sub]
  rw [← zero_add (1 - _)]
  refine price_cτ.mul (fee (-50*a) ?_ (fun _ n => (echo_cut n).via) (fun b => ?_))
  · zmove [m.lift]; zside
  by_cases k : reed a r i j h t X.2 p.2 p.1 b (χ (X.1 + h*b) - χ X.1) = 0
  · rw [k]; exact .zero
  exact (price_reed ha.1 (by zprice [ha.2, hh]) ht (freeze ha hh m X.1 (echo_cut k).via)
    (by rw [Prod.fst_sub, Prod.snd_sub, m.static, m.static, sub_self])).mono (by zprice [ha.1])

lemma drift_dynamic (ht : Price 0 t) :
    Price (1 - 10^8*a) (lyre a r i j h χ t p X - lyre a r i j 0 χ t p X) := by
  rw [lyre_model, ← lyre_constant,
    ← sub_add_sub_cancel _ (lyre a r i j h (fun _ => χ X.1) t p X)]
  exact ((drift_frozen ha hh m ht).mono (by zprice [ha.1])).add
    ((drift_static ha hh ht (m.price X.1)).mono (by zprice [ha.1]))

lemma near_time (n : lyre a r i j h χ t p X ≠ 0) :
    Price (1 - 500*a) (X.1 - τ) := by
  obtain ⟨b, _, k⟩ := hit (right_ne_zero_of_mul n)
  have v := m.cut (echo_cut k).test
  rw [add_sub_right_comm] at v
  zprice [v, (echo_cut k).via, hh, ha.1]

end

/-! ## Better flip error by frequency cutoff -/

def thread (a : ℝ) (r : KS3) (i j : Fin 2) (h : K)
    (χ : Tune) (t : K) (p X : Polar) (b e f : K) : KC :=
  KC.phase (e*b + f*(p.1 - b)) * score a r i j h t X.2 p.2 e f (χ (X.1 + h*b))

lemma lift_thread {A R : Type} [Reps A R] {S : Set A} {t p X b e f}
    (hc : Lifts χ)
    (ht : LiftsOn t S) (hp : LiftsOn p S) (hx : LiftsOn X S)
    (hb : LiftsOn b S) (he : LiftsOn e S) (hf : LiftsOn f S) :
    LiftsOn (fun y => thread a r i j h χ (t y) (p y) (X y) (b y) (e y) (f y)) S := by
  unfold thread; zmove [hc, ht, hp, hx, hb, he, hf]; zside

lemma thread_scroll {e f} (n : thread a r i j h χ t p X b e f ≠ 0) :
    Scroll a p.2 e f (χ (X.1 + h*b)) := scroll (right_ne_zero_of_mul n)

lemma lyre_thread :
    lyre a r i j h χ t p X =
      cτ * ∫ᶻ b, ∫ᶻ e, ∫ᶻ f, thread a r i j h χ t p X b e f := rfl

section
variable {τ : K}
  (ha : SmallScale a) (hh : Price (2 - 2*a) h) (hl : Low (2 + 2*a) h)
  (m : Tremolo a τ χ)
  (hx : Price (1 - 500*a) (X.1 - τ))
  {e f : K}

include hl m hx

lemma thread_via (n : χ (X.1 + h*b) ≠ 0) : Price (-1 - 502*a) b := by
  have v := m.cut n
  rw [add_sub_right_comm] at v
  zprice [v, hx, hl]

lemma thread_swap :
    lyre a r i j h χ t p X =
      cτ * ∫ᶻ e, ∫ᶻ f, ∫ᶻ b, thread a r i j h χ t p X b e f := by
  rw [lyre_thread]
  apply congrArg
  zreel [-1 - 502*a, -50*a, -50*a] => [2, 3]
  · zmove [lift_thread m.lift]
  · intro _ _ n
    have k := thread_scroll n
    exact ⟨thread_via hl m hx k.test, k.out, k.inp⟩
  · rfl

include hh

lemma thread_fourier (n : (∫ᶻ b, thread a r i j h χ t p X b e f) ≠ 0) :
    Price (1 - 3*a) (f - e) := by
  have k : Width (-1 + 3*a)
      (fun b => score a r i j h t X.2 p.2 e f (χ (X.1 + h*b))) := by
    refine ⟨?_, ⟨_, fun _ g => thread_via hl m hx (scroll g).test⟩, ?_⟩
    · zmove [m.lift]; zside
    intro u g w
    apply arc_score
    · exact .const _
    · exact .const _
    · exact m.arc (.add (.const _) (.mul (.const _) g)) (fun s hs => by
        rw [add_sub_add_left_eq_sub, ← mul_sub]
        zprice [hh, w s hs])
    · intro _ _; rw [sub_self]; exact .zero
    · intro _ _; rw [sub_self]; exact .zero
  rw [show 1 - 3*a = -(-1 + 3*a) by ring]
  refine k.test (f*p.1) (fun b => ?_) n
  rw [smul_eq_mul, thread]; congr 2; ring

include ha

lemma price_inner_flip (ht : Price 0 t) (ij : i ≠ j) :
    Price (3 - 10^6*a) (∫ᶻ b, thread a r i j h χ t p X b e f) := by
  by_cases k : (∫ᶻ b, thread a r i j h χ t p X b e f) = 0
  · rw [k]; exact .zero
  have fd := thread_fourier hh hl m hx k
  refine fee _ (by zmove [lift_thread m.lift])
    (fun _ n => thread_via hl m hx (thread_scroll n).test) (fun b => ?_)
  have v := price_score_big (r := r) (x := X.2) (d := p.2) (e := e) (f := f)
    (w := 2 - 202*a) ha.1 (hh.mono (by zprice [ha.2])) ht (m.price (X.1 + h*b)) (.inr (m.static _))
    (by zprice [ha.2]) (fun _ => ⟨ij, by zprice [hh], by zprice [fd, ha.1]⟩)
  unfold thread; zprice [ha.1, v]

omit hx in
lemma flip_dynamic (ht : Price 0 t) (ij : i ≠ j) :
    Price (3 - 10^7*a) (lyre a r i j h χ t p X) := by
  by_cases n : lyre a r i j h χ t p X = 0
  · rw [n]; exact .zero
  have v := near_time ha hh m n
  rw [thread_swap hl m v, ← zero_add (3 - _)]
  refine price_cτ.mul ?_
  zreel [-50*a, -50*a]
  · zreel [-1 - 502*a]
    · zmove [lift_thread m.lift]
    · exact fun _ _ _ _ k => thread_via hl m v (thread_scroll k).test
  · intro _ _ k
    obtain ⟨_, _, k⟩ := hit k
    exact ⟨(thread_scroll k).out, (thread_scroll k).inp⟩
  · exact ⟨trivial, trivial⟩
  · rw [cardK, Nat.cast_one]
    exact fun _ _ => (price_inner_flip ha hh hl m v ht ij).mono (by zprice [ha.1])

end

end

/-! ## Amplified probe estimates -/

/-- Parameters of the normal-kernel problem. -/
structure Stage extends RayRow where
  a : ℝ
  w : ℝ
  ℓ : K
  D : Spectrum
  χ : Signal
  v : V
  ok : Setup a w toRayRow ℓ D χ v

namespace Stage

variable (s : Stage)

def h := s.ℓ^2

lemma tiny : SmallScale s.a := ⟨s.ok.pos, s.ok.tiny.trans (by norm_num)⟩
lemma wide : -s.a ≤ s.w - 1 ∧ s.w - 1 ≤ s.a := abs_le.mp s.ok.width
lemma nonzero : s.ℓ ≠ 0 := by zprice [s.ok.large]
lemma hpos : 0 < s.h := sq_pos_of_ne_zero s.nonzero
lemma hh : Price (2 - 2*s.a) s.h := by unfold h; zprice [s.ok.small]
lemma hl : Low (2 + 2*s.a) s.h := by unfold h; zprice [s.ok.large]

def weakPart : Tune := fun T =>
  cap (1 - 500*s.a) (T - s.τ) • (weakTest s.ℓ s.D s.χ T, s.v)

lemma weak_tremolo : Tremolo s.a s.τ s.weakPart := by
  have c {T} (n : s.weakPart T ≠ 0) : Price (1 - 500*s.a) (T - s.τ) :=
    cap_support (smul_ne_zero_iff.mp n).1
  have k {T} (n : s.weakPart T ≠ 0) := s.ok.weak ((c n).mono (by zprice [s.ok.pos]))
  refine ⟨?_, c, ?_, ?_, ?_⟩
  · unfold weakPart weakTest
    zmove [s.ok.test.reg.liftsOn]
  · intro g hg m
    exact Arc.smul (arc_cap (hg.sub (.const _)) (fun u hu => by
      rw [sub_sub_sub_cancel_right]; zprice [m u hu, s.ok.pos]))
      (.pair (.sub (s.ok.test.reg.hol (g 0) trivial hg
        (fun _ hu => (m _ hu).mono (by zprice [s.wide]))) (.const _)) (.const _))
  · intro T
    by_cases n : s.weakPart T = 0
    · rw [n]; exact .zero
    unfold weakPart; zprice [(k n).1, s.ok.pole, price_cap (1 - 500*s.a) (T - s.τ), s.ok.pos]
  · intro T
    by_cases n : s.weakPart T = 0
    · rw [n]; rfl
    simp only [weakPart, Prod.smul_fst, Prod.smul_snd, (k n).2, smul_zero]

lemma weak_at {T} (ht : Price (1 - 100*s.a) (T - s.τ)) :
    s.weakPart T = (weakTest s.ℓ s.D s.χ T, s.v) := by
  rw [weakPart, cap_one (by zprice [ht, s.ok.pos]), one_smul]

def base : Tune := fun _ => (s.D, 0)
def run := s.base + s.ℓ • s.weakPart
def original : Tune := s.ℓ • (tideOnly s.χ + poleOnly s.v)

lemma lift_base : Lifts s.base := LiftsOn.const _
lemma price_base : Price 0 s.base := fun _ => ⟨s.ok.stiff, .zero⟩
lemma lift_run : Lifts s.run := s.lift_base.add (.smul (.const s.ℓ) s.weak_tremolo.lift)
lemma lift_real : Lifts s.original :=
  .smul (.const s.ℓ) (.add (lifts_tide s.ok.test) (lifts_pole s.v))

lemma wpos : 0 < s.w := by zprice [s.wide, s.tiny.2]

lemma run_at {T} (ht : Price (1 - 100*s.a) (T - s.τ)) :
    trim s.w s.original T = s.run T := by
  rw [trim, cap_one (by zprice [ht, s.tiny.2, s.wpos, s.ok.impact.time]),
    one_smul, original, run]
  unfold base
  simp only [Pi.smul_apply, Pi.add_apply, tideOnly, poleOnly, s.weak_at ht, weakTest]
  apply Prod.ext
  · rw [Prod.smul_fst, Prod.fst_add, Prod.fst_add, Prod.smul_fst]
    dsimp only
    rw [add_zero, smul_sub, smul_inv_smul₀ s.nonzero, add_sub_cancel]
  · simp only [Prod.smul_snd, Prod.snd_add, zero_add]

/-- Estimates for re-packaging. -/
lemma run_error (i) {t} (ht : Price 0 t) (p X) :
    Price (2 - 10^9*s.a)
      (lyre s.a s.r i i s.h s.run t p X -
        (lyre s.a s.r 0 0 0 s.base t p X + s.ℓ * lyre s.a s.r 0 0 0 s.weakPart t p X)) := by
  rw [← lyre_single (i := i), ← lyre_single (i := i) (χ := s.weakPart),
    run, lyre_add, lyre_smul, add_sub_add_comm, ← mul_sub]
  exact .add
    ((drift_static s.tiny s.hh ht ⟨s.ok.stiff, .zero⟩).mono (by zprice [s.ok.pos]))
    ((s.ok.small.ofK.mul (drift_dynamic s.tiny s.hh s.weak_tremolo ht)).mono (by zprice [s.ok.pos]))

lemma run_flip {t} (ht : Price 0 t) {i j} (n : i ≠ j) (p X) :
    Price (4 - 10^9*s.a) (lyre s.a s.r i j s.h s.run t p X) := by
  rw [run, lyre_add, lyre_smul]
  exact .add
    ((flip_static s.tiny s.hh ht ⟨s.ok.stiff, .zero⟩ n).mono (by zprice [s.ok.pos]))
    ((s.ok.small.ofK.mul (flip_dynamic s.tiny s.hh s.hl s.weak_tremolo ht n)).mono
      (by zprice [s.ok.pos]))

/-! ## Casting the normal kernel back to the radiation operator

* The layer integrand on tubes, `score_true`. Includes scaling and
  cutoff proofs; the singularity is resolved.
* `scale_play`: the link kernel applied to radiation recovers one
  layer of the tidal operator. Replace the signal by locality
  (`cast_back`); Fourier inversion and `score_true` (`match_pulse`);
  permutation and simultaneous rescaling of all variables.
* Stack the layers; `full_play` passes to the limit of vanishing
  minimum layer scale.
-/

/-- Valuation of h. -/
def vH := (exists_firm s.hpos).choose
lemma firmH : Firm s.vH s.h := (exists_firm s.hpos).choose_spec

/-- Negated valuation of central energy. -/
def vF := (exists_strip s.wpos s.ok.impact).choose
lemma strip : Strip s.w s.vF s.toRayRow :=
  (exists_strip s.wpos s.ok.impact).choose_spec

lemma nearH : 2 - 2*s.a ≤ s.vH ∧ s.vH ≤ 2 + 2*s.a := by
  zprice [s.hh, s.hl, s.firmH]

lemma nearF : 2 - 2*s.a ≤ s.vF ∧ s.vF ≤ 2 + 2*s.a := by
  zprice [s.ok.energy, s.strip.firm, s.strip.le, s.wide]

def coarse := s.h * spanG s.a
lemma firm_coarse : Firm (s.vH - 100*s.a) s.coarse := by
  unfold coarse spanG
  zprice +sign [s.firmH, mon_firm (-100*s.a)]

abbrev feed : Tune := trim s.w s.original
lemma lift_feed : Lifts s.feed := lift_trim _ s.lift_real
def skin (t) := layer s.coarse t

section
variable {t : K}

lemma door_gate (E : K) {F : K} (hf : Firm (-s.vF) F) :
    gate E F = s.h * door (50*s.a) (s.h*E) (s.h*F) := by
  have g : Firm (s.vH - s.vF) (s.h*F) := by zprice +sign [s.firmH, hf]
  rw [door_eq g, scale_gate s.hpos] <;> zprice [s.nearH, s.nearF, s.tiny.1]

lemma skin_cloud {o b : KS3} {m} (k : (t*s.h) • m = jump o b) (ht : t ≠ 0) :
    cloud s.a m = (t*s.h)^2 * t * s.skin t (gap o b) := by
  rw [cloud, skin, layer, coarse, gap, ← k, chord2_smul, ← mul_assoc]
  have n := s.hpos.ne'
  have g : spanG s.a ≠ 0 := (mon_pos _).ne'
  congr 1
  · field_simp
  · congr 2; field_simp

lemma wire_delta {o b : KS3} {m} (k : (t*s.h) • m = jump o b) (E F) :
    wire s.h t (s.h*E) (s.h*F) m (mid o b) = deltaK E F o b := by
  rw [wire, ← mul_sub, mul_comm s.h, mul_assoc, mul_inv_cancel₀ s.hpos.ne', mul_one]
  rw [show (s.h*E + s.h*F)/2*t = (E + F)/2*(t*s.h) by ring, ← smul_smul, k,
    mid, jump, deltaK]
  funext j
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

abbrev atX (x : XY) := latS s.r x.1 x.2

variable (ht : 0 < t) (pt : Price 0 t)
  (x d x' : XY) (shift : x' = x + (t*s.h) • d)
  (hz : High 0 x'.2)
include ht pt shift hz

lemma near_snip (hw : (t*s.h)*d.1 ∈ ringZ.set)
    (n : s.skin t (gap (s.atX x) (s.atX x')) ≠ 0) :
    snip s.a d = 1 := by
  obtain ⟨b, hb⟩ := exists_firm ht
  have ht' : Price (s.vH + b - 100*s.a) (s.coarse*t) := by zprice [hb, s.firm_coarse]
  have v := support_layer ht' n
  subst x'
  obtain ⟨u, w⟩ := price_offsets (by zprice [hb, pt, s.nearH, s.tiny.2]) hz hw v
  change Price _ (_*d.2) at w
  rw [snip, cap_one, cap_one, mul_one] <;> zprice [u, w, s.firmH, hb, s.tiny.1]

variable (hw : (t*s.h)*d.1 ∈ ringZ.set)
include hw

/-- At relevant tube data, the density is exactly the
rescaled operator integrand (single layer). -/
lemma score_true (E F) (hf : Firm (-s.vF) F) (D : Bell) (i j) :
    score s.a s.r i j s.h t x d (s.h*E) (s.h*F) D =
      ((s.h * (t*s.h)^2 * s.skin t (gap (s.atX x) (s.atX x')) * gate E F : K) : KC) *
        face E F (s.atX x) (s.atX x') D i j := by
  have cut := s.near_snip ht pt x d x' shift hz hw
  rw [score]
  by_cases n : snip s.a d = 0
  · have : s.skin t (gap (s.atX x) (s.atX x')) = 0 := by
      by_contra v
      exact one_ne_zero ((cut v).symm.trans n)
    rw [n, this, zero_mul, zero_mul, mul_zero, zero_mul, KC.ofK_zero, zero_mul, zero_mul]
  have hj : High 0 ((t*s.h) • d) := by zprice [snip_cut n, s.hh, s.tiny.2, pt]
  have hz' : High 0 x.2 := by
    rw [eq_sub_of_add_eq shift.symm]
    exact hz.sub hj.snd
  have k : (t*s.h) • chord s.r x (t*s.h) d = jump (s.atX x) (s.atX x') := by
    rw [chord_true _ _ _ _ hz' hj, ← shift, seat_eq _ _ hz', seat_eq _ _ hz]
  rw [← shift, seat_eq _ _ hz', seat_eq _ _ hz, s.wire_delta k, s.door_gate _ hf,
    s.skin_cloud k ht.ne', face, of_apply]
  by_cases v : s.skin t (gap (s.atX x) (s.atX x')) = 0
  · rw [v, mul_zero, mul_zero, zero_mul, mul_zero, zero_mul, KC.ofK_zero, zero_mul, zero_mul]
  rw [cut v, one_mul, ← k]
  push_cast
  apply aux
  exact amp_scale ..
where
  aux {g t h s d x y : KC} (k : h^2*y = t*x) :
      g*t*s*d*x = h*g*s*(h*d)*y := by linear_combination -g*s*d*k

end

abbrev normRad := τ₂.sqrt⁻¹

lemma hel_ne {x : Hel} {j} (h : x j ≠ 0) : x ≠ 0 := fun w => h (congrFun w j)

section

variable {r : Rad} (hr : Tube s.w s.toRayRow r)
include hr

lemma wide_polar (x : XY) (j) :
    Width (2*s.w) (fun F => polar s.r r (F, x) j) := by
  have g := s.ok.impact.toRowGood
  have v := hr.polar g
  refine ⟨?_, ⟨_, fun _ n => (s.strip.strip hr (hel_ne n)).1.2.price⟩, ?_⟩
  · zmove [v.lifts]; zside
  · intro u hu k
    refine (g.tubeRules.hol_polar v (u 0, x) (hu.pair (.const x))
      (fun t ht => High.pair (k t ht) (by rw [sub_self]; exact .zero))).apply j

lemma screen : ScreenTube s.w s.toRayRow (radiation s.r r) :=
  hr.radiation s.ok.impact.toRowGood

lemma ray_near {X : Polar} (n : radiation s.r r X ≠ 0) :
    Price (1 - 3*s.a) (X.1 - s.τ) ∧ Price 0 X.1 := by
  have h := ((s.screen hr).support _ _ _ n).1
  zprice [h, s.ok.energy, s.wide, s.tiny.2, s.ok.impact.time]

lemma listen (x : XY) (F q : K) (j) :
    (s.h : KC) * (∫ᶻ u, cτ * KC.phase (F*(q + s.h*u)) * radiation s.r r (q + s.h*u, x) j) =
      (normRad : KC) * polar s.r r (F, x) j := by
  have l : IntegrableZ (fun v => cτ * KC.phase (F*v) * radiation s.r r (v, x) j) volumeZ := by
    zreel [0]
    · zmove [(s.screen hr).lifts]; zside
    · exact fun _ _ n => (s.ray_near hr (hel_ne (right_ne_zero_of_mul n))).2
  rw [← smul_eq_mul, peel, ← aff_pos q s.hpos l, ← cτ_tau ((normRad : KC)*_),
    ← mul_smul_comm, τ₂, ← (s.wide_polar hr x j).invert F]
  simp only [radiation, Pi.smul_apply, integralZ_apply, ← peel, smul_eq_mul, ← integralZ_const_mul_c]
  refine integralZ_congr' (fun v _ => integralZ_congr' (fun E _ => ?_))
  rw [mul_assoc, mul_left_comm (KC.phase _), ← mul_assoc (KC.phase _), ← KC.phase_add,
    show F*v + -(v*E) = (F - E)*v by ring]

end

def cast (r : Rad) (t : K) (p X : Polar) (i : Fin 2) : KC :=
  ∑ j, lyre s.a s.r i j s.h s.run t p X * radiation s.r r (land s.h t p X) j

def play (r : Rad) (t : K) (X : Polar) (i : Fin 2) : KC :=
  ∫ᶻ d₁, ∫ᶻ d₂, ∫ᶻ u, s.cast r t (u, d₁, d₂) X i

def back (r : Rad) (t : K) (p X : Polar) (b e f : K) (i : Fin 2) : KC :=
  ∑ j, (cτ * thread s.a s.r i j s.h s.feed t p X b e f) * radiation s.r r (land s.h t p X) j

def pulse (r : Rad) (t : K) (X : Polar) (i : Fin 2) (E T F w ψ : K) : KC :=
  ((s.h * normRad : K) : KC) * KC.phase (-(X.1*E)) *
    hem (s.skin t) s.feed s.r r (E, X.2) T ψ w F i

section
variable {r : Rad} (hr : Tube s.w s.toRayRow r)
include hr

lemma cast_back (t : K) (p X : Polar) (i) :
    s.cast r t p X i = ∫ᶻ b, ∫ᶻ e, ∫ᶻ f, s.back r t p X b e f i := by
  simp only [cast, back, integralZ_sum, integralZ_mul_const_c, integralZ_const_mul_c, ← lyre_thread]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases n : radiation s.r r (land s.h t p X) j = 0
  · rw [n, mul_zero, mul_zero]
  refine congrArg (· * _) ?_
  have v := (s.ray_near hr (hel_ne n)).1
  simp only [land, add_sub_right_comm X.1] at v
  symm; apply lyre_local
  intro hp b hb; apply s.run_at
  rw [add_sub_right_comm]
  zprice [hp, hb, v, s.hh, s.tiny]

lemma back_lift {A R : Type} [Reps A R] {S : Set A} {p b e f} (t : K) (X : Polar) (i)
    (hp : LiftsOn p S) (hb : LiftsOn b S) (he : LiftsOn e S) (hf : LiftsOn f S) :
    LiftsOn (fun y => s.back r t (p y) X (b y) (e y) (f y) i) S := by
  unfold back land; zmove [lift_thread s.lift_feed, (s.screen hr).lifts, hp, hb, he, hf]; zside

lemma trail {t p X b e f i} (n : s.back r t p X b e f i ≠ 0) :
    Scroll s.a p.2 e f (s.feed (X.1 + s.h*b)) ∧ Price 0 (X.1 + s.h*p.1) := by
  obtain ⟨j, _, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  exact ⟨thread_scroll (right_ne_zero_of_mul (left_ne_zero_of_mul k)),
    (s.ray_near hr (hel_ne (right_ne_zero_of_mul k))).2⟩

end

section
variable {r : Rad} (hr : Tube s.w s.toRayRow r) (X : Polar) (i : Fin 2)
include hr

lemma unroll (t : K) (d : XY) (b E F : K) :
    s.h • (∫ᶻ u, s.back r t (u, d) X b (s.h*E) (s.h*F) i) =
      (normRad : KC) * KC.phase (-(X.1*E)) * KC.phase ((E - F)*(X.1 + s.h*b)) *
        ∑ j, score s.a s.r i j s.h t X.2 d (s.h*E) (s.h*F) (s.feed (X.1 + s.h*b)) *
          polar s.r r (F, X.2 + (t*s.h) • d) j := by
  simp only [back, thread, land, ← peel, smul_eq_mul, integralZ_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  -- move normRad to polar and invert
  generalize score .. = z
  rw [show ∀ a b c z p : KC, a*b*c*(z*p) = (b*c*z)*(a*p) from by intros; ring,
    ← KC.phase_add, ← s.listen hr _ _ X.1, mul_left_comm _ (s.h : KC), ← integralZ_const_mul_c
      (c := KC.phase _ * z)]
  apply congrArg
  refine integralZ_congr' (fun u _ => ?_)
  rw [show s.h*E*b + s.h*F*(u - b) =
    (-(X.1*E) + (E - F)*(X.1 + s.h*b)) + F*(X.1 + s.h*u) by ring, KC.phase_add]
  ac_rfl

lemma match_pulse {t} (ht : 0 < t) (pt : Price 0 t) (d : XY) (hw : t*s.h*d.1 ∈ ringZ.set)
    (b E F : K) :
    s.h • (∫ᶻ u, s.back r t (u, d) X b (s.h*E) (s.h*F) i) =
      (t*s.h)^2 • s.pulse r t X i E (X.1 + s.h*b) F (t*s.h*d.2) (t*s.h*d.1) := by
  rw [s.unroll hr, pulse, hem, note, raw]
  simp only [Pi.smul_apply, ← peel, smul_eq_mul, mulVec, dotProduct, Finset.mul_sum]
  let y := X.2 + (t*s.h) • d
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← polar_load]
  apply aux
  intro n
  obtain ⟨hf, hz⟩ := s.strip.strip hr (hel_ne n)
  exact s.score_true ht pt X.2 d y rfl hz hw E F hf _ _ _
where
  aux {a b c p z : KC} {u H l m g : K}
      (h : p ≠ 0 → c = ((H*l*m*g : K) : KC)*z) :
      (u : KC)*a*b*(c*p) = l*(((H*u : K) : KC)*a*(b*(m*(g*(z*p))))) := by
    by_cases n : p = 0
    · simp only [n, mul_zero]
    rw [h n]
    push_cast
    ring

end

section
variable {f g : K → KC} {a b c : K}

-- Change one variable in an integral with cumulative scaling factors.

lemma surf_start (he : (1 : K) • (∫ᶻ x, f x) = (1 : K) • (∫ᶻ x, g x)) :
    (∫ᶻ x, f x) = ∫ᶻ x, g x := by rwa [one_smul, one_smul] at he

lemma surf (hc : 0 < c) (hf : IntegrableZ f volumeZ)
    (he : ∀ x, (a*c) • f (c*x) = b • g x) :
    a • (∫ᶻ x, f x) = b • (∫ᶻ x, g x) := by
  rw [aff_pos 0 hc hf, smul_smul, ← integralZ_smul, ← integralZ_smul]
  exact integralZ_congr' (fun x _ => by rw [zero_add, he])

lemma surf' (q : K) (hc : 0 < c) (hf : IntegrableZ f volumeZ)
    (he : ∀ x, a • f x = (c*b) • g (q + c*x)) :
    a • (∫ᶻ x, f x) = b • (∫ᶻ x, g x) := by
  rw [aff_pos (-(c⁻¹*q)) (inv_pos.mpr hc) hf,
    smul_comm a, ← integralZ_smul _ a, ← integralZ_smul, ← integralZ_smul]
  refine integralZ_congr' (fun x _ => ?_)
  rw [he, mul_add, mul_neg, mul_inv_cancel_left₀ hc.ne', mul_inv_cancel_left₀ hc.ne',
    add_neg_cancel_left, smul_smul, inv_mul_cancel_left₀ hc.ne']

lemma surf_zero (hc : 0 < c) (hf : IntegrableZ f volumeZ)
    (he : ∀ x, a • f x = (c*b) • g (c*x)) :
    a • (∫ᶻ x, f x) = b • (∫ᶻ x, g x) :=
  surf' 0 hc hf (fun x => by rw [zero_add]; exact he _)

lemma high_ring {x : K} (hx : High 0 x) : x ∈ ringZ.set := by
  rw [ringZ, boxZ_set_k, Set.uIcc_of_le (neg_le_self K.pi_pos.le)]
  exact abs_le.mp ((hx.abs_lt (by zprice [])).le.trans (abs_of_pos K.pi_pos).le)

lemma surf_ring (hc : 0 < c) (hf : IntegrableZ f volumeZ)
    (hw : ∀ x, f x ≠ 0 → High 0 (c*x))
    (he : ∀ x, c*x ∈ ringZ.set → a • f x = (c*b) • g (c*x)) :
    a • (∫ᶻ x, f x) = b • (∫ᶻ x, g x ∂ringZ) := by
  rw [aff_pos 0 (inv_pos.mpr hc) hf]
  simp only [zero_add]
  have l : Lifts (fun x => f (c⁻¹*x)) := by zmove [hf.1]; exact fun _ _ => trivial
  rw [volumeZ_eq_boxZ (a := -K.pi) (b := K.pi) l,
    smul_comm a, ← integralZ_smul _ a, ← integralZ_smul, ← integralZ_smul]
  · refine integralZ_congr' (fun x hx => ?_)
    rw [he, mul_inv_cancel_left₀ hc.ne', smul_smul, inv_mul_cancel_left₀ hc.ne']
    rwa [mul_inv_cancel_left₀ hc.ne']
  · exact fun _ => neg_le_self K.pi_pos.le
  · exact fun x n => high_ring (mul_inv_cancel_left₀ hc.ne' x ▸ hw _ n)
end

section
variable {r : Rad} (hr : Tube s.w s.toRayRow r) (X : Polar) (i : Fin 2)
include hr

lemma scale_play {t} (ht : 0 < t) (pt : Price 0 t) :
    s.play r t X i =
      ∫ᶻ E, ∫ᶻ T, ∫ᶻ F, ∫ᶻ w, (∫ᶻ ψ, s.pulse r t X i E T F w ψ ∂ringZ) := by
  simp only [play, s.cast_back hr]
  obtain ⟨u, hu⟩ := exists_price X.1
  -- Joint rearrangement retaining slice integrability.
  zreel [-200*s.a, -200*s.a, (min u 0 - s.vH),
    (min u (-(2*s.w) - 1) - s.vH), -50*s.a, -50*s.a] => [5, 4, 6, 2, 1] valid
  · zmove [s.back_lift hr]
  · rintro ⟨d₁, d₂, v, b, e, f⟩ _ n
    obtain ⟨k, p⟩ := s.trail hr n
    dsimp only at k p ⊢
    exact ⟨k.angle.1, k.angle.2, by zprice [hu, p, s.firmH],
      by zprice [hu, trim_cut k.test, s.firmH], k.out, k.inp⟩
  intro l
  apply surf_start
  refine surf s.hpos l.1 (fun E => ?_)
  have v := l.2 (s.h*E) trivial
  clear l
  refine surf' X.1 s.hpos v.1 (fun b => ?_)
  have w := v.2 b trivial
  clear v
  rw [one_mul, mul_one, smul_right_inj s.hpos.ne']
  apply surf_start
  refine surf s.hpos w.1 (fun F => ?_)
  have g := w.2 (s.h*F) trivial
  clear w
  have p := mul_pos ht s.hpos
  refine surf_zero p g.1 (fun d₂ => ?_)
  rw [one_mul, mul_one]
  refine surf_ring p (g.2 d₂ trivial).1 ?_ (fun d₁ hw => ?_)
  · intro d₁ n
    obtain ⟨_, _, m⟩ := hit n
    zprice [show Price (-200*s.a) d₁ from (s.trail hr m).1.angle.1, s.hh, pt, s.tiny.2]
  · rw [← sq]
    exact s.match_pulse hr X i ht pt (d₁, d₂) hw b E F

end

section
variable {r : Rad} (hr : Tube s.w s.toRayRow r) (X : Polar) (i : Fin 2)
include hr

lemma lift_pulse {A R : Type} [Reps A R] {S : Set A} {t E T F w ψ}
    (ht : LiftsOn t S) (he : LiftsOn E S) (hT : LiftsOn T S) (hf : LiftsOn F S)
    (hw : LiftsOn w S) (hp : LiftsOn ψ S) (hn : ∀ y ∈ S, t y ≠ 0) :
    LiftsOn (fun y => s.pulse r (t y) X i (E y) (T y) (F y) (w y) (ψ y)) S := by
  unfold pulse hem note skin
  dsimp only
  zmove [ht, he, hT, hf, hw, hp, lift_layer s.firm_coarse.ne, lift_raw s.w,
    s.lift_feed, (s.strip.sails hr).lift]
  · zside
  · exact hn
  · exact fun _ _ => gap_nn ..
  · zside
  · zside
  · exact fun _ _ => load_shell (s.strip.band hr)

lemma early_layer {y : K} (hy : 0 < y) (py : Price 0 y) :
    (∫ᶻ t, s.play r t X i ∂boxZ y 1) =
      s.h • radiation s.r (regOp (s.coarse*y) s.original r) X i := by
  have tp t (ht : t ∈ (boxZ y 1).set) : 0 < t ∧ Price 0 t := by
    rw [boxZ_set_k] at ht
    rcases Set.mem_uIcc.mp ht with h|h
    · exact ⟨hy.trans_le h.1, Price.one.of_le (hy.le.trans h.1) h.2⟩
    · exact ⟨zero_lt_one.trans_le h.1, py.of_le (zero_le_one.trans h.1) h.2⟩
  rw [integralZ_congr' (fun t ht => s.scale_play hr X i (tp t ht).1 (tp t ht).2)]
  obtain ⟨p, hp⟩ := exists_price X.2.2
  change _ = _ -- present equality to zreel
  zreel [0, -s.vF, -(2*s.w) - 1, -s.vF, min p 0, 0] => [2, 3, 6, 5, 4]
  · zmove [s.lift_pulse hr]
    exact fun _ h => (tp _ h.1).1.ne'
  · rintro ⟨t, E, T, F, w, ψ⟩ _ n
    have k := note_hit (hel_ne (right_ne_zero_of_mul n))
    obtain ⟨hf, hz⟩ := s.strip.strip hr ((polar_load ..).trans_ne k.in_ne)
    dsimp only at *
    exact ⟨trivial, (k.back hf).2.price, trim_cut k.test, hf.2.price, by zprice [hp, hz], trivial⟩
  have sails := s.strip.sails hr
  have v : regOp (s.coarse*y) s.original r =
      launch (sash (s.coarse*y) - sash s.coarse) s.feed r := by
    rw [regOp, launch, launch, voyage_trim (coat_sash _) sails,
      coarse_voyage s.strip hr s.firm_coarse.2
        (by zprice [s.wide, s.nearH, s.tiny])
        (by zprice [s.nearF, s.nearH, s.tiny])]
  rw [v, radiation]
  have coat : Coat (sash (s.coarse*y) - sash s.coarse) := (coat_sash _).sub (coat_sash _)
  simp only [polar_launch s.strip hr coat,
    Pi.smul_apply, integralZ_apply, smul_smul, ← integralZ_csmul, ← integralZ_smul]
  refine integralZ_congr' (fun E _ => integralZ_congr' (fun T _ =>
    integralZ_congr' (fun ψ _ => integralZ_congr' (fun w _ =>
      integralZ_congr' (fun F _ => ?_)))))
  simp only [pulse, hem, note, Pi.smul_apply, Pi.sub_apply, sash_layer s.firm_coarse.ne (gap_nn ..) hy]
  rw [integralZ_const_mul_c, integralZ_csmul, integralZ_smul_const, mul_assoc,
    ← smul_eq_mul, peel]
  rfl

lemma lift_cast {A R : Type} [Reps A R] {S : Set A} {t p}
    (ht : LiftsOn t S) (hp : LiftsOn p S) :
    LiftsOn (fun y => s.cast r (t y) (p y) X i) S := by
  unfold cast land; zmove [ht, hp, lift_lyre s.lift_run, (s.screen hr).lifts]; zside

omit hr in
lemma cast_cut {t p} (n : s.cast r t p X i ≠ 0) :
    Price (-50*s.a) p.1 ∧ Price (-200*s.a) p.2 := by
  obtain ⟨_, _, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  exact lyre_cut (left_ne_zero_of_mul k)

lemma lift_play : Lifts (fun t => s.play r t X i) := by
  unfold play
  change LiftsOn _ _
  zreel [-200*s.a, -200*s.a, -50*s.a]
  · zmove [s.lift_cast hr]
  · intro _ _ _ _ n
    obtain ⟨p, q⟩ := s.cast_cut _ _ n
    exact ⟨q.1, q.2, p⟩

omit hr in
lemma rad_sub (u v : Rad) :
    radiation s.r (u - v) = radiation s.r u - radiation s.r v := by
  rw [eq_sub_iff_add_eq, ← radiation_add, sub_add_cancel]

open Filter

lemma full_play :
    (∫ᶻ t, s.play r t X i ∂unitZ) =
      s.h • radiation s.r (wash s.original r) X i := by
  apply LimZ.uniq (l := atTop) (f := fun q =>
    s.h • radiation s.r (regOp (mon q) s.original r) X i)
  · intro p
    have l := s.lift_play hr X i
    obtain ⟨v, hv⟩ := ((MeasureZ.compact_set unitZ).image (l.restrict _)).exists_price
    filter_upwards [eventually_gt_atTop (s.vH - 100*s.a), eventually_ge_atTop
      (p - v + (s.vH - 100*s.a))] with q q₁ q₂
    let y := mon q / s.coarse
    have k : Firm (q - (s.vH - 100*s.a)) y := by
      unfold y; zprice +sign [s.firm_coarse, mon_firm q]
    have h : High 0 y := by zprice [k, q₁]
    have e := s.early_layer hr X i k.1 h.price
    rw [show s.coarse*y = mon q from mul_div_cancel₀ _ s.firm_coarse.ne] at e
    rw [← e, unitZ, show (Cart.one : K) = 1 from rfl,
      ← boxZ_add_k (b := y) (c := 1) (a := 0) (l.restrict _), sub_add_eq_sub_sub_swap, sub_self, zero_sub]
    rw [← sub_add_cancel p v]
    refine (price_integralZ_finite ?_ (l.restrict _) (fun t ht => hv _ ⟨t, ?_, rfl⟩)).neg
    · rw [boxZ_mass_k, sub_zero]; zprice [k, q₂]
    rw [boxZ_set_k, Set.uIcc_of_le k.1.le] at ht
    rw [unitZ_set_k]
    exact ⟨ht.1, ht.2.trans ((le_abs_self y).trans (KS2.equator_abs_lt_one h).le)⟩
  intro p
  have g : RegularZ s.w s.original Set.univ :=
    RegularZ.smul (.const s.ℓ)
      ((s.ok.test.reg.pair (.const (0 : V))).add (.const ((0 : Spectrum), s.v)))
  filter_upwards [eventually_ge_atTop s.w, wash_lim s.wpos.le (s.strip.band hr) s.lift_real
    (p - s.vH + 10*s.w)] with q q₁ q₂
  have k := (s.ok.impact.toRowGood.tubeRules.price_radiation
    ((tube_regOp s.strip hr (.mon q) q₁ g).sub (tube_wash s.wpos g s.ok.impact hr)) q₂ X i)
  rw [rad_sub, Pi.sub_apply, Pi.sub_apply] at k
  rw [← smul_sub]; zprice [s.firmH, k]

end
end Stage

/-- Unboxed jump integral. -/
def strings (F : K → Polar → KC) :=
  ∫ᶻ t, (∫ᶻ d₁, ∫ᶻ d₂, ∫ᶻ u, F t (u, d₁, d₂)) ∂unitZ

attribute [local instance] actualTide

lemma Stage.representation (s : Stage) {r : Rad}
    (hr : Tube s.w s.toRayRow r) (X : Polar) (i : Fin 2) :
    s.ℓ^3 • radiation s.r (Tide.op s.χ r + Tide.spin s.v r) X i =
      ∑ j, strings (fun t p => lyre s.a s.r i j s.h s.run t p X *
        radiation s.r r (land s.h t p X) j) := by
  have w := s.full_play hr X i
  simp only [Stage.play, Stage.cast, integralZ_sum] at w
  rw [Stage.original, smul_wash, add_wash, ← peel s.ℓ, radiation_smul,
    Pi.smul_apply, Pi.smul_apply, peel, smul_smul] at w
  rw [pow_succ]
  exact w.symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult
