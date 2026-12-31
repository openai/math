module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Rate.Plain
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Inspection
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Motion
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Memory
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Sharp

/-!
# Gap propagation

Take a family of schedules in which a suppressed interval of levels
changes length. Assume the schedule visits agree (in the appropriate
addresses), durations have the right weights, and schedules are cyclic
outside the gap.

If launched with laced data of correct weights, we get laced output
and improved weights on the increment.

This is where we will use the deeper ripple alias for event prefixes,
ensuring the local debt bounds for twists. The weights fixed throughout
the tape are for state variables, with -3 on off-planar components.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth.State

open Analysis.AsymptoticField
variable [Scale] {T : Bool → Thread}

lemma Laced.add {x y} (hx : Laced T x) (hy : Laced T y) : Laced T (x + y) :=
  ⟨fun b j => (T b).shade.add (hx.x b j) (hy.x b j),
    fun b j => (T b).shade.add (hx.N b j) (hy.N b j)⟩

lemma Laced.sub {x y} (hx : Laced T x) (hy : Laced T y) : Laced T (x - y) :=
  ⟨fun b j => (T b).shade.sub (hx.x b j) (hy.x b j),
    fun b j => (T b).shade.sub (hx.N b j) (hy.N b j)⟩

end VorticityPreparation.LaunchDepth.State

namespace VorticityPreparation.LaunchDepth.Rate

open Analysis.AsymptoticField Asymptotic.Wind Set

variable [Scale] {I : Type} {I₀ : ℕ → Type} [Model I I₀]

/-- Family of schedules. Same number of events, each slot aligns across the family;
the durations have a depth rate (`clockWeight`). -/
structure Concert (s : Single) (d : Excursion.Drum) (S : Shade I)
    (μ : I → Mask) (U : I → Excursion.Schedule Excursion.Spot) where
  h : Hole I
  n : Hyper ℕ
  valid : h.Valid s.m
  spectral : h.Spectral s S
  ni_mask : NearlyInternal μ
  ni : NearlyInternal U
  fits (i) : d.Fits (U i)
  length (i) : (U i).length = n
  left (i) : CyclicOver d (U i) 0 h.s
  right (i) : CyclicOver d (U i) (h.stop i) d.cap
  slot (q) (hq : q ∈ Iio n ×ˢ collar) : ∃ a, h.Masked μ a ∧
    h.Aligned d.cap (fun i => atSlot (U i) q) a ∧
    S.holds (fun i => ((U i).get q.1).dur.col) (clockWeight (h.deep a))

/-- Family of launch data, with appropriate rates. -/
structure Data (e : EvalParams) (S : Shade I)
    (T : Bool → Thread) (F : I → Force) (w : I → State) : Prop where
  force (i) : (F i).OK e
  state (i) : (w i).OK e
  ni_F : Force.NIFam F univ
  ni_w : State.NIFam w univ
  lace_F (i) : (F i).Laced T
  lace_w (i) : (w i).Laced T
  wt : Colored (fun _ => S.byPt) w 0
  a (b p) : S.holds (fun i => (F i).a b p) (-3)
  d (b p) : S.holds (fun i => (F i).d b p) 0
  W (b p j) : S.holds (fun i => (F i).W b p j) (weight .x j)
  base : ∃ G : Force, G.OK e ∧ G.Guard T ∧
    ∃ r : ℝ, r < 1 ∧ ∀ i b p,
      max ‖(F i).W b p - G.W b p‖ ‖(F i).d b p - G.d b p‖ ≤ r

/-!
## Limiting the deep turn

To certify angular debt at a slot of a concert we may use a truncated
offset: the deep ripple reaches only through the current chunk.
This section sets up that offset and proves the frequency bound.
-/

variable {e : EvalParams} {s : Single} {d : Excursion.Drum} {K : Screen}

lemma Setup.small (h : Setup e s d K) : (s.m.ipow d.w.d).Small := by
  rw [← h.m, show d.w.m.ipow d.w.d = d.w.M by transfer i; rfl]
  exact h.valid.winding_small

lemma Setup.chunk (h : Setup e s d K) : ‖s.len d.w.d‖ ≤ 1 :=
  h.small.norm_colNat_le

abbrev Angles (I : Type) := I × 𝓡 × 𝓡

section

variable [Nonempty I]
variable {S : Shade I} {μ : I → Mask} {U : I → Excursion.Schedule Excursion.Spot}

namespace Concert

variable (c : Concert s d S μ U) (h : Setup e s d K)

def offset (q : Angles I) := c.h.offset s d.cap q.1 q.2.1 q.2.2

def limited (r : Hyper ℕ) (q : Angles I) :=
  s.ripple 0 c.h.s q.2.1 + s.ripple (c.h.stop q.1) r q.2.2

lemma start : c.h.s ≤ d.cap := (c.left (Classical.arbitrary I)).le

include h

lemma start_fit : s.fits c.h.s := h.cap.mono c.start

lemma ni_limited {r} (hr : r ≤ d.cap) (q) : NearlyInternal (c.limited r q) :=
  (s.ni_ripple _ (c.start_fit h) _).add (s.ni_ripple _ (h.cap.mono hr) _)

lemma ni_offset (q) : NearlyInternal (c.offset q) := c.ni_limited h le_rfl q

omit h

/-- A convenient cut level for the deep turn at pre-insertion depth a. -/
structure Cut (a : Hyper ℕ) (i : I) (r : Hyper ℕ) : Prop where
  above : c.h.ins i a < r
  le : r ≤ d.cap
  window : r ≤ c.h.ins i a + d.w.d
  boundary : ∃ b, r = d.w.d * b
  low : a < c.h.s → r ≤ c.h.stop i

include h in
omit [Nonempty I] in
lemma cut {a i} (ha : c.h.ins i a < d.cap) : ∃ r, c.Cut a i r := by
  let b := c.h.ins i a / d.w.d
  have hv : d.w.d * b ≤ c.h.ins i a ∧ c.h.ins i a < d.w.d * (b + 1) := by
    have p := h.valid.d_pos
    unfold b
    transfer j [p]
    exact ⟨Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ p⟩
  let r := d.w.d * (b + 1)
  have hr {t} (ht : ∃ u, t = d.w.d * u) (hi : c.h.ins i a < t) : r ≤ t := by
    obtain ⟨u, rfl⟩ := ht
    have l := hv.1.trans_lt hi
    unfold r
    transfer j [l]
    exact Nat.mul_le_mul_left _ (lt_of_mul_lt_mul_left' l)
  refine ⟨r, hv.2, hr (c.right i).right ha, ?_, ⟨_, rfl⟩, fun hs => hr (c.right i).left ?_⟩
  · unfold r
    rw [mul_add, mul_one]
    exact add_le_add_left hv.1 _
  · rw [c.h.ins_low i hs]
    exact hs.trans_le (c.h.le_stop i)

abbrev shallow := c.h.thetaFreq s
abbrev deep := c.h.phiFreq s

namespace Cut

variable {c} {a : Hyper ℕ} {i : I} {r : Hyper ℕ}

include h

omit [Nonempty I]

lemma len (k : c.Cut a i r) {t} (hl : c.h.stop i ≤ t) (ht : t < r) :
    ‖s.len (t - c.h.stop i)‖ ≤ c.deep a := by
  have ha : c.h.s ≤ a :=
    le_of_not_gt fun lt => ht.not_ge ((k.low lt).trans hl)
  have lv := k.above.trans_le k.le
  have fit : s.fits (a - c.h.s) :=
    (h.cap.mono ((c.h.le_ins i).trans lv.le)).sub _
  have le : (t - c.h.stop i) ≤ (a - c.h.s) + d.w.d := by
    have w := k.window
    rw [c.h.ins_high i ha] at w
    unfold Hole.stop
    transfer j [ha, w, ht]; omega
  have chunk : s.fits d.w.d := h.small.poly
  refine (s.norm_len_mono (fit.add chunk) le).trans ?_
  simp only [deep, Hole.phiFreq, Hole.deep, decide_eq_true ha, ↓reduceIte,
    s.len_add fit chunk, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) h.chunk

lemma free (k : c.Cut a i r) (hz : c.deep a = 0) (θ φ ψ) :
    c.limited r (i, θ, φ) = c.limited r (i, θ, ψ) := by
  have hr : r ≤ c.h.stop i := by
    refine le_of_not_gt fun lt => ?_
    have b := k.len h le_rfl lt
    rw [show c.h.stop i - c.h.stop i = 0 by transfer j; omega,
      s.len_zero, norm_one, hz] at b
    exact zero_lt_one.not_ge b
  simp [limited, s.ripple_empty hr]

omit h

lemma early (k : c.Cut a i r) (θ φ) {t} (ht : t ≤ c.h.ins i a) :
    c.limited r (i, θ, φ) t = c.offset (i, θ, φ) t := by
  have lt := ht.trans_lt k.above
  simp [limited, offset, Hole.offset, Single.ripple, lt, lt.trans_le k.le]

include h in
lemma split (k : c.Cut a i r) (θ φ) :
    ∃ l ψ, r ≤ l ∧ CyclicOver d (U i) l d.cap ∧
      c.offset (i, θ, φ) = c.limited r (i, θ, φ) + s.ripple l d.cap ψ := by
  rcases le_total r (c.h.stop i) with le | le
  · refine ⟨_, φ, le, c.right i, ?_⟩
    simp only [limited, s.ripple_empty le, add_zero]; rfl
  · refine ⟨r, s.len (r - c.h.stop i) * φ, le_rfl, ⟨k.boundary, (c.right i).right, le_rfl,
      fun n ln => (c.right i).cyc n (le.trans ln)⟩, ?_⟩
    simp only [limited, add_assoc, ← s.ripple_split le k.le h.cap]
    rfl

end Cut

include h

lemma period (i θ φ) {x y} (hx : x ∈ cInt) (hy : y ∈ cInt) (t) :
    c.offset (i, θ + x, φ + y) t - c.offset (i, θ, φ) t ∈ cInt := by
  simp only [offset, Hole.offset, Single.ripple_add, Pi.add_apply]
  rw [add_add_add_comm, add_sub_cancel_left]
  exact cInt.add_mem (s.ripple_int (c.start_fit h) _ hx _) (s.ripple_int h.cap _ hy _)

omit h [Nonempty I] in
private lemma rate_line {l r t : Hyper ℕ} {x : 𝓡} {b : ℝ}
    (hx : ‖x‖ * b ≤ 1)
    (hb : l ≤ t → t < r → ‖s.len (t - l)‖ ≤ b) :
    BDisc (fun z => s.ripple l r (z * x) t) 1 := by
  by_cases p : l ≤ t ∧ t < r
  · have le : ‖x * s.len (t - l)‖ ≤ 1 :=
      (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_left (hb p.1 p.2) (norm_nonneg _)).trans hx)
    simpa [Single.ripple, p, mul_comm (s.len _) _, mul_assoc] using
      BDisc.id.mul ((BDisc.const _).weaken le)
  · simp only [Single.ripple, ite_eq_right p]
    exact (BDisc.const _).weaken (by simp)

lemma line {a i r} (k : c.Cut a i r) (θ φ : 𝓡)
    {x y : 𝓡} (hx : ‖x‖ * c.shallow ≤ 1) (hy : ‖y‖ * c.deep a ≤ 1) (t) :
    let δ z := c.limited r (i, θ + z * x, φ + z * y) t
    BDisc (fun z => δ z - δ 0) 1 := by
  dsimp only [limited, Pi.add_apply]
  simp only [zero_mul, add_zero, Single.ripple_add, Pi.add_apply]
  have id (m n p q : 𝓡) : m + n + (p + q) - (m + p) = n + q := by abel
  simp only [id]
  refine ((rate_line hx ?_).add (rate_line hy (k.len h))).weaken (by simp)
  exact fun _ lt => s.norm_len_mono (c.start_fit h) (by transfer j [lt]; omega)

end Concert

end

/-!
## Twist analyticity with local widths

At a given slot of a concert, the scene and current state have good
plots in the turns. The deep turn may have limited plot width halfway
through the schedule. We avoid an accumulated cost by alias exclusion; everything
at the present instant is unchanged if we limit the turn to the needed
chunks, then we can apply tape plot theory.
-/

namespace Concert

variable [Nonempty I]
variable {S : Shade I} {μ : I → Mask} {U : I → Excursion.Schedule Excursion.Spot}

variable (c : Concert s d S μ U) (h : Setup e s d K)

include h

private lemma twist {X : Type} {plot : (𝓡 → X) → Prop}
    {a} (ha : ∀ i, c.h.ins i a < d.cap)
    (f : I → (Hyper ℕ → 𝓡) → X)
    (congr : ∀ i δ δ', NearlyInternal δ → NearlyInternal δ' →
      (∀ t, δ t - δ' t ∈ cInt) → f i δ = f i δ')
    (limit : ∀ i r, c.Cut a i r → ∀ θ φ, f i (c.offset (i, θ, φ)) = f i (c.limited r (i, θ, φ)))
    (line : ∀ i (δ : 𝓡 → Hyper ℕ → 𝓡), (∀ z, NearlyInternal (δ z)) →
      (∀ t, BDisc (fun z => δ z t - δ 0 t) 1) →
      plot (fun z => f i (δ z))) :
    TurnDebt plot c.shallow (c.deep a) (fun x => f x.1 (c.offset x)) := by
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only
  · intro i θ φ x y hx hy
    obtain ⟨r, k⟩ := c.cut h (ha i)
    simp only [limit i r k]
    exact line i _ (fun _ => c.ni_limited h k.le _) (c.line h k θ φ hx hy)
  · intro hz i θ φ ψ
    obtain ⟨r, k⟩ := c.cut h (ha i)
    rw [limit i r k, limit i r k, k.free h hz θ φ ψ]
  · intro i θ φ x y hx hy
    exact congr _ _ _ (c.ni_offset h _) (c.ni_offset h _) (c.period h i θ φ hx hy)

def tape (K : Screen) (x : Angles I) : Tape :=
  recording K d (μ x.1) (c.offset x) (U x.1)

include c

omit [Nonempty I] in
private lemma plot (i) (δ : 𝓡 → Hyper ℕ → 𝓡)
    (ni : ∀ z, NearlyInternal (δ z)) (hd : ∀ t, BDisc (fun z => δ z t - δ 0 t) 1) :
    Tape.Plot e (fun z => recording K d (μ i) (δ z) (U i)) := by
  refine ⟨fun _ => rfl, fun {q} hq => ?_, fun _ => Disc.const _⟩
  have v := valid_slot (c.fits i) hq
  exact h.ok.plot _ (fun z _ => v.turn (ni z)) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun t _ => by simpa using hd t)

variable {a : Hyper ℕ} {q : Slot} (hq : q ∈ Iio c.n ×ˢ collar)
variable (al : c.h.Aligned d.cap (fun i => atSlot (U i) q) a)

include hq al

lemma twist_scene :
    TurnDebt (Scene.Plot e) c.shallow (c.deep a) (fun x => (c.tape K x).scene q) := by
  refine c.twist h (fun i => al.depth i ▸ (al.valid i).depth)
    (fun i δ => K (μ i) ((atSlot (U i) q).turn δ)) ?_ ?_ ?_
  · intro i δ δ' n n' eq
    exact h.ok.congr ((al.valid i).turn n) ((al.valid i).turn n')
      (Visit.turn_same _ _ fun t _ => eq t)
  · intro i r k θ φ
    refine h.ok.congr ((al.valid i).turn (c.ni_offset h _))
      ((al.valid i).turn (c.ni_limited h k.le _)) (Visit.turn_same _ _ fun t ht => ?_)
    rw [k.early θ φ (al.depth i ▸ ht), sub_self]
    exact cInt.zero_mem
  · intro i δ n hd
    have hi : q ∈ Iio (U i).length ×ˢ collar := by rwa [c.length]
    exact (c.plot h i δ n hd).scene hi

lemma twist_solve [NearlyInternal.ColKernelTheory] {T F w} (input : Data e S T F w)
    {u : 𝓡} (hu : ‖u‖ < 1) :
    TurnDebt State.Plot c.shallow (c.deep a) (fun x =>
      (c.tape K x).solve e (F x.1) (w x.1) (e.clock * u) q) := by
  have hi i : q ∈ Iio (U i).length ×ˢ collar := by rwa [c.length]
  refine c.twist h (fun i => al.depth i ▸ (al.valid i).depth)
    (fun i δ => play K e d (μ i) δ (U i) (F i) (w i) u q) ?_ ?_ ?_
  · intro i δ δ' n n' eq
    exact (h.congr (c.fits i) (c.fits i) (input.force i) (input.state i)
      hu (μ i) n n' rfl (fun _ _ => ⟨rfl, Visit.turn_same _ _ fun t _ => eq t⟩)).2 (hi i)
  · intro i r k θ φ
    obtain ⟨l, ψ, le, cyc, eq⟩ := k.split h θ φ
    rw [eq]
    have lt : (atSlot (U i) q).depth < l := (al.depth i).trans_lt (k.above.trans_le le)
    exact h.inside (c.fits i) (input.force i) (input.state i) hu _
      (c.ni_limited h k.le _) cyc ψ q (hi i) lt
  · intro i δ n hd
    have g : Tape.RunPlot e false (fun z => recording K d (μ i) (δ z) (U i))
        (fun _ => F i) (fun _ => w i) (fun _ => e.clock * u) :=
      ⟨fun _ => h.run (c.fits i) (input.force i) (input.state i) hu _ (n _),
        c.plot h i δ n hd, .const _, .const _, Disc.const _⟩
    exact g.plot_solve ⟨Iio_subset_Iic_self (hi i).1, (hi i).2⟩

omit hq al

/-- Removing the turns by ripple invariance. -/
lemma finish_eq [NearlyInternal.ColKernelTheory] {T F w} (input : Data e S T F w)
    {u : 𝓡} (hu : ‖u‖ < 1) (x : Angles I) :
    (c.tape K x).finish e (F x.1) (w x.1) (e.clock * u) =
      hear K e d (μ x.1) 0 (U x.1) (F x.1) (w x.1) u := by
  apply (h.sweep (c.fits _) (input.force _) (input.state _) hu _
    (s.ni_ripple 0 (c.start_fit h) x.2.1) (c.right x.1) x.2.2).trans
  simpa only [zero_add] using
    h.sweep (c.fits _) (input.force x.1) (input.state x.1) hu (μ x.1)
      (show NearlyInternal 0 from NearlyInternalOn.const _) (c.left x.1) x.2.1

end Concert

/-!
## Putting on a concert

For a concert (a family with a hole of variable length), apply
the semantics with the flat shade globally and debt at each instant.
Then remove the turns.
-/

open scoped Matrix Matrix.Norms.Elementwise

section Local

variable {A B : ℝ}

section
omit [Model I I₀]

private lemma static (f : I → 𝓡) : Debt A B (fun x => f x.1) :=
  ⟨fun i _ _ _ _ _ _ => Disc.const (f i),
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

private lemma _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.TurnDebt.pass
    {X : Type} {plot : (𝓡 → X) → Prop} {f : Angles I → X}
    (h : TurnDebt plot A B f) (g : X → 𝓡)
    (ok : ∀ c : 𝓡 → Angles I, plot (f ∘ c) → Disc (fun z => g (f (c z)))) :
    Debt A B (fun x => g (f x)) :=
  ⟨fun i θ φ x y hx hy => ok _ (h.line i θ φ x y hx hy),
    fun hb i θ φ ψ => congrArg _ (h.free hb i θ φ ψ),
    fun i θ φ r s hr hs => congrArg _ (h.period i θ φ r s hr hs)⟩

private lemma disc_base {k : 𝓡 → Scene} (hk : ∀ z, (k z).OK e)
    (plot : Scene.Plot e k) (b p) {v : AsymptoticVector3} {δ : 𝓡} (hv : v 2 = 0)
    (hd : max ‖v‖ ‖δ‖ = 1) :
    Disc (fun z => (k z).baseline b p v δ) := by
  have f : Disc (fun z => (k z).horiz b p v) :=
    plot.hinv.smul ((plot.A b p).mulVec (.const v))
  refine (rad_disc zero_lt_one f ?_).disc
  intro z _
  rw [Scene.horiz, (hk _).iso_horiz b p hv, hd]

private lemma projected {k : Angles I → Scene} (hk : ∀ x, (k x).OK e)
    (twist : TurnDebt (Scene.Plot e) A B k)
    {f : Angles I → Bool → AsymptoticVector3 → AsymptoticVector3} {M}
    (src : ∀ x, Scene.Source e (f x) M)
    (hf : ∀ b p j, Debt A B (fun x => f x b p j)) (b p j) :
    Debt A B (fun x => (k x).P (f x) b p j) := by
  have line (c : 𝓡 → Angles I) (plot : Scene.Plot e (k ∘ c))
      (hd : ∀ b p j, Disc (fun z => f (c z) b p j)) :
      Disc (fun z => (k (c z)).P (f (c z)) b p j) :=
    (plot.map (fun _ _ => hk _) (fun z _ => src (c z))
      (fun b p => Disc.pi (hd b p)) b p).apply j
  have eq (x y) (e : k x = k y) (d : ∀ b p j, f x b p j = f y b p j) :
      (k x).P (f x) b p j = (k y).P (f y) b p j := by rw [e, show f x = f y by funext; apply d]
  constructor
  · exact fun i θ φ x y hx hy => line _ (twist.line i θ φ x y hx hy)
      fun _ _ _ => (hf ..).line i θ φ x y hx hy
  · exact fun h i θ φ ψ => eq _ _ (twist.free h ..) fun _ _ _ => (hf ..).free h i θ φ ψ
  · exact fun i θ φ r s hr hs => eq _ _ (twist.period _ _ _ _ _ hr hs)
      fun _ _ _ => (hf ..).period i θ φ r s hr hs

end

private lemma sharp_fixed (R : Bundle I) (g : I → AsymptoticVector3 → 𝓡) {w : Weight}
    (spec : ∀ p, R.shade.fit (fun i => g i p) w)
    (thread : ∀ i, R.thread.has (g i)) :
    (R.sharp A B).fit (fun q => g q.1.1 q.2) w :=
  ⟨⟨fun _ _ => spec, fun i _ _ => thread i⟩, fun p => static (fun i => g i p)⟩

private lemma sharp_diff [Nonempty I] (R : Bundle I)
    (spec : R.shade.fit R.D 2) {C} (bound : ∀ i, ‖R.D i‖ ≤ C)
    {deep : Bool} (shallow : deep = false → B = 0)
    {f : Angles I × AsymptoticVector3 → 𝓡} {r M w} (ni : NearlyInternal f)
    (band : ∀ i, Band r (fun p => f (i, p)) M)
    (fit : (R.sharp A B).holds f w) (j) :
    (R.sharp A B).holds (fun q => dirDerivWithin univ (asymptoticUnitVec j)
      (fun p => f (q.1, p)) q.2) (w + price deep j) := by
  rw [Shade.holds, WithTop.coe_add]
  apply Polar.sharp_dirDerivWithin R spec bound fit
    (band (Classical.arbitrary _)).pos ni (fun i => (band i).discMap)
  · apply WithTop.coe_le_coe.mpr
    cases deep <;> fin_cases j <;> decide
  · intro hj hb
    have : 2 = j := by by_contra h; exact hj (by simp [asymptoticUnitVec, h])
    subst j
    cases deep
    · exact (hb (shallow rfl)).elim
    · exact WithTop.coe_le_coe.mpr (by decide)

private lemma sharp_base {deep : Bool} {R : Bool → Bundle I} {k : Angles I → Scene}
    (ok : ∀ x, (k x).OK e) (twist : TurnDebt (Scene.Plot e) A B k)
    (flats : Scene.Flats e deep A B R k)
    {G : Force} (hG : G.OK e) (guard : G.Guard (fun b => (R b).thread)) (b) :
    ((R b).sharp A B).fit (fun q => (k q.1).baseline b q.2 (G.W b q.2) (G.d b q.2)) 0 := by
  refine ⟨⟨?_, ?_⟩, fun p => ?_⟩
  · exact fun θ φ p => flats.base b θ φ p (v := G.W b p) (δ := G.d b p)
      (guard.horizontal b p) (hG.guard b p)
  · intro i θ φ
    obtain ⟨M, band, eq⟩ := flats.frame b i θ φ
    have den := guard.den b band fun p v hv => by
      rw [← eq p v hv]
      exact (ok _).iso_horiz b p hv
    refine (R b).thread.shade.congr den (fun p => ?_)
    rw [← eq p _ (guard.horizontal b p)]
    rfl
  · exact twist.pass (fun k => k.baseline b p (G.W b p) (G.d b p)) fun _ plot =>
      disc_base (fun _ => ok _) plot _ _ (guard.horizontal b p) (hG.guard b p)

end Local

namespace Concert

variable {S : Shade I} {μ : I → Mask} {U : I → Excursion.Schedule Excursion.Spot}

variable (c : Concert s d S μ U)

private lemma ni_stretch : NearlyInternal (c.h.stretch s) :=
  s.ni_len.comp
    (show NearlyInternal c.h.stop by ni_hyper; exact c.valid.ni) (fun i _ => c.valid.fits_stop i)

private lemma spec : S.fit (c.h.stretch s) 2 := by
  refine S.congr (S.const_mul (s.len c.h.s) c.spectral.len) fun i =>
    (s.len_add ((c.valid.fits_stop i).mono (c.h.le_stop i)) (c.valid.fits_gap i)).symm

private lemma bound : ∃ C, ∀ i, ‖c.h.stretch s i‖ ≤ C := by
  obtain ⟨b, h, le⟩ := c.valid.height
  exact ⟨_, fun i => s.norm_len_mono h (le i)⟩

private def bundle (T : Bool → Thread) :=
  c.h.bundle s c.ni_stretch S T

variable {T : Bool → Thread} {F : I → Force} {w : I → State}
variable [Nonempty I]

private lemma rules
    {a} {k : Angles I → Scene} {g : I → 𝓡}
    (input : Data e S T F w)
    (ok : ∀ x, (k x).OK e)
    (twist : TurnDebt (Scene.Plot e) c.shallow (c.deep a) k)
    (flat : Scene.Flats e (c.h.deep a) c.shallow (c.deep a) (c.bundle T) k)
    (clock : S.holds g (clockWeight (c.h.deep a))) :
    Rules e (c.h.deep a) (fun b => (c.bundle T b).sharp c.shallow (c.deep a))
      (fun x => F x.1) k (fun x => g x.1) where
  A b j l := ⟨flat.A b j l, fun p => twist.pass (fun k => k.A b p j l)
    (fun _ plot => ((plot.A b p).matRow j).apply l)⟩
  B b j l := ⟨flat.B b j l, fun p => twist.pass (fun k => k.B b p j l)
    (fun _ plot => ((plot.B b p).matRow j).apply l)⟩
  hinv b := ⟨flat.hinv b, fun _ => twist.pass (fun k => k.h⁻¹) (fun _ plot => plot.hinv)⟩
  gate b := ⟨flat.gate b, fun _ => twist.pass Scene.gate (fun _ plot => plot.gate)⟩
  clock b := sharp_fixed _ (fun i _ => g i) (fun _ => clock) fun _ => (T b).shade.const _
  chi b := sharp_fixed _ (fun _ => e.χ) (fun _ => S.const _) fun _ =>
    (T b).of_slow ⟨e.band.ni, _, e.band.discMap⟩
  W b j := sharp_fixed _ (fun i p => (F i).W b p j) (fun p => input.W b p j)
    fun i => (input.lace_F i).W b j
  d b := sharp_fixed _ (fun i => (F i).d b) (input.d b) fun i => (input.lace_F i).d b
  a b := sharp_fixed _ (fun i => (F i).a b) (input.a b) fun i => (input.lace_F i).a b
  base b := by
    obtain ⟨G, hG, guard, r, hr, close⟩ := input.base
    exact ⟨_, _, guard.horizontal b, hG.guard b, ⟨r, hr, fun _ => close _ b⟩,
      sharp_base ok twist flat hG guard b⟩
  P ni src fit b j := ⟨flat.P ni src fit b j, fun p =>
    projected ok twist src (fun b p j => (fit b j).2 p) b p j⟩
  diff b _ _ _ _ ni band fit j := by
    obtain ⟨_, bd⟩ := c.bound
    exact sharp_diff _ c.spec bd (fun shallow => by simp [deep, Hole.phiFreq, shallow]) ni band fit j

variable [NearlyInternal.ColKernelTheory]

private lemma family (h : Setup e s d K) (input : Data e S T F w) :
    Family e (fun b => (c.bundle T b).flat) (fun x => F x.1) (fun x => w x.1)
      (c.tape K) c.n := by
  have tape x : (c.tape K x).OK e :=
    h.tape (c.fits _) _ (c.ni_offset h x)
  refine
    { length := fun _ => c.length _
      force := fun _ => input.force _
      state := fun _ => input.state _
      tape := tape
      ni_F := input.ni_F.comp NearlyInternalOn.id.fst (fun _ _ => trivial)
      ni_w := input.ni_w.comp NearlyInternalOn.id.fst (fun _ _ => trivial)
      ni_T := ?_
      launch := ?_
      instant := ?_ }
  · exact h.ni_tape (δ := c.offset) (fun _ _ => c.fits _)
      (c.ni.comp NearlyInternalOn.id.fst fun _ _ => trivial)
        (c.ni_mask.comp NearlyInternalOn.id.fst fun _ _ => trivial)
      (c.h.niOn_offset s c.valid.ni (c.start_fit h) h.cap NearlyInternalOn.id.fst.fst
        NearlyInternalOn.id.fst.snd.fst NearlyInternalOn.id.fst.snd.snd NearlyInternalOn.id.snd)
  · intro b part j
    refine ⟨fun _ _ => input.wt b part j, fun i _ _ => ?_⟩
    cases part
    · exact (input.lace_w i).x b j
    · exact (input.lace_w i).N b j
  · intro q hq
    obtain ⟨a, mask, al, clock⟩ := c.slot q hq
    refine ⟨c.h.deep a, fun _ => (debt I c.shallow (c.deep a)).byPt, ?_, ?_⟩
    · intro u hu b part j p
      refine (c.twist_solve h hq al input hu).pass (Reader.Test.eval ⟨b, p, part, j⟩) ?_
      intro _ plot
      cases part
      · exact (plot.x b p).apply j
      · exact (plot.N b p).apply j
    · have ok x : ((c.tape K x).scene q).OK e :=
        (tape x).scene (show q ∈ Iio (U x.1).length ×ˢ collar by rwa [c.length])
      exact c.rules input ok (c.twist_scene h hq al)
        (h.tint.hole _ c.valid c.start c.spectral c.ni_mask mask al c.ni_stretch T) clock

include c in
/-- Improvement in weights and retention of lacing in concert output. -/
lemma propagate (h : Setup e s d K) (input : Data e S T F w)
    {u : 𝓡} (hu : ‖u‖ < 1) :
    let y i := hear K e d (μ i) 0 (U i) (F i) (w i) u
    Colored (fun _ => S.byPt) (y - w) (-1) ∧ ∀ i, (y i).Laced T := by
  intro y
  have col : Colored (fun b => (c.bundle T b).flat) (fun x => (y - w) x.1) (-1) := by
    have p := Family.propagate (c.family h input) hu
    simp only [c.finish_eq h input hu] at p
    exact p
  refine ⟨fun b part j => (Bundle.Flat.spec (col b part j) 0 0), fun i => ?_⟩
  rw [show y i = (y - w) i + w i by simp]
  exact State.Laced.add
    ⟨fun b j => Bundle.Flat.thread (col b .x j) i 0 0,
      fun b j => Bundle.Flat.thread (col b .n j) i 0 0⟩ (input.lace_w i)

end Concert

end VorticityPreparation.LaunchDepth.Rate

end

end OAI.MathematicalPhysics.NavierStokes
