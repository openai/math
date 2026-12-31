module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Light
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Analysis.AsymptoticField.RawContraction

/-!
# Driving iteration and upgrade

The Green formula (including mixed anchors and growing workspaces).
Upgrade to day prices. Use this to realize the real contraction:
the Picard sequence is automatically bounded at a uniform ledger
price, so we don't have to shrink or change function spaces after
taking its limit.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse.ProbeBudget.Ride

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## Basics of the driving estimate

Real weighted bounds, equation and anchors.
-/

variable [Scale]

section

/-- Real weights used in the contraction are bounded and bounded away
from zero. -/
structure Range (w : 𝓡 → ℝ) (S : Set ST) : Prop where
  lower : ∃ l, 0 < l ∧ ∀ p ∈ S, l ≤ w p.1
  upper : ∃ B, ∀ p ∈ S, w p.1 ≤ B

/-- Real bound relative to a time weight. -/
def Bound (w : 𝓡 → ℝ) (S : Set ST) (m : Vec) (C : ℝ) :=
  ∀ p ∈ S, ‖m p‖ ≤ w p.1 * C

variable {w : 𝓡 → ℝ} {S : Set ST} {p : ST} {m n : Vec} {C : ℝ}

lemma Range.pos (r : Range w S) (hp : p ∈ S) : 0 < w p.1 := by
  obtain ⟨_, h, le⟩ := r.lower
  exact h.trans_le (le p hp)

lemma Range.finite (r : Range w S) (h : ∃ B, 0 ≤ B ∧ ∀ p ∈ S, ‖m p‖ ≤ B) :
    ∃ M, 0 ≤ M ∧ Bound w S m M := by
  obtain ⟨l, hp, lo⟩ := r.lower
  obtain ⟨B, hb, h⟩ := h
  exact ⟨B / l, div_nonneg hb hp.le, fun p hm => (h p hm).trans (by trop [hp, hb, lo p hm])⟩

lemma Range.filed [Params] {d : ProbeBudget} (r : Range w d.D)
    (h : MovingDomain.HasLineExtensionBound d.L m) :
    ∃ M, 0 ≤ M ∧ Bound w d.D m M := by
  obtain ⟨_, hl⟩ := h
  exact r.finite ⟨_, hl.nonneg, fun _ => hl.bound⟩

/-- A priori finite price and contractive estimate imply the desired bound. -/
lemma Range.pay (r : Range w S) (hc : 0 ≤ C)
    (finite : ∃ M, 0 ≤ M ∧ Bound w S m M)
    (improve : ∀ M, 0 ≤ M → Bound w S m M → Bound w S m (max C (M / 4))) :
    Bound w S m C := by
  obtain ⟨M, -, h⟩ := finite
  have test : AbsorptionTest (Bound w S m) :=
    .all fun _ => .all fun hp => .scale (.bound _) (r.pos hp).le
  refine test.absorb_max hc (inv_lt_one_of_one_lt₀ four.1) ⟨M, h⟩ ?_
  intro k gt b
  rw [← div_eq_inv_mul]
  exact improve k (hc.trans gt.le) b

lemma Bound.eq_zero (h : Bound w S m 0) : EqOn m 0 S :=
  fun p hp => by simpa using h p hp

lemma Range.compact (r : Range w S) {D K} (hk : MovingDomain.Inset D K) (hr : RegularOn m D)
    (hi : MovingDomain.Inside S K m) : ∃ M, 0 ≤ M ∧ Bound w S m M := by
  obtain ⟨_, hb, h⟩ := (hk.image hr.ni).isBounded.exists_pos_norm_le
  refine r.finite ⟨_, hb.le, fun p hp => ?_⟩
  by_cases hz : m p = 0
  · simpa [hz] using hb.le
  · exact h _ (mem_image_of_mem _ (hi hp hz))

variable {d : ProbeBudget} {a : Vec} {χ : 𝓡 → 𝓡}

/-- Iteration equation at one point. Momentum input `n`, output `m`. -/
def Line (d : ProbeBudget) (χ : 𝓡 → 𝓡) (a n m : Vec) (p : ST) :=
  MovingDomain.haul d.Y m p = a p + χ p.1 • (d.B p *ᵥ d.light n p)

variable [Params]

lemma Line.diff [NearlyInternal.ColKernelTheory] (c : d.Climate)
    {n' m'} (h : Line d χ a n m p) (h' : Line d χ a n' m' p)
    (hm : RegularAt m p) (hm' : RegularAt m' p) (hn : d.Boat p.1 n) (hn' : d.Boat p.1 n') :
    Line d χ 0 (n - n') (m - m') p := by
  have e := MovingDomain.haul_sub d.Y hm hm'
  rcases p with ⟨t, x⟩
  rw [Line, e, h, h', c.light_sub hn hn', Matrix.mulVec_sub, smul_sub, Pi.zero_apply,
    zero_add, add_sub_add_left_eq_sub]

/-- A Picard step (without boundary conditions). -/
structure Leg (d : ProbeBudget) (χ : 𝓡 → 𝓡) (a n m : Vec) : Prop where
  src : d.Ship n
  out : d.Ship m
  line : ∀ p ∈ d.D, Line d χ a n m p

lemma leg_self (h : d.Rider χ m a) : Leg d χ a m m :=
  ⟨h.toShip, h.toShip, h.eqn⟩

lemma Leg.diff [NearlyInternal.ColKernelTheory] (c : d.Climate)
    {n' m'} (h : Leg d χ a n m) (h' : Leg d χ a n' m') :
    Leg d χ 0 (n - n') (m - m') :=
  ⟨h.src.sub h'.src, h.out.sub h'.out, fun p hp =>
    Line.diff c (h.line p hp) (h'.line p hp)
      ((h.out.reg c).regAt (c.move.nhds hp)) ((h'.out.reg c).regAt (c.move.nhds hp))
      (h.src.boat c _) (h'.src.boat c _)⟩

def base (d : ProbeBudget) (b : 𝓡) (i : Fin 3) := if i = 2 then b else d.launch

/-- Boundary data. Vertical component at `b`, horizontal at launch. -/
def Pin (d : ProbeBudget) (b : 𝓡) (g : AsymptoticVector3 → AsymptoticVector3) (m : Vec) :=
  ∀ x ∈ d.era, ∀ i, MovingDomain.oneForm d.Y m (base d b i, x) i = g x i

variable {b : 𝓡} {g : AsymptoticVector3 → AsymptoticVector3}

lemma base_anchor (c : d.Climate) (hb : d.Anchor b) (i) : d.Anchor (base d b i) := by
  unfold base
  split
  · exact hb
  · exact c.launch

omit [Params] in
lemma Pin.diff (h : Pin d b g m) (h' : Pin d b g n) : Pin d b 0 (m - n) := by
  intro x hx i
  have e : MovingDomain.oneForm d.Y (m - n) =
    MovingDomain.oneForm d.Y m - MovingDomain.oneForm d.Y n :=
    funext fun _ => Matrix.mulVec_sub ..
  rw [e, Pi.sub_apply, Pi.sub_apply, h x hx, h' x hx, sub_self]
  rfl

omit [Params] in
lemma Pin.loaded (h : Pin d d.launch g m) : d.Loaded m g :=
  fun x hx => funext fun i => by simpa only [base, ite_self] using h x hx i

lemma Pin.unloaded (h : Pin d d.launch 0 m) (c : d.Climate) : d.Unloaded m :=
  fun x hx => c.move.eq_of_oneForm (n := 0) hx
    ((h.loaded x hx).trans (by simp [MovingDomain.oneForm]))

/-- A contractive budget is available for the given choice of anchors. -/
def Ready (d : ProbeBudget) (χ : 𝓡 → 𝓡) (b : 𝓡) :=
  ∃ w, Range w d.D ∧ ∀ ⦃n m⦄, Leg d χ 0 n m → Pin d b 0 m →
    ∀ M, 0 ≤ M → Bound w d.D n M → Bound w d.D m (M / 4)

end

/-!
## The iteration

First Green for an arbitrary regular compact RHS (no illumination
needed). Then a full Picard step which stays in ships.
-/

variable [Params] {d : ProbeBudget} {g : AsymptoticVector3 → AsymptoticVector3} {a f m n : Vec}
  {b t : 𝓡} {χ : 𝓡 → 𝓡}

lemma seed_zero : d.Seed 0 :=
  ⟨(LineExtensionBound.zero _).filed, by simp⟩

def primitive (d : ProbeBudget) (b : 𝓡) (g : AsymptoticVector3 → AsymptoticVector3)
    (f : Vec) (p : ST) : AsymptoticVector3 :=
  g p.2 + fun i => d.integral (base d b i) f p i

/-- Green integral for impulse in label covector components,
converted back to physical components. -/
def green (d : ProbeBudget) (b : 𝓡) (g : AsymptoticVector3 → AsymptoticVector3) (f : Vec) : Vec :=
  MovingDomain.worldForm d.Y (primitive d b g (MovingDomain.oneForm d.Y f))

lemma green_pin (c : d.Climate) (hb : d.Anchor b) :
    Pin d b g (green d b g f) := by
  intro x hx i
  rw [green, c.move.oneForm_worldForm (c.era_sub (base_anchor c hb i).time hx),
    primitive, Pi.add_apply, integral_start, Pi.zero_apply, add_zero]

private lemma primitive_inside (c : d.Climate) (hb : d.Anchor b) (hg : d.Seed g)
    (hi : MovingDomain.Inside d.D d.K f) : MovingDomain.Inside d.D d.K (primitive d b g f) := by
  intro p hp hn
  by_contra hk
  apply hn
  have e : g p.2 = 0 :=
    by_contra fun h => hk
      ((c.layout.increase p.1 (c.time hp) d.launch left_mem_uIcc).2 (hg.support h))
  rw [primitive, e, zero_add]
  funext i
  rw [(c.integral_inside hi (base_anchor c hb i)).eq_zero hp hk]

variable [EpochAPI]

private lemma seed_glass (c : d.Climate) (hg : d.Seed g) :
    d.Glass (fun p => g p.2) := by
  have epoch : Epoch d.L.blank d.launch d.pier (Sky.over univ '' d.stars) :=
    c.epoch.resize univ fun _ _ _ _ => mem_univ _
  have sub : (d.L.blank.slice d.pier).Sub (space d.tier.H (d.z d.pier)) :=
    ⟨subset_univ _, fun _ => subset_rfl⟩
  obtain ⟨hf, hl⟩ := epoch.static (hg.filed.restrict sub)
  refine ⟨hf.restrict c.ok.blank_sub, ?_⟩
  intro s hs x _ u hu
  exact hl _ (mem_image_of_mem (Sky.over univ) hs) (mem_univ x) hu

private lemma primitive_reg (c : d.Climate) (hb : d.Anchor b) (hg : d.Seed g)
    (hr : RegularOn f d.D) (hi : MovingDomain.Inside d.D d.K f) :
    RegularOn (primitive d b g f) d.D ∧ EqOn (MovingDomain.dot (primitive d b g f)) f d.D := by
  have step i := c.integral_reg (base_anchor c hb i) hr hi
  have reg : RegularOn (primitive d b g f) d.D :=
    ((seed_glass c hg).reg c).add (RegularOn.pi fun i => (step i).1.apply i)
  refine ⟨reg, fun p hp => ((reg.regAt (c.move.nhds hp)).hasDerivAt_dot).unique ?_⟩
  exact hasDerivAt_pi.mpr fun i =>
    (hasDerivAt_pi.mp ((step i).2 p hp) i).const_add (g p.2 i)

lemma green_leg (c : d.Climate) (hb : d.Anchor b) (hg : d.Seed g)
    (hr : RegularOn f d.D) (hi : MovingDomain.Inside d.D d.K f) :
    RegularOn (green d b g f) d.D ∧ MovingDomain.Inside d.D d.K (green d b g f) ∧
      EqOn (MovingDomain.haul d.Y (green d b g f)) f d.D := by
  have hs : MovingDomain.Inside d.D d.K (MovingDomain.oneForm d.Y f) :=
    hi.of_imp fun _ _ e => by rw [MovingDomain.oneForm, e, Matrix.mulVec_zero]
  obtain ⟨reg, eq⟩ := primitive_reg c hb hg (c.move.reg_oneForm hr) hs
  refine ⟨c.move.reg_worldForm reg, ?_, c.move.haul_worldForm reg eq⟩
  exact (primitive_inside c hb hg hs).of_imp fun _ _ e => by
    rw [green, MovingDomain.worldForm, e, Matrix.mulVec_zero]

private lemma primitive_glass (c : d.Climate) (hb : d.Anchor b) (hg : d.Seed g)
    (h : d.Ship f) : d.Glass (primitive d b g f) := by
  have k i := h.integral c (base_anchor c hb i)
  refine (seed_glass c hg).add (g := fun p i => d.integral (base d b i) f p i) ⟨?_, ?_⟩
  · exact (LineExtensionBound.pi_jetMax (fun i => (k i).glass.loan.apply i)).filed
  · exact fun _ hs => Lit.pi fun i => ((k i).lit _ hs).apply i

variable [HarmonicTransfer.FarApart] [NearlyInternal.ColKernelTheory]

def nextField (d : ProbeBudget) (χ : 𝓡 → 𝓡) (b : 𝓡)
    (g : AsymptoticVector3 → AsymptoticVector3) (a n : Vec) :=
  green d b g fun p => a p + χ p.1 • (d.B p *ᵥ d.light n p)

private lemma next_leg [AwakeAPI] (c : d.Climate) (hc : d.Tone χ) (hb : d.Anchor b)
    (hg : d.Seed g) (ha : d.Ship a) (hn : d.Ship n) :
    Leg d χ a n (nextField d χ b g a n) := by
  let f p := a p + χ p.1 • (d.B p *ᵥ d.light n p)
  have hf : d.Ship f :=
    ha.add ((hc.tint_glass c).smul_ship (c.skew_ship.mulVec_glass (hn.light_glass c)))
  obtain ⟨-, hi, eq⟩ := green_leg c hb hg (hf.reg c) hf.inside
  have k := primitive_glass c hb hg (c.frame_glass.transpose.mulVec_ship hf)
  have ship := (c.inv_glass.transpose.mulVec k).ship hi
  exact ⟨hn, ship, fun _ hp => eq hp⟩

/-!
## Upgrade on a day

By the equation the price of one dot can be estimated on that day.
A day is short, so recover price without the dot at reduced cost (up
to the real bound), and absorb using a priori finiteness. We need
this both on solutions and to bound iterates.
-/

section Day
omit [EpochAPI]
variable {C : ℝ}

private lemma Leg.dot_day (c : d.Climate) (hc : d.Tone χ)
    (h : Leg d χ a n m) (ht : t ∈ d.U) (ha : MovingDomain.LineExtensionBound (d.L.day t) a C)
    (hn : MovingDomain.LineExtensionBound (d.L.day t) n C)
      (hm : MovingDomain.LineExtensionBound (d.L.day t) m C) :
    MovingDomain.LineExtensionBound (d.L.day t) (MovingDomain.dot m) (d.tier.G * C) := by
  have light := h.src.light_day c ht hn
  have add := ha.add (((hc.tint_lineExtensionBound c).day t).smul ((c.belt.curl.day t).mulVec light))
  refine ((add.sub ((c.belt.grad.day t).transpose.mulVec hm)).mono
    (by trop [ha.nonneg, four, d.tier.G_large])).congr ?_
  exact fun _ hp => eq_sub_of_add_eq (h.line _ hp.1)

private lemma Leg.upgrade (c : d.Climate) (hc : d.Tone χ)
    (h : Leg d χ a n m) (ht : t ∈ d.U) (ha : MovingDomain.LineExtensionBound (d.L.day t) a C)
    (real : ∀ p ∈ (d.L.day t).dom, ‖m p‖ ≤ C)
    (hn : n = m ∨ MovingDomain.LineExtensionBound (d.L.day t) n C) :
    MovingDomain.LineExtensionBound (d.L.day t) m C := by
  have filed := h.out.filed.day t
  refine LineExtensionBound.priceTest.absorb_max ha.nonneg
    (inv_lt_one_of_one_lt₀ four.1) filed ?_
  intro M gt loan
  rw [← div_eq_inv_mul]
  have ge := gt.le
  have inM : MovingDomain.LineExtensionBound (d.L.day t) n M := by
    rcases hn with rfl | small
    · exact loan
    · exact small.mono ge
  refine filed.day_of_dot c.ok ht (h.dot_day c hc ht (ha.mono ge) inM loan)
    (fun p hp => (real p hp).trans (le_max_left ..)) ?_
  refine LE.le.trans (b := M / 4) ?_ (le_max_right ..)
  change d.clock.span t * _ ≤ _
  ratify d.tier [four, loan.nonneg, c.span_positive ht, c.span ht]

/-- Upgrade the real estimate to full price on each day. -/
lemma upgrade (c : d.Climate) (hc : d.Tone χ) (h : d.Rider χ m a)
    (ht : t ∈ d.U) (ha : MovingDomain.LineExtensionBound (d.L.day t) a C)
    (real : ∀ p ∈ (d.L.day t).dom, ‖m p‖ ≤ C) :
    MovingDomain.LineExtensionBound (d.L.day t) m C ∧ MovingDomain.LineExtensionBound
      (d.L.day t) (MovingDomain.dot m) (d.tier.G * C) :=
  let loan := (leg_self h).upgrade c hc ht ha real (.inl rfl)
  ⟨loan, (leg_self h).dot_day c hc ht ha loan loan⟩

end Day

/-! ## Solving -/

open Filter

omit [EpochAPI] in
/-- A uniformly bounded iteration pays a uniform Loan and its real
uniform limit remains in the same class. -/
private lemma limit_ship (c : d.Climate) (hc : d.Tone χ) (ha : d.Ship a)
    {u : ℕ → Vec} (h : ∀ i, Leg d χ a (u i) (u (i + 1)))
    {B} (bound : ∀ i, ∀ p ∈ d.D, ‖u i p‖ ≤ B)
    (lim : TendstoUniformlyOn u m atTop d.D) :
    d.Ship m := by
  have hs i := (h i).src
  obtain ⟨A, la⟩ := ha.filed
  obtain ⟨M, l0⟩ := (hs 0).filed
  let C := max (max A M) B
  have lac := la.mono (show A ≤ C from le_max_of_le_left (le_max_left ..))
  have day (i) : MovingDomain.LineExtensionBound d.L (u i) C := by
    induction i with
    | zero => exact l0.mono (le_max_of_le_left (le_max_right ..))
    | succ i ih =>
      refine .of_days c.ok lac.nonneg (hs _).filed.ni (fun t ht => ?_)
      exact (h i).upgrade c hc ht (lac.day t)
        (fun p hp => (bound _ p hp.1).trans (le_max_right ..)) (.inr (ih.day t))
  refine ⟨(LineExtensionBound.uniform_seq day lim tendsto_const_nhds).filed,
    fun _ hk => Lit.closed (c.fit hk).stable (fun i => (hs i).lit _ hk)
      (lim.mono (c.fit hk).sub), ?_⟩
  intro p hp hn
  by_contra hk
  exact hn (tendsto_nhds_unique (lim.tendsto_at hp)
    (tendsto_const_nhds.congr fun i => ((hs i).inside.eq_zero hp hk).symm))

variable [AwakeAPI]

/-- Existence by contraction for data and anchors as specified. -/
lemma solve (c : d.Climate) (hc : d.Tone χ) (hb : d.Anchor b)
    (ready : Ready d χ b) (hg : d.Seed g) (ha : d.Ship a) :
    ∃ m, d.Rider χ m a ∧ Pin d b g m := by
  obtain ⟨w, r, contract⟩ := ready
  let T := nextField d χ b g a
  have step n (hn : d.Ship n) : Leg d χ a n (T n) :=
    next_leg c hc hb hg ha hn
  have pin n : Pin d b g (T n) := green_pin c hb
  -- Picard, starting at zero. Some finite bound for the first
  -- iterate and contraction on differences suffice.
  obtain ⟨M, nn, hM⟩ := r.filed (step 0 Ship.zero).out.filed
  obtain ⟨B, hi⟩ := r.upper
  have bd {x k} (hk : 0 ≤ k) (h : Bound w d.D x k) (p) (hp : p ∈ d.D) :
      ‖x p‖ ≤ B * k :=
    (h p hp).trans (mul_le_mul_of_nonneg_right (hi p hp) hk)
  suffices ∃ n, d.Ship n ∧ Bound w d.D n M ∧ EqOn (T n) n d.D by
    obtain ⟨n, hn, -, eq⟩ := this
    have h := step n hn
    refine ⟨T n, ⟨h.out, ?_⟩, pin n⟩
    rintro ⟨t, x⟩ hp
    rw [c.light_congr (g := n) x (fun _ hy => eq hy)]
    exact h.line _ hp
  refine raw_contraction (F := T) (P := d.Ship)
    ?_ (@bd) ?_ Ship.zero (fun _ hn => (step _ hn).out) ?_
    nn hM (by norm_num : (0 : ℝ) ≤ 4⁻¹) (by norm_num) ?_
  · intro x y _ _ hx hy le p hp
    exact um_sub (hx p hp) ((hy p hp).trans (mul_le_mul_of_nonneg_left le (r.pos hp).le))
  · exact fun _ _ _ h lim p hp => le_of_tendsto' (lim.tendsto_at hp).norm fun i => h i p hp
  · intro u hs bound next _ lim
    exact limit_ship c hc ha (fun i => next i ▸ step _ (hs i)) (fun i => bd nn (bound i)) lim
  · intro x y k hx hy hk
    rw [← div_eq_mul_inv]
    exact contract (Leg.diff c (step x hx) (step y hy)) ((pin x).diff (pin y)) _ hk

end PressureFeedback.StressInverse.ProbeBudget.Ride

end

end OAI.MathematicalPhysics.NavierStokes
