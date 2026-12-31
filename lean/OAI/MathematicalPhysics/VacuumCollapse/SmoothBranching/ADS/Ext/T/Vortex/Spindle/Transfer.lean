module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.VortexReal
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle.Test
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender

/-!
# Lifting limits and solvers

We develop transfer of real Schwartz profiles and continuous
solvers on them, to our space in K. For the direction K to
real, we specifically use a linear smoothing operator. This
lets us transfer the solution modulo all orders even when the
limiting equation has a kernel, without choosing a basis for
the kernel or redoing a Fredholm test in K.

For landmarks and the comparison to ADS `ttorus`'s profile inverse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

open Ultra
variable [Zoom]

/-! ## Transfer of linear operators -/

section
variable {A B : Type} [AddCommGroup A] [Prices A] [Module K A]
  [AddCommGroup B] [Prices B] [Module K B]
variable {R : Screen A} {S : Screen B}
variable {G H : Type} [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]

structure Port (R : Screen A) (G : Type) [AddCommGroup G] [Module ℝ G] where
  sees : A → Hy G → Prop
  one {x} : R.nice x → ∃ g : Hy G, sees x g
  uniq {x y} {g : Hy G} : sees x g → sees y g → x = y
  sub {x y} {g h : Hy G} : sees x g → sees y h → sees (x-y) (g-h)
  add {x y} {g h : Hy G} : sees x g → sees y h → sees (x+y) (g+h)
  scale {x} {g : Hy G} {a : K} {b : Hy ℝ} : sees x g → Reads a b → sees (a • x) (b • g)
  family {U x} : R.read U x ↔
    ∃ g : Hy (ℝ → G), ∀ i ∈ U, ∀ j : Hy ℝ, Reads i j → sees (x i) (g j)

/-- Transport a bounded operator, satisfying relation `Job`.
A hypothesis ensures descent to K (including the price), except
it need not guarantee uniqueness in any solution class. -/
theorem transport [PriceGroup A] [PriceGroup B] (P : Port R G) (Q : Port S H)
    (Job : A → B → Prop)
    (L : Hy (G →ₗ[ℝ] H))
    (h : ∀ p x, R.nice x → Price p x → ∀ g : Hy G, P.sees x g →
      ∃ y, Q.sees y (L g) ∧ Job x y ∧ S.nice y ∧ Price p y) :
    ∃ F : A → B, (∀ x, R.nice x → Job x (F x)) ∧
      ∀ {s p f}, Pass R s p f → Pass S s p (fun i => F (f i)) := by
  -- Descent does not depend on the representative, since their
  -- difference gets sent to every price.
  have get (x) (hx : R.nice x) :
      ∃ y, Job x y ∧ S.nice y ∧
        (∀ p, Price p x → Price p y) ∧
        ∀ g : Hy G, P.sees x g → Q.sees y (L g) := by
    obtain ⟨g, hg⟩ := P.one hx
    obtain ⟨p, hp⟩ := R.finite hx
    obtain ⟨y, hy, jy, ny, _⟩ := h p x hx hp g hg
    refine ⟨y, jy, ny, ?_, ?_⟩
    · intro q hq
      obtain ⟨z, hz, _, _, pz⟩ := h q x hx hq g hg
      rwa [Q.uniq hy hz]
    · intro g' hg'
      obtain ⟨z, hz, _⟩ := h p x hx hp g' hg'
      suffices y = z by rwa [this]
      refine eq_of_price fun q => ?_
      have m := P.sub hg hg'
      rw [sub_self] at m
      obtain ⟨d, hd, _, _, pd⟩ := h q 0 R.zero .zero _ m
      simp only [map_sub] at hd
      rwa [Q.uniq (Q.sub hy hz) hd]
  choose! F job nice price see using get
  refine ⟨F, job, ?_⟩
  intro s p f hf
  refine ⟨fun hi => nice _ (hf.nice hi), fun hi => price _ (hf.nice hi) _ (hf.price hi), ?_, ?_⟩
  · intro ok
    obtain ⟨g, hg⟩ := P.family.mp (hf.read ok)
    exact Q.family.mpr ⟨fun [_] x => L (g x), fun i hi _ hr => see _ (hf.nice hi) _ (hg i hi _ hr)⟩
  · intro i j k a b hi hj hk t w
    obtain ⟨α, hα⟩ := exists_reads a
    obtain ⟨β, hβ⟩ := exists_reads b
    obtain ⟨u, hu⟩ := P.one (hf.nice hi)
    obtain ⟨v, hv⟩ := P.one (hf.nice hj)
    have m := P.add (P.scale hu hα) (P.scale hv hβ)
    rw [← hf.check hi hj hk t w] at m
    have out := see _ (hf.nice hk) _ m
    simp only [map_add, map_smul] at out
    exact Q.uniq out (Q.add (Q.scale (see _ (hf.nice hi) _ hu) hα)
      (Q.scale (see _ (hf.nice hj) _ hv) hβ))

def Port.prod (P : Port R G) (Q : Port S H) : Port (R.prod S) (G × H) where
  sees x g := P.sees x.1 g.1 ∧ Q.sees x.2 g.2
  one h :=
    let ⟨a, ha⟩ := P.one h.1
    let ⟨b, hb⟩ := Q.one h.2
    ⟨fun [_] => (a, b), ha, hb⟩
  uniq h j := Prod.ext (P.uniq h.1 j.1) (Q.uniq h.2 j.2)
  sub h j := ⟨P.sub h.1 j.1, Q.sub h.2 j.2⟩
  add h j := ⟨P.add h.1 j.1, Q.add h.2 j.2⟩
  scale h w := ⟨P.scale h.1 w, Q.scale h.2 w⟩
  family {_ _} := by
    constructor
    · rintro ⟨h, j⟩
      obtain ⟨a, ha⟩ := P.family.mp h
      obtain ⟨b, hb⟩ := Q.family.mp j
      exact ⟨fun [_] x => (a x, b x), fun _ hi _ hr => ⟨ha _ hi _ hr, hb _ hi _ hr⟩⟩
    · rintro ⟨g, hg⟩
      exact ⟨P.family.mpr ⟨fun [_] x => (g x).1, fun _ hi _ hr => (hg _ hi _ hr).1⟩,
        Q.family.mpr ⟨fun [_] x => (g x).2, fun _ hi _ hr => (hg _ hi _ hr).2⟩⟩

def Port.pi (P : Port R G) (ι : Type) [Finite ι] : Port (R.pi ι) (ι → G) where
  sees x g := ∀ i, P.sees (x i) (g i)
  one h := by
    choose a ha using fun i => P.one (h i)
    exact ⟨fun [_] i => a i, ha⟩
  uniq h j := funext fun i => P.uniq (h i) (j i)
  sub h j i := P.sub (h i) (j i)
  add h j i := P.add (h i) (j i)
  scale h w i := P.scale (h i) w
  family {_ _} := by
    constructor
    · intro h
      choose a ha using fun i => P.family.mp (h i)
      exact ⟨fun [_] x i => a i x, fun _ hi _ hr i => ha i _ hi _ hr⟩
    · rintro ⟨g, hg⟩ i
      exact P.family.mpr ⟨fun [_] x => g x i, fun _ hi _ hr => hg _ hi _ hr i⟩

end

def money : Port coin ℝ where
  sees := Reads
  one _ := exists_reads _
  uniq := Reads.uniq
  sub := Reads.sub
  add := Reads.add
  scale h k := k.mul h
  family {_ _} := by
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, fun _ hi _ hr => hg hi hr⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, fun i hi j hr => hg i hi j hr⟩

open Radii (Scalar Rapid Bound)

/-- Reading profiles everywhere. -/
abbrev Sees (u : Profile) (g : Hy Scalar) := ModelsOn u g Set.univ

def thread [ArcTheory] [GenericTheory] [IntegrationTheory] : Port cloth Scalar where
  sees := Sees
  one h := Fleet.lifts h
  uniq h j := funext fun x => by
    obtain ⟨_, e⟩ := exists_reads x
    exact (h trivial e).uniq (j trivial e)
  sub h j _ _ _ e := (h trivial e).sub (j trivial e)
  add h j _ _ _ e := (h trivial e).add (j trivial e)
  scale h k _ _ _ e := k.mul (h trivial e)
  family {_ _} := by
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨fun [_] x y => g (x, y), fun i hi j hr a _ b hb =>
        hg (a := (i, a)) (x := (j, b)) ⟨hi, trivial⟩ ⟨hr, hb⟩⟩
    · rintro ⟨g, hg⟩
      exact ⟨fun [_] z => g z.1 z.2, fun x hx y hy =>
        hg x.1 hx.1 y.1 hy.1 (Set.mem_univ x.2) hy.2⟩

/-! ## Pricing real families -/

section
variable {p q : ℝ}

def Toll (p : ℝ) (x : Hy ℝ) := x ≲[thin] stepR p

namespace Toll
variable {x y : Hy ℝ}

theorem via {a : K} (hx : Reads a x) (hp : Price p a) : Toll p x := hx.price_iff.mp hp

theorem real (a : ℝ) : Toll 0 a := via (.real _) (.real _)

theorem of_le (h : Toll p x) (e : Ev (|y| ≤ |x|)) : Toll p y :=
  Budget.Bound.trans (.of_abs_le e) h

theorem via_le (h : Toll p x) (e : Ev (|y| ≤ x)) : Toll p y :=
  h.of_le (e.mono fun h => h.trans (le_abs_self _))

theorem mul (h : Toll p x) (j : Toll q y) : Toll (p+q) (x*y) := by
  simpa only [Toll, stepR_add] using Budget.Bound.mul h j

theorem abs (h : Toll p x) : Toll p |x| := h.of_le (.of_forall (by simp))

theorem close (h : ∀ q < p, Ev (|x| ≤ stepR q)) : Toll p x :=
  thin_close fun q hq => .of_abs_le ((h q hq).mono fun h => h.trans (le_abs_self _))

theorem below (h : Toll p x) (hq : q < p) : Ev (|x| ≤ stepR q) :=
  (thin_lt h hq).mono le_of_lt

theorem value (h : Toll p x) : ∃ a : K, Reads a x ∧ Price p a :=
  let ⟨a, r⟩ := (Moderate.of_thin h).exists_value
  ⟨a, r, r.price_iff.mpr h⟩

end Toll

open scoped ContDiff

/-- All weighted seminorms at one price. -/
structure Fee (p : ℝ) (g : Hy Scalar) : Prop where
  smooth : Ev (ContDiff ℝ ∞ g)
  pays (j n : ℕ) (x : Hy ℝ) : Toll p (|iteratedDeriv j g x| * (1 + |x|)^n)

variable {g : Hy Scalar}

namespace Fee

theorem bound (h : Fee p g) (n) (hq : q < p) : Ev (Bound n g (stepR q)) := by
  have all (j : ℕ) : Ev (∀ x, |iteratedDeriv j g x| * (1 + |x|)^n ≤ stepR q) :=
    ev_forall.mpr fun x => ((h.pays j n x).below hq).mono fun e => (le_abs_self _).trans e
  have e : Ev (∀ j : Fin (n+1), ∀ x, |iteratedDeriv j g x| * (1 + |x|)^n ≤ stepR q) :=
    Filter.eventually_all.mpr (fun j => all j)
  exact e.mono fun e j hj => e ⟨j, Nat.lt_succ_of_le hj⟩

theorem of_bounds (s : Ev (ContDiff ℝ ∞ g))
    (h : ∀ n, ∀ q < p, Ev (Bound n g (stepR q))) : Fee p g where
  smooth := s
  pays j n x := Toll.close fun q hq => (h (j+n) q hq).mono fun e => by
    rw [abs_of_nonneg (by positivity)]
    apply le_trans _ (e j (by omega) x)
    gcongr
    · simp
    · omega

theorem const {f : Scalar} (h : Rapid f) : Fee 0 f :=
  of_bounds (.of_forall fun [_] => h.smooth) fun n _ hq =>
    let ⟨C, hC⟩ := h.bounds n
    ((Toll.real C).below hq).mono fun e j hj x => (hC j hj x).trans ((le_abs_self _).trans e)

theorem rate (h : Fee p g) : RateZ g (Set.univ : Set K) p 0 := by
  intro _ _ x _ n
  refine ⟨h.smooth.mono (fun s => (s.of_le (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))).contDiffAt), ?_⟩
  rw [mul_zero, sub_zero]
  simpa [Toll, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using h.pays n 0 x

theorem slope (h : Fee p g) : Fee p (deriv g) where
  smooth := h.smooth.mono fun h => .deriv' (by simpa)
  pays j n x := by simpa only [iteratedDeriv_succ'] using h.pays (j+1) n x

end Fee

theorem zero_of_decay {a y : K} (ha : ¬Price 0 a) (h : ∀ n : ℕ, Price p (y * a^n)) :
    y = 0 := by
  obtain ⟨q, hq, low⟩ := not_price_iff.mp ha
  refine zero_of_price fun r => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((r-p)/(-q))
  have e := (h n).mul (low.pow n).inv
  rw [mul_inv_cancel_right₀ (low.pow n).ne_zero] at e
  exact e.mono (by linarith [(div_lt_iff₀ (neg_pos.mpr hq)).mp hn])

variable {u : Profile}

theorem Fee.far (h : Fee p g) (m : Sees u g) {x} (hx : ¬Price 0 x) : u x = 0 := by
  obtain ⟨a, r⟩ := exists_reads x
  refine zero_of_decay (p := p) hx fun n => ((m trivial r).mul (r.pow n)).price_iff.mpr ?_
  apply (h.pays 0 n a).via_le
  apply Ev.of_forall
  intro
  rw [abs_mul, abs_pow, iteratedDeriv_zero]
  gcongr
  simp

namespace Fee
variable [TransferTheory]

theorem fleet (h : Fee p g) (m : Sees u g) : Fleet u where
  lifts := ⟨g, m⟩
  hol _ := TransferTheory.hol_of_rate
    (m.mono (Set.subset_univ _)) (h.rate.mono (Set.subset_univ _))
  far := h.far m

theorem launch (h : Fee p g) : ∃ u, Sees u g ∧ Fleet u ∧ Price p u :=
  let m := h.rate.tame.models_shadowZ (B := K)
  ⟨_, m, h.fleet m, fun _ => h.rate.price_shadowZ trivial⟩

theorem sees_slope (h : Fee p g) (m : Sees u g) : Sees (D u) (deriv g) := by
  intro x _ a r
  rw [D_eq]
  exact ModelsOn.reads_difZ m h.rate.tame .univ r .one

end Fee

/-! ## Linear generation of representatives -/

section
variable [FilterTheory]

omit [Zoom] [FilterTheory] in
theorem rapid_of_disk {f : Scalar} (s : ContDiff ℝ ∞ f)
    (R : ℝ) (hr : ∀ n x, R < |x| → iteratedDeriv n f x = 0) : Rapid f where
  smooth := s
  bounds n := by
    let g (j : Fin (n+1)) (x : ℝ) := |iteratedDeriv j f x| * (1+|x|)^n
    have c j : Continuous (g j) := by
      apply Continuous.mul
      · exact (s.continuous_iteratedDeriv _ (WithTop.coe_le_coe.mpr
          (show (j.val : ℕ∞) ≤ ⊤ from le_top))).abs
      fun_prop
    choose C hC using fun j => isCompact_Icc (a := -R) (b := R)
      |>.exists_bound_of_continuousOn (c j).continuousOn
    obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
    refine ⟨max B 0, fun j hj x => ?_⟩
    rcases le_or_gt |x| R with hx|hx
    · exact le_max_of_le_left ((le_trans (le_abs_self _) (hC ⟨j, by omega⟩ x (abs_le.mp hx))).trans
          (hB (Set.mem_range_self _)))
    rw [hr j x hx]
    simp

def cut (R : ℝ) : Scalar →ₗ[ℝ] Scalar where
  toFun f x := if |x| ≤ R then f x else 0
  map_add' f g := by ext; simp; split <;> simp
  map_smul' a f := by ext; simp
@[no_expose] def press (s R : ℝ) : Scalar →ₗ[ℝ] Scalar :=
  LinearMap.comp {
    toFun := realizeRaw s
    map_add' := realizeRaw_add s
    map_smul' := fun a f => by
      have h := realizeRaw_map s f (a • LinearMap.id)
      simp only [LinearMap.smul_apply, LinearMap.id_apply] at h
      exact h } (cut R)

open Filter Topology

omit [Zoom] in
theorem press_off (s R : ℝ) (f : Scalar) (n : ℕ) (x : ℝ) (hx : R + s < |x|) :
    iteratedDeriv n (press s R f) x = 0 := by
  have e : press s R f =ᶠ[𝓝 x] 0 := by
    filter_upwards [(continuous_abs.continuousAt (x := x)) (lt_mem_nhds hx)] with y hy
    change R + s < |y| at hy
    change realizeRaw s (cut R f) y = (0 : Scalar) y
    rw [← realizeRaw_zero s]
    apply realizeRaw_local
    intro z hz
    rw [Metric.mem_closedBall, Real.dist_eq] at hz
    exact ite_eq_right (by linarith [abs_sub_abs_le_abs_sub y z, abs_sub_comm z y])
  rw [e.iteratedDeriv_eq]
  simp

def issue : Hy (Scalar →ₗ[ℝ] Scalar) := press (stepR 1) (stepR (-1))

theorem issue_rapid [UIdx] (f : Scalar) : Rapid (issue f) :=
  rapid_of_disk (realizeRaw_spec _ _).1 _ (press_off _ _ _)

theorem Fleet.issue_spec [TransferTheory] (h : Fleet u) (hp : Price p u) (m : Sees u g) :
    Sees u (issue g) ∧ Fee p (issue g) := by
  have mc : Sees u (cut (stepR (-1)) g) := by
    intro x _ a r
    have e : Ev (|a| ≤ stepR (-1) ∨ stepR (-1) < |a|) := .of_forall fun [_] => le_or_gt _ _
    rcases ev_or.mp e with e|e
    · exact (m trivial r).congr (e.mono fun hx => (ite_eq_left hx).symm)
    · have hz : mon (-1) ≤ |x| := (Reads.mon _).le r.abs (e.mono le_of_lt)
      rw [h.far (fun hx => (rim_far hx).not_ge hz)]
      exact Reads.zero.congr (e.mono fun hx => (ite_eq_right (not_le.mpr hx)).symm)
  obtain ⟨mi, t⟩ := ModelsOn.realizedOn mc (fun x _ => ⟨Set.subset_univ _, h.hol x⟩)
    (show max 0 0 < (1 : ℝ) by norm_num) (.of_forall (stepR_pos 1)) ⟨.rfl, .rfl⟩
  change Sees u (issue g) at mi
  change TameZ (issue g) _ at t
  refine ⟨mi, .mk (.of_forall fun [_] => (issue_rapid g).smooth) ?_⟩
  intro j n x
  have e : Ev (|x| ≤ stepR (-1) + stepR 1 ∨ stepR (-1) + stepR 1 < |x|) :=
    .of_forall fun [_] => le_or_gt _ _
  rcases ev_or.mp e with e|e
  · have tx := (Toll.via ((Reads.mon (-1)).add (.mon 1))
        ((Price.mon _).add ((Price.mon _).mono (by norm_num)))).via_le e
    obtain ⟨a, r, _⟩ := tx.value
    suffices ∃ q, Price q ((1+|a|)^n) ∧ ∀ y ∈ disc 0 a, Price (p-q) (u y) by
      obtain ⟨q, qw, qh⟩ := this
      have rt := TransferTheory.rate_of_hol (mi.mono (Set.subset_univ _))
        (t.mono (Set.subset_univ _)) (h.hol _) qh
      have z : Toll (p-q) |iteratedDeriv j (issue g) x| := by
        simpa [Toll, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using (rt mem_disc_self r j).2
      simpa using z.mul (Toll.via ((Reads.one.add r.abs).pow n) qw)
    by_cases b : Price 0 a
    · exact ⟨0, by simpa using (Price.one.add b.abs).pow n, fun y _ => by simpa using hp y⟩
    obtain ⟨q, qw⟩ := exists_price ((1+|a|)^n)
    exact ⟨q, qw, fun _ hy => by rw [h.far (mt (face_disc hy).mp b)]; exact .zero⟩
  · refine Toll.via (Reads.zero.congr ?_) .zero
    filter_upwards [e] with i hi
    rw [issue, press_off _ _ _ _ _ hi]
    simp

end

/-! ## Reading integrals -/

section
open MeasureTheory

structure Mail (u : Profile) (g : Hy Scalar) : Prop where
  sees : Sees u g
  cont : Ev (Continuous g)
  pays : ∃ p : ℝ, ∀ (n : ℕ) (x : Hy ℝ), Toll p (|g x| * (1+|x|)^n)

theorem Fee.mail (h : Fee p g) (m : Sees u g) : Mail u g :=
  ⟨m, h.smooth.mono (fun h => h.continuous), p, fun n x => by simpa using h.pays 0 n x⟩

namespace Mail

theorem mul {v : Profile} {f : Hy Scalar} (h : Mail u g) (k : Mail v f) :
    Mail (u * v) (fun x => g x * f x) where
  sees _ _ _ r := (h.sees trivial r).mul (k.sees trivial r)
  cont := (h.cont.and k.cont).mono fun e => e.1.mul e.2
  pays :=
    let ⟨p, hp⟩ := h.pays
    let ⟨q, hq⟩ := k.pays
    ⟨p+q, fun n x => by simpa [abs_mul, mul_assoc] using (hp 0 x).mul (hq n x)⟩

theorem weight (h : Mail u g) : Mail (X*u) (fun x => x * g x) where
  sees _ _ _ r := r.mul (h.sees trivial r)
  cont := h.cont.mono fun h => continuous_id.mul h
  pays := by
    obtain ⟨p, hp⟩ := h.pays
    refine ⟨p, fun n x => (hp (n+1) x).via_le (.of_forall ?_)⟩
    intro
    rw [abs_of_nonneg (by positivity), abs_mul, pow_succ', ← mul_assoc, mul_comm |x|]
    gcongr; simp

private def pad (x : ℝ) := ((1+|x|)^2)⁻¹

omit [Zoom] in
private theorem pad_int : Integrable pad := by
  have e := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num)
  unfold pad
  simpa [Real.rpow_neg (by positivity : 0 ≤ 1 + |(_ : ℝ)|), pad] using e

private theorem envelopes (h : Mail u g) :
    ∃ q, ∀ n : ℕ, Ev (∀ x, |g x| * (1+|x|)^n ≤ stepR q * pad x) := by
  obtain ⟨p, hp⟩ := h.pays
  refine ⟨p-1, fun n => ev_forall.mpr fun x =>
    ((hp (n+2) x).below (sub_lt_self _ zero_lt_one)).mono fun e => ?_⟩
  rw [pad, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
  exact (le_abs_self _).trans e

theorem integrable (h : Mail u g) : Ev (Integrable g) := by
  obtain ⟨q, hq⟩ := h.envelopes
  filter_upwards [hq 0, h.cont] with i hi ci
  exact (pad_int.const_mul (stepR q)).mono' ci.aestronglyMeasurable (.of_forall fun x => by
    simpa using hi x)

private theorem tail (h : Mail u g) (S : Hy (Set ℝ))
    (s : Ev (MeasurableSet S ∧ ∀ x ∈ S, stepR (-1) ≤ |x|)) :
    Reads (0 : K) (∫ x in S, g x) := by
  obtain ⟨q, hq⟩ := h.envelopes
  have e (n : ℕ) : Toll (q+0) ((∫ x in S, g x) * stepR (-1)^n) := by
    apply ((Toll.via (.mon q) (.mon q)).mul (Toll.real (∫ x, pad x))).via_le
    filter_upwards [s, hq n, h.integrable] with i si hi int
    have p := pad_int.const_mul (stepR q)
    rw [← integral_mul_const, ← integral_const_mul]
    calc
      _ ≤ ∫ x in S, |g x * stepR (-1)^n| := abs_integral_le_integral_abs
      _ ≤ ∫ x in S, stepR q * pad x :=
        setIntegral_mono_on ((int.mul_const _).abs.integrableOn) p.integrableOn si.1 fun x hx => by
          rw [abs_mul, abs_pow, abs_of_pos (stepR_pos _)]
          apply le_trans _ (hi x)
          gcongr
          · exact (stepR_pos _).le
          · linarith [si.2 x hx]
      _ ≤ _ := setIntegral_le_integral p (.of_forall fun x =>
          mul_nonneg (stepR_pos _).le (by unfold pad; positivity))
  obtain ⟨a, r, _⟩ := (by simpa using e 0 : Toll _ (∫ x in S, g x)).value
  suffices a = 0 by rwa [← this]
  apply zero_of_decay (a := rim) (p := q+0) (fun hx => lt_irrefl _ (rim_beyond _ hx))
  exact fun n => (r.mul ((Reads.mon _).pow n)).price_iff.mpr (e n)

variable [RenderIntegrationTheory] {x : K} {a : Hy ℝ}

theorem before (h : Mail u g) (r : Reads x a) :
    Reads (past u x) (∫ y in Set.Iic a, g y) := by
  have t := h.tail (Set.Iic (-stepR (-1))) (.of_forall fun [_] =>
    ⟨measurableSet_Iic, fun y hy => (le_neg.mpr hy).trans (neg_le_abs y)⟩)
  rw [past_eq]
  have e := reads_boxZ_k (a := -rim) (Reads.mon (-1)).neg r
    (h.sees.mono (Set.subset_univ _))
    (h.cont.mono (fun c => c.intervalIntegrable _ _))
  rw [← add_zero (integralZ _ _)]
  refine (e.add t).congr (h.integrable.mono fun i => ?_)
  rw [← intervalIntegral.integral_Iic_sub_Iic i.integrableOn i.integrableOn, sub_add_cancel]

theorem total (h : Mail u g) : Reads (tot u) (∫ y, g y) := by
  have t := h.tail (Set.Ioi (stepR (-1))) (.of_forall fun [_] =>
    ⟨measurableSet_Ioi, fun y hy => (le_of_lt hy).trans (le_abs_self y)⟩)
  rw [← add_zero (tot _)]
  exact ((h.before (.mon _)).add t).congr (h.integrable.mono fun i =>
    intervalIntegral.integral_Iic_add_Ioi i.integrableOn i.integrableOn)

theorem after (h : Mail u g) (r : Reads x a) :
    Reads (future u x) (∫ y in Set.Ioi a, g y) :=
  (h.total.sub (h.before r)).congr (h.integrable.mono fun i =>
    (eq_sub_of_add_eq' (intervalIntegral.integral_Iic_add_Ioi i.integrableOn i.integrableOn)).symm)

theorem well (h : Mail u g) (r : Reads x a) : Reads (wall u x) (Radii.well g a) := by
  rw [wall_eq]
  apply ((r.mul (h.before r)).add (h.weight.after r)).congr
  filter_upwards [h.integrable, h.weight.integrable] with i L R
  let f := fun y => max a y * g y
  have e : Set.EqOn (fun y => a * g y) f (Set.Iic a) := fun _ hy =>
    congrArg (· * _) (max_eq_left hy).symm
  have d : Set.EqOn (fun y => y * g y) f (Set.Ioi a) := fun y hy =>
    congrArg (· * g y) (max_eq_right (le_of_lt hy)).symm
  rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Iic e,
    setIntegral_congr_fun measurableSet_Ioi d]
  exact intervalIntegral.integral_Iic_add_Ioi
    ((L.const_mul _).integrableOn.congr_fun e measurableSet_Iic)
    (R.integrableOn.congr_fun d measurableSet_Ioi)

end Mail
end

theorem step_cost (C : ℝ) (h : q < p) : Ev (C * stepR p ≤ stepR q) :=
  (((Toll.real C).mul (Toll.via (.mon p) (.mon p))).below (by simpa using h)).mono
    fun e => (le_abs_self _).trans e
end

/-! ## Leading profile and inverse -/

attribute [local instance] Radii.seedSpec

abbrev Palette := Hand → K
abbrev PairProfile := Hand → Profile
/-- Equation rows: the operator output and the mass constraints. -/
abbrev Target := PairProfile × Palette
/-- Augmented unknowns: profiles, energy variations and a shared scalar. -/
abbrev Source := PairProfile × Palette × K

section
variable [ArcTheory] [GenericTheory] [IntegrationTheory]
def canv : Screen PairProfile := cloth.pi Hand
omit [ArcTheory] [GenericTheory] [IntegrationTheory] in
def paints : Screen Palette := coin.pi Hand
def target : Screen Target := canv.prod paints
def source : Screen Source := canv.prod (paints.prod coin)
end

variable [Ridge] [Radii.Seed]
open Radii.Seed (level state)

@[no_expose] def φ (i : Hand) : Profile := shadowZ K K (level.f i)
def energy (i : Hand) := K.real (level.E i)
def α (i : Hand) := K.real (Radii.Spec.a i)
def ν (i : Hand) := K.real (Radii.Spec.q i)
def kinetic (i : Hand) (k : ℕ) := (2 * ((k:K)*ν i)^2)⁻¹

def bare (i : Hand) (k : ℕ) (u : Profile) : Profile :=
  -(C (kinetic i k) * D (D u)) - C (α i) * X * u

def surround (i : Hand) : Profile :=
  wall (φ i.rev * φ i.rev) - C (energy i)

def bend (i : Hand) (k : ℕ) (u : Profile) : Profile :=
  bare i k u + surround i * u

def scalarGoal (i : Hand) (k : ℕ) (u v : Profile) : Prop :=
  bend i k v = u - (if k = 1 then C (tot (φ i * u)) * φ i else 0)

/-- Augmented linearization and mass row. -/
def bridge (z : Source) : Target :=
  (fun i =>
    bend i 1 (z.1 i) +
    (C 2 * wall (φ i.rev * z.1 i.rev) - C (z.2.1 i)) * φ i +
    C z.2.2 * bare i 1 (φ i),
   fun i => 2 * tot (φ i * z.1 i))

def tilt (r : PairProfile) : K := 2 * (∑ i, tot (D (φ i) * r i))

def pairGoal (b : Target) (z : Source) : Prop :=
  bridge z = b ∧ tilt b.1 = (∑ i, (α i - 1)*b.2 i) + z.2.2

theorem φ_fee (i) : Fee 0 (level.f i) := Fee.const (state.rapid i)

variable [TransferTheory]

theorem φ_sees (i) : Sees (φ i) (level.f i) := (φ_fee i).rate.tame.models_shadowZ
theorem φ_mail (i) : Mail (φ i) (level.f i) := (φ_fee i).mail (φ_sees i)
theorem φ_fleet (i) : Fleet (φ i) := (φ_fee i).fleet (φ_sees i)
theorem φ_price (i) : Price 0 (φ i) := fun _ => (φ_fee i).rate.price_shadowZ trivial

theorem φ_slope_mail (i) : Mail (D (φ i)) (deriv (level.f i)) :=
  (φ_fee i).slope.mail ((φ_fee i).sees_slope (φ_sees i))

private def base (i : Hand) (k : ℕ) (u : Scalar) : Scalar :=
  fun x => -( (2 * ((k:ℝ)*Radii.Spec.q i)^2)⁻¹ * deriv (deriv u) x) - Radii.Spec.a i*x*u x

omit [Zoom] [TransferTheory] in
private theorem base_one (i) (u : Scalar) (x) : base i 1 u x = Radii.bare i u x := by
  simp [base, Radii.bare]
  ring

variable {u : Profile} {f : Hy Scalar} {p : ℝ}

private theorem sees_bare (i) (k) (h : Fee p f) (m : Sees u f) :
    Sees (bare i k u) (base i k f) := by
  intro x _ a r
  have d := h.slope.sees_slope (h.sees_slope m) (Set.mem_univ _) r
  have c : Reads (kinetic i k) (2 * ((k:ℝ)*Radii.Spec.q i)^2)⁻¹ := by
    have v := @Reads.real _ ((2 * ((k:ℝ)*Radii.Spec.q i)^2)⁻¹)
    rw [map_inv₀, map_mul, map_pow, map_mul, map_natCast, map_ofNat] at v
    exact v
  exact (c.mul d).neg.sub (((Reads.real _).mul r).mul (m trivial r))

variable [RenderIntegrationTheory]

theorem φ_well (i) {x : K} {a : Hy ℝ} (r : Reads x a) :
    Reads (wall (φ i * φ i) x) (Radii.well (level.f i ^ 2) a) :=
  (((φ_mail i).mul (φ_mail i)).well r).congr (.of_forall fun [_] => by rw [sq]; rfl)

private theorem sees_bend (i) (k) (h : Fee p f) (m : Sees u f) :
    Sees (bend i k u) (Radii.op level i k f) := by
  intro x _ a r
  have g := ((φ_well i.rev r).sub (.real (level.E i))).mul (m trivial r)
  exact ((sees_bare i k h m trivial r).add g).congr (.of_forall fun [_] => by
    unfold base Radii.op Radii.wall; ring)

theorem bend_φ (i) : bend i 1 (φ i) = 0 := by
  funext x
  obtain ⟨a, r⟩ := exists_reads x
  exact (sees_bend i 1 (φ_fee i) (φ_sees i) trivial r).uniq
    (Reads.zero.congr (.of_forall fun [_] => by rw [state.op_zero]; rfl))

theorem φ_mass (i) : tot (φ i * φ i) = 1 :=
  ((φ_mail i).mul (φ_mail i)).total.uniq (Reads.one.congr (.of_forall fun [_] =>
    by simpa only [← sq] using (state.mass i).symm))

theorem φ_moment (i) : tot (D (φ i) * (X * φ i)) = -(1/2) :=
  ((φ_slope_mail i).mul (φ_mail i).weight).total.uniq
    (by simpa only [map_neg, map_div₀, map_one, map_ofNat] using
        (Reads.real (-(1/2))).congr (.of_forall fun [_] => (state.translate i).symm))

private theorem carries_scalar (i k)
    {v : Profile} {g : Hy Scalar}
    (fu : Fee p f) (gv : Fee p g) (su : Sees u f) (sv : Sees v g)
    (r : Ev (∀ x, Radii.op level i k g x =
      f x - if k = 1 then (∫ y, level.f i y * f y) * level.f i x else 0)) :
    scalarGoal i k u v := by
  unfold scalarGoal
  funext x
  obtain ⟨a, t⟩ := exists_reads x
  refine (sees_bend i k gv sv trivial t).uniq ?_
  by_cases h : k = 1
  · rw [ite_eq_left h]
    have b := (((φ_mail i).mul (fu.mail su)).total).mul (φ_sees i trivial t)
    exact ((su trivial t).sub b).congr (r.mono fun e => by simpa only [ite_eq_left h] using (e a).symm)
  · rw [ite_eq_right h, sub_zero]
    exact (su trivial t).congr (r.mono fun e => by simpa only [ite_eq_right h, sub_zero] using (e a).symm)

theorem scalar_source [FilterTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
    (i : Hand) (k : ℕ) (hk : 1 ≤ k) :
    ∃ F : Profile → Profile, (∀ x, Fleet x → scalarGoal i k x (F x)) ∧
      ∀ {s p f}, Pass cloth s p f → Pass cloth s p (fun b => F (f b)) := by
  obtain ⟨L, r, h⟩ := Radii.Seed.single i k hk
  apply transport thread thread (scalarGoal i k) (L.comp issue)
  intro p u hu hp f m
  obtain ⟨m', fu⟩ := Fleet.issue_spec hu hp m
  have gv : Fee p (L (issue f)) := by
    apply Fee.of_bounds (.of_forall fun [_] => (r _ (issue_rapid f)).1.smooth)
    intro n q hq
    obtain ⟨j, c, w⟩ := h n
    obtain ⟨d, hd, hd'⟩ := exists_between hq
    filter_upwards [fu.bound j hd', step_cost c hd] with b e t
    exact fun _ hn x => (w _ _ (issue_rapid _) e _ hn x).trans t
  obtain ⟨v, sv, w, pv⟩ := gv.launch
  exact ⟨v, sv, carries_scalar i k fu gv m' sv (.of_forall fun [_] =>
    (r _ (issue_rapid _)).2), w, pv⟩

private theorem carries_pair {b : Target} {z : Source}
    {g : Hy Radii.Profile} {μ : Hy Radii.ScalarPair}
    {v : Hy Radii.Profile} {χ : Hy Radii.ScalarPair} {d : Hy ℝ}
    (ib : ∀ i, Mail (b.1 i) (g i))
    (mb : ∀ i, Reads (b.2 i) (μ i))
    (fv : ∀ i, Fee p (v i)) (sv : ∀ i, Sees (z.1 i) (v i))
    (rc : ∀ i, Reads (z.2.1 i) (χ i)) (rd : Reads z.2.2 d)
    (r : Ev (Radii.Response level g μ v χ d)) :
    pairGoal b z := by
  have m i := (φ_mail i).mul ((fv i).mail (sv i))
  have two : Reads (2 : K) (fun [_] => 2) := .ofNat 2
  refine ⟨Prod.ext ?_ ?_, ?_⟩
  · funext i x
    obtain ⟨a, t⟩ := exists_reads x
    have first := sees_bend i 1 (fv i) (sv i) trivial t
    have second := ((two.mul ((m i.rev).well t)).sub (rc i)).mul (φ_sees i trivial t)
    have last := sees_bare i 1 (φ_fee i) (φ_sees i) trivial t
    have last' := rd.mul (last.congr (.of_forall fun [_] => base_one _ _ _))
    exact (((first.add second).add last').congr (r.mono fun e => e.solve i a)).uniq
      ((ib i).sees trivial t)
  · funext i
    exact ((two.mul (m i).total).congr (r.mono fun e => e.norm_eq i)).uniq (mb i)
  · have moment : Reads (tilt b.1)
        (2 * (∑ i, ∫ x, deriv (level.f i) x * g i x)) :=
      two.mul (.sum fun i _ => ((φ_slope_mail i).mul (ib i)).total)
    exact (moment.congr (r.mono fun e => e.projection)).uniq
      ((Reads.sum fun i _ => ((Reads.real (Radii.Spec.a i)).sub .one).mul (mb i)).add rd)

variable [ArcTheory] [GenericTheory] [IntegrationTheory]

private def outPort : Port source (Radii.Profile × Radii.ScalarPair × ℝ) :=
  (thread.pi _).prod ((money.pi _).prod money)

private theorem carry_output {b : Target}
    {g : Hy Radii.Profile} {μ : Hy Radii.ScalarPair}
    (ib : ∀ i, Mail (b.1 i) (g i))
    (mb : ∀ i, Reads (b.2 i) (μ i))
    {o : Hy (Radii.Profile × Radii.ScalarPair × ℝ)}
    (r : Ev (Radii.Response level g μ o.1 o.2.1 o.2.2))
    (h : ∀ n, ∀ q < p, Ev (
      (∀ i, Bound n (o.1 i) (stepR q)) ∧
      (∀ i, |o.2.1 i| ≤ stepR q) ∧ |o.2.2| ≤ stepR q)) :
    ∃ z, outPort.sees z o ∧ pairGoal b z ∧ source.nice z ∧ Price p z := by
  have fv (i) : Fee p (o.1 i) :=
    .of_bounds (r.mono fun e => (e.rapid i).smooth)
      (fun n q hq => (h n q hq).mono fun e => e.1 i)
  have fc (i) : Toll p (o.2.1 i) :=
    .close fun q hq => (h 0 q hq).mono fun e => e.2.1 i
  have fd : Toll p o.2.2 := .close fun q hq => (h 0 q hq).mono fun e => e.2.2
  choose v sv nv pv using fun i => (fv i).launch
  choose c rc pc using fun i => (fc i).value
  obtain ⟨d, rd, pd⟩ := fd.value
  refine ⟨(v, c, d), ⟨sv, rc, rd⟩, ?_, ⟨nv, fun _ => trivial, trivial⟩, pv, pc, pd⟩
  exact carries_pair ib mb fv sv rc rd r

variable [FilterTheory]

private def pressBoth :
    Hy ((Radii.Profile × Radii.ScalarPair) →ₗ[ℝ] (Radii.Profile × Radii.ScalarPair)) :=
  fun [_] => {
    toFun := fun z => (fun i => issue (z.1 i), z.2)
    map_add' := fun _ _ => Prod.ext (funext fun _ => issue.map_add _ _) rfl
    map_smul' := fun _ _ => Prod.ext (funext fun _ => issue.map_smul _ _) rfl }

theorem pair_source :
    ∃ F : Target → Source, (∀ x, target.nice x → pairGoal x (F x)) ∧
      ∀ {s p f}, Pass target s p f → Pass source s p (fun b => F (f b)) := by
  obtain ⟨L, r, h⟩ := Radii.Seed.pair
  apply transport ((thread.pi _).prod (money.pi _)) outPort _ (L.comp pressBoth)
  intro p b hb hp z rz
  let g : Hy Radii.Profile := fun [_] i => issue (z.1 i)
  have iok (i) : Sees (b.1 i) (g i) ∧ Fee p (g i) :=
    Fleet.issue_spec (hb.1 i) (hp.1 i) (rz.1 i)
  apply carry_output (g := g) (μ := z.2) (fun i => (iok i).2.mail (iok i).1) rz.2
        (.of_forall fun [_] => r g z.2 (fun _ => issue_rapid _))
  intro n q hq
  obtain ⟨m, c, w⟩ := h n
  obtain ⟨d, hd, hd'⟩ := exists_between hq
  have B : Ev (∀ i, Bound m (g i) (stepR d)) :=
    Filter.eventually_all.mpr fun i => (iok i).2.bound _ hd'
  have C : Ev (∀ i, |z.2 i| ≤ stepR d) :=
    Filter.eventually_all.mpr fun i => (Toll.via (rz.2 i) (hp.2 i)).below hd'
  filter_upwards [B, C, step_cost c hd] with a e f t
  obtain ⟨wv, wc, wd⟩ := w g z.2 _ (fun _ => issue_rapid _) e f
  exact ⟨fun i _ hj x => (wv i _ hj x).trans t, fun i => (wc i).trans t, wd.trans t⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle
