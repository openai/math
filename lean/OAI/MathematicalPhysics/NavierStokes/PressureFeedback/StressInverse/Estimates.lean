module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget.Ride.Iteration
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.PricesAndConservativeDerivatives

/-!
# Real estimates for driving

Shared integration along a label. Then separate forward (P, K)
and mixed (E) estimates.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse.ProbeBudget.Ride

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

set_option autoImplicit false

section Trace
variable [Scale] {S : Set ST} {C : ℝ}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [IsUltrametricDist E]
    {f : ST → E} {x : AsymptoticVector3} {a t : 𝓡}

open Filter in
/-- Integrate a real budget along a label, even if the label enters later: zero-extend. -/
lemma trace_blank {U K} (hi : MovingDomain.Inlage U S K)
    (hf : RegularOn f S) (hf' : MovingDomain.Inside S K f)
    (hlen : ‖t - a‖ ≤ 1) (hs : uIcc a t ⊆ U) (ht : (t, x) ∈ S) (hc : 0 ≤ C)
    (ha : (a, x) ∈ S → ‖f (a, x)‖ ≤ C)
    (hb : ∀ s ∈ uIcc a t, (s, x) ∈ S → ‖MovingDomain.dot f (s, x)‖ ≤ C) :
    ‖f (t, x)‖ ≤ C := by
  rw [← indicator_of_mem ht f]
  refine MovingDomain.trace_bound (hi.op_base.isOpen.prod isOpen_univ) (hi.reg_indicator hf hf') hlen
    (fun _ h => ⟨hs h, mem_univ _⟩) ?_ ?_
  · by_cases h : (a, x) ∈ S
    · rw [indicator_of_mem h]; exact ha h
    · rwa [indicator_of_notMem h, norm_zero]
  · intro s h
    obtain ⟨V, hv, eq, sub⟩ := hi.gap
    rcases show (s, x) ∈ S ∪ V from eq.ge ⟨hs h, mem_univ _⟩ with h' | h'
    · rw [MovingDomain.dot_congr (g := f) (mem_of_superset (hi.op.isOpen.mem_nhds h')
          fun _ h => indicator_of_mem h _)]
      exact hb _ h h'
    · have e : S.indicator f =ᶠ[𝓝 (s, x)] (fun _ => 0) :=
        mem_of_superset (hv.isOpen.mem_nhds h') fun _ h =>
          hf'.indicator.eq_zero (mem_univ _) (sub h)
      rwa [MovingDomain.dot_congr e, MovingDomain.dot, dirDerivWithin_const, norm_zero]

end Trace

variable [Scale]

/-!
## Forward driving (P and K)

Estimate a leg through any given prefix. This also works for
solutions regular only on a neighborhood of that prefix. In
particular homogeneous solutions with zero launch data vanish.

We use the propagation weight from the desk. The key contraction
is for the cost of propagating from s to t after paying for an
application of B at s. The real estimate need not control that
ratio of frames by itself. For an external input, use rough control
by resolution and, late, cheap frames in a common anchor.
-/

namespace Forward

variable [Params] {d : ProbeBudget} {χ : 𝓡 → 𝓡} {w : 𝓡 → ℝ}
  {t s : 𝓡} {x : AsymptoticVector3} {M C : ℝ} {a m n : Vec}

lemma pos (hw : d.Weight w) (ht : t ∈ d.U) : 0 < w t :=
  (inv_pos.mpr (Real.exp_pos _)).trans_le (hw.lo _ ht)

lemma range (c : d.Climate) (hw : d.Weight w) {S} (hs : S ⊆ d.D) : Range w S :=
  ⟨⟨_, inv_pos.mpr (Real.exp_pos _), fun _ h => hw.lo _ (c.time (hs h))⟩,
   ⟨_, fun _ h => hw.hi _ (c.time (hs h))⟩⟩

def ratio (d : ProbeBudget) (t s : 𝓡) (x : AsymptoticVector3) :=
  (MovingDomain.frame d.Y (t, x))⁻¹ᵀ * (MovingDomain.frame d.Y (s, x))ᵀ

lemma feedback (c : d.Climate) (hc : d.Tone χ) (hw : d.Weight w)
    (ht : t ∈ d.U) (hs : d.Reaches s t) (hx : (s, x) ∈ d.D)
    (hM : 0 ≤ M) {v : AsymptoticVector3} (hv : ‖v‖ ≤ w s * M) :
    ‖ratio d t s x *ᵥ χ s • (d.B (s, x) *ᵥ v)‖ ≤ w t * (M / 4) := by
  have su := c.timing.reach ht hs
  have nn : 0 ≤ w t * (M / 4) := by trop [pos hw ht, hM, four]
  rcases le_total d.done s with le | le
  · rwa [hc.zero _ su le, zero_smul, Matrix.mulVec_zero, norm_zero]
  by_cases hk : (s, x) ∈ d.K
  · apply (norm_mulVec_le ..).trans
    unfold ratio
    trop [norm_mulVec_le (d.B (s, x)) v, pos hw ht, pos hw su, hM, hv, four,
      hc.loan.bound (x := s) su, hw.contract _ ht _ hs le x hk]
  · rwa [c.ribbon.inside.eq_zero hx hk, Matrix.zero_mulVec, smul_zero,
      Matrix.mulVec_zero, norm_zero]

/-- Admissible forcing. -/
def Source (d : ProbeBudget) (χ : 𝓡 → 𝓡) (a : Vec) (C : ℝ) (p : ST) :=
  ‖a p‖ ≤ C ∧ (p.1 ∉ d.late →
    ∃ v : AsymptoticVector3, ‖v‖ ≤ C ∧ (p.1 ≤ d.pier → v = 0) ∧
      ‖a p - χ p.1 • (d.B p *ᵥ v)‖ ≤ d.tier.tiny * C)

lemma Source.late {p} (hb : ‖a p‖ ≤ C) (hl : p.1 ∉ d.late → a p = 0) :
    Source d χ a C p := by
  have nn := (norm_nonneg _).trans hb
  refine ⟨hb, fun h => ⟨0, by simpa, fun _ => rfl, ?_⟩⟩
  simpa [hl h] using (mul_nonneg (show 0 ≤ d.tier.tiny from
    (inv_pos.mpr (Real.exp_pos _)).le) nn)

lemma Source.zero {p} (hz : a p = 0) : Source d χ a 0 p :=
  .late (by simp [hz]) fun _ => hz

lemma ratio_bound (c : d.Climate) (ht : (t, x) ∈ d.D) (hs : (s, x) ∈ d.D) :
    ‖ratio d t s x‖ ≤ d.tier.resolution ^ 2 := by
  have i : ‖(MovingDomain.frame d.Y (t, x))⁻¹‖ ≤ d.tier.resolution := c.belt.inv.bound ht
  unfold ratio
  apply (norm_matMul_le ..).trans
  rw [Matrix.norm_transpose, Matrix.norm_transpose]
  trop [i, c.belt.jac.bound hs]

lemma Source.cost [HarmonicTransfer.FarApart] (c : d.Climate) (hc : d.Tone χ) (hw : d.Weight w)
    (ht : t ∈ d.U) (hs : d.Reaches s t) (hx : (s, x) ∈ d.D)
    (h : Source d χ a C (s, x)) :
    ‖ratio d t s x *ᵥ a (s, x)‖ ≤ w t * (d.tier.G ^ 3 * C) := by
  have su := c.timing.reach ht hs
  have nn := (norm_nonneg _).trans h.1
  have g : 1 < d.tier.G := four.1.trans d.tier.G_large
  by_cases hl : s ∈ d.late
  · have ha : t ∈ d.active :=
      late_active (by_contra fun hn => c.reached_early hn hs hl)
    have hr : ‖ratio d t s x‖ ≤ d.tier.G ^ 2 :=
      c.frame_ratio ⟨ht, ha⟩ ⟨su, late_active hl⟩ (c.label hx)
    exact (norm_mulVec_le ..).trans (by
      trop [g, nn, hr, h.1, hw.receipt _ ht (c.timing.pier_active ha).le, pos hw ht])
  obtain ⟨v, hv, hz, he⟩ := h.2 hl
  have hvs : ‖v‖ ≤ w s * (d.tier.G * C) := by
    rcases le_total s d.pier with le | le
    · rw [hz le, norm_zero]
      trop [g, nn, pos hw su]
    · trop [hv, g, nn, pos hw su, hw.receipt _ su le]
  let b := χ s • (d.B (s, x) *ᵥ v)
  rw [← sub_add_cancel (a (s, x)) b, Matrix.mulVec_add]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  apply max_le
  · have ht' : (t, x) ∈ d.D := (c.layout.increase t ht s hs).1 hx
    have tiny : d.tier.resolution ^ 2 * d.tier.tiny ≤ d.tier.resolution⁻¹ := by
      ratify d.tier []
    change ‖a (s, x) - b‖ ≤ _ at he
    exact (norm_mulVec_le ..).trans (by
      trop [g, nn, he, tiny, ratio_bound c ht' hx, pos hw ht, hw.lo _ ht])
  · exact (feedback c hc hw ht hs hx (by trop [g, nn]) hvs).trans (by
      trop [g, nn, pos hw ht, four])

/-- Regularity margin for a prefix test. -/
structure Margin (d : ProbeBudget) (t : 𝓡) (I : Set 𝓡) (m : Vec) : Prop where
  span : uIcc d.launch t ⊆ I
  sub : I ⊆ d.U
  op : OpenRep I
  reg : RegularOn m (d.over I)
  inside : MovingDomain.Inside (d.over I) d.K m

variable {I : Set 𝓡}

namespace Margin
omit [Params] in
lemma diff (h : Margin d t I m) (h' : Margin d t I n) : Margin d t I (m - n) :=
  { h with reg := h.reg.sub h'.reg, inside := h.inside.sub h'.inside }

omit [Params] in
lemma boat (h : Margin d t I m) (hs : d.Reaches s t) : d.Boat s m :=
  let sub : MovingDomain.fibre d.D s ⊆ MovingDomain.fibre
    (d.over I) s := fun _ hx => ⟨hx, h.span hs, mem_univ _⟩
  ⟨(h.reg.freeze s).mono sub, (h.inside.slice s).mono sub⟩

lemma of_leg (c : d.Climate) (ht : t ∈ d.U) (h : Leg d χ a n m) :
    Margin d t d.U m :=
  ⟨fun _ => c.timing.reach ht, subset_rfl, c.open_U,
   (h.out.reg c).mono inter_subset_left, h.out.inside.mono inter_subset_left⟩

lemma inlage (h : Margin d t I m) (c : d.Climate) :
    MovingDomain.Inlage I (d.over I) (d.K ∩ (I ×ˢ univ)) :=
  c.layout.inlage.restrict h.op h.sub

end Margin

variable [HarmonicTransfer.FarApart]

/-- Integrate with target frame fixed. -/
lemma propagate (c : d.Climate) (h : Margin d t I m) (hz : d.Unloaded m)
    (hs : d.Reaches s t) (hx : (s, x) ∈ d.D) (nn : 0 ≤ C)
    (hb : ∀ u, d.Reaches u s → (u, x) ∈ d.D →
      ‖ratio d s u x *ᵥ MovingDomain.haul d.Y m (u, x)‖ ≤ C) :
    ‖m (s, x)‖ ≤ C := by
  let F := (MovingDomain.frame d.Y (s, x))⁻¹ᵀ
  let f p := F *ᵥ MovingDomain.oneForm d.Y m p
  have hr : RegularOn (MovingDomain.oneForm d.Y m) (d.over I) :=
    (c.move.reg_frame.transpose.mono inter_subset_left).mulVec h.reg
  have hr' : RegularOn f (d.over I) := (RegularOn.const F).mulVec hr
  rw [← c.move.worldForm_oneForm hx m]
  change ‖f (s, x)‖ ≤ C
  refine trace_blank (h.inlage c) hr' ?_
    (c.timing.norm_sub (c.time hx) c.timing.start)
    ((uIcc_subset_uIcc_left hs).trans h.span) ⟨hx, h.span hs, mem_univ _⟩ nn ?_ ?_
  · have hi : MovingDomain.Inside (d.over I) d.K f :=
      h.inside.of_imp fun _ _ e => by simp [f, MovingDomain.oneForm, e]
    exact fun _ hp hn => ⟨hi hp hn, hp.2⟩
  · intro hp
    have e : m (d.launch, x) = 0 := hz hp.1
    simpa [f, MovingDomain.oneForm, e] using nn
  · intro u hu hp
    have nh := (h.inlage c).op.isOpen.mem_nhds hp
    have e := c.move.dot_oneForm_haul (h.reg.regAt nh) hp.1
    unfold f MovingDomain.dot
    unfold MovingDomain.dot at e
    rw [(RegularAt.const F).cdr.dirDerivWithin_mulVec (hr.regAt nh).cdr, dirDerivWithin_const,
      Matrix.zero_mulVec, zero_add, e, MovingDomain.oneForm, Matrix.mulVec_mulVec]
    exact hb u hu hp.1

variable [NearlyInternal.ColKernelTheory]

/-- One application of the solution operator improves the price. -/
lemma improve (c : d.Climate) (hc : d.Tone χ) (hw : d.Weight w)
    (h : Margin d t I m) (hz : d.Unloaded m) (hn : ∀ s, d.Reaches s t → d.Boat s n)
    (he : ∀ p ∈ d.through t, Line d χ a n m p)
    (nn : 0 ≤ C) (ha : ∀ p ∈ d.through t, Source d χ a C p)
    (hM : 0 ≤ M) (bound : Bound w (d.through t) n M) :
    Bound w (d.through t) m (max (d.tier.G ^ 3 * C) (M / 4)) := by
  rintro ⟨s, x⟩ ⟨hx, hs, -⟩
  have su : s ∈ d.U := c.time hx
  refine propagate c h hz hs hx (by trop [pos hw su, nn, hM, four]) ?_
  intro u hu hp
  have hs' := uIcc_subset_uIcc_left hs hu
  have hp' : (u, x) ∈ d.through t := ⟨hp, hs', mem_univ _⟩
  rw [he _ hp', Matrix.mulVec_add]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [mul_max_of_nonneg _ _ (pos hw su).le]
  apply max_le_max
  · exact Source.cost c hc hw su hu hp (ha _ hp')
  · have hw' := pos hw (c.timing.reach su hu)
    exact feedback c hc hw su hu hp hM
      (c.light_le (hn _ hs') (mul_nonneg hw'.le hM)
        (fun _ hy => bound _ ⟨hy, hs', mem_univ _⟩) x)

/-- If we have a solution already, we can absorb, using
compactness over the prefix to ensure a finite price. -/
lemma pay (c : d.Climate) (hc : d.Tone χ) (hw : d.Weight w)
    (h : Margin d t I m) (hz : d.Unloaded m)
    (he : ∀ p ∈ d.through t, Line d χ a m m p)
    (nn : 0 ≤ C) (ha : ∀ p ∈ d.through t, Source d χ a C p) :
    Bound w (d.through t) m (d.tier.G ^ 3 * C) := by
  have r : Range w (d.through t) := range c hw inter_subset_left
  refine r.pay (by trop [nn]) ?_ (fun _ =>
    improve c hc hw h hz (fun _ => h.boat) he nn ha)
  refine r.compact ((h.inlage c).inner kSet_uIcc h.span) h.reg ?_
  intro p hp hn
  have ho : p ∈ d.over I := ⟨hp.1, h.span hp.2.1, mem_univ _⟩
  exact ⟨⟨h.inside ho hn, ho.2⟩, hp.2⟩

/-- Homogeneous forward solutions with zero launch data vanish,
even in a growing domain. -/
lemma zero (c : d.Climate) (hc : d.Tone χ) (ne : d.tier ≠ .E)
    (h : Margin d t I m) (hz : d.Unloaded m)
    (he : ∀ p ∈ d.through t, Line d χ a m m p) (ha : EqOn a 0 (d.through t)) :
    EqOn m 0 (d.through t) := by
  obtain ⟨_, hw⟩ := c.weight ne
  have b := pay c hc hw h hz he le_rfl (fun _ hp => .zero (ha hp))
  rw [mul_zero] at b
  exact b.eq_zero

/-- Global estimate using the prescribed full-workspace conditions
on the data. -/
lemma estimate (c : d.Climate) (hc : d.Tone χ) (ne : d.tier ≠ .E)
    (h : d.Rider χ m a) (hz : d.Unloaded m)
    (nn : 0 ≤ C) (ha : ∀ p ∈ d.D, Source d χ a C p) :
    ∀ p ∈ d.D, ‖m p‖ ≤ d.tier.G ^ 4 * C := by
  obtain ⟨w, hw⟩ := c.weight ne
  intro p hp
  have ht := c.time hp
  exact (pay c hc hw (.of_leg c ht (leg_self h)) hz (fun _ hq => h.eqn _ hq.1) nn
    (fun _ hq => ha _ hq.1) p ⟨hp, right_mem_uIcc, mem_univ _⟩).trans (by
      trop [hw.hi _ ht, pos hw ht, nn])

lemma ready (c : d.Climate) (hc : d.Tone χ) (ne : d.tier ≠ .E) :
    Ready d χ d.launch := by
  obtain ⟨w, hw⟩ := c.weight ne
  refine ⟨w, range c hw subset_rfl, ?_⟩
  intro n m h hz M nn b p hp
  have le := improve c hc hw (.of_leg c (c.time hp) h) (hz.unloaded c)
    (fun _ _ => h.src.boat c _) (fun _ hq => h.line _ hq.1) le_rfl (fun _ _ => .zero rfl)
    nn (fun _ hq => b _ hq.1) p ⟨hp, right_mem_uIcc, mem_univ _⟩
  rwa [mul_zero, max_eq_right (by positivity)] at le

/-- In the auxiliary solve we must preserve temporal support.
Apply the zero-data result up to any given point outside. -/
lemma support (c : d.Climate) (hc : d.Tone χ) (ne : d.tier ≠ .E)
    (ha : d.Well a C) (h : d.Rider χ m a) (hz : d.Unloaded m) :
    MovingDomain.Inside d.D d.roof m ∧ (d.tier = .P → EqOn m 0 d.D) := by
  have vanishes {p} (hp : p ∈ d.D) (he : EqOn a 0 (d.through p.1)) : m p = 0 :=
    zero c hc ne (.of_leg c (c.time hp) (leg_self h)) hz (fun _ hq => h.eqn _ hq.1) he
      (show p ∈ d.through p.1 from ⟨hp, right_mem_uIcc, mem_univ _⟩)
  refine ⟨?_, fun he _ hp => vanishes hp ((ha.zero he).mono inter_subset_left)⟩
  intro p hp hn
  refine ⟨h.inside hp hn, ?_, mem_univ _⟩
  by_contra ht
  exact hn (vanishes hp (fun _ hq => (ha.late ne).eq_zero hq.1
    fun hr => c.reached_early ht hq.2.1 hr.2.1))

end Forward

/-!
## Driving through depth (E)

The real estimate with componentwise anchors, and its version
on an external product workspace through pier (`tour`).

We use a source weight r given by a power of the depth R. The
propagated costs in the strap frame include a factor R⁻¹ for the
horizontal and R² for the vertical components. A `Tariff` expresses
that r times this factor will only increase on moving from the
respective anchor to the target.

The contraction norm uses the modified weight k(t) r(t), with k
paying for the depth-normalized frame and its inverse. Through
feedback times it is the *cheap* price; B overpays for two
applications. After the taper we can use the full geometry price.
-/

namespace Mixed

variable [Params] {d : ProbeBudget}

abbrev thin (d : ProbeBudget) (t : 𝓡) := (d.stretch t ^ 2)⁻¹

/-- Source rate `r` and vertical anchor `b` are matched: each
strap-component cost (rate times depth factor) increases from its
anchor to the target. -/
structure Tariff (d : ProbeBudget) (b : 𝓡) (r : 𝓡 → ℝ) : Prop where
  time : ∀ i, base d b i ∈ d.U
  limits : ∀ t ∈ d.U, (d.tier.resolution ^ 2)⁻¹ ≤ r t ∧ r t ≤ d.tier.resolution
  increase : ∀ t ∈ d.U, ∀ i s, s ∈ uIcc (base d b i) t →
    d.flare s i * r s ≤ d.flare t i * r t

variable {r : 𝓡 → ℝ} {b t s : 𝓡}

lemma Tariff.pos (tr : Tariff d b r) (ht : t ∈ d.U) : 0 < r t := by
  trop [tr.limits _ ht]

variable [HarmonicTransfer.FarApart]

lemma backward (c : d.Climate) (ht : t ∈ d.U) (hs : s ∈ uIcc d.done t) :
    d.stretch s ≤ d.stretch t := by
  have su := c.timing.ord.uIcc_subset c.timing.done_mem ht hs
  unfold stretch
  split
  next he =>
    have h := c.depth he
    rcases le_total t d.done with le | le
    · exact h.mono ht su ((uIcc_of_ge le).le hs).1
    · exact (h.mono c.timing.done_mem su ((uIcc_of_le le).le hs).1).trans
        ((h.late _ c.timing.done_days).trans_le (h.lo t ht))
  · exact le_rfl

/-- Three tariffs: thin (any vertical anchor); flat or stretch
(vertical anchor at end of taper). -/
lemma tariff (c : d.Climate) (hb : b ∈ d.U)
    (hr : r = thin d ∨ b = d.done ∧ (r = (fun _ => 1) ∨ r = d.stretch)) :
    Tariff d b r := by
  have time i : base d b i ∈ d.U := by
    unfold base; split; exact hb; exact c.timing.start
  refine ⟨time, fun t ht => ?_, fun t ht i s hs => ?_⟩
  · rcases hr with rfl | ⟨-, rfl | rfl⟩ <;>
      constructor <;> trop [c.stretch_lo ht, c.stretch_hi ht]
  have pt := c.stretch_pos ht
  have ps := c.stretch_pos (c.timing.ord.uIcc_subset (time i) ht hs)
  by_cases e : i = 2
  · subst i
    rw [flare_two, flare_two]
    rcases hr with rfl | ⟨rfl, h⟩
    · trop [pt, ps]
    · rcases h with rfl | rfl <;> trop [pt, ps, backward c ht hs]
  · rw [base, ite_eq_right e] at hs
    rw [flare_h e, flare_h e]
    rcases hr with rfl | ⟨-, rfl | rfl⟩ <;> trop [pt, ps, c.stretch_reach ht hs]

lemma thin_tariff (c : d.Climate) (hb : b ∈ d.U) : Tariff d b (thin d) :=
  tariff c hb (.inl rfl)

/-- Price of the depth-adjusted frame or its inverse, discounted
during feedback. -/
def k (d : ProbeBudget) (t : 𝓡) := if t ≤ d.done then petty else d.tier.G

lemma k_bounds (d : ProbeBudget) (t : 𝓡) : 4 ≤ k d t ∧ k d t ≤ d.tier.G := by
  unfold k
  split
  · exact ⟨four.2, d.tier.petty_hi⟩
  · exact ⟨four.2.trans d.tier.petty_hi, le_rfl⟩

/-- Contraction weight. -/
abbrev weight (d : ProbeBudget) (r : 𝓡 → ℝ) (t : 𝓡) := k d t * r t

lemma Tariff.range (tr : Tariff d b r) {S} (hs : ∀ p ∈ S, p.1 ∈ d.U) :
    Range (weight d r) S := by
  refine ⟨⟨(d.tier.resolution ^ 2)⁻¹, by trop [], fun p hp => ?_⟩,
    ⟨d.tier.G * d.tier.resolution, fun p hp => ?_⟩⟩
  · trop [k_bounds d p.1, four, tr.limits _ (hs p hp)]
  · trop [k_bounds d p.1, four, tr.limits _ (hs p hp)]

/-- Frame estimates and spare smallness for the feedback. -/
def Gear (d : ProbeBudget) (p : ST) (z : 𝓡) :=
  ‖Geo.fb d.Y (d.stretch p.1) p‖ ≤ k d p.1 ∧
  ‖(Geo.fb d.Y (d.stretch p.1) p)⁻¹‖ ≤ k d p.1 ∧
  ‖z‖ * ‖d.B p‖ ≤ (k d p.1 ^ 10)⁻¹

variable {p : ST} {m : Vec} {z : 𝓡}

omit [HarmonicTransfer.FarApart] in
lemma scale_iff (c : d.Climate) (ht : p.1 ∈ d.U) {A : ℝ} (nn : 0 ≤ A) :
    ‖(Geo.fb d.Y (d.stretch p.1) p)ᵀ *ᵥ m p‖ ≤ A ↔
      ∀ i, ‖MovingDomain.oneForm d.Y m p i‖ ≤ d.flare p.1 i * A := by
  rw [pi_norm_le_iff_of_nonneg nn, Geo.fb, Geo.bar, Matrix.transpose_mul,
    ← Matrix.mulVec_mulVec]
  refine forall_congr' fun i => ?_
  rw [← inv_mul_le_iff₀ (c.flare_pos ht i), Geo.scale,
    Matrix.diagonal_transpose, Matrix.mulVec_diagonal, norm_mul]
  have pos := c.stretch_pos ht
  fin_cases i <;> simp [flare, MovingDomain.oneForm, Geo.norm_rod pos]

lemma Gear.out (g : Gear d p z) (c : d.Climate) (ht : p.1 ∈ d.U) (m : Vec) (i) :
    ‖MovingDomain.oneForm d.Y m p i‖ ≤ d.flare p.1 i * (k d p.1 * ‖m p‖) := by
  refine (scale_iff c ht (by trop [k_bounds d p.1, four])).mp ((norm_mulVec_le ..).trans ?_) i
  rw [Matrix.norm_transpose]
  exact mul_le_mul_of_nonneg_right g.1 (norm_nonneg _)

lemma Gear.back (g : Gear d p z) (c : d.Climate) (ht : p.1 ∈ d.U)
    (hd : (MovingDomain.frame d.Y p).det = 1) {A : ℝ} (nn : 0 ≤ A)
    (hb : ∀ i, ‖MovingDomain.oneForm d.Y m p i‖ ≤ d.flare p.1 i * A) : ‖m p‖ ≤ k d p.1 * A := by
  have le := (scale_iff c ht nn).mpr hb
  let F := Geo.fb d.Y (d.stretch p.1) p
  have e : F⁻¹ᵀ *ᵥ (Fᵀ *ᵥ m p) = m p := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ (by simp [F, Geo.fb, hd]), Matrix.transpose_one, Matrix.one_mulVec]
  rw [← e]
  apply (norm_mulVec_le ..).trans
  rw [Matrix.norm_transpose]
  exact mul_le_mul g.2.1 le (norm_nonneg _) (by trop [k_bounds d p.1, four])

variable {C M : ℝ}

/-- Charging the frame on a feedback source (from input paid in
the modified weight), we meet the improved bound for the label
estimate. -/
lemma Gear.feedback (g : Gear d p z) {B} (pos : 0 < B) (nn : 0 ≤ C)
    {v : AsymptoticVector3} (hv : ‖v‖ ≤ k d p.1 * B * M)
    (h : ‖MovingDomain.haul d.Y m p - z • (d.B p *ᵥ v)‖ ≤ B * C) :
    k d p.1 * ‖MovingDomain.haul d.Y m p‖ ≤ B * max (d.tier.G * C) (M / 4) := by
  rw [← sub_add_cancel (MovingDomain.haul d.Y m p) (z • (d.B p *ᵥ v))]
  trop [k_bounds d p.1, four, g.2.2, pos, nn, hv, h, norm_mulVec_le (d.B p) v]

variable {χ : 𝓡 → 𝓡} {x : AsymptoticVector3}

omit [HarmonicTransfer.FarApart] in
lemma Gear.cheap (he : d.tier = .E) (le : t ≤ d.done) (h : d.Fine t x) (hz : ‖z‖ ≤ 1) :
    Gear d (t, x) z := by
  unfold Gear
  rw [stretch_E he, k, ite_eq_left le]
  exact ⟨h.1, h.2.1, (mul_le_of_le_one_left (norm_nonneg _) hz).trans h.2.2⟩

omit [HarmonicTransfer.FarApart] in
lemma Gear.desk (c : d.Climate) (hc : d.Tone χ) (he : d.tier = .E) (hp : (t, x) ∈ d.D) :
    Gear d (t, x) (χ t) := by
  have ht := c.time hp
  by_cases le : t ≤ d.done
  · exact .cheap he le ((c.depth he).cheap t ht le x hp) (hc.loan.bound ht)
  have day := c.ok.day_mem hp
  have j := (c.depth he).tape t ht
  unfold Gear
  rw [stretch_E he, k, ite_eq_right le, hc.zero t ht (not_le.mp le).le, norm_zero, zero_mul]
  exact ⟨j.frame.bound day, j.inv.bound day, by trop []⟩

/-- Cost incurred at component anchors. -/
def Entry (d : ProbeBudget) (b : 𝓡) (r : 𝓡 → ℝ) (m : Vec) (C : ℝ) (x : AsymptoticVector3) :=
  ∀ i, let t := base d b i
    ‖MovingDomain.oneForm d.Y m (t, x) i‖ ≤ d.flare t i * r t * C

omit [HarmonicTransfer.FarApart] in
lemma entry_zero (c : d.Climate) (tr : Tariff d b r) (h : Pin d b 0 m)
    (nn : 0 ≤ C) : ∀ x ∈ d.era, Entry d b r m C x := by
  intro x hx i
  dsimp only
  rw [h x hx, Pi.zero_apply, Pi.zero_apply, norm_zero]
  trop [c.flare_pos (tr.time i) i, tr.pos (tr.time i), nn]

/-- The mixed estimate on one label. Suppose the source (including
feedback), charged for the frame, already meets the improved
bound in the source tariff; at anchors pay the entry costs. Then
we meet the improved bound for the solution at the target in the
modified weight. -/
lemma label (c : d.Climate) (tr : Tariff d b r)
    {S} (g : MovingDomain.Move S d.Y) (hr : RegularOn m S)
    {I : Set 𝓡} (ht : t ∈ I) (span : ∀ i, uIcc (base d b i) t ⊆ I)
    (sub : I ⊆ d.U) (path : ∀ s ∈ I, (s, x) ∈ S)
    (gear : ∀ s ∈ I, Gear d (s, x) (χ s))
    (nn : 0 ≤ C) (ent : Entry d b r m C x)
    (src : ∀ s ∈ I, k d s * ‖MovingDomain.haul d.Y m (s, x)‖ ≤ r s * max (d.tier.G * C) (M / 4)) :
    ‖m (t, x)‖ ≤ weight d r t * max (d.tier.G * C) (M / 4) := by
  let X := max (d.tier.G * C) (M / 4)
  have cx : C ≤ X := (show C ≤ d.tier.G * C by trop [nn, four, d.tier.G_large]).trans
    (le_max_left ..)
  have xn := nn.trans cx
  have tu := sub ht
  change ‖m (t, x)‖ ≤ k d t * r t * X
  rw [mul_assoc]
  refine (gear t ht).back c tu (g.vol _ (path t ht))
    (mul_nonneg (tr.pos tu).le xn) (fun i => ?_)
  rw [← mul_assoc]
  have regs : RegularOn (MovingDomain.oneForm d.Y m) S := g.reg_oneForm hr
  refine MovingDomain.trace_bound g.op.isOpen (regs.apply i) (c.timing.norm_sub tu (tr.time i))
    (fun s hs => path s (span i hs)) ?_ ?_
  · exact (ent i).trans (mul_le_mul (tr.increase t tu i _ left_mem_uIcc)
      cx nn (mul_nonneg (c.flare_pos tu i).le (tr.pos tu).le))
  · intro s hs
    have si := span i hs
    have nh := g.nhds (path s si)
    have ds := g.dot_oneForm_haul (hr.regAt nh) (path s si)
    unfold MovingDomain.dot at ds ⊢
    rw [(regs.regAt nh).cdr.dirDerivWithin_apply, ds]
    apply ((gear s si).out c (sub si) (MovingDomain.haul d.Y m) i).trans
    apply (mul_le_mul_of_nonneg_left (src s si) (c.flare_pos (sub si) i).le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (tr.increase t tu i s hs) xn

variable [NearlyInternal.ColKernelTheory]

/-! ### Standard workspace -/

section Main

variable {a n : Vec}

private lemma improve (c : d.Climate) (hc : d.Tone χ) (he : d.tier = .E) (tr : Tariff d b r)
    (h : Leg d χ a n m)
    (nn : 0 ≤ C) (ent : ∀ x ∈ d.era, Entry d b r m C x)
    (ha : ∀ p ∈ d.D, ‖a p‖ ≤ r p.1 * C)
    (hM : 0 ≤ M) (bound : Bound (weight d r) d.D n M) :
    Bound (weight d r) d.D m (max (d.tier.G * C) (M / 4)) := by
  rintro ⟨t, x⟩ hp
  have ht : t ∈ d.U := c.time hp
  have hx : x ∈ d.era := (c.fiber_era (he ▸ by decide) ht).le hp
  have path (s) (hs : s ∈ d.U) : (s, x) ∈ d.D := c.era_sub hs hx
  refine label c tr c.move (h.out.reg c) ht
    (fun i => c.timing.ord.uIcc_subset (tr.time i) ht) subset_rfl path
    (fun s hs => Gear.desk c hc he (path s hs)) nn (ent x hx) ?_
  intro s hs
  have ps := path s hs
  have gs := Gear.desk c hc he ps
  refine gs.feedback (tr.pos hs) nn
    (c.light_le (h.src.boat c s) (by trop [tr.pos hs, k_bounds d s, four, hM])
      (fun _ hy => bound _ hy) x) ?_
  rw [h.line _ ps, add_sub_cancel_right]
  exact ha _ ps

lemma estimate (c : d.Climate) (hc : d.Tone χ) (he : d.tier = .E)
    (tr : Tariff d b r) (h : d.Rider χ m a)
    (nn : 0 ≤ C) (ent : ∀ x ∈ d.era, Entry d b r m C x)
    (ha : ∀ p ∈ d.D, ‖a p‖ ≤ r p.1 * C) :
    ∀ p ∈ d.D, ‖m p‖ ≤ d.tier.G ^ 4 * (r p.1 * C) := by
  have range : Range (weight d r) d.D := tr.range fun _ => c.time
  have paid := range.pay (C := d.tier.G * C) (by trop [nn]) (range.filed h.filed)
    (fun _ => improve c hc he tr (leg_self h) nn ent ha)
  intro p hp
  have ht := c.time hp
  exact (paid p hp).trans (by trop [tr.pos ht, k_bounds d p.1, d.tier.G_large, nn, four])

lemma ready (c : d.Climate) (hc : d.Tone χ) (he : d.tier = .E)
    (hb : b ∈ d.U) : Ready d χ b := by
  have tr := thin_tariff c hb
  refine ⟨_, tr.range (fun _ => c.time), ?_⟩
  intro n m h hz M nn bound
  have pay := improve c hc he tr h le_rfl (entry_zero c tr hz le_rfl)
    (by simp) nn bound
  rwa [mul_zero, max_eq_right (by positivity)] at pay

end Main

/-! ### Through pier only -/

section Tour

variable {I : Set 𝓡} {Δ D : Set AsymptoticVector3}

omit [Params] [HarmonicTransfer.FarApart] in
private lemma projected {Y f : AsymptoticVector3 → AsymptoticVector3}
    (g : MovingDomain.Place Δ Y) (hs : MovingDomain.Inset Δ D)
    (hr : RegularOn f Δ) (hi : MovingDomain.Inside Δ D f)
    (nn : 0 ≤ M) (h : ∀ y ∈ Δ, ‖f y‖ ≤ M) (x) :
    ‖NearlyInternal.cLeray (MovingDomain.put Δ Y f) x‖ ≤ M := by
  exact NearlyInternal.cLeray_op.contraction (g.regular_put hs hr hi)
    (g.supp_put hs hi) (MovingDomain.put_norm_le nn h) x

lemma tour (c : d.Climate) (he : d.tier = .E) (h : d.Tour I Δ D m C) :
    ∀ x ∈ Δ, ‖MovingDomain.oneForm d.Y m (d.launch, x) 2‖ ≤ d.tier.rate 1 * C := by
  have tr := thin_tariff c c.timing.pier_mem
  let J := Icc d.launch d.pier
  have sub : J ⊆ d.U := c.timing.ord.out c.timing.start c.timing.pier_mem
  have left : d.launch ∈ J := ⟨le_rfl, c.timing.pier⟩
  have anchor i : base d d.pier i ∈ J := by
    unfold base
    split
    · exact ⟨c.timing.pier, le_rfl⟩
    · exact left
  have gear t (ht : t ∈ J) (x) (hx : x ∈ Δ) : Gear d (t, x) 1 :=
    .cheap he (ht.2.trans (c.timing.pier_act.le.trans (d.act_le_start.trans d.start_le_done)))
      (h.cheap t ht x hx) (by simp)
  have entry x (hx : x ∈ Δ) : Entry d d.pier (thin d) m C x := by
    intro i
    dsimp only
    by_cases hi : i = 2
    · subst i
      simp only [base, flare_two, ↓reduceIte]
      trop [c.stretch_pos c.timing.pier_mem, h.price, h.end_bound x hx]
    · rw [base, ite_eq_right hi]
      rw [show MovingDomain.oneForm d.Y m (d.launch, x) i = 0 from h.launch x hx ⟨i, hi⟩, norm_zero]
      trop [c.flare_pos (sub left) i, tr.pos (sub left), h.price]
  have range : Range (weight d (thin d)) (J ×ˢ Δ) :=
    tr.range fun _ hp => sub hp.1
  -- Unknown in the feedback term is the field itself. Absorb.
  have pay : Bound (weight d (thin d)) (J ×ˢ Δ) m (d.tier.G * C) := by
    apply range.pay (by trop [h.price])
    · refine range.compact ((Inset.of_kSet kSet_Icc h.times).prod h.inset) h.reg ?_
      exact fun p hp hn => ⟨hp.1, h.inside p.1 hp.1 hp.2 hn⟩
    rintro M nn bound ⟨t, x⟩ ⟨ht, hx⟩
    refine label c tr h.move h.reg ht
      (fun i => ordConnected_Icc.uIcc_subset (anchor i) ht) sub
      (fun _ hs => ⟨h.times hs, hx⟩) (χ := fun _ => 1) (fun s hs => gear s hs x hx)
      h.price (entry x hx) ?_
    intro s hs
    have e : MovingDomain.fibre (I ×ˢ Δ) s = Δ := ext fun _ => and_iff_right (h.times hs)
    have light := projected (e ▸ h.move.place s) h.inset (e ▸ h.reg.freeze s) (h.inside s hs)
      (mul_nonneg (range.pos (p := (s, x)) ⟨hs, hx⟩).le nn)
      (fun y hy => bound (s, y) ⟨hs, hy⟩) (d.Y (s, x))
    refine (gear s hs x hx).feedback (tr.pos (sub hs)) h.price light ?_
    rw [one_smul]
    exact (h.force s hs x hx).trans (by rw [thin, stretch_E he, ← div_eq_inv_mul])
  intro x hx
  apply ((gear _ left x hx).out c (sub left) m 2).trans
  rw [flare_two]
  have hp := pay (d.launch, x) ⟨left, hx⟩
  ratify he [h.price, four, c.stretch_pos (sub left), k_bounds d d.launch, hp]

end Tour
end Mixed
end PressureFeedback.StressInverse.ProbeBudget.Ride

end

end OAI.MathematicalPhysics.NavierStokes
