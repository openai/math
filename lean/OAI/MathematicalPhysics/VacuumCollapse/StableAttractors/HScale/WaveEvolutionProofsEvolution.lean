module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleInterp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Weight
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Abstract evolution theory

1. Duhamel (`Evolution.duhamel`, `run_sol`)
2. Estimates and persistence under bounded perturbations
   (`Evolution.estimate`, `Perturbation.wellPosed`)
3. Galerkin convergence from uniform bounds at all levels (`Galerkin.wellPosed`)

## Linear evolution and Duhamel's formula

The qualitative abstract framework used in the proof of the wave theorem.
We work on a single compact interval. Homogeneous evolution well-posed at one Sobolev level,
with generator bounded into a lower level, implies a two-sided groupoid of solution operators
and Duhamel for any integrable right hand side.

For Duhamel we use direct differentiation. If
`w(b) = V(b,r) x + ∫ V(b,t) f(t) dt`, then
`w(b) - ∫ f` has derivative `G(a) w(a)` at `b = a` in lower norm. This
follows from homogeneous evolution and the Lipschitz bound on `V(b,t)-id` into
that norm, without any time regularity of `f`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale

set_option autoImplicit false

section
open Set Filter MeasureTheory
open Real (exp)
open scoped Topology FastAdditive

variable {E : Type} [AddCommGroup E] [Module ℂ E] (S : HScale E)

/-- Strongly continuous, uniformly bounded family. -/
structure StrongOps (I : Set ℝ) (s q : ℝ) (G : ℝ → E → E) : Prop where
  bounded : ∃ C, ∀ ⦃t⦄, t ∈ I → S.Op s S q (G t) C
  cont : ∀ ⦃x⦄, S.Has s x → S.ContOn q (fun t => G t x) I

/-- Hypothesis on the generator (e.g. with loss of one derivative). -/
def GoodGen (I : Set ℝ) (s : ℝ) (G : ℝ → E → E) :=
  ∃ q ≤ s, S.StrongOps I s q G

/-- Level-s continuous solution (equation tested coordinatewise). -/
structure Solution (I : Set ℝ) (s : ℝ) (G : ℝ → E → E) (u f : ℝ → E) : Prop where
  cont : S.ContOn s u I
  prim : S.Prim u (fun t => G t (u t) + f t) I

/-- Exponential energy bound for homogeneous solutions, in both time directions. -/
structure Growth (I : Set ℝ) (s : ℝ) (G : ℝ → E → E) (A : ℝ) : Prop where
  pos : 0 < A
  bound : ∀ ⦃u⦄, S.Solution I s G u 0 → ∀ ⦃r⦄, r ∈ I → ∀ ⦃t⦄, t ∈ I →
    S.norm s (u t) ≤ A * exp (A * |t-r|) * S.norm s (u r)

/-- Homogeneous solutions exist and have a growth bound. -/
structure WellPosed (I : Set ℝ) (s : ℝ) (G : ℝ → E → E) : Prop where
  interval : OrdConnected I
  compact : IsCompact I
  gen : S.GoodGen I s G
  solve : ∀ ⦃r⦄, r ∈ I → ∀ ⦃x⦄, S.Has s x → ∃ u, S.Solution I s G u 0 ∧ u r = x
  growth : ∃ A, S.Growth I s G A

/-- A particular solution operator. -/
structure Evolution (I : Set ℝ) (s : ℝ) (G : ℝ → E → E)
    (V : ℝ → ℝ → E → E) : Prop extends S.WellPosed I s G where
  sol : ∀ ⦃r⦄, r ∈ I → ∀ ⦃x⦄, S.Has s x →
    S.Solution I s G (fun t => V t r x) 0
  init : ∀ ⦃r⦄, r ∈ I → ∀ ⦃x⦄, S.Has s x → V r r x = x

def run (V : ℝ → ℝ → E → E) (r : ℝ) (x : E) (f : ℝ → E) (t : ℝ) : E :=
  V t r x + S.intv r t (fun p => V t p (f p))

variable {S} {I : Set ℝ} {s q r t p A C : ℝ} {x y : E}
variable {G : ℝ → E → E} {V : ℝ → ℝ → E → E}
variable {u v f g : ℝ → E}

theorem StrongOps.apply (h : S.StrongOps I s q G) (hc : S.ContOn s u I) :
    S.ContOn q (fun t => G t (u t)) I := by
  obtain ⟨_, hb⟩ := h.bounded
  exact hc.op_apply @hb (@h.cont)

theorem GoodGen.point (h : S.GoodGen I s G) (ht : t ∈ I) :
    ∃ q C, S.Op s S q (G t) C := by
  obtain ⟨_, _, ⟨_, hb⟩, _⟩ := h
  exact ⟨_, _, hb ht⟩

theorem Prim.right (h : S.Prim u f I) (ho : OrdConnected I) (he : EqOn f g I) :
    S.Prim u g I :=
  h.congr ho (fun _ _ => rfl) ((ae_restrict_mem ho.measurableSet).mono fun _ hi => (he hi).symm)

namespace Solution

theorem mono {J : Set ℝ} (h : S.Solution I s G u f) (hle : J ⊆ I) :
    S.Solution J s G u f :=
  ⟨h.cont.mono hle, h.prim.subset hle⟩

theorem lower (h : S.Solution I s G u f) (hle : q ≤ s) :
    S.Solution I q G u f :=
  ⟨h.cont.lower hle, h.prim⟩

theorem congr (h : S.Solution I s G u f) (ho : OrdConnected I) (he : EqOn v u I) :
    S.Solution I s G v f :=
  ⟨h.cont.congr he, h.prim.congr ho he
    ((ae_restrict_mem ho.measurableSet).mono fun t ht =>
      congrArg (fun z => G t z + f t) (he ht))⟩

theorem homogeneous (h : S.Solution I s G u 0) :
    S.Prim u (fun t => G t (u t)) I := by
  simpa only [Pi.zero_apply, add_zero] using h.prim

theorem add (h : S.Solution I s G u f) (k : S.Solution I s G v g)
    (wp : S.WellPosed I s G) :
    S.Solution I s G (u+v) (f+g) := by
  refine ⟨h.cont.add k.cont, (h.prim.add k.prim).right wp.interval ?_⟩
  intro t ht
  obtain ⟨_, _, hp⟩ := wp.gen.point ht
  simp only [Pi.add_apply, hp.add (h.cont.has ht) (k.cont.has ht)]
  exact add_add_add_comm ..

theorem smul (z : ℂ) (h : S.Solution I s G u f) (wp : S.WellPosed I s G) :
    S.Solution I s G (z • u) (z • f) := by
  refine ⟨h.cont.smul continuousOn_const, (h.prim.smul z).right wp.interval ?_⟩
  intro t ht
  obtain ⟨_, _, hp⟩ := wp.gen.point ht
  simp only [Pi.smul_apply, hp.smul z (h.cont.has ht), smul_add]

theorem sub (h : S.Solution I s G u f) (k : S.Solution I s G v g)
    (wp : S.WellPosed I s G) :
    S.Solution I s G (u-v) (f-g) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h.add (k.smul (-1) wp) wp

theorem bar (h : S.Solution I s G u f) (ho : OrdConnected I)
    (hg : ∀ t ∈ I, ∀ x, S.Has s x → S.bar (G t x) = G t (S.bar x)) :
    S.Solution I s G (fun t => S.bar (u t)) (fun t => S.bar (f t)) := by
  refine ⟨h.cont.bar, h.prim.bar.right ho ?_⟩
  intro t ht
  simp only [bar_add, hg t ht _ (h.cont.has ht)]

end Solution

theorem Growth.mono {A'} (g : S.Growth I s G A) (ha : A ≤ A') :
    S.Growth I s G A' := by
  refine ⟨g.pos.trans_le ha, fun u hu r hr t ht => (g.bound hu hr ht).trans ?_⟩
  have := g.pos.trans_le ha
  have := S.norm_nonneg s (u r)
  gcongr

theorem WellPosed.unique (h : S.WellPosed I s G) (hr : r ∈ I)
    (hu : S.Solution I s G u f) (hv : S.Solution I s G v f) (he : u r = v r) :
    EqOn u v I := by
  have hsub := hu.sub hv h
  rw [sub_self] at hsub
  obtain ⟨_, g⟩ := h.growth
  intro t ht
  refine sub_eq_zero.mp (Bd.eq_zero ((hsub.cont.has ht).bd.mono ?_))
  simpa only [Pi.sub_apply, he, sub_self, norm_zero, mul_zero] using g.bound hsub hr ht

theorem WellPosed.evolution (h : S.WellPosed I s G) :
    ∃ V, S.Evolution I s G V := by
  choose! u hu using h.solve
  exact ⟨fun t r x => @u r x t, h, fun _ hr _ hx => (hu hr hx).1, fun _ hr _ hx => (hu hr hx).2⟩

namespace Evolution

variable (h : S.Evolution I s G V)
include h

theorem has (ht : t ∈ I) (hr : r ∈ I) (hx : S.Has s x) : S.Has s (V t r x) :=
  (h.sol hr hx).cont.has ht

theorem eq (hr : r ∈ I) (hu : S.Solution I s G u 0) (he : u r = x) (ht : t ∈ I) :
    u t = V t r x := by
  subst x
  have hx := hu.cont.has hr
  exact h.unique hr hu (h.sol hr hx) (h.init hr hx).symm ht

theorem trans (ht : t ∈ I) (hp : p ∈ I) (hr : r ∈ I) (hx : S.Has s x) :
    V t p (V p r x) = V t r x :=
  (h.eq hp (h.sol hr hx) rfl ht).symm

theorem add (ht : t ∈ I) (hr : r ∈ I) (hx : S.Has s x) (hy : S.Has s y) :
    V t r (x+y) = V t r x + V t r y := by
  have hu := (h.sol hr hx).add (h.sol hr hy) h.toWellPosed
  rw [add_zero] at hu
  exact (h.eq hr hu (congrArg₂ (· + ·) (h.init hr hx) (h.init hr hy)) ht).symm

theorem smul (ht : t ∈ I) (hr : r ∈ I) (hx : S.Has s x) (z : ℂ) :
    V t r (z • x) = z • V t r x := by
  have hu := (h.sol hr hx).smul z h.toWellPosed
  rw [smul_zero] at hu
  exact (h.eq hr hu (congrArg (z • ·) (h.init hr hx)) ht).symm

theorem op_of_bound (ht : t ∈ I) (hr : r ∈ I) (hc : 0 ≤ C)
    (hb : ∀ x, S.Has s x → S.norm s (V t r x) ≤ C * S.norm s x) :
    S.Op s S s (V t r) C := by
  refine ⟨h.add ht hr, fun z _ hx => h.smul ht hr hx z, ?_⟩
  intro x R hx
  exact (h.has ht hr hx.has).bd.mono
    ((hb _ hx.has).trans (mul_le_mul_of_nonneg_left hx.norm_le hc))

theorem op_growth (g : S.Growth I s G A) (ht : t ∈ I) (hr : r ∈ I) :
    S.Op s S s (V t r) (A * exp (A * |t-r|)) :=
  h.op_of_bound ht hr (mul_nonneg g.pos.le (Real.exp_pos _).le) fun x hx => by
    simpa only [h.init hr hx] using g.bound (h.sol hr hx) hr ht

omit h in
private theorem uniform (S : HScale E) (s A : ℝ) (hc : IsCompact I) :
    ∃ C, 0 < C ∧ ∀ {G V}, S.Evolution I s G V → S.Growth I s G A →
      ∀ ⦃t⦄, t ∈ I → ∀ ⦃r⦄, r ∈ I → S.Op s S s (V t r) C := by
  obtain ⟨C, hC⟩ := ((hc.prod hc).image
    (show Continuous (fun z : ℝ × ℝ => A * exp (A * |z.1-z.2|)) by fun_prop)).bddAbove
  exact ⟨max 1 C, lt_max_of_lt_left zero_lt_one, fun e g t ht r hr =>
    (e.op_growth g ht hr).mono ((hC ⟨(t, r), ⟨ht, hr⟩, rfl⟩).trans (le_max_right ..))⟩

theorem bounded : ∃ C, 0 < C ∧ ∀ ⦃t⦄, t ∈ I → ∀ ⦃r⦄, r ∈ I → S.Op s S s (V t r) C := by
  obtain ⟨A, g⟩ := h.growth
  obtain ⟨_, hc, hb⟩ := uniform S s A h.compact
  exact ⟨_, hc, hb h g⟩

theorem op (ht : t ∈ I) (hr : r ∈ I) : ∃ C, S.Op s S s (V t r) C := by
  obtain ⟨_, _, hb⟩ := h.bounded
  exact ⟨_, hb ht hr⟩

theorem joint (hx : S.Has s x) :
    S.ContOn s (fun z : ℝ × ℝ => V z.1 z.2 x) (I ×ˢ I) := by
  obtain ⟨B, _, hb⟩ := h.bounded
  rintro ⟨t, r⟩ ⟨ht, hr⟩
  have hc := (h.sol hr hx).cont
  have hf := (hc.comp continuousOn_fst (fun _ hz => hz.1)) _ (mk_mem_prod ht hr)
  have hg := (hc.comp continuousOn_snd (fun _ hz => hz.2)) _ (mk_mem_prod ht hr)
  have hd := hx.lim_const.sub hg
  change S.Lim _ _ _ (x - V r r x) at hd
  rw [h.init hr hx, sub_self] at hd
  refine hf.of_close (d := fun z => B * S.norm s (x - V z.2 r x)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [← h.trans hz.1 hz.2 hr hx, ← (hb hz.1 hz.2).sub hx (h.has hz.2 hr hx)]
    exact (hb hz.1 hz.2).bd (hx.sub (h.has hz.2 hr hx)).bd
  · simpa only [norm_zero, mul_zero] using hd.norm.const_mul B

theorem back (ht : t ∈ I) : S.StrongOps I s s (V t) := by
  obtain ⟨_, _, hb⟩ := h.bounded
  exact ⟨⟨_, hb ht⟩, fun _ hx =>
    (h.joint hx).comp (continuousOn_const.prodMk continuousOn_id) (fun _ hp => ⟨ht, hp⟩)⟩

end Evolution

theorem StrongOps.intble {J : Set ℝ} (h : S.StrongOps I s q G) (hm : MeasurableSet J)
    (hj : J ⊆ I) (hf : S.Intble s f (volume.restrict J)) :
    S.Intble q (fun p => G p (f p)) (volume.restrict J) := by
  obtain ⟨_, hb⟩ := h.bounded
  exact hf.op_apply ((ae_restrict_mem hm).mono fun _ hp => hb (hj hp))
    (fun _ hx => ((h.cont hx).mono hj).mble hm)

theorem Mass.intv_op (hr : uIcc r t ⊆ I)
    (hb : ∀ p ∈ uIcc r t, S.Op s S q (G p) C)
    (hc : ∀ ⦃x⦄, S.Has s x → S.ContOn q (fun p => G p x) I)
    {R : ℝ} (hf : S.Mass s f (volume.restrict (uIcc r t)) R) :
    S.Bd q (S.intv r t (fun p => G p (f p))) (C * R) :=
  (hf.op_apply (hb _ left_mem_uIcc).nonneg ((ae_restrict_mem measurableSet_uIcc).mono hb)
    (fun _ hx => ((hc hx).mono hr).mble measurableSet_uIcc)).intv_bd

namespace Evolution

variable (h : S.Evolution I s G V)
include h

theorem intble (ht : t ∈ I) (hf : S.Intble s f (volume.restrict I)) :
    S.Intble s (fun p => V t p (f p)) (volume.restrict I) :=
  (h.back ht).intble h.interval.measurableSet Subset.rfl hf

theorem bd_run (hr : r ∈ I) (ht : t ∈ I)
    (hb : ∀ p ∈ uIcc r t, S.Op s S s (V t p) C) {R F : ℝ}
    (hx : S.Bd s x R) (hf : S.Mass s f (volume.restrict (uIcc r t)) F) :
    S.Bd s (S.run V r x f t) (C * (R + F)) := by
  rw [mul_add]
  exact ((hb _ left_mem_uIcc).bd hx).add
    (hf.intv_op (h.interval.uIcc_subset hr ht) hb (h.back ht).cont)

theorem init_run (hr : r ∈ I) (hx : S.Has s x) (f : ℝ → E) :
    S.run V r x f r = x := by
  rw [run, intv_self, add_zero, h.init hr hx]

theorem map_intv (ht : t ∈ I) (hp : p ∈ I) {a b : ℝ} (hj : uIcc a b ⊆ I)
    (hf : S.Intble s f (volume.restrict I)) :
    V t p (S.intv a b (fun z => V p z (f z))) = S.intv a b (fun z => V t z (f z)) := by
  obtain ⟨_, hb⟩ := h.op ht hp
  rw [hb.intv ((h.intble hp hf).subset hj)]
  exact S.intv_congr (((ae_restrict_mem measurableSet_uIcc).and (hf.subset hj).ae).mono
    fun _ hz => h.trans ht hp (hj hz.1) hz.2)

theorem cont_run (hr : r ∈ I) (hx : S.Has s x) (hf : S.Intble s f (volume.restrict I)) :
    S.ContOn s (S.run V r x f) I := by
  have hc := (h.intble hr hf).contOn h.interval hr
  obtain ⟨_, _, hb⟩ := h.bounded
  have hg := hc.op_apply (K := fun t => V t r)
    (fun _ ht => hb ht hr) (fun _ hy => (h.sol hr hy).cont)
  refine ((h.sol hr hx).cont.add hg).congr (fun _ ht => ?_)
  exact congrArg (_ + ·) (h.map_intv ht hr (h.interval.uIcc_subset hr ht) hf).symm

theorem run_trans (hr : r ∈ I) (hp : p ∈ I) (ht : t ∈ I) (hx : S.Has s x)
    (hf : S.Intble s f (volume.restrict I)) :
    S.run V p (S.run V r x f p) f t = S.run V r x f t := by
  have hj := h.interval.uIcc_subset hr hp
  unfold run
  rw [h.add ht hp (h.has hp hr hx) ((h.intble hp hf).subset hj).intv_has,
    h.trans ht hp hr hx, h.map_intv ht hp hj hf,
    (h.intble ht hf).intv_split h.interval hr hp ht, add_assoc]

/-- Propagation is Lipschitz in lower norm. -/
theorem lip (hg : S.StrongOps I s q G) :
    ∃ B, 0 < B ∧ ∀ ⦃t⦄, t ∈ I → ∀ ⦃r⦄, r ∈ I →
      S.Op s S q (fun x => V t r x - x) (|t-r| * B) := by
  obtain ⟨A, ha, hv⟩ := h.bounded
  obtain ⟨C, hc⟩ := hg.bounded
  refine ⟨max 1 C * A, mul_pos (zero_lt_one.trans_le (le_max_left _ _)) ha, ?_⟩
  intro t ht r hr
  constructor
  · intro x y hx hy
    rw [h.add ht hr hx hy, add_sub_add_comm]
  · intro z x hx
    rw [h.smul ht hr hx, smul_sub]
  · intro x R hx
    have hu := h.sol hr hx.has
    have hi := (hg.apply hu.cont).intble (μ := volume) h.compact
    have hj := h.interval.uIcc_subset hr ht
    have he : V t r x = x + _ :=
      (hu.homogeneous.eq hi h.interval hr ht).trans
        (congrArg (· + _) (h.init hr hx.has))
    rw [he, add_sub_cancel_left, mul_assoc, mul_assoc]
    refine ((hi.subset hj).mble.mass_const ?_).intv_bd
    filter_upwards [ae_restrict_mem measurableSet_uIcc] with p hp
    exact (((hc (hj hp)).mono (le_max_right 1 C)).bd ((hv (hj hp) hr).bd hx)).norm_le

end Evolution

theorem Intble.local_mass (hf : S.Intble s f (volume.restrict I))
    (ho : OrdConnected I) (hr : r ∈ I) :
    Tendsto (fun t => S.lOne s f (volume.restrict (uIcc r t))) (𝓝[I] r) (𝓝 0) := by
  have hc := ((hf.int.continuous_primitive r).tendsto r).abs
  simp only [intervalIntegral.integral_same, abs_zero] at hc
  refine (hc.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
  beta_reduce
  rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc,
    abs_of_nonneg (integral_nonneg (fun _ => S.norm_nonneg _ _)),
    Measure.restrict_restrict measurableSet_uIoc,
    inter_eq_self_of_subset_left (uIoc_subset_uIcc.trans (ho.uIcc_subset hr ht))]
  exact integral_Icc_eq_integral_Ioc.symm

theorem Intble.intv_sub_eq (hf : S.Intble s f (volume.restrict (uIcc r t)))
    (hg : S.Intble s g (volume.restrict (uIcc r t))) :
    S.intv r t (fun p => f p - g p) = S.intv r t f - S.intv r t g := by
  rw [eq_sub_iff_add_eq, ← (hf.sub hg).intv_add hg]
  simp only [sub_add_cancel]

namespace Evolution

variable (h : S.Evolution I s G V)
include h

private theorem local_error (hr : r ∈ I) (hf : S.Intble s f (volume.restrict I))
    (j : S.Idx) :
    HasDerivWithinAt
      (fun t => S.read (S.intv r t (fun p => V t p (f p) - f p)) j) 0 I r := by
  obtain ⟨q, hq, hg⟩ := h.gen
  obtain ⟨B, hb, hl⟩ := h.lip hg
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  simp only [intv_self, read_zero, Pi.zero_apply, smul_zero, sub_zero, Real.norm_eq_abs]
  intro c hc
  have he := (hf.local_mass h.interval hr).const_mul (S.w j ^ (-q) * B)
  rw [mul_zero] at he
  filter_upwards [self_mem_nhdsWithin, he.eventually (ge_mem_nhds hc)] with t ht he
  have hj := h.interval.uIcc_subset hr ht
  have ho : ∀ p ∈ uIcc r t, S.Op s S q (fun x => V t p x - x) (|t-r| * B) :=
    fun p hp => (hl ht (hj hp)).mono
      (mul_le_mul_of_nonneg_right (abs_sub_right_of_mem_uIcc hp) hb.le)
  have hm := (hf.subset hj).mass.intv_op hj ho
    (fun _ hx => (((h.back ht).cont hx).sub hx.contOn_const).lower hq)
  refine (hm.coord_le j).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right he (abs_nonneg (t-r)))

private theorem derivative (hr : r ∈ I) (hp : p ∈ I) (hx : S.Has s x)
    (hf : S.Intble s f (volume.restrict I)) (j : S.Idx) :
    HasDerivWithinAt (fun t => S.read (S.run V r x f t - S.intv r t f) j)
      (S.read (G p (S.run V r x f p)) j) I p := by
  let y := S.run V r x f p
  have hy : S.Has s y := (h.cont_run hr hx hf).has hp
  have hs := h.sol hp hy
  obtain ⟨_, _, hg⟩ := h.gen
  have hd := hs.homogeneous.deriv_read (hg.apply hs.cont) h.interval j _ hp
  simp only [h.init hp hy] at hd
  have he := (hd.add (h.local_error hp hf j)).sub_const (S.read (S.intv r p f) j)
  rw [add_zero] at he
  refine he.congr_of_mem (fun t ht => ?_) hp
  have hj := h.interval.uIcc_subset hp ht
  rw [← h.run_trans hr hp ht hx hf, hf.intv_split h.interval hr hp ht]
  change S.read (S.run V p y f t - _) j = _
  simp only [Pi.add_apply]
  rw [run, ((h.intble ht hf).subset hj).intv_sub_eq (hf.subset hj)]
  simp only [read_sub, read_add, Pi.sub_apply, Pi.add_apply]
  abel

theorem run_sol (hr : r ∈ I) (hx : S.Has s x) (hf : S.Intble s f (volume.restrict I)) :
    S.Solution I s G (S.run V r x f) f := by
  have hu := h.cont_run hr hx hf
  obtain ⟨_, _, hg⟩ := h.gen
  have hz := S.prim_of_deriv h.interval (hg.apply hu).read
    (fun j _ hp => h.derivative hr hp hx hf j)
  exact ⟨hu, by simpa only [sub_add_cancel] using hz.add (hf.prim h.interval hr)⟩

theorem duhamel (hr : r ∈ I) (hf : S.Intble s f (volume.restrict I))
    (hu : S.Solution I s G u f) (he : u r = x) :
    EqOn u (S.run V r x f) I := by
  subst x
  have hx := hu.cont.has hr
  exact h.unique hr hu (h.run_sol hr hx hf) (h.init_run hr hx f).symm

end Evolution

/-! ## Comparison of evolutions by Duhamel -/

variable {H : ℝ → E → E} {b B R : ℝ}

/-- Defect forcing. -/
def force (G H : ℝ → E → E) (u : ℝ → E) (t : ℝ) := H t (u t) - G t (u t)

theorem force_iff (G : ℝ → E → E) :
    S.Solution I s H u 0 ↔ S.Solution I s G u (force G H u) := by
  constructor <;> rintro ⟨hc, hp⟩ <;> exact ⟨hc, by simpa [force] using hp⟩

private theorem GoodGen.cont_read (h : S.GoodGen I s G) (hu : S.ContOn s u I) (j : S.Idx) :
    ContinuousOn (fun t => S.read (G t (u t)) j) I := by
  obtain ⟨_, _, hg⟩ := h
  exact (hg.apply hu).read j

/-- If the defect on a trajectory controlled at level b is bounded at some level q,
it is integrable there. -/
theorem WellPosed.defect (h : S.WellPosed I s G) (hle : s ≤ b)
    (hg : S.GoodGen I b H) (hu : S.ContOn b u I)
    (hb : ∀ t ∈ I, S.Bd q (force G H u t) B) :
    S.Intble q (force G H u) (volume.restrict I) := by
  have hm := h.interval.measurableSet
  have hf : S.Mble q (force G H u) (volume.restrict I) := by
    refine ⟨(ae_restrict_mem hm).mono fun _ ht => (hb _ ht).has, fun j => ?_⟩
    simp only [force, read_sub, Pi.sub_apply]
    exact ((hg.cont_read hu j).sub (h.gen.cont_read (hu.lower hle) j)).aemeasurable hm
  exact (hf.mass (integrableOn_const h.compact.measure_lt_top.ne)
    ((ae_restrict_mem hm).mono fun _ ht => (hb _ ht).norm_le)).intble

/-- Compare the H-trajectory with a G-trajectory. This is Duhamel for G at a
common low level s; only after writing the difference as a Duhamel formula
do we estimate at level q. Thus q can even be higher than b, for smoothing
defects. -/
theorem Evolution.compare (h : S.Evolution I s G V) (h' : S.Evolution I q G V)
    (hb : s ≤ b) (hq : s ≤ q) (hg : S.GoodGen I b H)
    (hu : S.Solution I b H u 0) (hd : ∀ p ∈ I, S.Bd q (force G H u p) B)
    (hr : r ∈ I) (ht : t ∈ I)
    (ho : ∀ p ∈ uIcc r t, S.Op q S q (V t p) C)
    (hx : S.Bd q (u r - x) R) :
    S.Bd q (u t - V t r x) (C * (R + |t-r| * B)) := by
  have hv := (force_iff G).mp (hu.lower hb)
  have hf := h.defect hb hg hu.cont hd
  have h₁ := hv.cont.has hr
  have h₂ : S.Has s x := by simpa using h₁.sub (hx.has.lower hq)
  obtain ⟨_, op⟩ := h.op ht hr
  rw [h.duhamel hr (hf.lower hq) hv rfl ht, run, add_sub_right_comm, ← op.sub h₁ h₂]
  have sub := h.interval.uIcc_subset hr ht
  exact h'.bd_run hr ht ho hx ((hf.subset sub).mble.mass_const
    ((ae_restrict_mem measurableSet_uIcc).mono fun _ hp => (hd _ (sub hp)).norm_le))

/-!
## Bounded perturbations

Duhamel/variation of constants and Picard iteration. A single exponentially
weighted estimate gives both convergence (even on long time intervals)
and the needed quantitative bounds.
-/

variable {D L N : ℝ}

/-- Gronwall with a tame forcing profile. -/
theorem Evolution.estimate (h : S.Evolution I s G V)
    (g : S.Growth I s G A) (hb : 0 ≤ B) (hl : A + 4*A*B ≤ L)
    (hr : r ∈ I) (ht : t ∈ I)
    (hu : S.Solution I s G u f) (hx : S.Bd s (u r) R)
    (hf : S.Intble s f (volume.restrict I)) (hn : 0 ≤ N) (hd : 0 ≤ D)
    (he : ∀ p ∈ I, S.norm s (f p) ≤ B * S.norm s (u p) + (N + B*D)*exp (L*|p-r|)) :
    S.Bd s (u t) ((2*A*(R + N*|t-r|) + D/2) * exp (L*|t-r|)) := by
  refine (hu.cont.has ht).bd.mono (Wave.Weight.weighted g.pos.le hb hn hx.nonneg hd hl
    h.interval hr hu.cont.norm (fun _ _ => S.norm_nonneg _ _) hf.int ?_ he t ht)
  intro z hz
  rw [h.duhamel hr hf hu rfl hz]
  refine (((h.op_growth g hz hr).bd hx).add ?_).norm_le
  have sub := h.interval.uIcc_subset hr hz
  have hi := hf.subset sub
  apply Mass.intv_bd
  refine ((h.intble hz hf).subset sub).mble.mass
    (IntegrableOn.continuousOn_mul (by fun_prop) hi.int isCompact_uIcc) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIcc, hi.ae] with p hp hfp
  exact (h.op_growth g hz (sub hp)).norm_le hfp

/-- Contraction principle in weighted sup norm. Transport F to the continuous
map space, dividing out the weight (similar to Cauchy). We also retain
the Picard sequence to verify preservation of closed constraints. -/
private theorem weighted_fix (hc : IsCompact I) (hne : I.Nonempty)
    (F : (ℝ → E) → (ℝ → E))
    (hf : ∀ u, S.ContOn s u I → S.ContOn s (F u) I)
    (w : ℝ → ℝ) (hw : ContinuousOn w I) (pos : ∀ t ∈ I, 0 < w t)
    (hl : ∀ u v, S.ContOn s u I → S.ContOn s v I → ∀ D : ℝ, 0 ≤ D →
      (∀ t ∈ I, S.Bd s (u t - v t) (D * w t)) →
      ∀ t ∈ I, S.Bd s (F u t - F v t) (D / 2 * w t)) :
    ∃ u, S.ContOn s u I ∧ EqOn u (F u) I ∧ ∃ v : ℕ → ℝ → E,
      EqOn (v 0) 0 I ∧ (∀ n, EqOn (v (n+1)) (F (v n)) I) ∧
      (∀ n, S.ContOn s (v n) I) ∧
      ∀ t ∈ I, S.Lim s (fun n => v n t) atTop (u t) := by
  let := isCompact_iff_compactSpace.mp hc
  let X := C(I, S.Space s)
  have := hne.coe_sort
  let p : ℝ → I := Function.invFun (Subtype.val : I → ℝ)
  have hp (t : I) : p t = t := Function.leftInverse_invFun Subtype.val_injective _
  have cp : ContinuousOn p I :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_id.congr fun t => (hp t).symm)
  -- x is the normalized path; u x is the corresponding actual path.
  let read (x : X) (t : ℝ) := w t • x (p t)
  let u (x) t := (read x t).val
  have c (x : X) : S.ContOn s (u x) I :=
    contOn_val_iff.mpr (hw.smul (x.continuous.comp_continuousOn cp))
  let T (x : X) : X :=
    ⟨fun t => (w t)⁻¹ • S.pack s (F (u x) t),
      ((hw.inv₀ fun _ h => (pos _ h).ne').smul (hf _ (c x)).pack).domRestrict⟩
  have eq (x) : EqOn (u (T x)) (F (u x)) I := by
    intro t ht
    unfold u read
    rw [show p t = _ from hp ⟨t, ht⟩]
    change (w t • (w t)⁻¹ • S.pack s _).val = _
    rw [smul_inv_smul₀ (pos _ ht).ne']
    exact ((hf _ (c x)).has ht).pack_val
  have metric (x y : X) {d : ℝ} (hd : 0 ≤ d) :
      dist x y ≤ d ↔ ∀ t ∈ I, S.Bd s (u x t - u y t) (d * w t) := by
    rw [ContinuousMap.dist_le hd, Subtype.forall']
    refine forall_congr' fun t => ?_
    have has := ((c x).has t.2).sub ((c y).has t.2)
    rw [bd_iff, and_iff_right has]
    unfold u
    rw [← Space.dist_def]
    unfold read
    rw [hp, dist_smul₀, Real.norm_of_nonneg (pos _ t.2).le, mul_comm,
      mul_le_mul_iff_left₀ (pos _ t.2)]
  have contract : ContractingWith (1/2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, one_div_mul_eq_div,
      metric _ _ (by positivity)]
    intro t ht
    rw [eq x ht, eq y ht]
    exact hl _ _ (c x) (c y) _ dist_nonneg ((metric _ _ dist_nonneg).mp le_rfl) t ht
  refine ⟨_, c (contract.fixedPoint T), ?_, fun n => u (T^[n] 0), ?_, ?_, fun _ => c _, ?_⟩
  · simpa only [contract.fixedPoint_isFixedPt.eq] using eq (contract.fixedPoint T)
  · intro t _
    exact congrArg Space.val (smul_zero (w t))
  · intro n
    beta_reduce
    rw [Function.iterate_succ_apply']
    exact eq _
  · intro t _
    exact lim_val_iff.mpr (tendsto_const_nhds.smul
      ((contract.tendsto_iterate_fixedPoint 0).eval tendsto_const_nhds))

/-- Bounded perturbation from G (base) to H. -/
structure Perturbation (S : HScale E) (I : Set ℝ) (s : ℝ)
    (G H : ℝ → E → E) (V : ℝ → ℝ → E → E) (B : ℝ) : Prop where
  base : S.Evolution I s G V
  gen : S.GoodGen I s H
  nonneg : 0 ≤ B
  op : ∀ ⦃t⦄, t ∈ I → S.Op s S s (fun x => H t x - G t x) B

namespace Perturbation

variable (h : S.Perturbation I s G H V B)
include h

theorem intble (hu : S.ContOn s u I) :
    S.Intble s (force G H u) (volume.restrict I) := by
  obtain ⟨_, hb⟩ := hu.bounded h.base.compact
  exact h.base.defect le_rfl h.gen hu (fun _ ht => (h.op ht).bd (hb _ ht))

theorem growth (g : S.Growth I s G A) (hl : A + 4*A*B ≤ L) (hl' : 2*A ≤ L) :
    S.Growth I s H L := by
  refine ⟨(mul_pos zero_lt_two g.pos).trans_le hl', fun u hu r hr t ht => ?_⟩
  rw [mul_right_comm]
  have hb := h.base.estimate g h.nonneg hl hr ht ((force_iff G).mp hu)
    (hu.cont.has hr).bd (h.intble hu.cont) le_rfl le_rfl fun _ hp => by
      simpa only [force, mul_zero, add_zero, zero_mul] using (h.op hp).norm_le (hu.cont.has hp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl' (S.norm_nonneg s (u r))) (Real.exp_pos _).le)
  simpa only [zero_mul, add_zero, zero_div] using hb.norm_le

theorem picard (hr : r ∈ I) (hx : S.Has s x) :
    ∃ u, S.Solution I s H u 0 ∧ u r = x ∧ ∃ v : ℕ → ℝ → E,
      EqOn (v 0) 0 I ∧ (∀ n, EqOn (v (n+1)) (S.run V r x (force G H (v n))) I) ∧
      (∀ n, S.ContOn s (v n) I) ∧
      ∀ t ∈ I, S.Lim s (fun n => v n t) atTop (u t) := by
  obtain ⟨A, g⟩ := h.base.growth
  let L := A + 4*A*B
  let F (u : ℝ → E) := S.run V r x (force G H u)
  have hF (u) (hu : S.ContOn s u I) : S.Solution I s G (F u) (force G H u) :=
    h.base.run_sol hr hx (h.intble hu)
  obtain ⟨u, hu, he, hp⟩ := weighted_fix h.base.compact ⟨_, hr⟩ F (fun u hu => (hF u hu).cont)
    (fun t => exp (L*|t-r|)) (by fun_prop) (fun _ _ => Real.exp_pos _) (by
      intro u v hu hv D hd hb t ht
      -- Contract by 1/2: use the e/D parameter of the weighted estimate.
      have sol := (hF u hu).sub (hF v hv) h.base.toWellPosed
      have hz : S.Bd s ((F u - F v) r) 0 := by
        simpa only [F, Pi.sub_apply, h.base.init_run hr hx, sub_self] using S.bd_zero s
      have bound := h.base.estimate g h.nonneg (le_refl L) hr ht sol hz
        ((h.intble hu).sub (h.intble hv)) le_rfl hd fun p hp => by
          apply le_add_of_nonneg_of_le (mul_nonneg h.nonneg (S.norm_nonneg _ _))
          rw [zero_add, mul_assoc, Pi.sub_apply]
          unfold force
          rw [← (h.op hp).sub (hu.has hp) (hv.has hp)]
          exact ((h.op hp).bd (hb p hp)).norm_le
      simpa only [Pi.sub_apply, zero_mul, zero_add, mul_zero] using bound)
  exact ⟨u, (force_iff G).mpr ((hF u hu).congr h.base.interval he),
    (he hr).trans (h.base.init_run hr hx _), hp⟩

theorem wellPosed : S.WellPosed I s H := by
  obtain ⟨_, g⟩ := h.base.growth
  refine ⟨h.base.interval, h.base.compact, h.gen, ?_, _,
    h.growth g (le_max_left ..) (le_max_right ..)⟩
  intro r hr x hx
  obtain ⟨_, hu, he, _⟩ := h.picard hr hx
  exact ⟨_, hu, he⟩

end Perturbation

theorem wellPosed_zero (S : HScale E) (s : ℝ) (ho : OrdConnected I) (hc : IsCompact I) :
    S.WellPosed I s (fun _ _ => 0) := by
  refine ⟨ho, hc, ⟨s, le_rfl, ?_⟩, ?_, 1, zero_lt_one, ?_⟩
  · refine ⟨⟨0, fun _ _ => ?_⟩, fun _ _ => (S.has_zero s).contOn_const⟩
    exact ⟨fun _ _ => (add_zero _).symm, fun _ _ _ => (smul_zero _).symm,
      fun _ => by simpa only [zero_mul] using S.bd_zero s⟩
  · intro r hr x hx
    refine ⟨fun _ => x, ⟨hx.contOn_const, ?_⟩, rfl⟩
    simp only [Pi.zero_apply, add_zero]
    exact S.prim_const x I
  · intro u hu r hr t ht
    have e : u t = u r := by
      refine S.read_injective (funext fun j => ?_)
      simpa only [read_zero, Pi.zero_apply, intervalIntegral.integral_zero, add_zero]
        using (hu.homogeneous j r hr t ht).2
    rw [e, one_mul, one_mul]
    exact le_mul_of_one_le_left (S.norm_nonneg ..) (Real.one_le_exp (abs_nonneg _))

theorem StrongOps.wellPosed (h : S.StrongOps I s s G)
    (ho : OrdConnected I) (hc : IsCompact I) : S.WellPosed I s G := by
  obtain ⟨C, hb⟩ := h.bounded
  obtain ⟨_, hv⟩ := (S.wellPosed_zero s ho hc).evolution
  refine Perturbation.wellPosed
    ⟨hv, ⟨s, le_rfl, h⟩, le_max_left 0 C, fun _ ht => ?_⟩
  simpa only [sub_zero] using (hb ht).mono (le_max_right 0 _)

end

/-!
## Galerkin approximation in Sobolev scales

Suppose G is approximated by generators Hₙ **bounded** in each space,
with convergence losing two derivatives. If energy (solution) bounds at every level
are uniform in n, then G is well-posed at every level.

Proof by Duhamel:
* the low norm of solution differences controlled by the high norm at one
  approximant (for the second approximant the low norm evolution bound suffices);
* applying this with high norm datum approximating a given low norm datum
  shows convergence of approximant solutions for the latter;
* pass the equation to the limit by dominated convergence;
* any other solution must agree with this strong limit, by comparison at
  two levels below. Thus the evolution inherits uniform growth bounds.
-/

open Set Filter MeasureTheory
open scoped Topology FastAdditive

variable {E : Type} [AddCommGroup E] [Module ℂ E]

structure Galerkin (S : HScale E) (I : Set ℝ)
    (G : ℝ → E → E) (H : ℕ → ℝ → E → E) : Prop where
  interval : OrdConnected I
  compact : IsCompact I
  gen (s : ℝ) : S.StrongOps I s (s-2) G
  regular (s : ℝ) (n : ℕ) : S.StrongOps I s s (H n)
  close (s : ℝ) : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ n t, t ∈ I → ∀ ⦃x R⦄, S.Bd s x R → S.Bd (s-2) (H n t x - G t x) (e n * R)
  energy (s : ℝ) : ∃ A, ∀ n, S.Growth I s (H n) A

variable {S : HScale E} {I : Set ℝ} {G : ℝ → E → E}
variable {H : ℕ → ℝ → E → E} {s C A B r : ℝ} {u : ℝ → E} {x : E}

private theorem uniform_limit {v : ℕ → ℝ → E} (hv : ∀ n, S.ContOn s (v n) I)
    (hc : ∀ ε > 0, ∃ a : ℝ → E, ∀ᶠ n in atTop, ∀ t ∈ I, S.Bd s (a t - v n t) ε) :
    ∃ u, S.ContOn s u I ∧ ∀ t ∈ I, S.Lim s (fun n => v n t) atTop (u t) := by
  have h : UniformCauchySeqOn (fun n t => S.pack s (v n t)) atTop I := by
    refine Metric.uniformCauchySeqOn_iff.mpr (fun ε hε => ?_)
    obtain ⟨a, ha⟩ := hc (ε/3) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ha
    refine ⟨N, fun n hn m hm t ht => ?_⟩
    rw [Space.dist_def, ((hv n).has ht).pack_val, ((hv m).has ht).pack_val,
      show v n t - v m t = (a t - v m t) - (a t - v n t) by abel]
    exact ((hN m hm t ht).sub (hN n hn t ht)).norm_le.trans_lt (by linarith only [hε])
  choose! b hb using fun t (ht : t ∈ I) => cauchySeq_tendsto_of_complete (h.cauchySeq ht)
  exact ⟨_, contOn_val_iff.mpr ((h.tendstoUniformlyOn_of_tendsto hb).continuousOn
    (Frequently.of_forall fun n => (hv n).pack)), fun t ht =>
    (lim_val_iff.mpr (hb t ht)).congr (Eventually.of_forall fun n => ((hv n).has ht).pack_val)⟩

namespace Galerkin

variable (h : S.Galerkin I G H)
include h

private theorem evolutions (s : ℝ) :
    ∃ (W : ℕ → ℝ → ℝ → E → E) (C : ℝ), 0 < C ∧ (∀ n, S.Evolution I s (H n) (W n)) ∧
      ∀ n, ∀ ⦃t⦄, t ∈ I → ∀ ⦃r⦄, r ∈ I → S.Op s S s (W n t r) C := by
  choose W hW using fun n => ((h.regular s n).wellPosed h.interval h.compact).evolution
  obtain ⟨A, g⟩ := h.energy s
  obtain ⟨_, hp, hc⟩ := Evolution.uniform S s A h.compact
  exact ⟨W, _, hp, hW, fun n => hc (hW n) (g n)⟩

private theorem good (s : ℝ) : S.GoodGen I s G :=
  ⟨_, sub_le_self _ zero_le_two, h.gen s⟩

private theorem converges {W : ℕ → ℝ → ℝ → E → E} (hr : r ∈ I) (hx : S.Has s x)
    (hpos : 0 < C) (hw : ∀ n, S.Evolution I s (H n) (W n))
    (hc : ∀ n, ∀ ⦃t⦄, t ∈ I → ∀ ⦃p⦄, p ∈ I → S.Op s S s (W n t p) C) :
    ∃ u, S.ContOn s u I ∧ ∀ t ∈ I, S.Lim s (fun n => W n t r x) atTop (u t) := by
  apply uniform_limit (fun n => ((hw n).sol hr hx).cont)
  intro ε hε
  -- Approximate x by y two levels smoother, so paying C*d leaves slack.
  obtain ⟨y, hd, hf⟩ := Metric.dense_iff.mp (S.dense_fast s)
    ⟨x, hx⟩ (ε/C) (div_pos hε hpos)
  let d := S.norm s (y.val - x)
  have hd' : C*d < ε := by
    rw [mul_comm, ← lt_div_iff₀ hpos]
    simpa only [Metric.mem_ball, Space.dist_def] using hd
  have hy : S.Has (s+2) y.val := hf _
  obtain ⟨T, hT⟩ := (h.compact.image
    (show Continuous (fun t => |t-r|) by fun_prop)).bddAbove
  obtain ⟨e, hl, he⟩ := h.close (s+2)
  rw [add_sub_cancel_right] at he
  obtain ⟨V, A, _, hv, hb⟩ := h.evolutions (s+2)
  let B := A * S.norm (s+2) y.val
  -- Choose one late higher-level solution from y as center.
  have hk : Tendsto (fun z => C * (d + T * (e z.1 * B + e z.2 * B)))
      (atTop ×ˢ atTop) (𝓝 (C*d)) := by
    have h' := hl.mul_const B
    simpa only [Function.comp_apply, zero_mul, mul_zero, add_zero] using
      ((((h'.comp tendsto_fst).add (h'.comp tendsto_snd)).const_mul T).const_add d).const_mul C
  obtain ⟨m, hm⟩ := (hk.eventually (ge_mem_nhds hd')).curry.exists
  let a p := V m p r y.val
  refine ⟨a, hm.mono (fun n hn t ht => ?_)⟩
  have hf : ∀ p ∈ I, S.Bd s (force (H n) (H m) a p) (e m * B + e n * B) := by
    intro p hp
    have hab : S.Bd (s+2) (a p) B := (hb m hp hr).bd hy.bd
    simpa only [force, sub_sub_sub_cancel_right] using
      (he m p hp hab).sub (he n p hp hab)
  refine ((hw n).compare (hw n) (le_add_of_nonneg_right zero_le_two) le_rfl (hv m).gen
    ((hv m).sol hr hy) hf hr ht (fun _ hp => hc n ht (h.interval.uIcc_subset hr ht hp))
    (R := d) ?_).mono ?_
  · rw [(hv m).init hr hy]
    exact (y.property.sub hx).bd
  · exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_right (hT ⟨t, ht, rfl⟩) (hf t ht).nonneg) _) hpos.le) hn

private theorem sol_limit {v : ℕ → ℝ → E}
    (hv : ∀ n, S.Solution I s (H n) (v n) 0)
    (hb : ∀ n t, t ∈ I → S.Bd s (v n t) B)
    (hu : S.ContOn s u I) (hl : ∀ t ∈ I, S.Lim s (fun n => v n t) atTop (u t)) :
    S.Solution I s G u 0 := by
  obtain ⟨e, hl', he⟩ := h.close s
  obtain ⟨A, op⟩ := (h.gen s).bounded
  have heB : Tendsto (fun n => e n * B) atTop (𝓝 0) := by simpa using hl'.mul_const B
  have hg (t) (ht : t ∈ I) :
      S.Lim (s-2) (fun n => H n t (v n t)) atTop (G t (u t)) :=
    ((op ht).lim (hl t ht)).of_close (Eventually.of_forall fun n => he n t ht (hb n t ht)) heB
  refine ⟨hu, ?_⟩
  simp only [Pi.zero_apply, add_zero]
  intro j r hr t ht
  have hj := h.interval.uIcc_subset hr ht
  refine ⟨((((h.gen s).apply hu).read j).mono hj).intervalIntegrable, ?_⟩
  have hdt : Tendsto (fun n => ∫ p in r..t, S.read (H n p (v n p)) j)
      atTop (𝓝 (∫ p in r..t, S.read (G p (u p)) j)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => S.w j ^ (-(s-2)) * (1 + A*B)) ?_ ?_ intervalIntegrable_const
      (Eventually.of_forall fun p hp => (hg p (hj (uIoc_subset_uIcc hp))).read j)
    · refine Eventually.of_forall fun n => ?_
      exact (intervalIntegrable_iff.mp ((hv n).homogeneous j r hr t ht).1).1
    · filter_upwards [heB.eventually (ge_mem_nhds zero_lt_one)] with n hn
      refine Eventually.of_forall fun p hp => ?_
      have hp' := hj (uIoc_subset_uIcc hp)
      have hb' := hb n p hp'
      simpa only [sub_add_cancel] using
        (((he n p hp' hb').mono hn).add ((op hp').bd hb')).coord_le j
  exact tendsto_nhds_unique ((hl t ht).read j)
    ((((hl r hr).read j).add hdt).congr
      (fun n => ((hv n).homogeneous j r hr t ht).2.symm))

/-- Any solution must be the same limit: compare at two levels below,
where generator defects are small. -/
private theorem is_limit (hu : S.Solution I s G u 0) (hr : r ∈ I)
    (v : ℕ → ℝ → E) (hv : ∀ n, S.Solution I s (H n) (v n) 0)
    (hi : ∀ n, v n r = u r) (t : ℝ) (ht : t ∈ I) :
    S.Lim (s-2) (fun n => v n t) atTop (u t) := by
  obtain ⟨_, C, _, hw, hc⟩ := h.evolutions (s-2)
  obtain ⟨B, hb⟩ := hu.cont.bounded h.compact
  obtain ⟨e, he, hd⟩ := h.close s
  have lo := sub_le_self s zero_le_two
  refine ((hu.cont.has ht).lower lo).lim_const.of_close (d := fun n => C*(|t-r| * (e n*B))) ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    have err (p) (hp : p ∈ I) : S.Bd (s-2) (force (H n) G u p) (e n * B) := by
      simpa only [neg_sub, force] using (hd n p hp (hb p hp)).neg
    have hz : S.Bd (s-2) (u r - u r) 0 := by rw [sub_self]; exact S.bd_zero _
    rw [(hw n).eq hr ((hv n).lower lo) (hi n) ht]
    simpa only [zero_add, neg_sub] using
      ((hw n).compare (hw n) lo le_rfl (h.good s) hu err hr ht
        (fun _ hp => hc n ht (h.interval.uIcc_subset hr ht hp)) hz).neg
  · simpa using ((he.mul_const B).const_mul |t-r|).const_mul C

theorem growth (g : ∀ n, S.Growth I s (H n) A) : S.Growth I s G A := by
  refine ⟨(g 0).pos, fun u hu r hr t ht => ?_⟩
  obtain ⟨_, _, hp, hw, hc⟩ := h.evolutions s
  have hx := hu.cont.has hr
  obtain ⟨_, _, hl⟩ := h.converges hr hx hp hw hc
  have hv n := (hw n).sol hr hx
  have hi n := (hw n).init hr hx
  rw [← (hl t ht).unique (h.is_limit hu hr _ hv hi t ht)]
  exact le_of_tendsto (hl t ht).norm (Eventually.of_forall fun n => by
    simpa only [hi n] using (g n).bound (hv n) hr ht)

theorem wellPosed (s : ℝ) : S.WellPosed I s G := by
  obtain ⟨_, g⟩ := h.energy s
  refine ⟨h.interval, h.compact, h.good s, ?_, _, h.growth g⟩
  intro r hr x hx
  obtain ⟨_, _, hp, hw, hc⟩ := h.evolutions s
  obtain ⟨u, hu, hl⟩ := h.converges hr hx hp hw hc
  refine ⟨_, h.sol_limit (fun n => (hw n).sol hr hx) (fun n _ ht => (hc n ht hr).bd hx.bd) hu hl,
    (hl r hr).unique (hx.lim_const.congr ?_)⟩
  exact Eventually.of_forall fun n => ((hw n).init hr hx).symm

end Galerkin

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale
