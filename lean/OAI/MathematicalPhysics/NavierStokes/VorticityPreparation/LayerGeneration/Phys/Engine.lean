module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.CoarseNormsAndExternalFields
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Tame
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Viscous
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.PurifyLaw

/-!
# Physical engine: feeding the chamber

Our two uses of the viscous chamber start with given impulse,
whose curl is the initial vorticity. There's one chamber through
purification (even with many strokes). Then one chamber after, reset
with the assembled impulses from purification, covering all Fast
and Unwind. Complex chambers used to do chord estimates.

* `Feed.Good`, `Feed.Open`: classical continuation and coarse high bounds.
* `Gale`: keep a stack of three impulses through many strokes, with
  total curl the chamber vorticity.
* `Gale.Stroke`: close the bootstrap, using the bleaching law.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff FastVector FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys
open Chamber

variable {K : Type} [RCLike K] {n i : ℕ}

section
variable {p : TierBudgets} {L a b : ℝ} {ν : K}

/-! ## High estimates -/

/-- Tame engine, for crude high estimates from sup estimates. -/
structure Baking (p : TierBudgets) (K : Type) [RCLike K] (n i : ℕ) : Prop where
  order : 2 ≤ n
  static : TameStatic K n (p.tierBudget i)
  vorts : TameTr (lieTwo (𝕜 := K)) n (p.tierBudget i)
  impulse : TameTr (lieOne (𝕜 := K)) n (p.tierBudget i)
  passive : TameTr (advect (𝕜 := K) (E := K) (d := 3)) n (p.tierBudget i)
  pay : p.tierBudget i ^ (10000 * (n + 1)) * p.tierBudget i ≤ p.tierBudget (i + 1)

/-- Available at every tier, and up to the indicated order. -/
def Oven (p : TierBudgets) (K : Type) [RCLike K] (n : ℕ) : Prop :=
  ∀ m, 2 ≤ m → m ≤ n → ∀ i, Baking p K m i

lemma Oven.eventually [TameTheory] (K : Type) [RCLike K] (n : ℕ) :
    ∀ᶠ p in funded, Oven p K n := by
  have h : ∀ᶠ p in funded, ∀ m ∈ Icc 2 n, ∀ i, Baking p K m i := by
    refine (eventually_all_finite (finite_Icc ..)).mpr fun m hm => ?_
    have hk : 1 ≤ m := (by decide : 1 ≤ 2).trans hm.1
    obtain ⟨b, hb⟩ := eventually_atTop.mp <|
      (TameTheory.static K hk).and <|
      (TameTheory.tr (𝕜 := K) .lieTwo hk).and <|
      (TameTheory.tr (𝕜 := K) .lieOne hk).and
      (TameTheory.tr (𝕜 := K) (E := K) .advect hk)
    filter_upwards [pennies b, steep ((10000 * (m + 1) + 1 : ℕ) : ℝ)] with p hp hs i
    obtain ⟨ha, hv, hj, hk⟩ := hb _ (hp.trans (cashMono p (Nat.zero_le i)))
    refine ⟨hm.1, ha, hv, hj, hk, ?_⟩
    simpa only [Real.rpow_natCast, pow_succ] using hs i (i + 1) (by omega)
  exact h.mono fun _ hh m hlo hhi => hh m ⟨hlo, hhi⟩

/-- Viscosity in range. -/
def Wet (p : TierBudgets) (v : K) : Prop :=
  ‖v - (↑(p.V⁻¹ ^ 2 : ℝ) : K)‖ ≤ p.V⁻¹ ^ 2 / p.tierBudget 159000

lemma Wet.near (h : Wet p ν) {I} : Near (fun _ => ν) I (p.V⁻¹ ^ 2) (1 / 2) where
  cont _ _ := continuousWithinAt_const
  pos := by payfund []
  nonneg := by positivity
  small := le_rfl
  close _ _ := le_trans h (by payfund [])

lemma Wet.lower (h : Wet p ν) : p.V⁻¹ ^ 2 / 2 ≤ RCLike.re ν :=
  h.near.lower 0 (mem_univ _)

lemma Wet.upper (h : Wet p ν) : ‖ν‖ ≤ 2 * p.V⁻¹ ^ 2 :=
  h.near.upper 0 (mem_univ _)

lemma Wet.visc (h : Wet p ν) {I} : Visc (fun _ => ν) I := h.near.visc

lemma Wet.vac (h : Wet p ν) (hi : 251000 ≤ i) :
    (p.tierBudget i)⁻¹ ≤ RCLike.re ν := by payfund [h.lower, cashMono p hi]

/-- Supremum bound. -/
def Sup {E : Type} [Norm E] (I : Set ℝ) (u : ℝ → R3 → E) (A : ℝ) : Prop :=
  ∀ t ∈ I, ∀ x, ‖u t x‖ ≤ A

/-- Linear passenger priced in the next tier. -/
lemma bake {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace K E]
    {v : VF K} {u F : ℝ → R3 → E}
    {B : (R3 → V 3 K) → (R3 → E) → R3 → E}
    (h : Baking p K n i) (hb : TameTr B n (p.tierBudget i)) (hi : 251000 ≤ i)
    (hw : Wet p ν)
    (hv : Band false L (Icc a b) n v (p.tierBudget i))
    (hF : Band false L (Icc a b) n F (p.tierBudget i))
    (hu : CxPer n L u (Icc a b)) (he : TransportEquation B (fun _ => ν) v F u (Icc a b))
    (ha : bcNorm n (u a) ≤ p.tierBudget i) (hs : Sup (Icc a b) u (p.tierBudget i)) :
    Band true L (Icc a b) n u (p.tierBudget (i + 1)) := by
  have hf := hF.down (n - 1)
  have r : 1 ≤ p.tierBudget i := by pay []
  have r4 : p.tierBudget i ≤ p.tierBudget i ^ 4 := by pay []
  have gain := hb.gain r hv.pos hw.visc (fun _ _ => hw.vac hi)
    hv.reg hf.reg hu (hu.of_le (by exact_mod_cast h.order)) he
    (fun _ ht x => (hv.sup ht x).trans r4)
    (fun t ht x => (hs t ht x).trans r4)
    (fun _ ht => hf.bc ht)
    (fun t ht => by
      have h0 : 0 ≤ bcNorm n (u t) := jetSupNorm_nonneg ..
      pay [hv.bc ht, h0])
  exact Band.ofBc hv.clip isCompact_Icc hu fun t ht => (gain.through ha t ht).1.trans h.pay

namespace Feed
/-! ## The chamber -/

variable (s : Feed K L a)

/-- Inputs satisfactory. -/
structure Good (p : TierBudgets) (n : ℕ) (b C : ℝ) : Prop where
  le : a ≤ b
  order : 6 ≤ n
  wet : Wet p s.ν
  seed : Band true L univ (n + 1) (fun _ => s.seed) C
  air : Band false L (Icc a b) n s.q C
  div : ∀ t ∈ Icc a b, coordDivergence (s.q t) = 0

/-- Chamber is classical through `b`. -/
structure Open (p : TierBudgets) (n : ℕ) (b C : ℝ) : Prop extends s.Good p n b C where
  runs : s.Runs n b

variable {s} {C t : ℝ}

namespace Good

variable (h : s.Good p n b C)
include h

lemma mono (ht : t ∈ Icc a b) : s.Good p n t C :=
  have hs : Icc a t ⊆ _ := Icc_subset_Icc_right ht.2
  { h with le := ht.1, air := h.air.mono hs, div := fun _ hu => h.div _ (hs hu) }

lemma pos : 0 < L := h.air.pos
lemma clip : Clip L n := h.air.clip
lemma visc : Visc s.νt (Icc a b) := h.wet.visc

lemma initField :
    Band true L univ n (fun _ => curl s.seed) (L ^ 2 * C) :=
  h.seed.curl

/-- Continued as long as we can bound vorticity values. -/
lemma run [ViscousTheory] {B : ℝ}
    (hbound : ∀ t ∈ Ico a b, s.Open p n t C → ∀ x, ‖s.w t x‖ ≤ B) :
    s.Open p n b C := by
  have := h.order
  refine ⟨h, regular_of_bound (by ordfee) (by per_order) h.pos h.le
    h.visc h.air.reg .zero (h.initField.slice (mem_univ a)) B ?_⟩
  exact fun t ht hr => hbound _ ht ⟨h.mono (Ico_subset_Icc_self ht), hr⟩

end Good

namespace Open

variable (h : s.Open p n b C)
include h

lemma mono (ht : t ∈ Icc a b) : s.Open p n t C :=
  ⟨h.toGood.mono ht, h.runs.mono ht.2⟩

lemma regw : CxPer n L s.w (Icc a b) := h.runs.cx
lemma vorts : VorticityEquation s.νt s.v 0 s.w (Icc a b) := h.runs.eqn

variable [KernelTheory]

lemma regv : CxRPer n L s.v (Icc a b) :=
  h.air.reg.induced_of_cxPer h.regw h.pos isCompact_Icc

lemma divv (t) (ht : t ∈ Icc a b) : coordDivergence (s.v t) = 0 := by
  have := h.order
  have u : (1 : ℕ∞ω) ≤ n := by ordfee
  have w := (h.regw.slice t ht).of_le u
  have dv := ((h.air.slice ht).of_le u).smooth.differentiable one_ne_zero
  have db := (w.biotSavart h.pos).smooth.differentiable one_ne_zero
  change coordDivergence (s.q t + biotSavart L (s.w t)) = _
  funext x
  rw [coordDivergence_op.add_pi (dv x) (db x), h.div t ht,
    coordDivergence_biotSavart w.smooth (.inl h.pos)]
  simp

/-- High estimate for this nonlinear chamber. -/
lemma high (hh : Baking p K n i) (hi : 251000 ≤ i)
    (hL : L ≤ p.tierBudget i) (hc : C ≤ p.tierBudget i) (hc' : L ^ 2 * C ≤ p.tierBudget i)
    (hs : Sup (Icc a b) s.w (p.tierBudget i)) :
    Band true L (Icc a b) n s.w (p.tierBudget (i + 1)) ∧
      Band false L (Icc a b) n s.v (p.tierBudget (i + 1)) := by
  have q := h.air.weaken hc
  have low : Sup (Icc a b) s.v (p.tierBudget i ^ 4) := fun t ht =>
    hh.static.sup h.pos hL (q.sup ht) (hs t ht)
  have r : 1 ≤ p.tierBudget i := by pay []
  have f : Band false L (Icc a b) (n - 1) (0 : VF K) 0 := Band.zero (h.clip.down (by omega))
  have g := hh.vorts.gain r h.pos h.visc (fun _ _ => h.wet.vac hi)
    h.regv f.reg h.regw (h.regw.of_le (by exact_mod_cast hh.order)) h.vorts low
    (fun t ht x => (hs t ht x).trans (by pay [])) (fun _ ht => (f.bc ht).trans (by pay []))
    (fun t ht => hh.static.induced r h.pos rfl (q.slice ht) (h.regw.slice t ht)
      (q.bc ht) (low t ht))
  have sharp := g.through (by rw [s.init]; exact (h.initField.bc (mem_univ a)).trans hc')
  refine ⟨Band.ofBc h.clip isCompact_Icc h.regw fun t ht => (sharp t ht).1.trans hh.pay,
    h.clip, h.regv, by simp, fun {t} ht => ?_⟩
  exact ((h.regv.slice t ht).bc h.pos).bound.weaken ((sharp t ht).2.trans hh.pay)

end Open
end Feed

/-! ## Two ways of growing a cargo -/

variable {v w : VF K} {f : R3 → V 3 K}

/-- Evolve by Lie transport. -/
def lieCargo (L : ℝ) (ν : K) (v : VF K) (a : ℝ) (f : R3 → V 3 K) : Cargo K :=
  let m := impulse L (fun _ => ν) v 0 a f
  ⟨m, fun t => curl (m t)⟩

/-- Reconstruct impulse from known vorticity by Cartan transport. -/
def cartCargo (L : ℝ) (ν : K) (v w : VF K) (a : ℝ) (f : R3 → V 3 K) : Cargo K :=
  let u := biotSavart L ∘ w
  ⟨impulse L (fun _ => ν) (v - u) (fun t x => cross (u t x) (w t x)) a f, w⟩

lemma lie_init : (lieCargo L ν v a f).m a = f := impulse_initial
lemma cart_init : (cartCargo L ν v w a f).m a = f := impulse_initial

variable [ViscousTheory]

/-- Evolve the impulse by Lie transport; curl is transported vorticity. -/
lemma lieCargo_good (hk : 3 ≤ n)
    (hL : 0 < L) (hab : a ≤ b) (hν : Visc (fun _ => ν) (Icc a b))
    (hv : CxRPer n L v (Icc a b)) (hf : SpatiallyPeriodic n L f) :
    let c := lieCargo L ν v a f
    CxPer n L c.m (Icc a b) ∧ c.Reg (n - 1) L (Icc a b) ∧ c.Lie ν v (Icc a b) := by
  obtain ⟨hm, he⟩ := solve_impulse (by ordfee) (by per_order) hL hab hν hv .zero hf
  refine ⟨hm, ⟨hm.of_le (by ordfee), hm.lin hL .curl (by ordfee), fun _ _ => rfl⟩, he, ?_⟩
  exact (Impulses.curl hL (.const ν) (hv.of_le (by ordfee)) .zero
    (hm.of_le (by ordfee)) he).congr_F (fun _ _ => curl_op.zero.symm)

lemma lieCargo_zero (hL : 0 < L) (hab : a ≤ b)
    (hν : Visc (fun _ => ν) (Icc a b))
    (hv : CxRPer 2 L v (Icc a b)) {t} (ht : t ∈ Icc a b) :
    (lieCargo L ν v a 0).m t = 0 ∧ (lieCargo L ν v a 0).w t = 0 := by
  have he : (lieCargo L ν v a 0).m t = 0 :=
    (eq_impulse hL hab hν hv .zero .zero (TransportEquation.zero .lieOne) rfl ht).symm
  exact ⟨he, (congrArg curl he).trans curl_op.zero⟩

/-- Cartan transport, taking this cargo's own velocity out of
the advective part and adding the corresponding cross product forcing. -/
lemma cartCargo_good [KernelTheory] (hn : 3 ≤ n)
    (hL : 0 < L) (hab : a ≤ b)
    (hν : Visc (fun _ => ν) (Icc a b))
    (hv : CxRPer n L v (Icc a b)) (hw : CxPer n L w (Icc a b))
    (he : VorticityEquation (fun _ => ν) v 0 w (Icc a b))
    (hf : SpatiallyPeriodic n L f) (hi : w a = curl f) :
    let c := cartCargo L ν v w a f
    c.Reg n L (Icc a b) ∧ c.Cartan ν v L (Icc a b) := by
  let c := cartCargo L ν v w a f
  let u := biotSavart L ∘ w
  let S := fun t x => cross (u t x) (w t x)
  have hw' := hw.cxRPer hL isCompact_Icc
  have hu : CxRPer n L u (Icc a b) := hw'.biotSavart hL
  have hS : CxRPer n L S (Icc a b) := hu.bil0 hw' hL .cross
  have d : CxRPer n L (v - u) (Icc a b) := hv.sub hu hL
  obtain ⟨hm, hc⟩ := solve_impulse (by ordfee) (by per_order) hL hab hν d hS hf
  change CxPer n L c.m _ at hm
  refine ⟨⟨hm, hw, ?_⟩, hc, he⟩
  have k : (2 : ℕ∞ω) ≤ n := by ordfee
  have j : (1 : ℕ∞ω) ≤ n := by ordfee
  -- Curl recovery: divergence-free `w` also solves the curled equation.
  have hd : ∀ t ∈ Icc a b, coordDivergence (w t) = 0 := by
    refine (preserve hL hab hν (hv.of_le k) .zero (hw.of_le k) he ?_
      (fun _ _ => coordDivergence_op.zero)).1
    rw [hi]; exact funext fun _ => coordDivergence_curl (hf.of_le k).smooth.contDiffAt
  have other : VorticityEquation (fun _ => ν) (v - u) (fun t => curl (S t)) w (Icc a b) := by
    refine (he.change_coeff .lieTwo _ (fun _ ht => ((d.of_le j).slice _ ht).smooth)
      (fun _ ht => ((hv.of_le j).slice _ ht).smooth)).congr_F (fun t ht => ?_)
    funext x
    have du := ((hu.of_le j).slice t ht).smooth.differentiable one_ne_zero x
    have dw := ((hw.of_le j).slice t ht).smooth.differentiable one_ne_zero x
    dsimp only [S, Pi.sub_apply, Pi.zero_apply]
    rw [← neg_lieTwo_of_coordDivergence_zero du dw (congrFun (hd t ht) x), zero_add,
      sub_self, zero_smul, sub_zero, sub_right_comm, sub_self, zero_sub]
    exact (lieTwo_op.neg_left _ _ _).symm
  -- Identify both by uniqueness.
  have canonical := eq_vorts hL hab hν (d.of_le k) (hS.lin hL .curl (by ordfee))
    (hm.lin hL .curl (by ordfee))
    (Impulses.curl hL (.const ν) (d.of_le k) (hS.of_le j)
      (hm.of_le (by ordfee)) hc) (congrArg curl cart_init)
  exact fun _ ht => (canonical ht).trans ((eq_vorts hL hab hν (d.of_le k)
    (hS.lin hL .curl (by ordfee)) (hw.of_le k) other hi) ht).symm

end

/-!
## One uninterrupted chamber through Purification

Spectator Lie impulse from start; active Cartan impulse through a
whole stage (all Cartesian strokes together; then after splitting,
the final heat). Pilot Lie passenger on that same stage, zero on
Cartesian strokes. Here we implement these histories, and prove that
on success prefixes they satisfy the equations required by the
bleaching law, as well as high crude bounds if values are controlled.
-/

section

variable {p : TierBudgets} {L a r b t : ℝ}

/-- Keep a stack of three impulses: Spectator from chamber start `a`;
Active and Pilot from cut time `r` (possibly `a`). -/
structure Gale (K : Type) (L a r : ℝ) where
  f : Feed K L a
  spec : R3 → V 3 K
  pilot : R3 → V 3 K
  act : R3 → V 3 K

namespace Gale

variable (s : Gale K L a r)

def S := lieCargo L s.f.ν s.f.v a s.spec
def P := lieCargo L s.f.ν s.f.v r s.pilot

/-- The residual vorticity is prescribed rather than derived from
the active impulse, so the latter is a linear passenger. -/
def A := cartCargo L s.f.ν s.f.v (s.f.w - s.S.w - s.P.w) r s.act

def stack : Stack K := ⟨s.A, s.S, s.P⟩

lemma initS : s.S.m a = s.spec := lie_init
lemma initP : s.P.m r = s.pilot := lie_init
lemma initA : s.A.m r = s.act := cart_init
lemma wS : s.S.w a = curl s.spec := congrArg curl s.initS
lemma wP : s.P.w r = curl s.pilot := congrArg curl s.initP

lemma w_eq : s.f.w = s.A.w + s.S.w + s.P.w := by
  change _ = s.f.w - s.S.w - s.P.w + _ + _
  abel

/-- Inputs including the consistency at the cut. `n`: differentiability
order. `i`: cash tier to charge initial data (we change both between
Cartesian and final strokes). -/
structure Good (p : TierBudgets) (n i : ℕ) (b : ℝ) : Prop
    extends toFeed : s.f.Good p n b (p.tierBudget 260200) where
  cut : r ∈ Icc a b
  spec : Band true L univ n (fun _ => s.spec) (p.tierBudget i)
  pilot : Band true L univ n (fun _ => s.pilot) (p.tierBudget i)
  act : Band true L univ n (fun _ => s.act) (p.tierBudget i)
  anchor : s.A.w r = curl s.act
  index : 260300 ≤ i
  cost : L ≤ p.tierBudget 120000
  oven : Oven p K n

/-- Classical through `b`. -/
structure Open (p : TierBudgets) (n i : ℕ) (b : ℝ) : Prop
    extends s.Good p n i b where
  runs : s.f.Runs n b

/-- Bootstrap controls. Before `r` not all stack entries are meaningful. -/
structure Low (t : ℝ) : Prop where
  w (x) : ‖s.f.w t x‖ ≤ 16
  spec (x) : ‖s.S.m t x‖ ≤ 1
  stack : r ≤ t → s.stack.Low t 1

variable {s}

lemma lowOfStack (h : s.stack.Low t 1) : s.Low t where
  stack _ := h
  spec x := (h.S x).1
  w x := by
    rw [s.w_eq]
    simp only [Pi.add_apply]
    change ‖s.stack.A.w t x + s.stack.S.w t x + s.stack.P.w t x‖ ≤ _
    pay [(h.A x).2, (h.S x).2, (h.P x).2]

lemma Good.mono (h : s.Good p n i b) (ht : t ∈ Icc r b) : s.Good p n i t :=
  { h with cut := ⟨h.cut.1, ht.1⟩, toFeed := h.toFeed.mono ⟨h.cut.1.trans ht.1, ht.2⟩ }

section
variable [ViscousTheory]

/-- General continuation on an a priori estimate of stack values. -/
lemma Good.run (h : s.Good p n i b)
    (hpre : ∀ t ∈ Ico a r, s.Low t)
    (hstep : ∀ t ∈ Ico r b, s.Open p n i t → s.Low t) :
    s.Open p n i b := by
  refine ⟨h, (h.toFeed.run (B := 16) ?_).runs⟩
  intro t ht hr
  rcases lt_or_ge t r with htr | htr
  · exact (hpre t ⟨ht.1, htr⟩).w
  · exact (hstep t ⟨htr, ht.2⟩ ⟨h.mono ⟨htr, ht.2.le⟩, hr.runs⟩).w

lemma Good.openOfLow (h : s.Good p n i b) (hs : ∀ t ∈ Icc a b, s.Low t) :
    s.Open p n i b :=
  ⟨h, (h.toFeed.run (fun t ht _ => (hs t (Ico_subset_Icc_self ht)).w)).runs⟩

end

namespace Open

variable (h : s.Open p n i b)
include h

lemma mono (ht : t ∈ Icc r b) : s.Open p n i t :=
  ⟨h.toGood.mono ht, h.runs.mono ht.2⟩

lemma feed : s.f.Open p n b (p.tierBudget 260200) := ⟨h.toFeed, h.runs⟩

lemma sub : Icc r b ⊆ Icc a b := Icc_subset_Icc_left h.cut.1

variable [KernelTheory] [ViscousTheory]

lemma specEq :
    CxPer n L s.S.m (Icc a b) ∧ s.S.Reg (n - 1) L (Icc a b) ∧
    s.S.Lie s.f.ν s.f.v (Icc a b) :=
  lieCargo_good (le_trans (by decide) h.order) h.pos h.le h.visc
    h.feed.regv (h.spec.slice (mem_univ a))

lemma pilotEq :
    CxPer n L s.P.m (Icc r b) ∧ s.P.Reg (n - 1) L (Icc r b) ∧
    s.P.Lie s.f.ν s.f.v (Icc r b) :=
  lieCargo_good (le_trans (by decide) h.order) h.pos h.cut.2 h.wet.visc
    (h.feed.regv.mono h.sub) (h.pilot.slice (mem_univ r))

lemma pilotZero (hz : s.pilot = 0) (ht : t ∈ Icc r b) :
    s.P.m t = 0 ∧ s.P.w t = 0 := by
  unfold P
  rw [hz]
  have := h.order
  exact lieCargo_zero h.pos h.cut.2 h.wet.visc
    ((h.feed.regv.mono h.sub).of_le (by ordfee)) ht

/-- In particular the Cartan impulse has the right curl. -/
lemma actEq :
    s.A.Reg (n - 1) L (Icc r b) ∧ s.A.Cartan s.f.ν s.f.v L (Icc r b) := by
  have := h.order
  have d : ((n - 1 : ℕ) : ℕ∞ω) ≤ n := by ordfee
  have f := (h.feed.regw.of_le d).mono h.sub
  have g := h.specEq.2.1.w.mono h.sub
  have j := h.pilotEq.2.1.w
  refine cartCargo_good (by omega) h.pos h.cut.2 h.wet.visc
    ((h.feed.regv.of_le d).mono h.sub) ((f.sub g).sub j) ?_
    ((h.act.slice (mem_univ r)).of_le d) h.anchor
  have low {u : VF K} (hx : CxPer ((n - 1 : ℕ) : ℕ∞ω) L u (Icc r b)) :
      ∀ t ∈ Icc r b, ContDiff ℝ 2 (u t) :=
    fun t ht => ((hx.of_le (by ordfee)).slice t ht).smooth
  exact ((h.feed.vorts.mono h.sub).sub_hom (h.specEq.2.2.w.mono h.sub) (low f) (low g)).sub_hom
    h.pilotEq.2.2.w (low (f.sub g)) (low j)

/-- Exact velocity decomposition. -/
lemma velocity (ht : t ∈ Icc r b) :
    s.f.v t = s.f.q t + s.A.u L t + s.S.u L t + s.P.u L t := by
  have f := (h.actEq.1.w.slice t ht).smooth.continuous
  have g := (h.specEq.2.1.w.slice t (h.sub ht)).smooth.continuous
  have u := (h.pilotEq.2.1.w.slice t ht).smooth.continuous
  change s.f.q t + biotSavart L (s.f.w t) = _
  rw [s.w_eq, Pi.add_apply, Pi.add_apply, biotSavart_add (f.add g) u (.inl h.pos),
    biotSavart_add f g (.inl h.pos)]
  simp only [Cargo.u, add_assoc]

end Open

/-- Classical with bootstrap controls. -/
structure Sharp (s : Gale K L a r) (p : TierBudgets) (n i : ℕ) (b : ℝ) : Prop
    extends s.Open p n i b where
  low (t : ℝ) : t ∈ Icc a b → s.Low t

namespace Sharp
/-! High crude bounds. The dependency order matters:
* chamber w, v: `fields`
* spectator and pilot: `ms`, `mp`, then their curls `ws`, `wp`
* residual vorticity `wa`
* active impulse `ma`
-/

variable (h : s.Sharp p n i b)
include h

private lemma curl_fee :
    L ^ 2 * p.tierBudget (i + 1) ≤ p.tierBudget (i + 2) := by
  payfund [cashMono p h.index, h.cost, h.pos, rung p i (i + 1), rung p (i + 1) (i + 2)]

variable [KernelTheory]

lemma fields :
    Band true L (Icc a b) n s.f.w (p.tierBudget 260250) ∧
    Band false L (Icc a b) n s.f.v (p.tierBudget 260250) :=
  h.feed.high (h.oven n (le_trans (by decide) h.order) le_rfl 260249) (by decide)
    (by payfund [h.cost]) (by payfund []) (by payfund [h.cost, h.pos])
    (fun t ht x => ((h.low _ ht).w x).trans (by payfund []))

private lemma bakeImpulse {c} {u : VF K} (sub : Icc c b ⊆ Icc a b)
    (hu : CxPer n L u (Icc c b)) (he : Impulses s.f.νt s.f.v 0 u (Icc c b))
    (ha : bcNorm n (u c) ≤ p.tierBudget i) (hs : Sup (Icc c b) u 1) :
    Band true L (Icc c b) n u (p.tierBudget (i + 1)) :=
  have hi := h.index
  have oven := h.oven n (le_trans (by decide) h.order) le_rfl i
  bake oven oven.impulse (by omega) h.wet
    ((h.fields.2.mono sub).weaken (cashMono p (by omega)))
    ((Band.zero h.clip).weaken (p.pos i).le) hu he ha
    (fun t ht x => (hs t ht x).trans (by pay []))

variable [ViscousTheory]

lemma ms : Band true L (Icc a b) n s.S.m (p.tierBudget (i + 1)) :=
  h.bakeImpulse subset_rfl h.specEq.1 h.specEq.2.2.m
    (by rw [s.initS]; exact h.spec.bc (mem_univ a))
    (fun _ ht => (h.low _ ht).spec)

lemma mp : Band true L (Icc r b) n s.P.m (p.tierBudget (i + 1)) :=
  h.bakeImpulse h.sub h.pilotEq.1 h.pilotEq.2.2.m
    (by rw [s.initP]; exact h.pilot.bc (mem_univ r))
    (fun _ ht x => (((h.low _ (h.sub ht)).stack ht.1).P x).1)

lemma ws : Band true L (Icc a b) (n - 1) s.S.w (p.tierBudget (i + 2)) :=
  (h.ms.curl (by have := h.order; omega)).weaken h.curl_fee

lemma wp : Band true L (Icc r b) (n - 1) s.P.w (p.tierBudget (i + 2)) :=
  (h.mp.curl (by have := h.order; omega)).weaken h.curl_fee

lemma wa : Band true L (Icc r b) (n - 1) s.A.w (p.tierBudget (i + 3)) :=
  (((h.fields.1.mono h.sub).sub (h.ws.mono h.sub)).sub h.wp).trim (by
    payfund [cashMono p h.index, rung p i (i + 2), rung p (i + 2) (i + 3)])

lemma ma : Band true L (Icc r b) (n - 1) s.A.m (p.tierBudget (i + 5)) := by
  have := h.order
  have := h.index
  have oven := h.oven (n - 1) (by omega) (by omega) (i + 4)
  have r₁ := rung p i (i + 3)
  have r₂ := rung p (i + 3) (i + 4)
  refine bake oven oven.impulse (by omega) h.wet
    (((h.fields.2.mono h.sub).sub h.wa.bs.rough).trim ?_)
    ((h.wa.bs.cross h.wa).rough.trim ?_) h.actEq.1.m h.actEq.2.m
    (by rw [s.initA]; exact ((h.act.down (n - 1)).bc (mem_univ r)).trans (cashMono p (by omega)))
    (fun t ht x => (((h.low _ (h.sub ht)).stack ht.1).A x).1.trans (by pay []))
  all_goals payfund [cashMono p h.index, r₁, r₂, h.pos, h.cost]

end Sharp
end Gale

end

/-!
## Running a purification stroke

For one real or complex parameter at a time; given entrance and
the previously controlled stack, runs to completion.
-/

open Bleaching

variable {L : ℝ} {I J : Set ℝ}

namespace Cargo

variable {s : Cargo K} {v : VF K} {ν : K}

lemma Reg.take (h : s.Reg n L I) (hi : i ≤ n) (hJ : J ⊆ I) :
    s.Reg i L J :=
  have le : (i : ℕ∞ω) ≤ n := by exact_mod_cast hi
  ⟨(h.m.mono hJ).of_le le, (h.w.mono hJ).of_le le, fun _ ht => h.curl_eq _ (hJ ht)⟩

lemma Lie.take (h : s.Lie ν v I) (hJ : J ⊆ I) : s.Lie ν v J :=
  ⟨h.m.mono hJ, h.w.mono hJ⟩

lemma Cartan.take (h : s.Cartan ν v L I) (hJ : J ⊆ I) : s.Cartan ν v L J :=
  ⟨h.m.mono hJ, h.w.mono hJ⟩

end Cargo

variable {d : Rigging} {a b t : ℝ} {r : Slot d}

lemma Bleaching.Mantle.mono {q : VF K} (h : Mantle d I q) (hs : J ⊆ I) : Mantle d J q :=
  ⟨h.reg.mono hs, fun _ ht => h.tight _ (hs ht)⟩

namespace Mint
attribute [scoped trop_rule] TierBudgets.Tb.eq_1 TierBudgets.Tb.eq_2
  TierBudgets.strength.eq_1 TierBudgets.strength.eq_2 TierBudgets.hb.eq_1 TierBudgets.pitch.eq_1
  Ms.eq_1 Ws.eq_1
end Mint
open scoped Mint

/-- A bit smaller than the final vorticity cap. -/
abbrev tiny (p : TierBudgets) : ℝ := (p.tierBudget 125000)⁻¹

namespace Gale

variable {s : Gale K d.L start a}

/-- Controls to be retained in the output. -/
structure Locked (s : Gale K d.L start a) (t : ℝ) : Prop where
  storage : Storage d s.S s.f.v t
  impulse (x) : ‖s.stack.m t x‖ ≤ d.p.E ^ (-18 : ℝ) / d.p.V
  tiny (x) : ‖s.f.w t x‖ ≤ tiny d.p

lemma leaveSmall (hd : d.OK) (h : r.Leave s.stack s.f.v t) :
    s.Low t ∧ s.Locked t :=
  have ma := h.mild
  have ms := h.storage.box
  have mp := h.pilot
  ⟨lowOfStack ⟨fun x => (ma x).relax (by payfund []) (by payfund []),
      fun x => (ms x).relax (by payfund []) (by payfund []),
      fun x => (mp x).relax (by payfund [hd.pitch]) (by payfund [hd.pitch])⟩,
    h.storage, fun x => by
      simp only [Stack.m, Pi.add_apply]
      payfund [(ma x).1, (ms x).1, (mp x).1, hd.pitch],
    fun x => by
      rw [s.w_eq]
      change ‖s.stack.A.w t x + s.stack.S.w t x + s.stack.P.w t x‖ ≤ _
      payfund [(ma x).2, (ms x).2, (mp x).2, hd.pitch]⟩

/-- One stroke on `[r.a, r.b]` in a stage started at `a`. The chamber
itself opened at `start`. -/
structure Stroke (r : Slot d) (s : Gale K d.L start a) (n i : ℕ) : Prop where
  slot : r.Good
  len : r.a ≤ r.b
  stage : a ≤ r.a
  none : r.c.o ≠ .finish → s.pilot = 0
  gale : s.Good d.p n i r.b
  fee : i ≤ 261000
  mantle : Mantle d r.c.I (overlay d s.f.q)
  enter : r.Enter s.stack s.f.v
  prior : ∀ t ∈ Ico start r.a, s.Low t

variable [KernelTheory] [ViscousTheory]

lemma Sharp.high (h : s.Sharp d.p n i b) (hi : i ≤ 261000) :
    s.stack.High b 4 (d.p.tierBudget 296000) ∧
    ∀ u ∈ Icc start b, s.stack.S.High u 4 (d.p.tierBudget 296000) := by
  have := h.order
  have cap {c I k j} {f : VF K} (g : Band c d.L I k f (d.p.tierBudget j))
      {t} (ht : t ∈ I) (hk : 4 ≤ k := by omega) (hj : j ≤ 296000 := by omega) :
      bcNorm 4 (f t) ≤ d.p.tierBudget 296000 :=
    ((g.down 4 hk).bc ht).trans (cashMono d.p hj)
  have hb := right_mem_Icc.mpr h.cut.2
  have spec (u) (hu : u ∈ Icc start b) : s.stack.S.High u 4 (d.p.tierBudget 296000) :=
    ⟨cap h.ms hu, cap h.ws hu⟩
  exact ⟨⟨⟨cap h.ma hb, cap h.wa hb⟩, spec b (h.sub hb), cap h.mp hb, cap h.wp hb⟩, spec⟩

namespace Stroke

variable (h : s.Stroke r n i)
include h

/-- On a classical prefix, provide everything needed to apply the
bleaching law. -/
lemma runs (hb : b ∈ r.c.I) (g : s.Open d.p n i b) :
    r.Runs s.stack s.f.ν (overlay d s.f.q) s.f.v b :=
  have := g.order
  have d4 : 4 ≤ n - 1 := by omega
  have hs := Icc_subset_Icc_left (b := b) h.stage
  { time := hb
    viscosity := g.wet
    mantle := h.mantle.mono (Icc_subset_Icc_right hb.2)
    velocity_reg := g.feed.regv.of_le (by ordfee)
    velocity_div := g.feed.divv
    velocity := fun t ht => by
      unfold stack overlay
      dsimp only
      rw [g.velocity (hs ht)]
      abel
    reg := ⟨g.actEq.1.take d4 hs, g.specEq.2.1.take d4 (hs.trans g.sub), g.pilotEq.2.1.take d4 hs⟩
    spec_reg := g.specEq.2.1.take d4 subset_rfl
    spec := g.specEq.2.2
    pilot := g.pilotEq.2.2.take hs
    active := g.actEq.2.take hs
    none := fun hn t ht x => by
      obtain ⟨hm, hw⟩ := g.pilotZero (h.none hn) (hs ht)
      simp [stack, Cargo.Box, hm, hw]
    high := fun t ht hl =>
      Sharp.high ⟨g.mono (hs ht), fun u hu => by
        rcases lt_or_ge u r.a with ha | ha
        · exact h.prior u ⟨hu.1, ha⟩
        · exact lowOfStack (hl u ⟨ha, hu.2⟩)⟩ h.fee }

variable (law : Bleaching.Law d.p K)
include law

/-- Continue to the end of the stroke. -/
lemma openFull : s.Open d.p n i r.b := by
  refine h.gale.run (fun t ht => h.prior t ⟨ht.1, ht.2.trans_le h.stage⟩) fun t ht g => ?_
  rcases lt_or_ge t r.a with ha | ha
  · exact h.prior t ⟨h.gale.cut.1.trans ht.1, ha⟩
  · exact (leaveSmall h.slot.ok
      (law.leave rfl h.slot h.enter (h.runs ⟨ha, ht.2.le⟩ g) t ⟨ha, le_rfl⟩)).1

lemma full : r.Runs s.stack s.f.ν (overlay d s.f.q) s.f.v r.b :=
  h.runs ⟨h.len, le_rfl⟩ (h.openFull law)

lemma leave (ht : t ∈ r.c.I) : r.Leave s.stack s.f.v t :=
  law.leave rfl h.slot h.enter (h.full law) t ht

lemma endLeave : r.Leave s.stack s.f.v r.b :=
  h.leave law ⟨h.len, le_rfl⟩

lemma sharp : s.Sharp d.p n i r.b :=
  ⟨h.openFull law, fun t ht => by
    rcases lt_or_ge t r.a with ha | ha
    · exact h.prior t ⟨ht.1, ha⟩
    · exact (leaveSmall h.slot.ok (h.leave law ⟨ha, ht.2⟩)).1⟩

end Stroke

/-- Storage and crude sizes from the start of this stage. -/
def Vault (s : Gale K d.L start a) (b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, s.Locked t

lemma Stroke.vault (h : s.Stroke r n i) (law : Bleaching.Law d.p K)
    (hp : r.a ≠ a → s.Vault r.a) : s.Vault r.b := by
  intro t ht
  rcases lt_or_ge t r.a with ha | ha
  · exact hp (ht.1.trans_lt ha).ne' t ⟨ht.1, ha.le⟩
  · exact (leaveSmall h.slot.ok (h.leave law ⟨ha, ht.2⟩)).2

end Gale
end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
