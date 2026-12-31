module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection.DualShuttle
public import OAI.MathematicalPhysics.VacuumCollapse.IVDualAccess
public import OAI.MathematicalPhysics.VacuumCollapse.IVDualMeasure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVSquareThermal
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trim.SquareTrimAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection.DualFlight
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWindLabel
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Reflection bridge

## Launching twisted solutions

Use spectral certificates at the two radii to meet all hypotheses
of `Shuttle`, in particular solvability for the auxiliary dual.
This also gives tools for moving between global and disk equations
on the main returns.
-/

set_option autoImplicit false
noncomputable section
open SmoothBranching

section
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground Stabilization.Return SmoothBranching.Micro Stabilization.Branching.Micro Bay
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] [DecidableEq I]
variable {s : Side} {b : Bay} {P β r : ℝ} {m : Machine I}

lemma Mirror.duo (h : Mirror s b P β r m) :
    (tube s b P β m).Duo (tube s.other b P β m.dual) r :=
  ⟨⟨rfl, rfl, rfl, b.facing s⟩, h.front.frozen, h.back.frozen⟩

namespace Glass

variable {f u : Ground (I → ℝ)}

lemma boot [Machine.ThermalAPI] [RegAPI] (h : Glass s b P β r m)
    {j : ℕ} (hi : j+1+20 ≤ 300000) {t : ℝ} (lo : (j+1 : ℕ) + (20 : ℝ) ≤ t)
    (hu : (tube s b P β m).Global t f u)
    (hf : Profile (j+1+20 : ℕ) f) : Profile j u := by
  apply Profile.via_slab_iso
  · intro a d had
    obtain ⟨i, hi'⟩ := exists_int_le (a/P)
    have le := (le_div_iff₀ (zero_lt_one.trans_le h.shiny.one)).mp hi'
    have lt := le.trans_lt had
    obtain ⟨_, hb⟩ := h.shiny.iso (by decide) h.frozen.fit (.Icc lt)
      (Delay.window_Icc (h.shiny.period.delay.aligned.int_mul i))
      hi ((hu _ _ lt).of_le lo) (fun _ _ => hf.per _) (hf.slab_iso lt)
    exact ⟨_, Iso_mono hb (Icc_subset_Icc_left le)⟩
  · intro a
    have w := Wave_pair_mem (hu _ _ (lt_add_one a)).wave (left_mem_Icc.mpr (lt_add_one a).le)
    obtain ⟨_, hw⟩ := w
    exact TorBall.per hw.1

lemma profile [Machine.ThermalAPI] [RegAPI] (h : Glass s b P β r m)
    {t : ℝ} (lo : 141 ≤ t) (hu : (tube s b P β m).Global t 0 u) :
    Profile 120 u :=
  h.boot (j := 120) (by decide) (by norm_num; exact lo) hu ⟨contDiff_const, fun _ _ _ => rfl⟩

lemma raw_bound (h : Glass s small P β r m)
    (hu : Bound s u) : Bound s (m.raw u) := by
  intro t x hx
  obtain ⟨_, hi⟩ := h.frozen.fit.shop.inner t
  have ho := hi.torOpen.isOpen.preimage continuous_sp
  have hz : WJ.j2 u.uncurry (tx t x) = WJ.j2 (0 : Ground (I → ℝ)).uncurry (tx t x) :=
    WJ.j2_congr ((ho.eventually_mem (by simpa)).mono fun _ hy => hu _ _ hy)
  have ze : (0 : Ground (I → ℝ)).j2 = 0 := by simpa using Ground.j2_smul 0 u
  rw [← uncurry_j2, ← uncurry_j2, uncurry_tx, ze] at hz
  rw [h.shiny.layout.raw_formula, show u.j2 t x = 0 from hz,
      ← WJ.LC.residL_apply, map_zero, zero_add]
  unfold Delay.act push
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [h.frozen.fit.sender i (Finset.mem_range.mp hi) t x hx, smul_zero]

lemma as_raw [LabelAPI] (h : Glass s small P β r m)
    (hu : Fine s 40 u) (he : Clear (m.raw u)) :
    (tube s small P β m).Raw 40 0 u := by
  have hb := PB.Service.of_station h.frozen.est h.frozen.fit
  have hc : u.Class 2 univ := (hu.lower (show 2 ≤ 40 by decide)).profile.class
  have hp := hb.raw_per .univ hc (fun _ _ => hu.profile.per _)
  exact ⟨hu.profile, hu.bound, fun t =>
    agree (h.raw_bound hu.bound) (g := 0) (fun _ _ _ => rfl) he
      (hb.raw_cont hc (mem_univ t)) continuous_const (hp t trivial) (fun _ _ => rfl)⟩

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] {S : Z ≃ₗ[ℝ] Z}

lemma slower (h : Glass s small P (-4) r m) :
    (tube s small P (-4) m).rate < -P := by
  have := h.shiny.one
  change -4 * P < -P
  linarith

variable [RunAPI] [LabelAPI] [RegAPI] [API]

lemma silent [ParaPhysAPI] (h : Glass s small P (-4) r m)
    (hp : (tube s small P (-4) m).past = ⊥) (hs : Grows S (-P))
    {u} (hu : Yarn s P 40 S u)
    (V : Submodule ℝ Z) (hv : ∀ z ∈ V, S z ∈ V)
    (he : ∀ z ∈ V, Clear (m.raw (u z))) :
    ∀ z ∈ V, Clear (u z) :=
  fun _ hz _ hx => h.frozen.silent_on h.fixed hp (hs.slower h.slower.le)
    hu.toSpiral V hv (fun z hz => h.as_raw (hu.fine z) (he z hz)) le_rfl hz _
    (small.active _ (lens_active hx))

lemma solve [Machine.ThermalAPI] (h : Glass s small P (-4) level m)
    (hp : (tube s small P (-4) m).past = ⊥) (hs : Grows S (-P))
    {f} (hf : Yarn s P 100 S f) :
    ∃ u, Yarn s P 60 S u ∧ ∀ z, EqOn (m.raw (u z)).uncurry (f z).uncurry lens := by
  obtain ⟨u, ht, hu⟩ := h.frozen.spectral.twisted hp (s := 90) (by norm_num)
    (by norm_num [level]) h.slower hs (f := hf.toSpiral.bundle)
    (fun z _ _ hab => Profile.slab_force (k := 99) (hf.fine z).profile (hf.fine z).bound
      (by norm_num) hab) hf.shift
  have hraw (z) := (hu z).as_raw h.frozen.toBase
    (h.boot (j := 60) (by decide) (by norm_num) (hu z)
      ((hf.fine z).lower (by decide)).profile)
  exact ⟨u,
    ⟨⟨map_add _, map_smul _, ht⟩, fun z => ⟨(hraw z).profile, (hraw z).safe⟩⟩,
    fun z _ hx => (hraw z).eqn _ (small.active _ (lens_active hx))⟩

end Glass

omit [DecidableEq I] in
lemma other_past :
    (tube s.other small P β m).past ≤ (tube s.other s.here P β m).past := by
  cases s
  · exact past_relax _ _ (large.relax .e 0)
  · exact le_rfl

lemma Loom.Gold.tailored [RunAPI] [LabelAPI] [RegAPI] [ParaPhysAPI] [Machine.ThermalAPI]
    [API] [SeamAPI] {l : Loom} (h : l.Gold s P) : l.Tailored s P := by
  have hd (a) : (tube s.other Bay.small P (-4) (l.aux a).dual).past = ⊥ :=
    bot_unique (other_past.trans ((h.here.aux a).duo.depleted.mp (h.depleted a)).le)
  exact ⟨h.toSilver,
    fun hs a _ hu => (h.small.aux a).front.silent
      ((h.small.aux a).duo.depleted.mpr (hd a)) hs hu,
    fun hs _ => (h.small.aux _).back.solve (hd _) hs⟩

end

/-!
## Spectral intertwining by reflection

The Einstein shuttle on the small disk yields injections of twisted
solutions between the main returns. In particular we can compare
the spectral groups at corresponding cuts (`conveys`). Crucially we
can vary the cut here. This will transfer gaps (`summit_shift`).
-/

section
namespace Loom
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground Stabilization.Return SmoothBranching.Micro Stabilization.Branching.Micro Bay SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped SmoothBranching.FastInstances

local notation "U" => Ground (Ten ℝ)
local notation "W" => Ground (Vec ℝ)

variable {l n : Loom} {s : Side} {P β γ : ℝ}

variable [RunAPI] [LabelAPI] [RegAPI] [ParaPhysAPI]

/-- Forward main equations are determined by their solution on the disk. -/
lemma ingress [Machine.ThermalAPI] (hl : l.Gold s P)
    {u} (hu : (l.x s P s.wick).Global 141 0 u) :
    Fine s 120 u ∧ Clear (l.red.raw u) ∧ (Clear u → u = 0) := by
  have g := (hl.here.red le_rfl).front
  have hp := g.profile le_rfl hu
  have hr := hu.as_raw g.frozen.toBase hp
  refine ⟨⟨hp, ?_⟩, fun _ hx => hr.eqn _ (s.here.active s (lens_active hx)), ?_⟩
  · cases s
    · exact bound_w _
    · exact hr.safe
  intro hz
  rw [← hu.rewritten]
  funext t
  exact g.frozen.fit.shop.out.extendPhys_zero (hp.per t)
    ((hp.class (k := 120)).space (mem_univ t)).continuous
    (hl.collar (hr.lower (by decide)) hz t)

abbrev outShop (s : Side) := s.here.port s.other

omit [RunAPI] [LabelAPI] [RegAPI] [ParaPhysAPI] in
lemma dom : (outShop s).out = (home s.other).out := by cases s <;> rfl

lemma egress (hl : l.Gold s P)
    {v : U} (hv : Fine s.other 40 v) (he : Clear (l.red.dual.raw v)) :
    let w := (outShop s).rewrite v
    Fine s.other 2 w ∧ (l.x' s P s.wick).Global 32 0 w ∧
      EqOn w.uncurry v.uncurry {x | rad (sp x) ≤ radius} := by
  have g := (hl.here.red le_rfl).back
  have g₀ := (hl.small.red le_rfl).back
  have raw : (l.x' s P s.wick).Raw 40 0 v :=
    ⟨hv.profile, hv.bound.relax _, fun t _ hx =>
      (g₀.as_raw hv he).eqn t (dom (s := s) ▸ hx)⟩
  let w := (outShop s).rewrite v
  have hc := g.frozen.fit.shop
  have wp : Profile (↑(2 : ℕ)) w := (hv.lower (show 2+7 ≤ 40 by decide)).profile.rewritten hc
  have agree (t) : EqOn (w t) (v t) (home s.other).out := by
    rw [← dom]
    exact hv.profile.rewrite_eq (by decide) hc t
  refine ⟨⟨wp, fun t x hx =>
    (agree t (g₀.frozen.fit.shop.sub t hx)).trans (hv.bound t x hx)⟩,
    raw.as_global g.frozen.toBase g.fixed le_rfl, fun x hx => ?_⟩
  have hr : sp x ∈ closure (ball radius) :=
    (mem_closure_ball small.pos small.half).mpr ((torRad_le _).trans hx)
  exact (agree _).closure (wp.class.space (mem_univ _)).continuous
    (hv.profile.class.space (mem_univ _)).continuous
    (closure_mono (small.active s.other) hr)

variable [Machine.ThermalAPI] [API] [SeamAPI]
variable (sh : Shuttle) (hl : l.Gold s P) (hn : n.Gold s.other P) (tw : l.Twins n)
include sh hl hn tw

lemma weave {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {S : Z ≃ₗ[ℝ] Z} (hs : Grows S (s.wick * P))
    {h : Z → U} (hh : Spiral P S h)
    (hg : ∀ z, (l.x s P s.wick).Global 141 0 (h z)) (hi : Function.Injective h) :
    ∃ (w : Z → U) (a : Z → W), Yarn s P 2 (turnBy (s.step P) S) w ∧
      (∀ z, (n.x' s.other P s.other.wick).Global 32 0 (w z)) ∧
      Function.Injective w ∧
      Yarn s P 2 S a ∧
      ∀ z, ThreadEq s.ch l.u n.u (h z) (w z).rev (a z) := by
  have wt (i : Side) : -P ≤ i.wick * P := by
    have := hl.one
    cases i <;> simp only [Side.wick, Side.σ, Side.ch, Cyl.Ch.sgn] <;> linarith
  have hs' := hs.turned (s.step P)
  rw [show s.wick * P + s.step P = s.other.wick * P by
    unfold Side.wick Side.step; rw [Side.σ_other]; ring] at hs'
  have ih z := ingress hl (hg z)
  obtain ⟨v, a, hv, he, ker, ha, eq⟩ := sh hl.tailored hn.tailored tw
    (hs.slower (wt _)) (hs'.slower (wt _))
    ⟨hh, fun z => (ih z).1⟩ (fun z => (ih z).2.1)
  let w z := (outShop s.other).rewrite (v z)
  have ew z := egress hn (by simpa using hv.fine z) (he z)
  have sw : Spiral P (turnBy (s.step P) S) w :=
    ⟨fun _ _ => by unfold w; rw [hv.add, map_add],
     fun _ _ => by unfold w; rw [hv.smul, map_smul],
     fun z t => congrArg (outShop s.other).cut (hv.shift z t)⟩
  refine ⟨w, a, ⟨sw, fun z => by simpa using (ew z).1⟩,
    fun z => (ew z).2.1, (injective_iff_map_eq_zero sw.bundle).mpr ?_, ha, ?_⟩
  · intro z hz
    change w z = 0 at hz
    have e : Clear (v z) := by
      intro x hx
      have a : (v z).uncurry x = (w z).uncurry x :=
        ((ew z).2.2 (show rad (sp x) ≤ radius from le_of_lt hx)).symm
      rw [a, hz]
      rfl
    exact hi (((ih z).2.2 (ker z e)).trans (map_zero hh.bundle).symm)
  intro z x hx
  have ep : (w z).rev.uncurry (Cyl.revT x) = (v z).rev.uncurry (Cyl.revT x) := by
    simpa [uncurry, Ground.rev] using (ew z).2.2 hx
  rw [ep]
  exact eq z x hx

lemma conveys (hb : s.wick ≤ β) (step : γ = β + 2*s.σ) :
    (l.x s P β).Conveys (n.x' s.other P γ) := by
  intro gap d R read
  have g := ((hl.here.red hb).front.frozen.spectral.atGap gap).frame read
  have hp : 0 ≤ P := zero_le_one.trans hl.one
  obtain ⟨w, _, hw, hg, hi, _⟩ := weave sh hl hn tw
    (g.grows.slower (mul_le_mul_of_nonneg_right hb hp))
    g.spiral_mode (fun z _ _ hab =>
      (g.mode_global z _ _ hab).of_le (by norm_num [level])) g.mode_inj
  have e : γ * P - β * P = s.step P := by rw [step]; unfold Side.step; ring
  exact ⟨w, by change Spiral P (turnBy (γ * P - β * P) _) _; rw [e]; exact hw.toSpiral, hg, hi⟩

end Loom
end

/-!
## Matching the two poles

Assembly of the reflection argument given the local
gauge calculation `Shuttle`.

* Gap and action at the shifted cut: compare by injections in
  both directions.
* Mode bases and spacetime testers in both directions: compare
  each with its image under reflection; express in the required
  basis or change normalization.
-/

section
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground Stabilization.Return SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Cyl
open scoped Matrix SmoothBranching.FastInstances
open SmoothBranching.Stab.Pole (sun)

local notation "U" => Ground (Ten ℝ)
local notation "W" => Ground (Vec ℝ)
local notation "w" => Side.w
local notation "e" => Side.e

variable {d : ℕ} {P : ℝ}

section

variable {x y : Return SymIx} {r a : ℝ}

lemma paired [SeamAPI] (h : x.Duo y r) (hs : x.Summit d a) :
    y.Summit d a :=
  have p := h.pair hs.gap
  ⟨h.gap.mp hs.gap, p.rank.symm.trans hs.dim, (p.scalar _).mp hs.scalar⟩

abbrev identity (d : ℕ) := LinearEquiv.refl ℝ (V d)

lemma grows_id {α : ℝ} (ha : α ≤ 0) : Grows (identity d) α := by
  refine Grows.slower (S := 1) (α := 0) ?_ ha
  exact ⟨1, fun _ _ _ => by simp [Green.weight]⟩

structure Family (x : Return SymIx) (f : V d → U) : Prop where
  spiral : Spiral x.P (identity d) f
  solutions (z) : x.Global 32 0 (f z)
  inj : Function.Injective f

variable {f g : V d → U}

lemma Family.framed {R : East.Reader d} (hf : Family x f)
    (hr : x.rate ≤ 0) (h : x.FrameFacts r R) :
    ∃ L : V d ≃ₗ[ℝ] V d, ∀ z, x.mode R (L z) = f z := by
  obtain ⟨L, _, hL⟩ := h.in_modes (grows_id hr) hf.spiral hf.solutions
  have hi : Function.Injective L := fun _ _ hz => hf.inj (by rw [← hL, ← hL, hz])
  exact ⟨LinearEquiv.ofBijective L ⟨hi, LinearMap.surjective_of_injective hi⟩, hL⟩

variable [API]

lemma Family.change (hf : Family x f) (hg : Family x g)
    (hx : x.Frozen level) (hs : x.Summit d 1) (hr : x.rate ≤ 0) :
    ∃ L : V d ≃ₗ[ℝ] V d, ∀ z, f z = g (L z) := by
  obtain ⟨gap, R, read, _⟩ := (summit_iff hx).mp hs
  have h := (hx.spectral.atGap gap).frame read
  obtain ⟨F, hF⟩ := hf.framed hr h
  obtain ⟨G, hG⟩ := hg.framed hr h
  exact ⟨F.trans G.symm, fun z => by
    rw [← hF, ← hG, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]⟩

lemma Family.rise (hf : Family x f)
    (hx : x.Frozen level) (hs : x.Summit d 1) (hr : x.rate ≤ 0)
    (z) : x.Global 141 0 (f z) := by
  obtain ⟨gap, R, read, _⟩ := (summit_iff hx).mp hs
  have h := (hx.spectral.atGap gap).frame read
  obtain ⟨F, hF⟩ := hf.framed hr h
  rw [← hF]
  exact fun _ _ hab => (h.mode_global _ _ _ hab).of_le (by norm_num [level])

end

abbrev unit (i : Fin d) : V d := Pi.single i 1

lemma to_lace {c : Ch} {u v : U} {y : Fin d → U} (z : V d →ₗ[ℝ] U)
    (L : V d ≃ₗ[ℝ] V d) (h : ∀ i, Thread c P u v (y i) (z (L (unit i)))) :
    Lace c P u v y (fun i => z (unit i)) := by
  refine ⟨(LinearMap.toMatrix' L.toLinearMap)ᵀ, ?_, fun i => ?_⟩
  · rw [Matrix.det_transpose, LinearMap.det_toMatrix', ← LinearEquiv.coe_det]
    exact Units.ne_zero (LinearEquiv.det L)
  · have hl : ∑ j, L (unit i) j • unit j = L (unit i) := by
      ext; simp [unit, Pi.single_apply]
    simp only [Matrix.transpose_apply, LinearMap.toMatrix'_apply, ← map_smul, ← map_sum]
    change Thread _ _ _ _ _ (z (∑ j, L (unit i) j • unit j))
    rw [hl]
    exact h i

lemma cd_of_class {u : U} (h : u.Class 2 univ) : ContDiff ℝ 2 u.uncurry :=
  contDiff_iff_contDiffAt.mpr fun _ => h.at trivial

lemma cd_of_global {x : Return SymIx} {r} {u} (h : x.Global r 0 u) :
    ContDiff ℝ 2 u.uncurry :=
  cd_of_class fun t _ => (h _ _ (lt_add_one t)).smooth _ (left_mem_Icc.mpr (lt_add_one t).le)

def backwards : U →ₗ[ℝ] U :=
  { toFun := Ground.rev
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

lemma backwards_inside {u : U} (h : Inside u) : Inside u.rev := by
  intro x hx hr
  simpa [uncurry, Ground.rev] using h (revT x) (by simpa) (by simpa)

abbrev cut := West.cut - 2

variable {θ : Turf} {g : Fabric}
variable {b : West.Beam d} {n : Loom}

abbrev loomW (p : West.Witness d) := West.loom p.γ p.setup p.u

lemma bW : Side.w.wick ≤ West.cut := by
  norm_num [Side.wick, Side.σ, Side.ch, Ch.sgn, West.cut]
lemma bE : Side.e.wick < cut := by
  norm_num [Side.wick, Side.σ, Side.ch, Ch.sgn, cut, West.cut]
lemma neg : cut < 0 := by norm_num [cut, West.cut]

variable [RunAPI] [LabelAPI] [RegAPI] [Micro.ParaPhysAPI] [Machine.ThermalAPI]
variable [API] [SeamAPI]

section Lacing
variable (sh : Shuttle) (hl : (loomW b.toWitness).Gold w P) (hn : n.Gold e P)
variable (tw : (loomW b.toWitness).Twins n)
variable (hw : b.Valid θ P g) (hs : (n.x e P cut).Summit d 1)
include sh hl hn tw hw hs

lemma west_lace {z : V d →ₗ[ℝ] U}
    (hz : Family (n.x' e P cut) (backwards ∘ₗ z)) :
    Lace .i P b.u n.u (b.incoming P) (fun i => z (unit i)) := by
  have hx : (b.x P).Frozen level := (hl.here.red bW).front.frozen
  have hf := (hx.spectral.atGap hw.gap).frame hw.reads
  have ha (v) := (hf.auto v).trans (hw.action v)
  have hp : 0 ≤ P := zero_le_one.trans hn.one
  obtain ⟨v, a, hv, hg, hi, hb, he⟩ := Loom.weave sh hl hn tw
    (hf.grows.slower (mul_le_mul_of_nonneg_right bW hp))
    hf.spiral_mode
    (fun _ _ _ hab => (hf.mode_global _ _ _ hab).of_le (by norm_num [level])) hf.mode_inj
  have iden : turnBy (Side.w.step P) ((b.x P).auto b.R) = identity d := by
    have en : Real.exp (Side.w.step P) = (sun P)⁻¹ := by
      rw [show Side.w.step P = -(2*P) by
        change 2 * (-1) * P = _; ring, Real.exp_neg]; rfl
    ext c
    rw [turnBy_apply, en, ha, sun, inv_smul_smul₀ (Real.exp_ne_zero _)]
    rfl
  rw [iden] at hv
  have hy := (hn.here.red bE.le).duo
  have fam : Family (n.x' e P cut) v := ⟨hv.toSpiral, hg, hi⟩
  obtain ⟨L, hL⟩ := fam.change hz hy.right (paired hy hs)
    (mul_nonpos_of_nonpos_of_nonneg neg.le hp)
  refine to_lace z L (fun i => ⟨a (unit i), (hb.fine _).profile.cd, ?_, ?_, by simp⟩)
  · have hi' : (v (unit i)).rev = z (L (unit i)) := by rw [hL]; exact SmoothBranching.Ground.rev_rev _
    rw [← hi']
    exact he _
  · intro _ t
    rw [hb.shift, ha, hb.smul]
    rfl

lemma east_lace [FluxAPI] [ReciprocityAPI] {y}
    (hy : Family (n.x e P cut) y) :
    ∃ z, Supported P b z ∧ Lace .e P n.u b.u (fun i => y (unit i)) z := by
  have hp : 0 ≤ P := zero_le_one.trans hn.one
  obtain ⟨v, a, hv, hg, hi, hb, he⟩ := Loom.weave sh hn hl tw.symm
    (grows_id (mul_nonpos_of_nonpos_of_nonneg (bE.trans neg).le hp)) hy.spiral
    (hy.rise (hn.here.red bE.le).front.frozen hs
      (mul_nonpos_of_nonpos_of_nonneg neg.le hp)) hy.inj
  have ht c t : v c (t+P) = sun P • v c t := by
    rw [hv.shift, turnBy_apply, hv.smul, show Side.e.step P = 2*P by
      change 2 * 1 * P = _; ring]
    rfl
  have inside {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Ground E}
      (hf : Fine e 2 u) : Inside u :=
    hf.bound.inside (fun t => (hf.profile.class.space (mem_univ t)).continuous)
  have duo := (hl.here.red bW).duo
  obtain ⟨L, supp⟩ := tune hw duo.partners duo.left.toBase duo.right.toBase rfl
    (hl.shiny.of_le (by decide)) (v := hv.toSpiral.bundle) hg hi ht
    (fun _ => backwards_inside (inside (hv.fine _)))
  let z := backwards ∘ₗ (hv.toSpiral.bundle ∘ₗ L.toLinearMap)
  refine ⟨fun i => z (unit i), ?_, to_lace z L.symm ?_⟩
  · exact supp
  intro i
  change Thread _ _ _ _ _ (v (L (L.symm (unit i)))).rev
  rw [LinearEquiv.apply_symm_apply]
  exact ⟨a (unit i), (hb.fine _).profile.cd, he (unit i), by simp, fun _ => inside (hb.fine _)⟩

end Lacing

variable [Green.Dichotomy]

lemma east_summit (sh : Shuttle) {p : West.Witness d}
    (hl : (loomW p).Gold w P) (hn : n.Gold e P) (tw : (loomW p).Twins n)
    (hw : p.Perfect θ P g) :
    (n.x e P cut).Summit d 1 := by
  have hw' (u : ℝ) (hu : Side.e.wick ≤ u) : Side.w.wick ≤ u+2 :=
    (show Side.w.wick = Side.e.wick + 2 by
      norm_num [Side.wick, Side.σ, Side.ch, Ch.sgn]).le.trans (add_le_add_left hu 2)
  refine summit_shift ((loomW p).x w P 0) ((loomW p).x' w P 0)
    (n.x e P 0) (n.x' e P 0) rfl (δ := 2) bE neg
    (fun _ hu => (hl.here.red (hw' _ hu)).duo)
    (fun _ hu => (hn.here.red hu).duo)
    (fun u hu => Loom.conveys sh hl hn tw (hw' _ hu)
      (show u = u + 2 + 2 * (-1) by ring))
    (fun u hu => Loom.conveys sh hn hl tw.symm hu
      (show u + 2 = u + 2 * 1 by ring)) ?_
  rw [show cut + 2 = West.cut from sub_add_cancel _ _]
  have hf : (p.x P).Frozen level := (hl.here.red bW).front.frozen
  exact (summit_iff hf).mpr ⟨hw.gap, p.R, hw.reads, hw.action⟩

lemma lacing [FluxAPI] [ReciprocityAPI] [Trim.API]
    (sh : Shuttle) {γ s v}
    (hl : (loomW b.toWitness).Gold w P) (hn : (East.loom γ s v).Gold e P)
    (tw : (loomW b.toWitness).Twins (East.loom γ s v))
    (hw : b.Valid θ P g) {t : Trim d} (ht : t.Backed γ P (East.cell s v) 600000 East.opp)
    (hd : t.D1 γ P (East.cell s v) = 0) :
    ∃ z : Fin d → U, Supported P b z ∧
      Laced P b.u v (b.incoming P) z
        (fun i => t.Y γ P (East.cell s v) (unit i))
        (fun i => t.Z γ P (East.cell s v) East.opp (unit i)) := by
  let y := t.Y γ P (East.cell s v)
  let q := t.Z γ P (East.cell s v) East.opp
  have useY := ht.toPrimed.uses
  have test := ht.tests
  have yp a : Function.Periodic (y a) P := (useY.one a).tube.periodic
  have qp a : Function.Periodic (q a) P := (test.tube a).periodic
  have ey a := useY.Y_sol hd a
  have eq a := test.Z_sol hd a
  have hy : Family ((East.loom γ s v).x e P cut) y := by
    refine ⟨⟨map_add _, map_smul _, yp⟩,
      fun a _ _ _ => (ey a).mono (subset_univ _),
      (injective_iff_map_eq_zero y).mpr (fun a hz => useY.Y_inj a fun _ _ _ => ?_)⟩
    exact congrFun (congrFun hz _) _
  have hq : Family ((East.loom γ s v).x' e P cut) (backwards ∘ₗ q) := by
    refine ⟨⟨map_add _, map_smul _, fun a r => ?_⟩,
      fun a _ _ _ => (eq a).mono (subset_univ _),
      (injective_iff_map_eq_zero _).mpr (fun a hz => test.Z_inj a fun r x _ => ?_)⟩
    · change q a (-(r+P)) = q a (-r)
      rw [neg_add]
      exact (qp a).neg _
    · have h0 : q a (- -r) x = 0 := congrFun (congrFun hz (-r)) x
      rw [neg_neg] at h0
      exact h0
  have hs := east_summit sh hl hn tw hw.toPerfect
  obtain ⟨z, hz, lace⟩ := east_lace sh hl hn tw hw hs hy
  have west := west_lace sh hl hn tw hw hs hq
  have hx : (b.x P).Frozen level := (hl.here.red bW).front.frozen
  have hf := (hx.spectral.atGap hw.gap).frame hw.reads
  refine ⟨z, hz, west, lace,
    fun _ => cd_of_global (hf.mode_global _),
    fun i => cd_of_class (hz.test.cd i),
    fun _ => cd_of_class (ey _).smooth, ?_, ?_,
    hz.test.twist, fun _ => yp _, fun _ => qp _, ?_, hz.inside⟩
  · intro i
    apply cd_of_class
    rw [← Ground.rev_rev (q (unit i))]
    exact (eq _).smooth.rev (fun _ _ => trivial)
  · intro i a
    refine (hf.mode_twists (unit i) a).trans ?_
    rw [hw.action, map_smul]
    rfl
  · exact fun i => Bound.inside (useY.one _).tube.safe
      (fun _ => ((ey _).smooth.space (mem_univ _)).continuous)

variable [PanelAPI] [ClipAPI] [Gear.TurnAPI] [Bichar.ChangeAPI]
  [Gear.ZephyrAPI] [Machine.DualAPI] [ThermostatAPI] [Gear.ThermalLaw]
  [East.BaseAPI] [West.BaseAPI] [PDE.FinitePropagation] [CovarianceAPI]

omit [Micro.ParaPhysAPI] [API] [SeamAPI] [Green.Dichotomy] in
lemma link {p : West.Witness d} (hw : p.Perfect θ P g)
    {γ s v} (hm : Match θ P p.u γ s v) :
    (loomW p).Gold w P ∧ (East.loom γ s v).Gold e P ∧
      (loomW p).Twins (East.loom γ s v) :=
  have tw : (loomW p).Twins (East.loom γ s v) :=
    fun _ hx => hm.metric (lens_zone hx e)
  have hn := hm.stable.gold ⟨hm.gauge, fun _ hx => hm.vacuum (lens_zone hx e)⟩
  ⟨hw.toStable.gold hm.stable.high hw.ready_all
    ⟨hw.gauge, tw.symm.vacuum_rev hn.toSilver⟩, hn, tw⟩

public theorem crossing [FluxAPI] [ReciprocityAPI] [Trim.API] [WardAPI] [GeometryAPI] :
    BridgeAPI where
  transfer hw _ _ _ hm := by
    obtain ⟨hl, hn, tw⟩ := link hw hm
    obtain ⟨gap, R, read, act⟩ := (summit_iff (hn.here.red bE.le).front.frozen).mp
      (east_summit shuttle hl hn tw hw)
    exact ⟨R, ⟨hm.stable, by norm_num [West.cut], gap, read⟩,
      fun x => (act x).trans (one_smul ..)⟩
  testers hw _ _ _ hm :=
    let ⟨hl, hn, tw⟩ := link hw.toPerfect hm
    lacing shuttle hl hn tw hw

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Reflection.crossing

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection
