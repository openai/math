module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelTrace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelForce

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafeExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymLength
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Silk
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
-- Test-function bounds; also brings in background on the kernel,
-- tail, and calculus used below.
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelTape
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccelOp

-- end internal

/-!
# Flat ideals, radial cutoffs and polynomially costly coefficients (V J6.3)

A `Flat` function is smooth in ordinary space, compactly supported
inside a deck (the closed wedge), jets zero at its axis. After removing
a radial neighborhood of the axis (`keep`) we still have such a function.
The difference, and terms with derivative hitting the cutoff, are tiny
as cutoff scale tends to infinity (in the sense of `ZTiny`). The
`Flat` and `ZTiny` classes are stable under multiplication by fields
with polynomial derivatives (`Rock`). The metric on the deck, also its
low derivatives, satisfy this polynomiality by H3 and the estimate on
the thin band that some fixed power of radius is bounded by a constant
times ρ.

We use `Rapid` and `rapid_taylor` from `Silk`. Thus even `ZTiny`
estimates enjoy radial gains, allowing us to multiply by the singular
coefficients. At the end, stress-to-acceleration conversion falls
under the same calculus, so retarded projections of tiny stresses
are negligible.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance Source.Config

open scoped ContDiff
open Filter Topology

open Wedge Set

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {D : Drum} {K : Scale}
  {x : ℋ (X 4)}

/-! ## Polynomial derivative cost calculus -/

-- begin internal

structure Spot (D : Drum) (x : ℋ (X 4)) : Prop where
  punct : Ev (x ∈ D.wedge ∩ D.punct)
  time : ordinary.Dom (x 0) 1

namespace Spot
variable (hx : Spot D x)
include hx

lemma safe {S} (hs : IsClosed S) (h : D.wedge ⊆ S) : ordinary.Safe S x := by
  have hb : ordinary.Dom x 1 := by
    dominance only [hx.time, hx.punct.mono fun h => wedge_norm h.1]
  exact (hb.safe_univ_ord.closed hs (hx.punct.mono fun hx => h hx.1)).mono inter_subset_right

lemma bdd : ordinary.Dom (rad D x) 1 :=
  (hx.safe isClosed_univ (subset_univ _)).dom_of_continuousOn (rad_cont D).continuousOn

lemma pos : Ev (0 < rad D x) := hx.punct.mono fun h => (rad_pos_iff _ _).mpr h.2
end Spot

lemma rock_easy {S} (hs : IsClosed S) (h : D.wedge ⊆ S)
    {g : X 4 → V} (hg : COn ⊤ g S) : Rock D g where
  continuous _ hx := (hg _ (h hx)).continuousAt.continuousWithinAt
  smooth _ hx := hg _ (h hx.1)
  sym := ⟨0, fun _ hx ht => by simpa using (Spot.safe ⟨hx, ht⟩ hs h).sym hg⟩

/-- Can use a larger exponent. -/
lemma Rock.flexible {g : X 4 → V} (hg : Rock D g) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ x : ℋ (X 4), Ev (x ∈ D.wedge ∩ D.punct) →
      ordinary.Dom (x 0) 1 → ordinary.Sym ⊤ g x (fun _ => (rad D x)⁻¹ ^ m) 1 := by
  obtain ⟨n, hn⟩ := hg.sym
  refine ⟨n, fun m hm x hx ht => (hn x hx ht).cost fun _ => ?_⟩
  have hr : Spot D x := ⟨hx, ht⟩
  dominance only [hr.bdd, hr.pos, hm]

-- end internal

namespace Rock
variable {g : X 4 → V}

public lemma of_cOn (hd : D.Sound) (hg : COn ⊤ g D.wedge) : Rock D g := /-impl-/
  rock_easy hd.isClosed_wedge (Subset.refl _) hg

public lemma post [FiniteDimensional ℝ V] (hg : Rock D g) (hd : D.Sound)
    {p : V → W} (hp : ∀ x ∈ D.wedge, CAt ⊤ p (g x)) :
    Rock D (fun x => p (g x)) := /-impl-/
  { continuous _ hx :=
      (hp _ hx).continuousAt.comp_continuousWithinAt (hg.continuous _ hx)
    smooth _ hx := (hp _ hx.1).comp _ (hg.smooth _ hx)
    sym :=
      let ⟨n, hn⟩ := hg.sym
      ⟨n, fun x hx ht => (hn x hx ht).smooth (S := g '' D.wedge)
        (by rintro _ ⟨_, hy, rfl⟩; exact hp _ hy)
        ((Spot.safe ⟨hx, ht⟩ hd.isClosed_wedge (Subset.refl _)).map hg.continuous (mapsTo_image ..))⟩ }

public lemma prodMk (hg : Rock D g) {h : X 4 → W} (hh : Rock D h) :
    Rock D (fun x => (g x, h x)) := /-impl-/
  { continuous := hg.continuous.prodMk hh.continuous
    smooth _ hx := (hg.smooth _ hx).prodMk (hh.smooth _ hx)
    sym :=
      let ⟨n, hn⟩ := hg.flexible
      let ⟨m, hm⟩ := hh.flexible
      ⟨max n m, fun x hx ht => (hn _ (le_max_left ..) x hx ht).prodMk
        (hm _ (le_max_right ..) x hx ht)⟩ }

public lemma pi {ι : Type} [Fintype ι] {p : X 4 → ι → V} (hp : ∀ i, Rock D (fun x => p x i)) :
    Rock D p := /-impl-/
  { continuous := continuousOn_pi.mpr fun i => (hp i).continuous
    smooth _ hx := contDiffAt_pi.mpr fun i => (hp i).smooth _ hx
    sym := by
      choose n hn using fun i => (hp i).flexible
      exact ⟨Finset.univ.sup n, fun x hx ht =>
        .pi fun i => hn i _ (Finset.le_sup (f := n) (Finset.mem_univ i)) x hx ht⟩ }

end Rock

/-! ## Metric costs -/

open ER Tail Aug
variable {c : Source.Config} [c.Ready] {s : Station c}

-- begin internal

theorem rock_of_ws {f : X 4 → V} {b : ℝ} (hd : D.Sound) (hb : 0 ≤ b)
    (hc : ContinuousOn f D.wedge) (hs : COn ⊤ f (D.wedge ∩ D.punct))
    (hf : WSmooth ordinary D univ 1 b f) : Rock D f := by
  obtain ⟨n, hn⟩ := slim_gain hd 1
  refine ⟨hc, hs, n, fun x hm ht => ?_⟩
  have hp : Spot D x := ⟨hm, ht⟩
  by_cases hx : Ev (x ∈ D.strip)
  · have hx : Strip D x := hx.and (hm.mono And.right)
    refine (hf.strip (Ev.all hd) hb (hx.mono fun h => ⟨trivial, h⟩)).cost fun i => ?_
    have h := hn (hx.rho_pos hd) (hx.rho_bdd hd) (hx.rad_dom hd)
    dominance only [hx.cost_upper hd i, h, hp.pos, hx.rho_pos hd]
  · refine (hf.outside x ?_).cost (fun _ => by dominance only [hp.pos, hp.bdd])
    evt [hm, Ev.not_iff.mpr hx] with hm hx
    exact ⟨trivial, hm.1, hx⟩

-- end internal

/-- Metric jets of low order are `Rock`: their `WSmooth` exponent is still
positive, so on the strip we get bounded amplitude and derivative costs
controlled in terms of ρ and hence `rad`. -/
public lemma rock_metric (hd : s.Deck D) (w : List (Fin 4)) (hw : w.length ≤ 5) :
    Rock D (pds w s.orbit.pull) := /-impl-/ by
  have h (v : List (Fin 4)) :
      WSmooth ordinary D univ 1 (Source.m s.v - v.length) (pds v s.orbit.pull) := by
    induction v with
    | nil => simpa using hd.pull.smooth
    | cons i v ih =>
      rw [pds_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ← sub_sub]
      exact ih.partial_deriv (Tidy.const _ hd.nest.sturdy.choose_spec) (.all Past.univ) i
  have hj : w.length ≤ mid c := by budget c [hw]
  refine rock_of_ws hd.sound ?_ ?_ (fun _ hx => (hd.pull_smooth _ hx).pds w le_top) (h w)
  · budget c [hw, hd.good.source.m_large]
  · intro x hx
    have hr : CAt w.length s.orbit.pull x :=
      cAt_pullTen ((hd.phi _ trivial).lower le_top)
        ((hd.host.solves.reg.g _ ⟨x, ⟨hx, trivial⟩, rfl⟩).lower (by exact_mod_cast hj))
    exact (hr.pds (l := 0) w (by simp)).continuousAt.continuousWithinAt

/-! ## Multiplying -/

public lemma Flat.test {f : X 4 → V} (hf : Flat D f) : Weak.Test D.wedge f := /-impl-/
  ⟨contDiff_iff_contDiffAt.mpr (fun x => hf.smooth x trivial), hf.compact, hf.supp⟩

-- begin internal

/-- Rapid decay pays polynomial losses, even for derivatives of the product. -/
lemma Rapid.pay {a : ℋ ℝ} {f : ℋ (X 4 → V)} (hf : Rapid (rad D x) f x a)
    (hx : Spot D x) {m : ℕ} {g : ℋ (X 4 → V →L[ℝ] W)}
    (hg : ordinary.Sym ⊤ g x (fun _ => (rad D x)⁻¹ ^ m) (rad D x)⁻¹)
    (w) (n : ℕ) :
    ordinary.Dom (pds w (fun y => g y (f y)) x) (a * rad D x ^ n) := by
  have h := hg.eval ((hf (n + 1 + m * w.length)).cost (fun _ => by
    dominance only [hx.bdd, hx.pos]))
  refine (h.bound w le_top).trans ?_
  simp only [List.map_const', List.prod_replicate]
  dominance only [hx.pos]

lemma Rapid.pay_rock {a : ℋ ℝ} {f : ℋ (X 4 → V)} (hf : Rapid (rad D x) f x a)
    (hx : Spot D x) {g : X 4 → V →L[ℝ] W} (hg : Rock D g) (w) (n : ℕ) :
    ordinary.Dom (pds w (fun y => g y (f y)) x) (a * rad D x ^ n) :=
  let ⟨_, h⟩ := hg.sym
  hf.pay hx ((h x hx.punct hx.time).mono (by dominance only [hx.pos, hx.bdd])) w n

lemma Flat.rapid {f : X 4 → V} (hf : Flat D f) : Rapid (rad D x) f x :=
  rapid_taylor (fun _ => .all (hf.zero ..)) (fun y _ =>
    ordinary.sym_of_compactSupport hf.compact hf.test.smooth y)

lemma ZTiny.rapid {f : ℋ (X 4 → V)} (hf : ZTiny K D f) (b : ℝ) :
    Rapid (rad D x) f x (K.val ^ b) := by
  refine rapid_taylor (fun _ => hf.flat.mono fun h => h.zero ..) fun y _ =>
    ⟨.of_ev (hf.flat.mono fun h => h.smooth _ trivial), fun w _ _ => ?_⟩
  simp only [List.map_const', List.prod_replicate, one_pow, mul_one]
  exact .of_le ((hf.negl w y (b - 1) b (sub_lt_self _ zero_lt_one)).mono
    fun h => h.trans (le_abs_self _))

theorem map_support (f : X 4 → V) (g : X 4 → V →L[ℝ] W) :
    Function.support (fun x => g x (f x)) ⊆ Function.support f :=
  fun _ h he => h (by simp only [he, map_zero])

theorem map_ts (f : X 4 → V) (g : X 4 → V →L[ℝ] W) :
    tsupport (fun x => g x (f x)) ⊆ tsupport f :=
  closure_mono (map_support f g)

-- For product errors, enough to check on punctured wedge at bounded times.

lemma tiny_map {f : ℋ (X 4 → V)} {g : ℋ (X 4 → V →L[ℝ] W)}
    (hf : Ev (Flat D (fun x => g x (f x))))
    (ht : ∃ S, IsCompact S ∧ Ev (tsupport f ⊆ S))
    (hb : ∀ x : ℋ (X 4), Spot D x → ∀ w, K.Negl (pds w (fun y => g y (f y)) x)) :
    ZTiny K D (fun x => g x (f x)) := by
  obtain ⟨S, hS, hs⟩ := ht
  have ht : Ev (tsupport (fun x => g x (f x)) ⊆ S) := hs.mono fun h => (map_ts f g).trans h
  refine ⟨hf, ⟨S, hS, ht⟩, fun w x => ?_⟩
  by_cases hz : Ev (pds w (fun y => g y (f y)) x = 0)
  · exact Scale.Negl.zero.congr (hz.mono Eq.symm)
  have e : Ev (x ∈ D.wedge ∩ D.punct ∧ x ∈ S) := by
    evt [hf, ht, Ev.not_iff.mpr hz] with hf ht hz
    obtain ⟨hs, hp⟩ := locate (hf.zero _) hz
    exact ⟨⟨hf.supp hs, hp⟩, ht hs⟩
  have safe : ordinary.Safe S x := .of_compact hS (e.mono And.right)
  exact hb x ⟨e.mono And.left, safe.dom_of_continuousOn (continuous_apply _).continuousOn⟩ w

-- end internal

/-- Stability under linear multiplication by a polynomial-cost coefficient. -/
public theorem Flat.app {f : X 4 → V} (hf : Flat D f) {g : X 4 → V →L[ℝ] W}
    (hg : Rock D g) : Flat D (fun x => g x (f x)) := /-impl-/ by
  refine Falls.flat ?_ (hf.compact.mono (map_support ..))
  refine ⟨fun t => by rw [show f _ = 0 from hf.zero [] t, map_zero],
    (map_ts ..).trans hf.supp,
    (fun _ hx => (hg.smooth _ hx).clm_apply (hf.smooth _ trivial)), fun t x hx hp w _ => ?_⟩
  have hs : Spot D x := ⟨hp, (hx.post (continuous_apply _).continuousAt).dom⟩
  simpa using hf.rapid.pay_rock hs hg w 2

public lemma ZTiny.app {f : ℋ (X 4 → V)} (hf : ZTiny K D f)
    {g : X 4 → V →L[ℝ] W} (hg : Rock D g) :
    ZTiny K D (fun x => g x (f x)) := /-impl-/ by
  refine tiny_map (hf.flat.mono fun h => h.app hg) hf.compact (fun x hx w b => ?_)
  exact .of_dom (.of_ordinary (by simpa using (hf.rapid b).pay_rock hx hg w 0))

/-! ## Radial cutoffs -/

public lemma keep_zero {k : ℝ} {x : X 4} (h : k * rad D x < 1) : keep D k =ᶠ[𝓝 x] 0 := /-impl-/ by
  filter_upwards [(continuous_const.mul (rad_cont D)).continuousAt.eventually
    (gt_mem_nhds h)] with y hy
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos_of_le hy.le)

public lemma keep_one {k : ℝ} {x : X 4} (h : 2 < k * rad D x) : keep D k =ᶠ[𝓝 x] 1 := /-impl-/ by
  filter_upwards [(continuous_const.mul (rad_cont D)).continuousAt.eventually
    (lt_mem_nhds h)] with y hy
  exact Real.smoothTransition.one_of_one_le
    (le_sub_iff_add_le.mpr (by rw [one_add_one_eq_two]; exact hy.le))

public lemma keep_smooth (D : Drum) (k : ℝ) : COn ⊤ (keep D k) univ := /-impl-/ by
  intro x _
  by_cases hx : x ∈ D.punct
  · exact Real.smoothTransition.contDiff.contDiffAt.comp _
      ((contDiffAt_const.mul (rad_reg hx)).sub contDiffAt_const)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (keep_zero (by rw [at_axis hx, rad_axis]; simp))

-- begin internal

theorem rad_sym (hp : Ev (x ∈ D.punct)) :
    ordinary.Sym ⊤ (rad D) x (fun _ => (rad D x)⁻¹) (rad D x) := by
  have pos := hp.mono fun h => (rad_pos_iff _ _).mpr h
  have h : ordinary.Drift ⊤ D.rel x (fun _ => (rad D x)⁻¹) (rad D x) :=
    .sub (.of_linear (X.tailL 3) (fun _ => by dominance only [pos])) (.const _)
  exact h.length .refl pos

theorem keep_sym (K : Scale) (hp : Ev (x ∈ D.punct))
    (h : Ev (K.val * rad D x ≤ 2)) :
    ordinary.Sym ⊤ (keep D K.val) x (fun _ => (rad D x)⁻¹) 1 := by
  have pos := hp.mono fun h => (rad_pos_iff _ _).mpr h
  have g : ordinary.Sym ⊤ (fun y => K.val * rad D y - 1) x
      (fun _ => (rad D x)⁻¹) 1 :=
    (((Gauge.Sym.const .refl).mul (rad_sym hp)).mono (by dominance only [pos, h])).sub (.fixed _)
  exact g.smooth (fun _ _ => Real.smoothTransition.contDiff.contDiffAt) g.val.safe_univ_ord

theorem Flat.smul {f : X 4 → V} (hf : Flat D f)
    {g : X 4 → ℝ} (hg : COn ⊤ g univ) :
    Flat D (fun x => g x • f x) := by
  let L : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ
  exact hf.app (g := fun x => L (g x)) (rock_easy isClosed_univ (subset_univ _)
    (fun x hx => L.contDiff.contDiffAt.comp _ (hg x hx)))

/-- A multiplier localized to the shrinking tube can turn rapid decay
in the radius into arbitrary gains in the tube scale. -/
theorem cut_general {f : X 4 → V} (hf : Flat D f)
    {g : ℋ (X 4 → ℝ)} (hc : Ev (COn ⊤ g univ))
    (hs : Ev (∀ x, 2 < K.val * rad D x → g =ᶠ[𝓝 x] 0))
    (hb : ∀ x : ℋ (X 4), Spot D x → Ev (K.val * rad D x ≤ 2) →
      ordinary.Sym ⊤ g x (fun _ => (rad D x)⁻¹) (rad D x)⁻¹) :
    ZTiny K D (fun x => g x • f x) := by
  let L : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ
  refine tiny_map (f := f) (g := fun x => L (g x)) (hc.mono hf.smul)
    ⟨_, hf.compact, Ev.all (fun h => h)⟩ ?_
  intro x hx w
  by_cases he : Ev (K.val * rad D x ≤ 2)
  · have hg : K.Bd (-1) (rad D x) := by dominance only [hx.pos, he]
    intro b
    obtain ⟨n, hn⟩ := exists_nat_gt (-b)
    have h := hf.rapid.pay (g := fun y => L (g y)) (m := 1) hx
      (by simpa using (hb x hx he).clm L) w n
    dominance only [hg, hn, h]
  · refine Scale.Negl.zero.congr ?_
    evt [hs, Ev.not_iff.mpr he] with hs he
    refine ((pds_congr w ?_).trans (pds_zero w)).symm
    filter_upwards [hs x (lt_of_not_ge he)] with y hy
    simp [hy]

-- end internal

public lemma Flat.keep_smul {f : X 4 → V} (hf : Flat D f) (k : ℝ) :
    Flat D (fun x => keep D k x • f x) := /-impl-/
  hf.smul (keep_smooth D k)

section
variable {f : X 4 → V}

/-- Error of cutting out a shrinking radial tube. -/
public lemma Flat.cut (hf : Flat D f) (K : Scale) :
    ZTiny K D (f - fun x => keep D K.val x • f x) := /-impl-/ by
  have eq (k : ℝ) : f - (fun x => keep D k x • f x) =
      (fun x => (1 - keep D k x) • f x) := by
    funext x
    rw [sub_smul, one_smul]
    rfl
  simp_rw [eq]
  refine cut_general hf (Ev.all fun _ h => contDiffAt_const.sub (keep_smooth _ _ _ h))
    (Ev.all fun x h => (keep_one h).mono fun _ he => sub_eq_zero.mpr he.symm) ?_
  intro x hx he
  exact ((Gauge.Sym.fixed _).sub (keep_sym K (hx.punct.mono And.right) he)).mono
    (by dominance only [hx.bdd, hx.pos])

/-- Error-type bound when differentiating a cutoff. -/
public lemma Flat.pd_keep (hf : Flat D f) (K : Scale) (i : Fin 4) :
    ZTiny K D (fun x => pd i (keep D K.val) x • f x) := /-impl-/ by
  refine cut_general hf (Ev.all fun _ h => (keep_smooth _ _ _ h).pd i le_top)
    (Ev.all fun x h => (keep_one h).eventually_nhds.mono fun _ he =>
      (pd_congr i he).trans (pd_const _ _)) ?_
  intro x hx he
  simpa using (keep_sym K (hx.punct.mono And.right) he).pd (l := ⊤) i le_top

end

/-! ## Retarded functional -/

-- begin internal

lemma accelOp_rock (hd : s.Deck D) : Rock D (accelOp ∘ s.orbit.pull) :=
  (rock_metric hd [] (by simp)).post hd.sound (fun _ hx => accelOp_cAt (hd.temporal hx))

/-- Acceleration corresponding to a stress (in aligned coordinates). -/
def fire (s : Station c) (f : TenF) : TenF :=
  fun x => accelOp (s.orbit.pull x) (f x)

omit [c.Ready] in
lemma labFromStress_add (s : Station c) (f g : TenF) :
    s.labFromStress (f + g) = s.labFromStress f + s.labFromStress g := by
  change pullTen _ (fire s (f + g)) = _
  rw [show fire s (f + g) = fire s f + fire s g from funext fun _ => map_add (accelOp _) _ _,
      pullTen_add]
  rfl

-- end internal

public lemma Flat.transient {f : TenF} (hf : Flat D f) (hd : s.Deck D) :
    Kernel.Transient c (s.labFromStress f) := /-impl-/
  have ht : Flat D (fire s f) := hf.app (accelOp_rock hd)
  hd.good.lab_transient ht.test

public lemma flux_add {f g : TenF} (hd : s.Deck D) (hf : Flat D f) (hg : Flat D g) :
    s.orbit.retU (s.labFromStress (f + g)) =
      s.orbit.retU (s.labFromStress f) + s.orbit.retU (s.labFromStress g) := /-impl-/ by
  rw [labFromStress_add, hd.good.host.dynamics.retU_add (hf.transient hd) (hg.transient hd)]

/-- Unstable retarded response to a tiny stress is negligible. -/
public lemma ZTiny.flux {f : ℋ TenF} (hf : ZTiny K D f) (hd : s.Deck D) :
    K.Negl (s.orbit.retU (s.labFromStress f)) := /-impl-/ by
  have ht : ZTiny K D (fire s f) := hf.app (accelOp_rock hd)
  obtain ⟨_, ha, hb⟩ := ht.compact
  refine hd.good.lab_tiny ha ?_ ht.negl
  evt [ht.flat, hb] with t b
  exact { t.test with supp := b }

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH
