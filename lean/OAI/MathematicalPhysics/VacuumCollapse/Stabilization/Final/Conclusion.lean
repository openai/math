module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.FinalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Split
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Stability.API
public import OAI.MathematicalPhysics.VacuumCollapse.IVTaylorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish.API
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraSpectrum
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Final

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Final split, tuning and claims

Conclude from the matrix disk. Apply the splitting theorem with
the geometric side conditions. Take a sufficiently short interval
of the resulting marginal path. Apply the return, continuity and
obstruction results along this path (at its origin for B).

Read the quadratic coefficient both via the forced linear equation
(for the physical obstruction and the branching problem) and from
actual nonlinear Cauchy evolution (for the direct dynamical assertion).

For C we also supply the station results for any new reduced root
close to our path: physical consistency, spectral bounds with its
own action on the finite-dimensional block.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.UPar
open Stabilization.Branching

open Set Filter Stabilization.Public SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha
open scoped Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "Op" d:arg => V d →L[ℝ] V d
local notation "U" => Ground (Ten ℝ)

variable {d : ℕ}

/-! ## The split -/

section

/-- Family just after splitting and tuning. -/
structure Trail (G : Network) (A : Op d) (Q : V d →L[ℝ] Op d)
    (θ : Turf) (c : Common) (β : ℝ) (R : East.Reader d)
    (p : ℝ → Cylinder) (ε : ℝ) : Prop where
  pos : 0 < ε
  neg : β < 0
  cue {σ : ℝ} : σ ∈ Ico 0 ε → Cue G θ c (p σ)
  varies {σ : ℝ} : σ ∈ Ico 0 ε → Varies θ c.P p σ
  hit {σ : ℝ} : σ ∈ Ico 0 ε → Hit θ c β R (p σ) (1 + σ • A)
  tuned {σ : ℝ} : σ ∈ Ico 0 ε → square c β R (p σ) = Q
  separated {σ : ℝ} : σ ∈ Ico 0 ε → ∀ z ∈ eig (1 + σ • A), Real.exp (β * c.P) < ‖z‖
  index {σ : ℝ} : σ ∈ Ioo 0 ε → ReturnIndex 0 (1 + σ • A)
  radius : ∃ δ > (0 : ℝ), RadiusWorks θ c.P δ (p 0).u (p 0).v
      (p 0).west.locus (p 0).east.locus ∧
    ∀ σ ∈ Ico 0 ε, Iso (branchLevel θ) univ ((p σ).u - (p 0).u) δ ∧
      Iso (branchLevel θ) univ ((p σ).v - (p 0).v) δ

def exampleOf (θ : Turf) (c : Common) (β : ℝ) (R : East.Reader d)
    (p : ℝ → Cylinder) (ε : ℝ) : Example d where
  P := c.P
  S := θ.Splan
  ε := ε
  cyl := p
  step σ := Physics.step c.γ c.P β (p σ).east (p σ).v
  block σ := Physics.block c.γ c.P β (p σ).east (p σ).v R

variable {G : Network} {θ : Turf} {c : Common} {β : ℝ}

lemma Varies.comp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {g : Y → Cylinder} {x : X} {P : ℝ}
    (h : Varies θ P g (f x)) (hc : ContinuousAt f x) :
    Varies θ P (g ∘ f) x :=
  fun _ hy => h _ (hc.tendsto.comp hy)

theorem Avenue.trail [East.BaseAPI] [Return.API] [Square.API]
    {n : ℕ} {p : (Op n) → Cylinder} {R : East.Reader n}
    (h : Avenue G d θ c β R p) (hd : 0 < d)
    (A : Op d) (Q : V d →L[ℝ] Op d) (ha : Hurwitz A) (symm : ∀ x y, Q x y = Q y x) :
    ∃ (β' : ℝ) (R' : East.Reader d) (p' : ℝ → Cylinder) (ε : ℝ),
      Trail G A Q θ c β' R' p' ε := by
  obtain ⟨b, hb, R', m, ⟨_, S, hS, lip⟩, path⟩ := Split.realize hd A Q symm
    _ _ h.neg (h.disk.mono fun _ hd => ⟨hd.2.2.frame, hd.2.2.linear⟩)
    h.armed h.lip h.disk
  have hp : 0 < c.P := zero_lt_one.trans_le h.disk.self_of_nhds.2.2.frame.one
  have hev : ∀ᶠ σ in 𝓝 (0 : ℝ),
      Cue G θ c ((p ∘ m) σ) ∧ Varies θ c.P (p ∘ m) σ ∧
        Hit θ c b R' ((p ∘ m) σ) (1 + σ • A) ∧ square c b R' ((p ∘ m) σ) = Q := by
    filter_upwards [path, eventually_eventually_nhds.mpr hS] with σ hσ hSσ
    obtain ⟨⟨hc, hv, -⟩, hf, hl, ht⟩ := hσ
    exact ⟨hc, hv.comp (lip.continuousOn.continuousAt hSσ), ⟨hf, hl⟩, ht⟩
  have sep := (show Tendsto (fun σ : ℝ => 1 + σ • A) (𝓝 0) (𝓝 1) from by
      simpa using (show Continuous (fun σ : ℝ => 1 + σ • A) from by fun_prop).tendsto 0).eventually
    (eventually_large_eig (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hb.2 hp)))
  have idx := eventually_nhdsWithin_iff.mp ha.eventually_index
  have h0 := hev.self_of_nhds
  obtain ⟨δ, hd, rad⟩ := h0.1.robust
  have small : ∀ᶠ σ in 𝓝 (0 : ℝ),
      Iso (branchLevel θ) univ (((p ∘ m) σ).u - ((p ∘ m) 0).u) δ ∧
        Iso (branchLevel θ) univ (((p ∘ m) σ).v - ((p ∘ m) 0).v) δ :=
    eventually_iff_near.mpr fun _ hy =>
      ((Iso_valid.evValid.little_one.mp (h0.2.1 _ hy).1 _ hd).and
        (Iso_valid.evValid.little_one.mp (h0.2.1 _ hy).2.field _ hd)).mono
        fun hi => ⟨Iso_of_le hi.1 (Nat.sub_le ..), Iso_of_le hi.2 (Nat.sub_le ..)⟩
  obtain ⟨ε, he, spec⟩ := exists_Ico_subset_of_mem_nhds
    (hev.and (sep.and (idx.and small))) ⟨1, one_pos⟩
  exact ⟨b, R', p ∘ m, ε, he, hb.2, fun hs => (spec hs).1.1, fun hs => (spec hs).1.2.1,
    fun hs => (spec hs).1.2.2.1, fun hs => (spec hs).1.2.2.2, fun hs => (spec hs).2.1,
    fun hs => (spec (Ioo_subset_Ico_self hs)).2.2.1 hs.1,
    δ, hd, rad, fun _ hs => (spec hs).2.2.2⟩

end

variable {G : Network} {A : Op d} {Q : V d →L[ℝ] Op d}
  {θ : Turf} {c : Common} {β : ℝ} {R : East.Reader d} {p : ℝ → Cylinder} {ε : ℝ}

/-! ## Continuity -/

theorem Trail.continuous [East.BaseAPI] [Return.API]
    (h : Trail G A Q θ c β R p ε)
    {σ : ℝ} (hs : σ ∈ Ico 0 ε) :
    (exampleOf θ c β R p ε).Continuous σ := by
  have frame := (h.hit hs).frame
  have klo : ⌈0.02 * θ.Splan⌉₊ ≤ level θ := by upar at frame.valid.tower
  refine ⟨?_, ?_, fun x => ?_⟩
  · intro e he
    apply eventually_nhdsWithin_of_eventually_nhds
    exact eventually_iff_near.mpr fun _ hy =>
      (Iso_valid.evValid.little_one.mp (h.varies hs _ hy).1 e he).mono
        fun hi => Iso_of_le hi klo
  · intro e he
    apply eventually_nhdsWithin_of_eventually_nhds
    exact eventually_iff_near.mpr fun _ hy =>
      Iso_valid.evValid.little_one.mp ((h.varies hs _ hy).2.lower klo).field e he
  · intro e he
    apply eventually_nhdsWithin_of_eventually_nhds
    refine eventually_iff_near.mpr fun _ hy => ?_
    have hi : 0.01 * θ.Splan ≤ East.precision (level θ) := by
      unfold East.precision
      upar at frame.valid.tower
    have emb := (frame.nearby (h.varies hs _ hy).2).emb (by upar at frame.valid.tower)
      (hi.trans (le_add_of_nonneg_right zero_le_one)) (.inl hi) x
    exact (Shop.state_valid.evValid.little_one.mp emb e he).mono fun ha => ha.2

/-! ## Quadratic -/

section

theorem force_eq [Taylor.API] {s : Setup} {u : U} {γ : ℕ}
    (hr : Ready γ univ u) (v w : U) :
    (East.cell s u).force2 γ v w =
      ((-(1/2) : ℝ) • (s.expand 0).d2F u v w) := by
  rw [Reactor.Cell.force2, neg_div]
  congr 1
  funext t x
  exact (Taylor.API.clip_eq (fun _ _ => hr _ _ trivial) v w (hr t x trivial)).1

theorem Trail.center [East.BaseAPI] [Square.API] [Taylor.API] (h : Trail G A Q θ c β R p ε) :
    PeriodBranch.Center θ c.γ c.P (level θ) (p 0).east (p 0).v β R Q := by
  have hz : (0 : ℝ) ∈ Ico 0 ε := ⟨le_rfl, h.pos⟩
  have hf := (h.hit hz).frame
  have facts := hf.packet.facts
  refine ⟨by upar at hf.valid.tower, hf, h.neg, by simpa using (h.hit hz).linear, ?_⟩
  intro x y
  rw [← h.tuned hz, square, facts.square, facts.recoil, force_eq hf.ready]
  rfl

section

variable {γ : ℕ} {P : ℝ} {h : Reactor.Cell} {k : ℕ} (facts : Square.Facts γ P β h k R)

local notation "r" => h.ret γ P β

def reco : V d →ₗ[ℝ] V d →ₗ[ℝ] Phase (Ten ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => h.recoil γ P ((r).emb R x) ((r).emb R y))
    facts.recoil_add_left (fun a x y => facts.recoil_smul_left x y a)
    (fun x y z => by rw [facts.recoil_symm x (y+z), facts.recoil_symm x y,
      facts.recoil_symm x z, facts.recoil_add_left])
    (fun a x y => by rw [facts.recoil_symm x (a • y), facts.recoil_symm x y,
      facts.recoil_smul_left])

lemma peano_uniform {K : ℝ} (hK : 0 < K) :
    ∃ C, ∀ x, ‖x‖ ≤ 1 → ∀ w,
      Square.Path γ P β h R x w → Iso (k-400) (Icc 0 P) w (K * ‖x‖) →
      (r).X (k-1000) (w.pair P - (r).emb R ((r).action R x) - reco facts x x)
        (C * ‖x‖ ^ 3) := by
  obtain ⟨C, -, -, hc⟩ := Shop.state_valid.evValid.uniform
    (p := (r).X (k-1000)) (R := Budget.base.Bound)
    (fun a : V d × U => ‖a.1‖ ≤ 1 ∧ Square.Path γ P β h R a.1 a.2 ∧
      Iso (k-400) (Icc 0 P) a.2 (K * ‖a.1‖))
    (fun a => a.2.pair P - (r).emb R ((r).action R a.1) - reco facts a.1 a.1)
    (fun a => ‖a.1‖ ^ 3)
    (by
      intro a ha
      apply facts.peano (x := a.1) (w := a.2)
      · exact .of_le (.of_forall (norm_nonneg _)) (ha.mono And.left)
      · exact ha.mono fun h => h.2.1
      · apply Iso_valid.evValid.bound_iff.mpr
        refine ⟨K, hK, ha.mono fun h => ?_⟩
        rw [abs_norm]
        exact h.2.2)
  apply ev_const.mp
  exact hc.mono fun hu => ⟨C, fun x hx w hp hw => by
    simpa [abs_pow] using hu (x, w) ⟨hx, hp, hw⟩⟩

end

lemma core {x : Phase (Ten ℝ)} {s t B : ℝ}
    (h : East.shop.state s t x B) (hs : 32 ≤ s) : DE.Core x :=
  have sub : DE.blank ⊆ ballE 0.130 :=
    fun _ hx => (torRadF_eq hx.1).trans_lt hx.2
  ⟨⟨_, Phase.gauge_of_le h.2 hs⟩, fun _ hx => h.1.1.2 _ (sub hx), fun _ hx => h.1.2.2 _ (sub hx)⟩

lemma eval_eq [ClipAPI] {γ} {u : U} (hr : Ready γ univ u) (s : Scene) :
    (clip γ).eval s u = s.F u := by
  funext t x
  exact (ClipAPI.match_ready hr (fun _ _ => trivial)).eval (hr t x trivial)

variable [Stability.API] [Square.API] [East.BaseAPI] [Return.API] [ClipAPI]

/-- Quadratic expansion on small center data. -/
lemma quadratic {q : Cylinder}
    (hf : East.Frame θ c.γ c.P (level θ) q.east q.v β R)
    (he : Physics.ReducedEq q.east q.v) :
    Quadratic (square c β R q) c.P (0.01 * θ.Splan) q (Physics.block c.γ c.P β q.east q.v R) := by
  -- Use the nonlinear solver well above spectral core level.
  obtain ⟨δ, hd, C, hC, small⟩ := Stability.API.finite hf.toBase
    (j := level θ - 40) (by upar at hf.valid.tower) (by upar at hf.valid.tower)
  obtain ⟨B, hB⟩ := hf.facts.bound
  let L := B + 1
  have hp : 0 < L := add_pos_of_nonneg_of_pos hB.emb.1 one_pos
  obtain ⟨D, err⟩ := peano_uniform hf.packet.facts (mul_pos hC hp)
  have facts := hf.packet.facts
  refine ⟨Stability.API.unique hf.toBase, reco facts, facts.recoil_symm,
    ?_, fun x y => (facts.square x y).symm, min 1 (δ / L), by positivity, D, ?_⟩
  · intro x y
    obtain ⟨C, h⟩ := facts.recoil_mem x y
    exact ⟨core h (by upar at hf.valid.tower), C,
      Phase.gauge_of_le h.2 (by upar at hf.valid.tower)⟩
  intro x hx
  obtain ⟨hx, hx'⟩ := lt_min_iff.mp hx
  have price := hB.emb.2 (x := x) le_rfl
  obtain ⟨w, hw, init⟩ := small _ (L * ‖x‖)
    (Shop.state_valid.mono (Shop.state_of_le price (by unfold East.precision; upar at hf.valid.tower))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
    ((lt_div_iff₀' hp).mp hx')
  have sol := hw.nl he
  refine ⟨w, sol, (Iso_class (Iso_of_le hw.iso (by upar at hf.valid.tower)) isOpen_univ).mono
      (subset_univ _), init,
    core ⟨hw.fits c.P trivial, hw.wave.pair _ trivial⟩ (by upar at hf.valid.tower),
    Phase.gauge_of_le (err x hx.le w ?_ ?_).2 (by upar at hf.valid.tower)⟩
  · -- Actual equations agree with extension.
    refine ⟨sol.smooth, sol.per, fun _ _ => (hw.fits _ trivial).1.2, init, ?_⟩
    erw [eval_eq hw.ready, eval_eq hf.ready]
    exact hw.eqn
  · rw [mul_assoc]
    exact Iso_mono (Iso_of_le hw.iso (by upar at hf.valid.tower)) (subset_univ _)

theorem Trail.quadratic [Physics.API] (h : Trail G A Q θ c β R p ε)
    {σ : ℝ} (hs : σ ∈ Ico 0 ε) :
    Quadratic Q c.P (0.01 * θ.Splan) (p σ) (Physics.block c.γ c.P β (p σ).east (p σ).v R) := by
  rw [← h.tuned hs]
  exact Final.quadratic (h.hit hs).frame ((h.cue hs).stage.solves (h.hit hs).frame.toBase)

end

/-! ## Output -/

/-- All the fixed-root hypotheses in C give the partial physical hypotheses. -/
lemma Stage.branch [Physics.API] [Distinguish.API]
    {P : ℝ} {γ : ℕ} {q : Cylinder} (h : Stage θ P q)
    (b : East.Base θ γ P (level θ) q.east q.v)
    {v : Ground (Ten ℝ)}
    (root : PeriodBranch.Root γ P (branchLevel θ) q.east q.v v)
    (bv : East.Stable θ γ P (branchLevel θ) q.east v) :
    Stage θ P {q with v} := by
  have solves : Physics.ReducedEq q.east v := by
    intro t x hx
    rw [root.solves]
    exact h.solves b _ _ hx
  have hc := Physics.API.clears bv h.czero
    (fun t _ hx => sub_eq_zero.mp (root.tube.safe t _ hx)) solves
  refine { h with cuff := ?_, czero := hc,
                  vacuum := (Physics.API.solve_iff bv.toBase hc).mp solves }
  have eq := Distinguish.API.collar b bv.toBase root.tube.safe root.solves
  intro z hz
  refine Eq.trans ?_ (h.cuff hz)
  exact congrArg _ (eq _ _ hz)

variable [East.BaseAPI] [Return.API] [Physics.API] [Distinguish.API] [Obstruction.API]
  [Square.API] [Stability.API] [Taylor.API] [ClipAPI]

lemma Trail.conclude (h : Trail G A Q θ c β R p ε) :
    (exampleOf θ c β R p ε).Claims G A Q ∧
    Track (exampleOf θ c β R p ε) A Q θ c.γ β R := by
  have zero : (0 : ℝ) ∈ Ico 0 ε := ⟨le_rfl, h.pos⟩
  have hc := h.cue zero
  have center := h.center
  have valid := center.frame.valid
  have height := height valid
  have hp : 0 < c.P := zero_lt_one.trans_le center.frame.one
  obtain ⟨δ, hd, rob, close⟩ := h.radius
  have clearance σ (hs : σ ∈ Ico 0 ε) :
      Clearance c.P δ (p σ).u (p σ).v (p σ).west.locus (p σ).east.locus := by
    have g := h.cue hs
    rw [g.west, ← hc.west, g.east.locus, ← hc.east.locus]
    exact rob _ _ g.stage.west.periodic (h.hit hs).frame.hall.periodic g.stage.cuff
      (close _ hs).1 (close _ hs).2
  have replies := fun σ (hs : σ ∈ Ico 0 ε) =>
    (h.cue hs).stage.respond height (h.hit hs).frame h.neg
      (east_inside (clearance _ hs) hd)
  constructor
  · refine {
      period := center.frame.one
      size := height.large
      pos := h.pos
      interior := ⟨_, _, _, _, hc.critical, fun _ hs => (h.cue hs).interior⟩
      expansion := ?_
      linear := fun _ hs => (h.hit hs).linear
      quadratic := fun _ hs => h.quadratic hs
      stable := ?_
      equipment := ⟨_, _, hc.west_right, hc.east_right, fun _ hs =>
        ⟨(h.cue hs).west, (h.cue hs).east⟩⟩
      clearance := ⟨δ, hd, clearance⟩
      continuous := fun _ hs => h.continuous hs
      obstruction := ?_ }
    · refine ⟨_, neg_pos.mpr (mul_neg_of_neg_of_pos h.neg hp),
        fun σ hs => ⟨(replies _ hs).1, ?_⟩⟩
      rw [neg_neg]
      exact ((h.hit hs).linear.symm ▸ h.separated hs :
        ∀ z ∈ eig ((East.ret c.γ c.P β (p σ).east (p σ).v).action R),
          Real.exp (β * c.P) < ‖z‖)
    · intro σ hs
      have hi : σ ∈ Ico 0 ε := Ioo_subset_Ico_self hs
      exact (replies _ hi).2 ((h.hit hi).linear.symm ▸ h.index hs)
    · obtain ⟨Q', hQ, result⟩ := Obstruction.API.property
        (Obstruction.API.spectral center.frame) hc.stage.vacuum hc.stage.czero
        h.neg center.neutral
        (show 15 ≤ 0.01 * θ.Splan from by upar at valid.tower)
        (show 0.01 * θ.Splan + 600 ≤ (level θ : ℝ) from by upar at valid.tower)
      have eq : Q' = Q :=
        ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
          (hQ v w).trans (center.quad v w)
      subst Q'
      exact result
  · refine {
      size := rfl
      center := center
      noKilling := hc.nokill
      frame := fun _ hs => (h.hit hs).frame
      czero := fun _ hs => (h.cue hs).stage.czero
      linear := fun _ hs => (h.hit hs).linear
      close := fun _ near => (h.varies zero _ near).2
      advice := ?_ }
    refine ⟨δ, hd, ?_⟩
    intro σ hs v hsmall root frame
    change σ ∈ Ico 0 ε at hs
    have stage := (h.cue hs).stage.branch (h.hit hs).frame.toBase root frame.toStable
    have inside : Inside c.P (rflip 0.123) .e v (p σ).east.locus := by
      rw [(h.cue hs).east.locus, ← hc.east.locus]
      exact east_inside (rob _ _ stage.west.periodic frame.hall.periodic stage.cuff
        (close _ hs).1 hsmall) hd
    exact ⟨stage.czero, _, _, (stage.respond (branchHeight valid) frame h.neg inside).1, rfl⟩

public theorem finalAPI [AvenueAPI] : API where
  realize {d} G A Q M hd ha symm := by
    obtain ⟨θ, c, β, n, R, p, large, avenue⟩ := AvenueAPI.build G d M
    obtain ⟨β', R', p', ε, path⟩ := avenue.trail hd A Q ha symm
    obtain ⟨claims, track⟩ := path.conclude
    exact ⟨_, large, claims, _, _, _, _, track⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Final.finalAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Final
