module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIProbe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIFill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIOptics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Smooth probe

Cf. ADS probe; going from localized compact quasimodes to a smooth
probe family. We solve exactly once; then keep the even part of the
exact solution and prescribe a new odd part *up to the localized
mixed correction*. This has third-order residual. Solving exactly
again gives the probe. Away from the packet it is mirror even to
third order; on the packet the first-order fields are entirely
explicit up to second-order errors.

The packets here include their tuning/dial parameter; both solves
are on families. Also here: integration estimates for listening to
oscillatory packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
namespace ADS.Seed.Telegraph
open scoped VacuumCollapse.Extensions.Matrix PolyFamily Ultra.Grow

open Set Filter Ultra CEFE Wave.WStable Years Probe
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section Repair
open Ultra.Extensions
open scoped RealLinear

variable [Dial] {D : Deck} {b : Pattern}

attribute [local instance] nonempty_param compact_param

/-! ## Jet bookkeeping -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cost bound throughout slab in every standard smoothness order. -/
def Cost (A : Hy ℝ) (u : Hy (Param → V 4 → E)) : Prop :=
  ∀ (p : Hy Param) (x : Hy (V 4)), Ev (x ∈ slab) →
    AllJetAt .base A (u p) x

variable {A B : Hy ℝ} {u v : Hy (Param → V 4 → E)}

omit [Dial] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.probePay {b : Budget} {x : Hy (V 4)} {n : Hy ℕ}
    {f : Hy (V 4 → E)} (h : JetAt b n A f x) (g : A ≺[b] B) :
    JetAt .base n B f x := by
  have e : jnorm n f x ≺[b] B := fun t => g (t.trans h.bound)
  exact ⟨h.cd, Budget.bound_base.mpr e.strict.bound⟩

lemma Cost.add (hu : Cost A u) (hv : Cost A v) : Cost A (u + v) :=
  fun p x hx => (hu p x hx).add (hv p x hx)

lemma Cost.sub (hu : Cost A u) (hv : Cost A v) : Cost A (u - v) :=
  fun p x hx => (hu p x hx).sub (hv p x hx)

lemma Cost.mono (hu : Cost A u) (h : A ≲ B) : Cost B u :=
  fun p x hx => (hu p x hx).mono (Budget.bound_base.mpr h)

lemma Cost.scale (hu : Cost A u) (c : ℝ) : Cost A (c • u) :=
  fun p x hx => (hu p x hx).map (c • ContinuousLinearMap.id ℝ E)

lemma Cost.eq (hu : Cost A u) (h : ∀ [UIdx], v = u) : Cost A v :=
  (show @u = @v from (funext fun i => @h i).symm) ▸ hu

lemma Cost.through (hu : Cost A u)
    (h : Ev (∀ᶠ x in 𝓝ˢ slab, ∀ p, v p x = u p x)) : Cost A v := by
  intro p x hx
  refine (hu p x hx).congr ?_
  filter_upwards [h, hx] with i hi hm
  exact (hi.filter_mono (nhds_le_nhdsSet hm)).mono fun _ hh => hh p

end

variable {A B : Hy ℝ} {u v : Hy Family}

lemma Cost.duet (hu : Cost A u) (hv : Cost B v) :
    Cost (A * B) (fun p x => duet (u p x) (v p x)) :=
  fun p x hx => (hu p x hx).bilinear Probe.duet (hv p x hx)

/-! ## Exact solution step

The support notion at each stage is equality with W through a
slightly shrinking sector. Taking the cap patch to have radius
capRad at that retarded time, we place the barrier for exact solution
strictly exterior to it.
-/

def base (b : Pattern) : Family := fun _ => b.W

structure Watch (D : Deck) (b : Pattern) (R : ℝ) (u : Family) : Prop where
  runs : Runs u slab
  before : ∀ᶠ x in 𝓝ˢ (D.sector R), ∀ p, u p x = b.W x

def ExactFamily (u : Family) : Prop :=
  ∀ᶠ x in 𝓝ˢ slab, ∀ p, TrueAt 0 (u p) x

section
open SmoothBranching.Extensions

variable {R S : ℝ}

lemma Watch.pre {u : Family} (hu : Watch D b R u)
    (hb : Pattern.Basic D b) :
    ∀ᶠ x in 𝓝ˢ (D.sector R), ∀ p, TrueAt 0 (u p) x := by
  filter_upwards [hb.solves.filter_mono (nhdsSet_mono fun _ h => h.1),
    hu.before.eventually_nhdsSet] with x hx he
  exact fun p => hx.congr (he.mono fun _ h => h p)

open Overlay

/-- From before `R` to before `S`. -/
structure Barrier (D : Deck) (b : Pattern) (R S : ℝ)
    (g : Basin) (r : ℝ) : Prop where
  admissible : g.Admissible
  cyl : g.cyl = slab
  inner : D.sector S ⊆ g.outside D
  outer : g.outside D ⊆ D.sector R
  space (x) : x ∈ g.gate D → D.Spacelike g.k x (b.W x).metric
  radius : r ∈ Icc 0.1 0.2

  disk (y) : rad y ≤ r → g.level < D.gate g.k (tx 0 y)
  extra (y) : r < rad y → D.phase (tx 0 y) ≤ label R

variable {g : Basin} {r : ℝ}

lemma Barrier.fits {z : Family} (h : Barrier D b R S g r)
    (hb : Pattern.Basic D b) (hz : Watch D b R z) : Fits D g 0 z := by
  have out : g.gate D ⊆ D.sector R := fun _ hx => h.outer ⟨hx.1, hx.2.le⟩
  refine ⟨h.admissible, hz.runs.mono h.cyl.subset,
    (hz.pre hb).filter_mono (nhdsSet_mono out), ?_⟩
  intro x hx p
  rw [hz.before.self_of_nhdsSet x (out hx) p]
  exact h.space x hx

lemma Barrier.finish {z u : Family} {v} (h : Barrier D b R S g r)
    (hb : Pattern.Basic D b) (hz : Watch D b R z)
    (e : End D g 0 z v u) :
    Watch D b S u ∧ ExactFamily u := by
  have ha : ∀ᶠ x in 𝓝ˢ (g.outside D), ∀ p, u p x = b.W x := by
    filter_upwards [e.agrees, hz.before.filter_mono (nhdsSet_mono h.outer)] with x e₁ e₂ p
    exact (e₁ p).trans (e₂ p)
  refine ⟨⟨e.runs.mono h.cyl.symm.subset, ha.filter_mono (nhdsSet_mono h.inner)⟩, ?_⟩

  have eq : slab = g.inside D ∪ g.outside D := by
    rw [← h.cyl]
    ext x
    simp only [mem_union, Basin.inside, Basin.outside, mem_ofPred_eq, ← and_or_left,
      le_total, and_true]
  rw [ExactFamily, eq]
  apply e.solves.union
  filter_upwards [ha.eventually_nhdsSet,
    hb.solves.filter_mono (nhdsSet_mono fun _ h => h.1.1)] with x he hx p
  exact hx.congr (he.mono fun _ h => h p)

variable [SlabAPI]

-- Take a level in label space directly.

omit [Dial] [SlabAPI] in
private lemma room (hu : 0 < b.U) (hS : 0 ≤ S) (hs : S + b.U / 10 ≤ R)
    (hR : R ≤ 0.1) :
    label S + b.U / 200 < label R ∧ 0 ≤ label S ∧ label R ≤ 0.029 := by
  have s : 0 < 4 + S := by rlinear [hS]
  have r : 0 < 4 + R := by rlinear [hs, hu, hS]
  have m := mul_le_mul (show 4 + S ≤ 4.1 by rlinear [hs, hR, hu])
    (show 4 + R ≤ 4.1 by rlinear [hR]) r.le (by rlinear)
  have e : b.U / 200 < 2 / (4 + S) - 2 / (4 + R) := by
    rw [div_sub_div _ _ s.ne' r.ne', lt_div_iff₀ (mul_pos s r)]
    rlinear [mul_le_mul_of_nonneg_left m (show 0 ≤ b.U / 200 by rlinear [hu]), hs, hu]
  have e₁ : 2 / (4 + S) ≤ 0.5 := (div_le_iff₀ s).mpr (by rlinear [hS])
  have e₂ : 0.471 ≤ 2 / (4 + R) := (le_div_iff₀ r).mpr (by rlinear [hR])
  unfold label
  rlinear [e, e₁, e₂]

omit [Dial] in
lemma barrier (hD : D.Good) (hb : Pattern.Basic D b)
    (hS : 0 ≤ S) (hs : S + b.U / 10 ≤ R) (hR : R ≤ 6 * b.U) :
    ∃ g r, Barrier D b R S g r := by
  let g : Basin := ⟨0.25, b.U / 100, label S + b.U / 200⟩
  have hu := hb.span.1
  have us : b.U < 0.01 := by rlinear [hb.span.2, hD.delta.2]
  have hr : R ∈ Icc (-0.1) 0.1 := by rlinear [hu, us, hR, hs, hS]
  obtain ⟨hl, l₁, l₂⟩ := room hu hS hs hr.2
  change g.level < _ at hl
  have hk : g.k ∈ Icc 0 0.01 :=
    show b.U / 100 ∈ Icc 0 0.01 by rlinear [hu, us]
  have cy : g.cyl = slab :=
    Set.Subset.antisymm (fun _ hx => hx.1) (fun _ hx => ⟨hx, hx.1.2⟩)
  have gp (x) : D.phase x ≤ D.gate g.k x :=
    le_add_of_nonneg_right <| mul_nonneg hk.1 <| rad_nonneg _
  have outer : g.outside D ⊆ D.sector R :=
    fun x hx => ⟨hx.1.1, (gp x).trans (hx.2.trans hl.le)⟩
  have geom := hD.geometry.ground
  refine ⟨g, D.capRad R, ⟨show (0.25 : ℝ) ∈ _ from ⟨by rlinear, le_rfl⟩,
    hk, abs_le.mpr ⟨?_, hl.le.trans l₂⟩⟩, cy, ?_, outer, ?_,
    Ioo_subset_Icc_self (geom.capRad hr), ?_, ?_⟩
  · change _ ≤ label S + b.U / 200
    rlinear [l₁, hu]
  · intro x hx
    refine ⟨cy.symm.subset hx.1, add_le_add hx.2 ?_⟩
    exact (mul_le_mul_of_nonneg_left hx.1.2 hk.1).trans
      (show b.U / 100 * 0.29 ≤ b.U / 200 by rlinear [hu])
  · intro x hx
    apply hb.spacelike
    exact ⟨hx.1.1, (outer ⟨hx.1, hx.2.le⟩).2.trans
      (SlabAPI.mono_label.monotoneOn (show -4 < R by rlinear [hr])
        (show -4 < 6 * b.U by rlinear [hu]) hR)⟩
  · intro y hy
    exact (hl.trans_le (not_lt.mp (mt (geom.phase_lt hr y).mp hy.not_gt))).trans_le (gp _)
  · exact fun y hy => (geom.phase_le hr y).mpr hy.le

variable {z : Hy Family} {σ : Hy ℝ}

lemma Barrier.patchable (h : Barrier D b R S g r) (hb : Pattern.Basic D b)
    (hz : Ev (Watch D b R z)) (hc : Cost A (z - base b)) (hA : A ≺ 1) :
    Patchable D g σ 0 z r b.W := by
  refine ⟨.zero, h.radius, .of_forall h.disk, ?_, ?_⟩
  · filter_upwards [hz] with i hi y hy hr p
    have t := (hi.pre hb).self_of_nhdsSet _ ⟨hy.1.1, h.extra y hr⟩ p
    exact t.exact.cut (t.cd.differentiableAt (by decide))
  intro p y hy
  have hx : Ev (tx 0 y ∈ slab) := hy.mono fun h => by
    simp only [slab, mem_ofPred_eq, Seed.R, sp_tx]
    exact ⟨⟨le_rfl, by simp; rlinear⟩, h⟩
  obtain ⟨x, _, xn⟩ := SlabAPI.compact_slab.exists_near hx
  have yn : Near (𝓝 (sp x)) y :=
    (xn.map_nhds (show ContinuousAt sp x from continuous_sp.continuousAt)).congr
      (.of_forall (sp_tx ..))
  have f : AllJetAt .base 1 (tx 0) y :=
    .of_near (contDiffAt_const.tx contDiffAt_id) yn
  have j : AllJetAt .base A (cutSp (z p) 0 - cutSp b.W 0) y := by
    refine ((f.comp_left (hc p _ hx)).map rawSpCL).congr (.of_forall ?_)
    exact Eventually.of_forall fun _ => (map_sub rawSpCL _ _).symm
  exact (Budget.bound_base.mp (j 100).bound).trans_strict hA

lemma Barrier.ink (h : Barrier D b R S g r) (hD : D.Good) (hb : Pattern.Basic D b)
    (hz : Ev (Watch D b R z)) (hc : Cost A (z - base b)) (hA : A ≺ 1)
    (hp : Ev (0 < σ)) (hs : σ ≺ 1)
    (he : Cost σ (fun p => mismatch 0 (z p))) :
    Ink D g σ 1 0 z := by
  refine ⟨hD, hp, hs, .of_forall le_rfl, hz.mono (h.fits hb), ?_, ?_, ?_⟩
  · intro p x hx
    rw [h.cyl] at hx
    obtain ⟨y, hy, yn⟩ := SlabAPI.compact_slab.exists_near hx
    have t := hb.solves.self_of_nhdsSet y hy
    have n : Near (𝓝 (b.W y)) (z p x) := by
      refine (yn.map_nhds t.cd.continuousAt).trans_dist (near_zero_iff.mpr ?_)
      simp_rw [dist_comm (b.W _), dist_eq_norm]
      exact (Budget.bound_base.mp (hc p x hx).val).trans_strict hA
    have l : IsLinearMap ℝ Raw.cof := by poly_fam
    exact ⟨_, t.thread, n.map_nhds (l.mk' Raw.cof).toContinuousLinearMap.continuous.continuousAt⟩
  · have back : Cost 1 (base b) := by
      intro p x hx
      obtain ⟨y, hy, yn⟩ := SlabAPI.compact_slab.exists_near hx
      exact .of_near (hb.solves.self_of_nhdsSet y hy).cd yn
    have all : Cost 1 z := by simpa only [sub_add_cancel] using (hc.mono hA.bound).add back
    intro p x hx
    exact .of_all (all p x (hx.mono fun h => h.1)) (.refl _)
  · exact fun p x hx => he p x (hx.mono fun h => h.1.1) 5000

/-- Exact correction with a bit of retreat and subpower loss on correction size. -/
lemma repair [FillAPI] [OverlayAPI]
    (hD : D.Good) (hb : Pattern.Basic D b) (bolt : Bolt b.W)
    (hS : 0 ≤ S) (hrt : S + b.U / 10 ≤ R) (hR : R ≤ 6 * b.U)
    (hz : Ev (Watch D b R z)) (hc : Cost A (z - base b)) (hA : A ≺ 1)
    (hp : Ev (0 < σ)) (hs : σ ≺ 1)
    (he : Cost σ (fun p => mismatch 0 (z p)))
    (loss : σ ≺[Budget.subpow 0 σ⁻¹] B) :
    ∃ u : Hy Family, Ev (Watch D b S u ∧ ExactFamily u) ∧ Cost B (u - z) := by
  obtain ⟨g, r, h⟩ := barrier hD hb hS hrt hR
  have hz' := h.ink hD hb hz hc hA hp hs he
  obtain ⟨v, hv, -⟩ := FillAPI.patch bolt hz' (h.patchable hb hz hc hA)
  obtain ⟨u, e⟩ := OverlayAPI.solve hz' hv
  refine ⟨u, ?_, ?_⟩
  · filter_upwards [hz, e.result] with _ i j using h.finish hb i j
  intro p x hx n
  rw [← h.cyl] at hx
  have t := (e.close p x hx).jet (fun _ => .refl _) (.refl _) n
  simp only [one_pow, mul_one] at t
  exact t.probePay loss

end

/-! ## Symmetrization

Key cancellation at the second solve.

* First solve with perturbation e+o (even + odd), to get v.
* m + j = v, m − j = mirror(v); thus m is even. The mismatch on
  m is a quadratic in j (`mean`).
* Replace j by o+k, with k the previously constructed mixed response.
  Recall ripple is the linearized mismatch and duet the second variation.
  `restore`: expand about m; regroup so only third-order errors remain
  if ripple(o) is negligible and ripple(k) cancels duet(e,o).
* Thus the input at the second solve is **even up to localized terms**.
  The last solve introduces parity errors but they're third order anyway.

This saves having to compute possibly noncompact pure quadratic responses
directly, and to make a PDE solution operator respect parity.
-/

local notation "c₂" => (2 : ℝ)⁻¹

section
omit [Dial]
variable {m j t o k : V 4 → Raw} {x : V 4}

lemma mismatch_true (h : TrueAt 0 t x) : mismatch 0 t x = 0 :=
  Prod.ext (sub_eq_zero.mpr h.exact.normEq) h.exact.eqn

private lemma mean (hm : DifferentiableAt ℝ m x) (hj : DifferentiableAt ℝ j x)
    (hp : TrueAt 0 (m + j) x) (hn : TrueAt 0 (m - j) x) :
    mismatch 0 m x = - (c₂ • duet (j x) (j x)) := by
  have h := mismatch_true hp
  rw [sub_eq_add_neg, ← neg_one_smul ℝ j] at hn
  have hr : ripple m j x = 0 := by
    rw [ripple_of_mismatch hm hj]
    simp only [mismatch_true hp, mismatch_true hn, sub_self, smul_zero]
  rw [mismatch_add hm hj, hr, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma square (a b : Raw) : duet (a + b) (a - b) = duet a a - duet b b := by
  rw [map_sub, map_add, add_apply, add_apply, duet_symm a b]
  abel

private lemma ripple_shift (m w t : V 4 → Raw) (x) :
    ripple m t x = ripple w t x + duet (m x - w x) (t x) := by
  rw [ripple, ripple, map_sub, sub_apply, add_assoc, add_sub_cancel]

lemma restore (w e : V 4 → Raw) (hm : DifferentiableAt ℝ m x)
    (hj : DifferentiableAt ℝ j x) (ho : DifferentiableAt ℝ o x)
    (hk : DifferentiableAt ℝ k x)
    (hp : TrueAt 0 (m + j) x) (hn : TrueAt 0 (m - j) x) :
    mismatch 0 (m + (o + k)) x =
      ripple w o x + (ripple w k x + duet (e x) (o x)) +
        duet (o x) (m x - w x - e x) + duet (m x - w x) (k x) +
          c₂ • duet (o x + k x + j x) (o x + k x - j x) := by
  rw [mismatch_add hm (ho.add hk), mean hm hj hp hn,
    Pi.add_apply, square, smul_sub, ripple_add ho hk, ripple_shift m w o, ripple_shift m w k,
    duet_symm (o x), map_sub duet (m x - w x), sub_apply]
  abel

end

def antipode (v : Family) : Family := fun p => twist (v p)

def evenPart (v : Family) : Family := c₂ • (v + antipode v)

def oddPart (v : Family) : Family := v - evenPart v

omit [Dial] in
private lemma hpair {E : Type} [AddCommGroup E] [Module ℝ E] (p q : E) :
    c₂ • (p + q) - (p - c₂ • (p + q)) = q := by module

omit [Dial] in
private lemma hself {E : Type} [AddCommGroup E] [Module ℝ E] (p : E) :
    c₂ • (p + p) = p := by module

lemma parts_sum (v : Family) : evenPart v + oddPart v = v :=
  add_sub_cancel _ _

lemma parts_diff (v : Family) : evenPart v - oddPart v = antipode v :=
  hpair _ _

section

variable [InitialAPI]

lemma costTurn [SlabAPI] (h : Cost A v) : Cost A (antipode v) := by
  intro p x hx
  obtain ⟨y, _, yn⟩ := SlabAPI.compact_slab.exists_near hx
  have t := AllJetAt.of_near (b :=.base) cd_turn.contDiffAt yn
  exact (t.comp_left (h p _ (hx.mono fun h => (turn_mem_slab _).mpr h))).map
    (IsLinearMap.mk' _ linear_parityRaw).toContinuousLinearMap

variable {w : Family}

lemma exact_antipode (h : ExactFamily w) : ExactFamily (antipode w) := by
  have t : Tendsto turn (𝓝ˢ slab) (𝓝ˢ slab) :=
    cd_turn.continuous.tendsto_nhdsSet fun _ h => (turn_mem_slab _).mpr h
  exact (t.eventually h).mono fun _ h p => (h p).twist

lemma even_twist (w : Family) (p : Param) : twist (evenPart w p) = evenPart w p := by
  change twist (c₂ • (w p + twist (w p))) = _
  rw [twist_smul, twist_add, twist_twist, add_comm]
  rfl

lemma Watch.even {R : ℝ} (h : Watch D b R w) (hb : Pattern.Basic D b) :
    Watch D b R (evenPart w) := by
  have tm : MapsTo turn slab slab := fun _ h => (turn_mem_slab _).mpr h
  have t : Runs (antipode w) slab := by
    have a : Runs (fun _ : Param => turn) slab :=
      runs_const (.of_forall fun _ => cd_turn.contDiffAt)
    exact (a.andThen h.runs fun _ => tm).post cd_parity
  refine ⟨Runs.smul (runs_param continuous_const) (h.runs.add t), ?_⟩
  have ts : MapsTo turn (D.sector R) (D.sector R) := fun x h =>
    ⟨tm h.1, D.phase_turn x ▸ h.2⟩
  filter_upwards [h.before, (cd_turn.continuous.tendsto_nhdsSet ts).eventually h.before,
    hb.parity.filter_mono (nhdsSet_mono fun _ h => h.1)] with x h₁ h₂ e p
  change c₂ • (w p x + parityRaw (w p (turn x))) = _
  rw [h₁, h₂]
  exact (congrArg (c₂ • (b.W x + ·)) e).trans (hself _)

end

/-! ## The two repairs -/

structure Sends (D : Deck) (b : Pattern) (e o k : Family) : Prop where
  left : Narrow D b.U e
  right : Narrow D b.U o
  cross : Narrow D b.U k
  even : ∀ᶠ x in 𝓝ˢ slab, ∀ p, twist (e p) x = e p x
  odd : ∀ᶠ x in 𝓝ˢ slab, ∀ p, twist (o p) x = -o p x

/-- A, B, C: budgets for the orders 1, 2, 3. -/
structure Waves (D : Deck) (b : Pattern) (A B C : Hy ℝ) (e o k : Hy Family) : Prop where
  deck : D.Good
  basic : Pattern.Basic D b
  bolt : Bolt b.W
  sends : Ev (Sends D b e o k)
  pos : Ev (0 < A)
  pos' : Ev (0 < B)
  small : A ≺ 1
  lower : B ≲ A
  lowest : C ≲ B
  first : A * A ≺[Budget.subpow 0 (A * A)⁻¹] B
  second : A * B ≺[Budget.subpow 0 (A * B)⁻¹] C
  left : Cost A e
  right : Cost A o
  cross : Cost B k
  linear : Cost (A * A) (fun p => ripple b.W (e p))
  odd : Cost (A * B) (fun p => ripple b.W (o p))
  mixed : Cost (A * B) (fun p x => ripple b.W (k p) x + duet (e p x) (o p x))

private lemma diff {z : Family} (hz : Runs z slab) :
    ∀ᶠ x in 𝓝ˢ slab, ∀ p, DifferentiableAt ℝ (z p) x :=
  Eventually.mono hz fun _ h p => (h p).contDiffAt.differentiableAt (by decide)

private lemma Watch.add_pair [SlabAPI] (hD : D.Good) {R : ℝ}
    (hR : -4 < R) (hL : R < 5.3 * b.U)
    {w e o : Family} (hw : Watch D b R w)
    (he : Narrow D b.U e) (ho : Narrow D b.U o) :
    Watch D b R (w + (e + o)) := by
  refine ⟨hw.runs.add (he.runs.add ho.runs), ?_⟩
  have lo := SlabAPI.mono_label hR (lt_trans hR hL) hL
  have out : ∀ᶠ x in 𝓝ˢ (D.sector R), ¬ gate D b.U x := by
    refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
    filter_upwards [hD.geometry.continuous_phase.continuousAt.eventually
      (gt_mem_nhds (hx.2.trans_lt lo))] with _ hi hg using hi.not_ge hg.1.1
  have t : D.sector R ⊆ slab := fun _ h => h.1
  filter_upwards [hw.before, he.support.filter_mono (nhdsSet_mono t),
    ho.support.filter_mono (nhdsSet_mono t), out] with x w₁ e₁ o₁ h p
  simp only [Pi.add_apply, w₁, e₁ h, o₁ h, add_zero]

namespace Waves

variable {C : Hy ℝ} {e o k : Hy Family} (h : Waves D b A B C e o k)
include h

lemma first_error :
    Cost (A * A) (fun p => mismatch 0 ((base b + (e + o)) p)) := by
  have y := h.left.add h.right
  refine ((h.linear.add (h.odd.mono ((Bound.refl _).mul h.lower))).add
    ((y.duet y).scale c₂)).through ?_
  filter_upwards [h.sends] with i hi

  filter_upwards [h.basic.solves, diff hi.left.runs, diff hi.right.runs] with x hx a r p
  change mismatch 0 (b.W + (e p + o p)) x = _
  rw [mismatch_add (hx.cd.differentiableAt (by decide)) ((a p).add (r p)),
    mismatch_true hx, zero_add, ripple_add (a p) (r p)]
  rfl

variable [SlabAPI]

lemma once [FillAPI] [OverlayAPI] :
    ∃ v : Hy Family, Ev (Watch D b (5 * b.U) v ∧ ExactFamily v) ∧
      Cost B (v - (base b + (e + o))) := by
  have hu := h.basic.span.1
  have w : Watch D b (5.2 * b.U) (base b) :=
    ⟨runs_const (h.basic.solves.mono fun _ t => t.cd), .of_forall fun _ _ => rfl⟩
  have hz := h.sends.mono fun hh =>
    w.add_pair h.deck (by rlinear [hu]) (by rlinear [hu]) hh.left hh.right
  exact repair h.deck h.basic h.bolt (by rlinear [hu]) (by rlinear [hu]) (by rlinear [hu]) hz
    (by simp only [add_sub_cancel_left]; exact h.left.add h.right) h.small
    (h.pos.mono fun p => mul_pos p p) (by ugrow [h.small]) h.first_error h.first

variable [InitialAPI]

/-- Even part inherits first-order expansion. -/
lemma even_cost (hc : Cost B (v - (base b + (e + o)))) :
    Cost B (evenPart v - base b - e) := by
  refine ((hc.add (costTurn hc)).scale c₂).through ?_
  filter_upwards [h.sends] with i hi
  filter_upwards [hi.even, hi.odd, h.basic.parity] with x a r t p
  simp only [evenPart, base, antipode, twist, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    linear_parityRaw.map_add, linear_parityRaw.map_sub]
  unfold twist at a r t
  rw [a, r, t]
  module

lemma odd_cost (hc : Cost B (v - (base b + (e + o)))) :
    Cost B ((o + k) - oddPart v) := by
  refine ((h.even_cost hc).sub (hc.sub h.cross)).through
    ?_
  apply Ev.of_forall
  intro i
  refine Eventually.of_forall fun _ _ => ?_
  simp only [oddPart, Pi.add_apply, Pi.sub_apply]
  abel

lemma even_close (hc : Cost B (v - (base b + (e + o)))) :
    Cost A (evenPart v - base b) := by
  simpa only [sub_add_cancel] using ((h.even_cost hc).mono h.lower).add h.left

lemma second_error (hv : Ev (Watch D b (5 * b.U) v ∧ ExactFamily v))
    (hc : Cost B (v - (base b + (e + o)))) :
    Cost (A * B) (fun p => mismatch 0 ((evenPart v + (o + k)) p)) := by
  have t := h.right.add (h.cross.mono h.lower)
  have tj := h.odd_cost hc
  have j : Cost A (oddPart v) := by
    simpa only [sub_sub_cancel] using t.sub (tj.mono h.lower)
  have l₁ := (h.odd.add h.mixed).add (h.right.duet (h.even_cost hc))
  have l₂ := l₁.add ((h.even_close hc).duet h.cross)
  refine (l₂.add (((t.add j).duet tj).scale c₂)).through ?_
  filter_upwards [hv, h.sends] with i vv hh
  have m := (vv.1.even h.basic).runs
  have g : Runs (oddPart v) slab := vv.1.runs.sub m
  have s : ExactFamily (evenPart v + oddPart v) := by rw [parts_sum]; exact vv.2
  have d : ExactFamily (evenPart v - oddPart v) := by
    rw [parts_diff]
    exact exact_antipode vv.2
  filter_upwards [diff m, diff g, diff hh.right.runs, diff hh.cross.runs, s, d]
    with x d₁ d₂ d₃ d₄ hp hn p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, base]
  exact restore b.W (e p) (d₁ p) (d₂ p) (d₃ p) (d₄ p) (hp p) (hn p)

end Waves

/-- Smooth probe estimates, with extra parity precision off the packet.
We will use value estimates off the packet at nearby points. -/
structure Clear (D : Deck) (b : Pattern) (A B C : Hy ℝ)
    (lead u : Hy Family) : Prop where
  scout : Scout D b u
  cost : Cost A (u - base b)
  leading : Cost B (u - base b - lead)
  parity (p : Hy Param) (x : Hy (V 4)) :
    Ev (x ∈ slab) → Ev (¬ gate D b.U x) →
    ‖antipode u p x - u p x‖ ≲ C

omit [Dial] in
lemma turn_gate (D : Deck) (U : ℝ) (x : V 4) :
    gate D U (turn x) ↔ gate D U x := by
  rw [gate, gate, D.phase_turn, sp_turn, dir_neg, Pi.neg_apply, abs_neg]

namespace Waves

variable [SlabAPI] [InitialAPI] {C : Hy ℝ} {e o k : Hy Family}
  (h : Waves D b A B C e o k)
include h

lemma parity (hc : Cost C (u - (evenPart v + (o + k))))
    (p : Hy Param) (x : Hy (V 4)) (hx : Ev (x ∈ slab))
    (hg : Ev (¬ gate D b.U x)) :
    ‖antipode u p x - u p x‖ ≲ C := by
  let diff : Hy Family := u - (evenPart v + (o + k))
  have t : Cost C (antipode diff - diff) := (costTurn hc).sub hc
  refine Bound.trans (.of_abs_le ?_) (Budget.bound_base.mp (t p x hx).val)
  filter_upwards [h.sends, hx, hg] with i hi hm hf

  have lo := hi.right.support.self_of_nhdsSet
  have lk := hi.cross.support.self_of_nhdsSet
  have hm' := (turn_mem_slab _).mpr hm
  have hf' := mt (turn_gate _ _ _).mp hf
  have eq : parityRaw (evenPart v p (turn x)) = evenPart v p x :=
    congrFun (even_twist v p) x
  simp only [diff, antipode, twist, Pi.sub_apply, Pi.add_apply,
    lo _ hm hf, lo _ hm' hf', lk _ hm hf, lk _ hm' hf', add_zero]
  rw [linear_parityRaw.map_sub, eq, sub_sub_sub_cancel_right]

lemma twice [FillAPI] [OverlayAPI] :
    ∃ u : Hy Family, Clear D b A B C (e + o) u := by
  obtain ⟨v, vv, hc⟩ := h.once
  have hu := h.basic.span.1
  let z : Hy Family := evenPart v + (o + k)
  have hz : Ev (Watch D b (5 * b.U) z) := by
    filter_upwards [vv, h.sends] with i hv hh
    exact (hv.1.even h.basic).add_pair h.deck (by rlinear [hu]) (by rlinear [hu])
      hh.right hh.cross
  have clo : Cost A (z - base b) := by
    refine ((h.even_close hc).add (h.right.add (h.cross.mono h.lower))).eq ?_
    intro i
    exact add_sub_right_comm ..
  obtain ⟨u, hw, cc⟩ := repair h.deck h.basic h.bolt
    (show 0 ≤ 4.85 * b.U by rlinear [hu]) (by rlinear [hu]) (by rlinear [hu]) hz clo h.small
    (by filter_upwards [h.pos, h.pos'] with _ a b using mul_pos a b)
    (by ugrow [h.lower, h.small]) (h.second_error vv hc) h.second
  have near : Cost A (u - base b) := by
    simpa only [sub_add_sub_cancel] using (cc.mono (h.lowest.trans h.lower)).add clo

  refine ⟨u, ⟨⟨hw.mono (·.2), hw.mono (·.1.runs), hw.mono (·.1.before), ?_⟩, near, ?_,
    h.parity cc⟩⟩
  · intro p x n hx
    exact (Budget.bound_base.mp (near p x hx n).bound).trans_strict h.small
  · refine ((cc.mono h.lowest).add ((h.even_cost hc).add h.cross)).eq ?_
    intro i
    unfold z
    abel

end Waves

/-! ## Applying to a packet

Allow a small fractional power of slack at each order.
-/

def rate₁ (a : ℝ) := a ^ (0.95 : ℝ)
def rate₂ (a : ℝ) := a ^ (1.8 : ℝ)
def rate₃ (a : ℝ) := a ^ (2.5 : ℝ)

variable {a : Hy ℝ}

omit [Dial] in
lemma huge_inverse (hp : Ev (0 < a)) (hs : a ≺ 1) : Huge 0 a⁻¹ := by
  intro x hx
  obtain ⟨c, t⟩ := std_zero_iff.mp hx
  ugrow [hp, hs, t]

omit [Dial] in
lemma weak_subpow (hp : Ev (0 < a)) (hs : a ≺ 1) :
    a ≺[Budget.subpow 0 a⁻¹] 1 := by
  ugrow [hp, (huge_inverse hp hs).one_strict]

section
omit [Dial]
variable (hp : Ev (0 < a)) (hs : a ≺ 1)
include hp hs

private lemma step₂ :
    rate₁ a * rate₁ a ≺[Budget.subpow 0 (rate₁ a * rate₁ a)⁻¹] rate₂ a := by
  unfold rate₁ rate₂
  ugrow [hp, weak_subpow (a := a ^ (0.95 : ℝ) * a ^ (0.95 : ℝ)) (by ugrow [hp]) (by ugrow [hp, hs])]

private lemma step₃ :
    rate₁ a * rate₂ a ≺[Budget.subpow 0 (rate₁ a * rate₂ a)⁻¹] rate₃ a := by
  unfold rate₁ rate₂ rate₃
  ugrow [hp, weak_subpow (a := a ^ (0.95 : ℝ) * a ^ (1.8 : ℝ)) (by ugrow [hp]) (by ugrow [hp, hs])]

end

def fundamental (D : Deck) (l a : ℝ) (w : Packet) (f : Bool) : Family :=
  a • w.wave D l f

def cross (a : ℝ) (w : Packet) : Family := a ^ 2 • w.mixed

lemma narrow_scale {U : ℝ} {y : Family} (h : Narrow D U y) (a : ℝ) :
    Narrow D U (a • y) :=
  ⟨Runs.smul (runs_param continuous_const) h.runs,
    h.support.mono fun _ hx hg p => by simp only [Pi.smul_apply, hx hg, smul_zero]⟩

lemma sends [InitialAPI] {l : ℝ} {w : Packet} (a : ℝ)
    (h : Packet.Prepared D b.U l w) :
    Sends D b (fundamental D l a w false) (fundamental D l a w true) (cross a w) := by
  refine ⟨narrow_scale (h.wave _) _, narrow_scale (h.wave _) _, narrow_scale h.mixed _, ?_, ?_⟩
  · exact h.even.mono fun _ he p => by
      simp only [fundamental, Pi.smul_apply, twist_smul, he]
  · exact h.odd.mono fun _ he p => by
      simp only [fundamental, Pi.smul_apply, twist_smul, he, smul_neg]

def lead (D : Deck) (l a : ℝ) (w : Packet) : Family :=
  fundamental D l a w false + fundamental D l a w true

private lemma cross_res (l a : ℝ) (w : Packet) (p) (x) :
    ripple b.W (cross a w p) x +
      duet (fundamental D l a w false p x) (fundamental D l a w true p x) =
    a ^ 2 • w.residual D b l p x := by
  simp only [cross, fundamental, Pi.smul_apply, ripple_smul, map_smul, smul_apply,
    Packet.residual, smul_add, smul_smul, sq]

variable [Request] [Design] [Scene] [Paint] {l : Hy ℝ} {g : ℝ → ℝ} {w : Hy Packet}

section
variable (h : Packet.Good D b l a g w)
include h

lemma cost_fundamental (f : Bool) :
    Cost (rate₁ a) (fundamental D l a w f) := by
  intro p x hx n
  refine (((h.wave f p x hx).const_smul (.refl a)) n).probePay ?_
  unfold rate₁
  ugrow [h.pos, h.weak]

lemma cost_cross : Cost (rate₂ a) (cross a w) := by
  intro p x hx n
  refine (((h.mixed p x hx).const_smul (.refl (a ^ 2))) n).probePay ?_
  unfold rate₂
  ugrow [h.pos, h.weak]

lemma cost_ripple (f : Bool) :
    Cost (rate₁ a * rate₂ a)
      (fun p => ripple b.W (fundamental D l a w f p)) := by
  intro p x hx
  have he := (h.linear f p x hx).const_smul (Budget.Bound.refl a)
  refine (he.mono ?_).congr ?_
  · unfold rate₁ rate₂
    ugrow [h.pos, h.weak]
  apply Ev.of_forall
  intro i
  exact Eventually.of_forall fun _ => ripple_smul _

lemma cost_mixed :
    Cost (rate₁ a * rate₂ a)
      (fun p x => ripple b.W (cross a w p) x +
        duet (fundamental D l a w false p x) (fundamental D l a w true p x)) := by
  intro p x hx
  have he := (h.residual p x hx).const_smul (Budget.Bound.refl (a ^ 2))
  refine (he.mono ?_).congr ?_
  · unfold rate₁ rate₂
    ugrow [h.pos, h.weak]
  apply Ev.of_forall
  intro i
  exact Eventually.of_forall fun _ => cross_res ..

lemma build_waves [InitialAPI] (hD : D.Good) (hb : Pattern.Basic D b)
    (bolt : Bolt b.W) :
    Waves D b (rate₁ a) (rate₂ a) (rate₃ a) (fundamental D l a w false)
      (fundamental D l a w true) (cross a w) := by
  have hp := h.pos.right
  have hs := h.weak.strict
  have h₂ : rate₂ a ≲ rate₁ a := by unfold rate₁ rate₂; ugrow [hp, hs]
  refine ⟨hD, hb, bolt, h.prepared.mono fun hh => sends _ hh,
    ?_, ?_, ?_, h₂, ?_, step₂ hp hs, step₃ hp hs,
    cost_fundamental h _, cost_fundamental h _, cost_cross h,
    (cost_ripple h _).mono ((Bound.refl _).mul h₂), cost_ripple h _, cost_mixed h⟩
  · unfold rate₁; ugrow [hp]
  · unfold rate₂; ugrow [hp]
  · unfold rate₁; ugrow [hp, hs]
  · unfold rate₃ rate₂; ugrow [hp, hs]

end

/-- A smooth probe with packet estimates. -/
structure Broadcast (D : Deck) (b : Pattern) (l a : Hy ℝ) (g : ℝ → ℝ)
    (w : Hy Packet) (u : Hy Family) : Prop
    extends Clear D b (rate₁ a) (rate₂ a) (rate₃ a) (lead D l a w) u where
  deck : D.Good
  basic : Pattern.Basic D b
  wake : Wake b.U b.rect
  good : Packet.Good D b l a g w

theorem broadcast [InitialAPI] [FillAPI] [OverlayAPI] [SlabAPI] [ProbeAPI]
    (hD : D.Good) (hb : Pattern.Basic D b) (hw : Wake b.U b.rect) (bolt : Bolt b.W) :
    ∃ (l a : Hy ℝ) (g : ℝ → ℝ) (w : Hy Packet) (u : Hy Family), Broadcast D b l a g w u := by
  obtain ⟨l, a, g, w, h⟩ := ProbeAPI.launch hD hb hw
  obtain ⟨u, hu⟩ := (build_waves h hD hb bolt).twice
  exact ⟨_, _, _, _, _, hu, hD, hb, hw, h⟩

end Repair

/-! ## Listening to the probe

How the signal is sent: integrals of components with almost sinusoidal
carrier. Here are estimates for such integrals, for use in computing
the connection / curvature primitive and finally fluence.

We work throughout a standard interval, with an approximate primitive
(avoids tracking integrals here). If the derivative is modeled by a
carrier, then:
* `Carrier.bound`: variation of primitive on an interval is at most
  on the wavelength scale (for order-one carrier amplitudes and unit
  interval), plus accumulated modeling error.
* `Carrier.primitive`: get the expansion to this order, by the
  quarter-shifted carrier (assuming envelopes vanish initially).

Both are integration by parts estimates. Put to work with regular
(cheap) envelopes as in `Broadcast`. We will also use the bound for
double frequency, due to squaring the primitive for fluence.
-/

section Listen

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {k : Budget} {M N : Hy ℝ} {x y : Hy E}

/-- A shorthand also for scalars. -/
def Size (k : Budget) (M : Hy ℝ) (x : Hy E) : Prop := ‖x‖ ≲[k] M

lemma size_real {f : Hy ℝ} : Size k M f ↔ f ≲[k] M := by
  unfold Size
  simp_rw [Real.norm_eq_abs]
  constructor <;> intro h <;> ugrow [h]

lemma Size.bound (h : Size k M x) : ‖x‖ ≲[k] M := h

lemma Size.mono (h : Size k M x) (e : M ≲[k] N) : Size k N x := h.bound.trans e

lemma size_of_le {C : Hy ℝ} (h : C ≲[k] M) (e : Ev (‖x‖ ≤ C)) :
    Size k M x := by
  unfold Size
  ugrow [h, e]

lemma Size.congr (h : Size k M x) (e : Ev (y = x)) : Size k M y :=
  size_of_le h (e.mono fun h => (congrArg norm h).le)

lemma Size.eq (h : Size k M x) (e : ∀ [UIdx], y = x) : Size k M y :=
  h.congr (.of_forall e)

lemma Size.add (h : Size k M x) (g : Size k M y) : Size k M (x + y) :=
  size_of_le (h.bound.add g.bound) (.of_forall (norm_add_le ..))

lemma Size.sub (h : Size k M x) (g : Size k M y) : Size k M (x - y) :=
  size_of_le (h.bound.add g.bound) (.of_forall (norm_sub_le ..))

lemma Size.trans {z : Hy E} (h : Size k M (x - y)) (g : Size k M (y - z)) : Size k M (x - z) :=
  (h.add g).eq (sub_add_sub_cancel ..).symm

lemma Size.back {z : Hy E} (h : Size k M (x - y)) (g : Size k M (z - y)) : Size k M (x - z) :=
  (h.sub g).eq (sub_sub_sub_cancel_right ..).symm

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma Size.scale {c : Hy ℝ} (h : Size k M x) (e : c ≲[k] N) :
    Size k (N * M) (c • x) :=
  size_of_le ((size_real.mpr e).bound.mul h.bound) (.of_forall (norm_smul_le ..))

lemma Size.app {L : Hy (E →L[ℝ] F)} (h : Size k M L) (g : Size k N x) :
    Size k (M * N) (L x) :=
  size_of_le (h.bound.mul g.bound) (.of_forall (L.le_opNorm x))

lemma Size.coeff {c : Hy ℝ} (h : Size k M x) (e : c ≲[k] 1) :
    Size k M (c • x) := by
  simpa only [one_mul] using h.scale e

lemma Size.clm {L : Hy (E →L[ℝ] F)} (h : Size k M x) (g : Size k 1 L) :
    Size k M (L x) := by
  simpa only [one_mul] using g.app h

lemma Size.map (L : E →L[ℝ] F) (h : Size k M x) : Size k M (L x) :=
  h.clm (L := L) ((k.bound_one).mpr (k.const _))

variable {s t : ℝ} {u : Hy ℝ} {f : Hy (ℝ → E)}

/-- Approximate derivative v at u. -/
structure Listens (k : Budget) (M : Hy ℝ) (f : Hy (ℝ → E)) (v : Hy E)
    (u : Hy ℝ) : Prop where
  diff : Ev (DifferentiableAt ℝ f u)
  error : Size k M (deriv f u - v)

lemma Listens.change (hf : Listens k M f x u) (h : Size k M (x - y)) :
    Listens k M f y u :=
  ⟨hf.diff, hf.error.trans h⟩

lemma Listens.mono (hf : Listens k M f x u) (h : M ≲[k] N) :
    Listens k N f x u :=
  ⟨hf.diff, hf.error.mono h⟩

lemma Listens.peel {g : Hy (ℝ → E)} (hf : Listens k M f x u)
    (hg : Ev (HasDerivAt g (x - y) u)) :
    Listens k M (f - g) y u := by
  constructor
  · filter_upwards [hf.diff, hg] with i h j using h.sub j.differentiableAt
  · refine hf.error.congr ?_
    filter_upwards [hf.diff, hg] with i h j
    rw [(h.hasDerivAt.sub j).deriv, sub_sub, sub_add_cancel]

/-- Integrating the error. -/
lemma variation (hu : Ev (u ∈ Icc s t))
    (h : ∀ z : Hy ℝ, Ev (z ∈ Icc s t) → Listens k M f 0 z) :
    Size k M (f u - f s) := by
  have diff : Ev (∀ z ∈ Icc s t, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).diff
  obtain ⟨C, hC, hp, hb⟩ := k.uniform (α := ℝ)
    (· ∈ Icc s t) (fun z => ‖deriv f z‖) (fun _ => M)
    (fun z hz => by simpa only [sub_zero] using (h z hz).error.bound)
  refine size_of_le (C := C * |M| * (t - s)) (by ugrow [hC]) ?_
  filter_upwards [diff, hb, hu, hp] with i d e a p
  refine le_trans (norm_image_sub_le_of_norm_deriv_le_segment'
    (fun z hz => (d z hz).hasDerivAt.hasDerivWithinAt)
    (fun z hz => (le_abs_self _).trans (e z (Ico_subset_Icc_self hz))) u a) ?_
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right a.2 _) (by positivity)

def crest (θ : ℝ) (p q : E) := Real.cos θ • p + Real.sin θ • q

def quarter (θ : ℝ) (p q : E) := Real.sin θ • p - Real.cos θ • q

lemma wave_cost (θ : Hy ℝ) (hx : Size k M x) (hy : Size k M y) :
    Size k M (crest θ x y) ∧ Size k M (quarter θ x y) := by
  have hc : Real.cos θ ≲[k] 1 :=
    .of_abs_le (.of_forall (by rw [abs_one]; exact Real.abs_cos_le_one _))
  have hs : Real.sin θ ≲[k] 1 :=
    .of_abs_le (.of_forall (by rw [abs_one]; exact Real.abs_sin_le_one _))
  exact ⟨(hx.coeff hc).add (hy.coeff hs), (hx.coeff hs).sub (hy.coeff hc)⟩

def potential (l a : ℝ) (p q : ℝ → E) (v : ℝ) :=
  (a * l) • quarter (v / l) (p v) (q v)

lemma deriv_potential {p q : ℝ → E} {l a v : ℝ} (hl : l ≠ 0)
    (hp : DifferentiableAt ℝ p v) (hq : DifferentiableAt ℝ q v) :
    HasDerivAt (potential l a p q)
      (a • crest (v / l) (p v) (q v) -
        (a * l) • crest (v / l) (deriv q v) (-deriv p v)) v := by
  have z := (hasDerivAt_id' v).div_const l
  have d := ((z.sin.smul hp.hasDerivAt).sub
    (z.cos.smul hq.hasDerivAt)).const_smul (a * l)
  refine d.congr_deriv ?_
  simp only [crest, smul_add, smul_sub, smul_smul]
  have e (b : ℝ) : a * l * (b * (1 / l)) = a * b := by
    rw [one_div, mul_mul_mul_comm, mul_inv_cancel₀ hl, mul_one]
  rw [e, e, mul_neg, neg_smul, smul_neg]
  abel

/-- Envelope regularity over the listening interval. -/
def Envelope (k : Budget) (s t : ℝ) (p : Hy (ℝ → E)) : Prop :=
  ∀ z : Hy ℝ, Ev (z ∈ Icc s t) → AllJetAt k 1 p z

variable {l a : Hy ℝ} {p q : Hy (ℝ → E)}

lemma Envelope.size (hp : Envelope k s t p) (hu : Ev (u ∈ Icc s t)) :
    Size k 1 (p u) := (hp _ hu).val

lemma Envelope.diff (hp : Envelope k s t p) (hu : Ev (u ∈ Icc s t)) :
    Ev (DifferentiableAt ℝ p u) :=
  (hp _ hu 1).cd.mono fun h => h.differentiableAt (by decide)

lemma Envelope.derivative (hp : Envelope k s t p) : Envelope k s t (deriv p) :=
  fun _ hu => (hp _ hu).fderiv.map (ContinuousLinearMap.apply ℝ E (1 : ℝ))

lemma Envelope.neg (hp : Envelope k s t p) : Envelope k s t (-p) :=
  fun _ hu => (hp _ hu).neg

/-- Listening to an approximate sinusoidal carrier. -/
structure Carrier (k : Budget) (s t : ℝ) (M l a : Hy ℝ) (p q f : Hy (ℝ → E)) :
    Prop where
  ne : Ev (l ≠ 0)
  cos : Envelope k s t p
  sin : Envelope k s t q
  listens (z : Hy ℝ) : Ev (z ∈ Icc s t) →
    Listens k M f (a • crest (z / l) (p z) (q z)) z

lemma Carrier.peel (h : Carrier k s t M l a p q f) :
    Carrier k s t M l (a * l) (deriv q) (-deriv p)
      (f - potential l a p q) := by
  refine ⟨h.ne, h.sin.derivative, h.cos.derivative.neg, fun u hu =>
    (h.listens _ hu).peel ?_⟩
  filter_upwards [h.ne, h.cos.diff hu, h.sin.diff hu] with _ hl hp hq
  exact deriv_potential hl hp hq

lemma Carrier.rough (h : Carrier k s t M l a p q f) (ha : a ≲[k] M)
    (hu : Ev (u ∈ Icc s t)) : Size k M (f u - f s) := by
  refine variation hu fun z hz => (h.listens _ hz).change ?_
  simpa only [mul_one, sub_zero] using
    (wave_cost (z / l) (h.cos.size hz) (h.sin.size hz)).1.scale ha

/-- One integration by parts. -/
lemma Carrier.bound (h : Carrier k s t M l a p q f) (ha : a * l ≲[k] M)
    (hu : Ev (u ∈ Icc s t)) : Size k M (f u - f s) := by
  have est (z : Hy ℝ) (hz : Ev (z ∈ Icc s t)) : Size k M (potential l a p q z) := by
    simpa only [potential, mul_one] using
      (wave_cost (z / l) (h.cos.size hz) (h.sin.size hz)).2.scale ha
  refine ((h.peel.rough ha hu).add ((est u hu).sub
    (est s (hu.mono fun h => ⟨le_rfl, h.1.trans h.2⟩)))).eq ?_
  intro i
  rw [Pi.sub_apply, Pi.sub_apply]
  abel

/-- Twice by parts. -/
lemma Carrier.primitive (h : Carrier k s t M l a p q f) (ha : a * l * l ≲[k] M)
    (mute : Ev (p s = 0 ∧ q s = 0 ∧ f s = 0)) (hu : Ev (u ∈ Icc s t)) :
    Size k M (f u - (a * l) • quarter (u / l) (p u) (q u)) := by
  refine (h.peel.bound ha hu).congr ?_
  filter_upwards [mute] with _ hh
  simp only [Pi.sub_apply, potential, quarter, hh.1, hh.2.1, hh.2.2, smul_zero, sub_zero]

end Listen

section Arrival

/-- Projection of raw variation onto the rescaled curvature slot. -/
def radiation : Raw →L[ℝ] Raw :=
  (IsLinearMap.mk' (fun r => (0, 0, r.r) : Raw → Raw)
    (by poly_fam)).toContinuousLinearMap

lemma radiation_apply (y : Raw) : radiation y = (0, 0, y.r) := rfl

/-- Subpower losses with respect to the wavelength. -/
abbrev blur (l : Hy ℝ) : Budget := Budget.subpow 0 l⁻¹

variable {l a : Hy ℝ} {D : Deck} {b : Pattern} {s t : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The variation of interest is an integral of an observable.
Here `W` is baseline and `u` a single probe field; `x` is the path (parametrized
by retarded time), `f` the integral, `L` the response of the observable
to variations of the field. -/
structure PicksUp (D : Deck) (U : ℝ) (W : V 4 → Raw) (u : Hy (V 4 → Raw))
    (s t : ℝ) (l a : Hy ℝ) (x : Hy (ℝ → V 4)) (f : Hy (ℝ → E))
    (L : Hy (ℝ → Raw →L[ℝ] E)) : Prop where
  path : Envelope (blur l) s t x
  gain : Envelope (blur l) s t L
  whereAt : Ev (∀ z ∈ Icc s t, x z ∈ slab ∧ D.ret (x z) = z)
  start : Ev (¬ gate D U (x s) ∧ f s = 0)
  listens (z : Hy ℝ) : Ev (z ∈ Icc s t) →
    Listens (blur l) (rate₂ a) f (L z (u (x z) - W (x z))) z

/-- Quarter-wave expansion of a primitive, accurate relative to the leading
scale a·l with a spare half-power of l (modulo subpower losses). -/
structure Reception (s t : ℝ) (l a : Hy ℝ) (Y : Hy (Bool → ℝ → E))
    (f : Hy (ℝ → E)) : Prop where
  envelope (i : Bool) : Envelope (blur l) s t (Y i)
  expansion (z : Hy ℝ) : Ev (z ∈ Icc s t) →
    Size (blur l) (a * l * √l)
      (f z - (a * l) • quarter (z / l) (Y false z) (Y true z))

variable [Dial]

def cap (w : Packet) (p : Param) : Bool → V 4 → Raw
  | false => w.cosine false p + w.cosine true p
  | true => w.sine false p + w.sine true p

lemma lead_apply (w : Packet) (p : Param) (x : V 4) (l a : ℝ) :
    lead D l a w p x =
      a • crest (D.ret x / l) (cap w p false x) (cap w p true x) := by
  simp only [lead, fundamental, Pi.add_apply, Pi.smul_apply, Packet.wave,
    crest, cap, ← smul_add]
  rw [add_add_add_comm, ← smul_add, ← smul_add]

lemma cap_mute {w : Packet} {U r : ℝ} (h : Packet.Prepared D U r w)
    {x} (hx : x ∈ slab) (he : ¬ gate D U x) (p i) :
    cap w p i x = 0 := by
  have mute {y : Family} (hy : Narrow D U y) := hy.support.self_of_nhdsSet _ hx he p
  cases i
  · simp only [cap, Pi.add_apply, mute (h.cosine _), add_zero]
  · simp only [cap, Pi.add_apply, mute (h.sine _), add_zero]

lemma cover_gap {y : Hy Family} (hy : Cover l y)
    (p : Hy Param) {x : Hy (V 4)} (hx : Ev (x ∈ slab)) :
    Size (blur l) (√l) (y p x - radiation (y p x)) := by
  let L : (Tcr × Frm TAlg) →L[ℝ] Raw :=
    (IsLinearMap.mk' (fun u => (u.1, u.2, 0) : Tcr × Frm TAlg → Raw)
      (by poly_fam)).toContinuousLinearMap
  have v : Size (blur l) (√l) ((y p x).I, (y p x).A) :=
    (hy.small p x hx).val.mono (Budget.base_le _)
  refine (v.map L).eq ?_
  intro
  exact Prod.ext (sub_zero _) (Prod.ext (sub_zero _) (sub_self _))

namespace Broadcast

variable [Request] [Design] [Scene] [Paint]
  {g : ℝ → ℝ} {w : Hy Packet} {u : Hy Family}
  (h : Broadcast D b l a g w u)
include h

lemma cap_gap (p : Hy Param) {x : Hy (V 4)} (hx : Ev (x ∈ slab)) (i : Bool) :
    Size (blur l) (√l) (cap w p i x - radiation (cap w p i x)) := by
  have gap {y z : Hy Family} (hy : Cover l y) (hz : Cover l z) :
      Size (blur l) (√l) (y p x + z p x - radiation (y p x + z p x)) := by
    simp only [map_add, add_sub_add_comm]
    exact (cover_gap hy p hx).add (cover_gap hz p hx)
  cases i
  · exact gap (h.good.cosine _) (h.good.cosine _)
  · exact gap (h.good.sine _) (h.good.sine _)

lemma cap_cost (p : Hy Param) {x : Hy (V 4)} (hx : Ev (x ∈ slab)) (i : Bool) :
    AllJetAt (blur l) 1 (cap w p i) x := by
  cases i
  · exact ((h.good.cosine _).all p _ hx).add ((h.good.cosine _).all p _ hx)
  · exact ((h.good.sine _).all p _ hx).add ((h.good.sine _).all p _ hx)

variable {x : Hy (ℝ → V 4)} {f : Hy (ℝ → E)} {L : Hy (ℝ → Raw →L[ℝ] E)}
    {p : Hy Param} (hh : PicksUp D b.U b.W (u p) s t l a x f L)
include hh

private lemma listen {M : Hy ℝ} (hM : rate₂ a ≲[blur l] M) :
    Carrier (blur l) s t M l a
      (fun z => L z (cap w p false (x z)))
      (fun z => L z (cap w p true (x z))) f := by
  have pth (z : Hy ℝ) (hz : Ev (z ∈ Icc s t)) :
      Ev (x z ∈ slab ∧ D.ret (x z) = z) := by
    filter_upwards [hh.whereAt, hz] with _ e d using e z d
  have env (i) : Envelope (blur l) s t (fun z => L z (cap w p i (x z))) := by
    intro z hz
    simpa only [one_mul] using (hh.gain _ hz).clm_apply
      ((hh.path _ hz).comp_left (h.cap_cost p (pth z hz).left i))
  refine ⟨h.good.pos.left.mono (·.ne'), env _, env _, ?_⟩
  intro z hz
  have gap : Size (blur l) (rate₂ a)
      (u p (x z) - b.W (x z) - lead D l a w p (x z)) :=
    (h.leading p _ (pth z hz).left).val.mono (Budget.base_le _)
  refine ((hh.listens _ hz).change ((gap.clm (hh.gain.size hz)).congr ?_)).mono hM
  filter_upwards [(pth z hz).right] with i e
  rw [map_sub _ (_ - _) _, lead_apply, e, map_smul, crest, crest, map_add, map_smul, map_smul]

/-- The computed carrier primitive with projected response. -/
lemma receive :
    Reception s t l a (fun i z => L z (radiation (cap w p i (x z)))) f := by
  have pth (z : Hy ℝ) (hz : Ev (z ∈ Icc s t)) : Ev (x z ∈ slab) := by
    filter_upwards [hh.whereAt, hz] with _ e d using (e z d).1
  constructor
  · intro i z hz
    simpa only [one_mul] using (hh.gain _ hz).clm_apply
      (((hh.path _ hz).comp_left (h.cap_cost p (pth z hz) i)).map radiation)
  intro z hz
  have hp := h.good.pos
  have hs := h.good.short.strict
  have err : rate₂ a ≲[blur l] a * l * √l := by
    unfold rate₂
    ugrow [hp, h.good.weak, (huge_inverse hp.left hs).same_poly]
  have q := (h.listen hh err).primitive (by ugrow [hp, hs]) (by
    filter_upwards [h.good.prepared, hh.start,
      pth s (hz.mono fun h => ⟨le_rfl, h.1.trans h.2⟩)] with i hi e m
    rw [cap_mute hi m e.1, cap_mute hi m e.1, map_zero]
    exact ⟨rfl, rfl, e.2⟩) hz
  refine q.trans ?_
  have gap (i) := (h.cap_gap p (pth z hz) i).clm (hh.gain.size hz)
  refine ((wave_cost (z / l) (gap false) (gap true)).2.scale (.refl (a * l))).eq ?_
  intro i
  rw [← smul_sub, map_sub, map_sub]
  congr 1
  simp only [quarter, smul_sub]
  exact sub_sub_sub_comm ..

end Broadcast
end Arrival

end ADS.Seed.Telegraph

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
