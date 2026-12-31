module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedChart
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.NearVertices
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Away -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Inlet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.SecondRobustCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondTailPlayPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTubeLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI

-- internal

/-!
# Estimates on surgery profiles

Low convergence estimates around [V] K8.6 "Outer convergence";
corollaries for the companions of `Chart` are at the end (`Duo`).
We call the marked axis the source or tip. The relevant fields:

* `Δ`: the perturbation `p.pull - j.base.pull`. Think of `p` as
  having the outer expansion of `Focus.Image`: slow plus wave.
* `σ = j.drift k`: the slow size; price `δ = -(order+1)/4` where
  `order` is insertion order. Derivatives barely cost anything on
  this part, to relevant orders, because the regular + deep split
  shields us from cusp costs near the tip (`slow`).
* The wave costs instead `k⁻¹ a^order` (and `k^n` extra at derivative
  `n`). In addition we gain the cusp depth `ρ` to a huge power,
  losing at most one `ρ` per derivative (`wave`).

Combine these for the effective charges on `Δ` away from nodes
(`away`); we use the expansion on outer points. Right on the
axis, read jets from below where there's no wave (`axis`).
We highlight a useful microscopic variant
(`micro`; also used for exterior continuation): wave
charges pay themselves from depth gains if close enough to the tip
and not going to too high orders. At nodes we have other inputs; in
particular `whole` gets the global power gain `-1/4` for values.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
open scoped Accelerate
public section
noncomputable section

open scoped Dominance EvRW Price Source.Config

open Aug Set Gauge Cyl Filter Topology ER Wedge
variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {p q : ℋ (Play c)} {n : ℕ}
local notation "k" => (K.val)
local notation "σ" => (j.drift k)
local notation "δ" => (-((j.order:ℝ)+1)/4)
local notation "Δ" => (p.pull - j.base.pull)

/-! ## The expansion on outer points -/

section
omit [c.Ready]

theorem Presented.forget_drift {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {i : ℕ∞} {x : ℋ E} {f : ℋ (E → F)}
    {d : ℋ (ι → ℝ)} (hf : K.g.Sym i f x d (j.drift K.val)) :
    ordinary.Sym i f x d 1 := /-impl-/
  ⟨hf.uc, fun w hw _ => by dominance only [hf.bound w hw, Companion.fee K j]⟩

variable {x : ℋ (X 4)} {f : ℋ Image}

theorem Resolves.phase_ordinary (hf : Resolves j K p f)
    (hv : v.Sound) (hd : j.root.Deck j.D) (hx : j.Optic x) :
    ordinary.Sym ⊤ f.Φ x (j.cost x) 1 := /-impl-/ by
  obtain ⟨i, n, hn⟩ := Job.tubes_ev.mp hx.2.2
  exact (Presented.forget_drift (hf.phase x hx i n hn)).along_add (hv.phase_sym hd hx hn)

/-- Evaluate `V` at phase `kΦ`. Either `V` vanishes locally, or `Φ` has
controlled derivatives; differentiating the phase costs a `k`. -/
theorem Resolves.wave_of_sym {P : Gauge} {s : ℋ ℝ} {C : ℋ (Fin 4 → ℝ)}
    (hf : Resolves j K p f) (hv : v.Sound) (hd : j.root.Deck j.D)
    (hx : j.Outer x) (hc : ∀ i, P.Dom (k * j.cost x i) (C i))
    (h : j.Optic x → (∀ ε > 0, Ev (x ∈ j.tubes ε)) →
      ∀ θ : ℋ ℝ, P.Sym ⊤ f.V (x, θ) (Sum.elim C 1) s) :
    P.Sym ⊤ (p.pull - f.slow) x C (k⁻¹ * s) := /-impl-/ by
  by_cases hz : Ev (x ∈ f.dark)
  · exact Sym.zero.congr ((hf.germ_dark hz).mono fun e => e.mono fun y hy => sub_eq_zero.mpr hy)
  obtain ⟨ho, ht⟩ := hf.support x hx (Ev.not_iff.mpr hz)
  have hφ : P.Sym ⊤ f.Φ x (j.cost x) 1 := (hf.phase_ordinary hv hd ho).of_ordinary
  have hj : P.Drift ⊤ (fun y => k * f.Φ y) x C 1 :=
    ((Sym.const Dom.refl).mul hφ).drift.reprice
      (fun i => by dominance only [hc i, Ev.all K.one_lt])
      (fun i => by simpa using hc i)
  have hfix := Fits.prodMk (Fits.id (c := C)) hj.fits_one
  have hinv : P.Sym ⊤ (fun _ => k⁻¹) x C k⁻¹ := .const Dom.refl
  refine (hinv.smul ((h ho ht _).comp (f := fun y => (y, k * f.Φ y)) hfix)).congr ?_
  evt [hf.eval] with he
  rw [← he]
  filter_upwards with y
  simp [Image.wave]

end

namespace Presented

variable (h : Presented v K p) {f : ℋ Image} {x : ℋ (X 4)}
include h

section
omit [c.Ready]

theorem phase_sym (hf : Resolves j K p f) (hx : j.Optic x) :
    K.g.Sym ⊤ f.Φ x (j.cost x) 1 := /-impl-/
  (hf.phase_ordinary h.guard.toSound h.deck hx).of_ordinary

theorem wave (hf : Resolves j K p f) (hx : j.Outer x) :
    K.g.Sym ⊤ (p.pull - f.slow) x (fun i => k * j.cost x i)
      (k⁻¹ * a k ^ j.order * j.ρ x ^ j.m) := /-impl-/ by
  simp only [mul_assoc]
  refine hf.wave_of_sym h.guard.toSound h.deck hx (fun _ => .refl) fun _ _ θ =>
    (hf.fast x θ hx).cost ?_
  rintro (i | _)
  · change K.g.Dom (j.cost x i) (k * j.cost x i)
    dominance only
  · exact Dom.refl

theorem rho_cost (hx : j.Outer x) :
    Ev (0 < j.ρ x) ∧ Ev (j.ρ x ≤ 1) ∧
    ∀ i, K.g.Dom (j.cost x i) (j.ρ x)⁻¹ := /-impl-/ by
  rw [← and_assoc, ← Ev.and_iff]
  exact ⟨hx.1.mono fun hx => j.ρ_mem h.soundD hx.2, fun i => Dom.of_le (hx.1.mono fun hx => by
    obtain ⟨ha, hb⟩ := j.cost_mem h.soundD hx.2 i
    rw [Real.norm_of_nonneg (zero_le_one.trans ha)]
    exact hb.trans (le_abs_self _))⟩

theorem m_bound : (c.r : ℝ) - 1 ≤ j.m := /-impl-/ by
  refine Ev.const_iff.mp ?_
  evt [h.approx.fixed, h.approx.feed] with hf hs
  change _ ≤ Source.m j.base.rates
  rw [← hf.2]
  exact le_trans (by price only [hs.near]) hs.rates.m_bounds.1

end

theorem deep : (watch c : ℝ)+100 ≤ j.m := /-impl-/ by
  have hr : watch c + 101 ≤ c.r := by budget c []
  price only [h.m_bound, hr]

/-- Low-order slow estimates at unit derivative cost. In the strip,
the singular remainder from `split` has huge depth gain, with depth
positive since `x` is off axis. -/
theorem slow (hf : Resolves j K p f) (hx : j.Outer x) :
    K.g.Sym (watch c) (f.slow - j.base.pull) x 1 σ := /-impl-/ by
  by_cases hs : Ev (x ∈ j.D.strip)
  · have hc := hs.mono (q := x ∈ j.D.cove j.D.tail) fun h' => h.soundD.strip_subset_cove h'
    obtain ⟨r, hsp⟩ := hf.split
    have hd := hs.and (hx.1.mono (q := x ∈ j.D.punct) fun h => h.2)
    have hb := hsp.pure.band x (Ev.and (Ev.all trivial) hd)
    have hr := hsp.regular x (Ev.and (Ev.all trivial) hc)
    refine Sym.along_add ?_ (hr.lower le_top)
    have costs := h.rho_cost hx
    evrw [show Ev (j.ρ x = j.D.ρ x) from hs.mono fun hs => ite_eq_left hs,
          show Ev (j.cost x = j.D.cost x) from hs.mono fun hs => ite_eq_left hs] at costs
    obtain ⟨hρ, hρ', hc⟩ := costs
    exact (hb.cost hc).decost le_top fun _ hw => by dominance only [hw, h.deep, hρ, hρ']
  · refine ((hf.slow x hx).cost ?_).lower le_top
    intro i
    evrw [show Ev (j.cost x = 1) from (Ev.not_iff.mpr hs).mono fun hs => ite_eq_right hs]
    exact Dom.refl

/-! ## The regular comparison at the tip -/

section
omit [c.Ready]

theorem source_away (hx : Cv (j.D.rel x) 0) : Job.Away j.nodes x := /-impl-/
  (h.guard.toSound.cusp_away h.deck hx).mono (Job.vertices_mono (by linarith only [h.guard.pos]))

theorem source_cove (hx : Cv (j.D.rel x) 0) : Ev (x ∈ j.D.cove j.D.tail) := /-impl-/ by
  obtain ⟨r, hr, hc⟩ := h.soundD.cove_ball h.soundD.tail_pos
  exact (hx.norm.eventually (ge_mem_nhds (by simpa using hr))).mono
    fun _ hy => interior_subset (hc _ hy)

-- begin internal

private theorem light (hf : Resolves j K p f) (hx : j.Outer x) (hc : Cv (j.D.rel x) 0)
    (hz : ¬ Ev (x ∈ f.dark)) : Ev (x ∈ j.D.strip) := by
  have ht := (hf.support x hx (Ev.not_iff.mpr hz)).2 (32*j.w) (by linarith only [h.guard.pos])
  evt [ht, h.source_cove hc] with ht hc
  exact (h.guard.toSound.packed_tubes h.deck ht hc).2.1

-- end internal

end

theorem ref_pull (hx : Ev (x ∈ j.D.wedge)) :
    ordinary.Sym (watch c) j.base.pull x 1 1 := /-impl-/
  (h.deck.pull_origin (hx.mono h.inside)).1.lower (wm _)

theorem uc (hx : Ev (x ∈ j.D.wedge)) : UCAt (watch c) Δ x := /-impl-/ by
  intro n hn
  evt [hx, h.refl.reg_pull, (h.ref_pull hx).uc n hn] with hx hp hr
  exact ((hp _ hx).lower (hn.trans (by budget c []))).sub hr

/-! Along the axis the jets of `Δ` through watch order coincide
with those of the regular slow increment `r`. Indeed, just below
the tip we are on outer points, and both the wave and the singular
tail vanish. -/

section

-- Avoid local notation σ in a `variable` command (Lean hygiene).

variable {r : ℋ TenF} (hf : Resolves j K p f)
  (hs : Tail.CoveSplit K.g j.D univ (fun _ => j.drift K.val) j.m (f.slow - j.base.pull) r)
include hs

omit [c.Ready] in
theorem reg_tip (t : ℋ ℝ) :
    K.g.Sym ⊤ r (j.D.axis t) 1 σ := /-impl-/
  hs.regular _ (Ev.and (Ev.all trivial) (h.source_cove (by simp)))

include hf

omit [c.Ready] in
theorem below_uniform :
    ∃ b > 0, Ev (∀ x, ‖j.D.rel x‖ < b →
      j.D.v x < j.D.lo (j.D.θ x) → Δ x = r x) := /-impl-/ by
  refine Spillover.right fun b hb _ => ?_
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro x hx hv
  have hx : Cv (j.D.rel x) 0 := cv_zero_iff.mpr (by dominance only [cv_zero_iff.mp hb, hx])
  have hc := h.source_cove hx
  have hp : Ev (x ∈ j.D.punct) := hv.mono fun hv => PBH.bay_punct hv
  have ho : j.Outer x := by
    refine ⟨?_, h.source_away hx⟩
    evt [hp, hc, hv]
    have hd := h.soundD
    have hc' : x ∈ j.D.cove (20*j.D.tail) := hd.cove_mono (by linarith only [hd.tail_pos]) hc
    exact ⟨(hd.wedge_on_cove hc').mpr (hv.le.trans (hd.lo_le_hi _)), hp⟩
  have hb : Ev (x ∈ f.dark) := by
    by_contra hno
    refine Ev.const_iff.mp ?_
    evt [hv, h.light hf ho hx hno] with hv hs
    exact (not_le.mpr hv) hs.2.1
  evt [hc, hp, hv, hs.pure.below, hf.germ_dark hb] with hc hp hv he hzero
  rw [Pi.sub_apply, hzero.self_of_nhds]
  exact sub_eq_zero.mp (he x trivial hc hp hv.le)

omit [c.Ready] in
/-- Just below the axis, the perturbation agrees with the regular increment
(`PBH.Under` in `Second.PBH.Inlet`). -/
theorem below_axis :
    Ev (∀ t, Δ =ᶠ[𝓝[{x | j.D.v x < j.D.lo (j.D.θ x)}] (j.D.axis t)] r) := /-impl-/ by
  obtain ⟨b, hp, he⟩ := h.below_uniform hf hs
  evt [he]
  intro t
  rw [eventuallyEq_nhdsWithin_iff]
  have hc : Continuous j.D.rel := j.D.rel_reg.continuous
  filter_upwards [hc.norm.continuousAt (gt_mem_nhds (show _ < b by simpa using hp))] with y hy
  exact he y hy

end

theorem axis (t : ℋ ℝ) :
    K.g.Sym (watch c) Δ (j.D.axis t) 1 σ := /-impl-/ by
  obtain ⟨f, hf⟩ := h.image
  obtain ⟨r, hs⟩ := hf.split
  refine ⟨h.uc (Ev.all (h.soundD.axis_mem_wedge t)), fun w hw _ =>
    ((h.reg_tip hs t).bound w le_top).congr ?_⟩
  have ha := h.uc (Ev.all (h.soundD.axis_mem_wedge t)) _ hw
  evt [h.below_axis hf hs, ha, (h.reg_tip hs t).uc w.length le_top] with he ha hb
  exact ((PBH.Under.jets he h.soundD ha hb).jets _ le_rfl).symm

/-! ## Combined estimates -/

/-- Cost of the outer expansion at unweighted order n. -/
@[expose] def charge (j : Job c) (n : ℕ) : ℝ :=
  max (-((j.order:ℝ)+1)/4) ((n:ℝ)-1-j.order/4)

-- begin internal

/-- Two unweighted estimates: away from nodes (cost k^n on wave),
and near source (depth gains also pay the k^n). -/
private theorem joint (hx : Ev (x ∈ j.D.wedge)) (ha : Job.Away j.nodes x)
    (hn : n ≤ watch c) {b : ℝ} (hb : δ ≤ b)
    (gain : charge j n ≤ b ∨ (K.Bd (-1/(20*c.N)) (j.D.rel x) ∧ n ≤ 4*c.N+10)) :
    K.g.Sym n Δ x 1 (k^b) := by
  have hd : K.g.Dom σ (k^b) := by dominance only [drift_mag K j, hb]
  by_cases hp : Ev (x ∈ j.D.punct)
  case neg =>
    have he : Ev (j.D.axis (x 0) = x) := by
      evt [Ev.not_iff.mpr hp] with hp
      have : X.tail x = j.D.o := not_not.mp hp
      rw [Drum.axis, ← this, X.cons_tail]
    exact (((h.axis _).lower (by exact_mod_cast hn)).along_move he).mono hd
  have ho : j.Outer x := ⟨hx.and hp, ha⟩
  obtain ⟨f, hf⟩ := h.image
  have hs := ((h.slow hf ho).lower (show (n : ℕ∞) ≤ _ by exact_mod_cast hn)).mono hd
  by_cases hz : Ev (x ∈ f.dark)
  · exact hs.congr ((hf.germ_dark hz).mono fun e => e.sub .rfl)
  refine Sym.along_trans ?_ hs
  obtain ⟨hρ, hρ', hc⟩ := h.rho_cost ho
  have wave := (h.wave hf ho).cost (c' := fun _ => k * (j.ρ x)⁻¹)
    (fun i => by dominance only [hc i])
  refine wave.decost le_top fun _ hw => ?_
  unfold a
  rcases gain with high | ⟨tiny, small⟩
  · unfold charge at high
    dominance only [hρ, hρ', hw, hn, h.deep, high]
  · have hN : 1 ≤ c.N := by budget c []
    have ht : Cv (j.D.rel x) 0 := cv_zero_iff.mpr (by dominance only [tiny, hN])
    have hr : K.Bd (-1/(20*c.N)) (j.ρ x) := by
      have hle : Ev (j.ρ x ≤ ‖j.D.rel x‖) := by
        have ht' : Ev (‖j.D.rel x‖ ≤ 0.25) := ht.norm.eventually (ge_mem_nhds (by norm_num))
        evt [ht', h.light hf ho ht hz] with ht' hs
        exact (ite_eq_left hs).trans_le (h.soundD.ρ_le_rel ht')
      dominance only [tiny, hle, hρ]
    have hm : 1000 * (c.N:ℝ)^2 ≤ j.m := by
      have r := (inferInstance : c.Ready)
      have h₂ := (Nat.pow_le_pow_right hN (by decide : 2 ≤ 100)).trans r.deep
      price only [h.m_bound, hN, h₂, r.high]
    dominance only [hb, hρ, hr, hw, small, hN, hm]

-- end internal

theorem away (hx : Ev (x ∈ j.D.wedge)) (ha : Job.Away j.nodes x) (hn : n ≤ watch c) :
    K.g.Sym n Δ x 1 (k^(charge j n)) := /-impl-/
  h.joint hx ha hn (le_max_left ..) (.inl le_rfl)

/-- Only pay slow price within `k^(-1/(20*N))` of the source:
if not locally dark and off-axis we're on the strip, with depth
at least as small in price as this radius; `m ≫ N²` lets the depth
gains absorb derivative costs. -/
theorem micro (hx : Ev (x ∈ j.D.wedge)) (ht : K.Bd (-1/(20*c.N)) (j.D.rel x))
    (hn : n ≤ 4*c.N+10) : K.g.Sym n Δ x 1 (k^δ) := /-impl-/ by
  have hc : Cv (j.D.rel x) 0 :=
    cv_zero_iff.mpr (by dominance only [ht, show 1 ≤ c.N by budget c []])
  exact h.joint hx (h.source_away hc) (by budget c [hn]) le_rfl (.inr ⟨ht, hn⟩)

end Presented

/-! ## At nodes -/
open Veil

namespace Presented

variable (h : Presented v K p) {x : ℋ Pt}
include h

section
omit [c.Ready]

theorem base_echo (m : ℤ) (x) : j.base.pull (j.echo m x) = j.base.pull x := /-impl-/
  h.deck.good.solves.pull_periodic.int_mul m x

theorem echo_pull : Ev (∀ m x, p.pull (j.echo m x) = p.pull x) := /-impl-/ by
  evt [h.approx.fixed, h.approx.solves] with hf hs
  intro m x
  have he : p.L = j.root.L := congrArg Stage.L hf.1
  rw [Job.echo, ← he]
  exact hs.pull_periodic.int_mul m x

theorem echo (m : ℋ ℤ) : Ev (∀ y, Δ (j.echo m y) = Δ y) := /-impl-/
  h.echo_pull.mono fun he y => congrArg₂ (· - ·) (he m y) (h.base_echo m y)

end

-- begin internal

omit h [c.Ready] in
private theorem cap_bill (i : j.Id) (x : ℋ Pt) :
    K.g.Dom (j.capSize i k x) (k^(-(j.order:ℝ)/4)) := by
  have ht : Ev (‖a k ^ (1/4:ℝ)‖ ≤ |(1:ℝ)|) := by unfold a; dominance only
  unfold Job.capSize
  refine (Dom.refl.mul (Dom.of_le (a := 1) (ht.mono fun h => ?_))).trans ?_
  · split
    · exact le_rfl
    · exact h
  · unfold a; dominance only

-- end internal

/-- Across nodes in the high insertion case, use the cap expansion. -/
theorem carve (ho : 8 ≤ j.order) (hx : Ev (x ∈ j.D.wedge)) (hn : n ≤ watch c) :
    K.g.Sym n Δ x 1 (k^((n:ℝ)-j.order/4)) := /-impl-/ by
  by_cases ha : Job.Away j.nodes x
  · exact (h.away hx ha hn).mono (by unfold charge; dominance only)
  obtain ⟨i, m, hm⟩ := Job.near_node ha
  have hb := (h.cap ho i _ hm).mono (cap_bill i _)
  have hz : K.g.Sym n Δ (j.echo m x) 1 (k^((n:ℝ)-j.order/4)) :=
    hb.decost le_top fun _ hw => by dominance only [hw]
  unfold Job.echo at hz
  refine hz.translate.congr ?_
  evt [h.echo m] with he
  filter_upwards with y
  exact (he y).symm

/-- Value comparison everywhere. At first-order insertion, near
a node we only need value comparison from the lens hypothesis. -/
theorem whole (hx : Ev (x ∈ j.D.wedge)) :
    K.g.Sym (0 : ℕ) Δ x 1 (k^(-1/4:ℝ)) := /-impl-/ by
  by_cases ha : Job.Away j.nodes x
  · exact (h.away hx ha (Nat.zero_le _)).mono (by unfold charge; dominance only)
  rcases h.order with ho | ho
  · obtain ⟨i, m, hm⟩ := Job.near_node ha
    obtain ⟨U, g, hU, hg⟩ := h.lens ho i
    have ha := (h.guard.beam i).axis (j.tv i) (by
      rw [Job.tv, sub_self, abs_zero]
      linarith only [h.guard.pos])
    have hb : K.Bd (-1/4) (Δ (j.echo m x)) := (hg.core_bound hU ha hm).1
    have he : Ev (Δ (j.echo m x) = Δ x) := (h.echo m).mono fun h => h _
    evrw [he] at hb
    refine .along_mk ((h.uc hx).lower (by norm_cast; omega)) fun w hw => ?_
    rw [show w = [] by simpa using hw]
    exact hb.dom
  · exact (h.carve ho hx (Nat.zero_le _)).mono (by dominance only [ho])

end Presented

/-! ## Metric projections -/

namespace Companion
variable (h : Companion v K p q) {x : ℋ Pt}
include h

/-- Comparison through order `n`, both in aligned coordinates
(each field pulled by its own alignment) and in lab coordinates
(comparison at a common lab point). -/
abbrev Duo (j : Job c) (K : Scale) (q : ℋ (Play c)) (x : ℋ Pt)
    (n : ℕ) (b : ℝ) : Prop :=
  K.g.Sym n (q.pull - j.base.pull) x 1 (K.val^b) ∧
    K.g.Sym n (q.g - j.base.g) (q.phi x) 1 (K.val^b)

theorem away_duo (hx : Ev (x ∈ j.D.wedge)) (ha : Job.Away j.nodes x)
    (hn : n < watch c) :
    Duo j K q x n (Presented.charge j n) := /-impl-/
  h.transfer hx hn _ (le_max_left ..) (h.away hx ha hn.le)

theorem carve_duo (hx : Ev (x ∈ j.D.wedge)) (ho : 8 ≤ j.order)
    (hn : n < watch c) :
    Duo j K q x n ((n:ℝ)-j.order/4) := /-impl-/
  h.transfer hx hn _ (by price only) (h.carve ho hx hn.le)

theorem whole_duo (hx : Ev (x ∈ j.D.wedge)) : Duo j K q x 0 (-1/4) := /-impl-/
  h.transfer hx (by budget c []) _ (by price only) (h.whole hx)

theorem axis_duo (t : ℋ ℝ) (hn : n < watch c) :
    Duo j K q (j.D.axis t) n δ := /-impl-/
  h.transfer (Ev.all (h.soundD.axis_mem_wedge _)) hn _ le_rfl
    (((h.axis t).lower (by exact_mod_cast hn.le)).mono (by dominance only [drift_mag K j]))

theorem micro_duo (hx : Ev (x ∈ j.D.wedge)) (ht : K.Bd (-1/(20*c.N)) (j.D.rel x))
    (hn : n ≤ 4*c.N+10) : Duo j K q x n δ := /-impl-/
  h.transfer hx (by budget c [hn]) _ le_rfl (h.micro hx ht hn)

theorem pull (hx : Ev (x ∈ j.D.wedge)) : K.Bd (-1/4) (q.pull x - j.base.pull x) := /-impl-/
  (h.whole_duo hx).1.along_bd [] le_rfl

theorem g (hx : Ev (x ∈ j.D.wedge)) : K.Bd (-1/4) (q.g (q.phi x) - j.base.g (q.phi x)) := /-impl-/
  (h.whole_duo hx).2.along_bd [] le_rfl

end Companion

/-! ## High insertion corollary -/

namespace Presented
variable (h : Presented v K p)
include h

/-- At much higher insertion order even the low monitor changes little. -/
theorem delta_cv (ho : 40*c.r ≤ j.order) : Cv (j.base.delta p) 0 := /-impl-/ by
  have hc : watch c+2 ≤ c.r := by budget c []
  have ho' : 8 ≤ j.order := by omega
  have hd : K.g.Dom (j.drift K.val) (K.val ^ (-2 : ℝ)) := by
    dominance only [ho', drift_mag K j]
  obtain ⟨pf, ps⟩ := h.refl.displays
  obtain ⟨bf, bs⟩ := display (p := j.base) h.house.stage (Ev.all rfl) (Ev.all h.house.solves)
  have hb : K.Bd (-2) (p.monitor j.base.toStage - j.base.monitor j.base.toStage) := by
    refine ((pf.sub bf).bd.mpr ?_).prodMk
      ((ps.sub bs).bd.mpr fun t _ => (h.refl.sym_slots t).mono hd)
    intro x hx
    have hx : Ev (x ∈ j.D.wedge) := hx.mono fun h => h.1
    -- `carve` controls pulls; `drop` goes to lab differences using full chart estimates.
    -- Return to aligned-frame differences of lab components for the monitor.
    have hr := h.refl.drop (u := p.g) hx le_rfl le_top h.full (-2) (by price only [ho'])
      ((h.carve ho' hx le_rfl).mono (by dominance only [ho, hc]))
    exact (hr.comp (h.refl.chart x).phi.fits_one).along_trans ((h.refl.delta_chart hx).mono hd)
  unfold Play.delta
  simp only [dist_comm (j.base.monitor _), dist_eq_norm]
  exact hb.norm.cv_of_neg (by norm_num)

end Presented

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
