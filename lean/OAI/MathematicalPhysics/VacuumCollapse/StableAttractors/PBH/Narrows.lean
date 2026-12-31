module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Moor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SmoothStep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.FlatAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPullSmooth
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondHomeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeForgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff

/-!
# Narrower decks; cutting Jordan forces (V H4.3/J6)

Here we discharge `CanBend` (see Bend). We use three nested wedges.

* Finish the Jordan construction, on the middle deck (`Laden.obtain`):
  to globalize a local correction built on the widest deck, use a
  cutoff (`Buoy`) supported there which is still 1 on the middle
  deck near the tip (except on the axis itself).
* Make the resulting stress and gauge forces into compact seeds
  (ticket below), inducing this same forcing on the smallest deck.
  Use another such cutoff, and a two-period time shutter.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped ContDiff
open Filter Topology

open Set Aug ER Source Wedge Deckside

variable {c : Config} {s : Station c} {D E : Drum}

local notation "𝕡" => s.orbit
local notation "g₀" => s.orbit.g
local notation "Φ" => s.orbit.phi
local notation "Ψ" => s.orbit.psi
local notation "tub" => Cyl.tube 1
local notation "l₀" => Cyl.ell Cyl.Side.inner
local notation "tail₀" => s.orbit.linTail 0

/-! ## Narrowing -/

structure Widens (D E : Drum) : Prop where
  sound : D.Sound
  more : E.Sound
  weights : D.b = E.b
  lower : D.lower = E.lower
  upper : D.upper < E.upper
  inside : D.wedge ∩ D.punct ⊆ interior E.wedge

namespace Widens

variable (h : Widens D E)
include h

lemma center : D.o = E.o := h.sound.center.trans h.more.center.symm
lemma punct_eq : D.punct = E.punct := by unfold Drum.punct; rw [h.center]

lemma punct_subset : D.wedge ∩ D.punct ⊆ E.wedge ∩ E.punct :=
  fun _ hx => ⟨interior_subset (h.inside hx), h.punct_eq ▸ hx.2⟩

lemma axis : D.axis = E.axis := by unfold Drum.axis; rw [h.center]
lemma rel : D.rel = E.rel := by unfold Drum.rel; rw [h.center]
lemma v_eq : D.v = E.v := by unfold Drum.v; rw [h.rel]
lemma rho : D.ρ = E.ρ := by unfold Drum.ρ Drum.θ; rw [h.rel, h.weights]
lemma cost : D.cost = E.cost := by unfold Drum.cost; rw [h.weights, h.rho]
lemma bay_eq : bay D = bay E := by
  unfold bay Drum.lo Drum.θ; rw [h.v_eq, h.weights, h.lower, h.rel]
lemma inlet_eq : inlet D = inlet E := by unfold inlet; rw [h.axis, h.bay_eq]

lemma flare {t x r w} (hx : @Flare D t @x @r @w) : @Flare E t @x @r @w := by
  cases hx with
  | low _ hc hs =>
    have he : rad D = rad E := by unfold rad; rw [h.rel]
    rw [he]
    rw [h.axis] at hc
    rw [h.bay_eq] at hs
    exact .low h.more hc hs
  | band _ hc hs =>
    have hc' := hc
    rw [h.axis] at hc'
    rw [h.rho, h.cost]
    apply Flare.band h.more hc'
    evt [hs, hc.ev (near_strip h.sound t), hc'.ev (near_strip h.more t)] with hs hd he
    obtain ⟨hw, hb⟩ := hd.mp hs.1
    have hg := h.punct_subset ⟨hw, hs.2⟩
    exact ⟨he.mpr ⟨hg.1, h.bay_eq ▸ hb⟩, hg.2⟩

end Widens

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {f g : X 4 → A}

variable {z : ℂ} {k : Bool → TenF} {v : Bool → Run c ℝ}
variable {b : Bool → s.U}

variable (h : Widens D E)
include h

lemma Polite.narrow (p : Polite E f) : Polite D f := fun _ hx => p _ (h.punct_subset hx)

lemma Depth.narrow {r} (p : Depth E r f) : Depth D r f :=
  fun _ _ _ _ hx => p (h.flare hx)

lemma Level.narrow (p : Level E f) : Level D f := fun _ => (p _).narrow h

omit [NormedAddCommGroup A] [NormedSpace ℝ A] in
lemma Under.narrow (p : Under E f g) : Under D f g := by unfold Under; rw [h.inlet_eq]; exact p

lemma Facing.narrow {r} (p : Facing E r f g) : Facing D r f g :=
  ⟨⟨by unfold Fine; rw [h.axis]; exact p.fine, p.under.narrow h⟩, p.error.narrow h⟩

lemma Pan.narrow (p : Pan s E z b v) : Pan s D z b v :=
  ⟨p.slots, p.reg, (fun i => (p.clear i).narrow h), p.turn⟩

lemma Quay.narrow {gs} (k : Quay s E gs) (hd : s.Deck D) : Quay s D gs :=
  ⟨hd, k.bank.narrow h, k.smooth, k.per⟩

lemma Cargo.narrow (p : Cargo s E z b v k) : Cargo s D z b v k :=
  ⟨fun i => {p.vessel i with
    clear := (p.vessel i).clear.narrow h
    metric := (p.vessel i).metric.narrow h}, p.sewn, p.turn⟩

end

theorem Widens.three [c.Ready] (hs : s.Good) :
    ∃ D E F, s.Deck D ∧ s.Deck E ∧ s.Deck F ∧ Widens D E ∧ Widens E F := by
  obtain ⟨G, h⟩ := hs.exists_home isCompact_empty (by simp)
  have hi : G.upper < 2 * G.upper := by linarith only [h.engine.upper]
  obtain ⟨r, hr, hr'⟩ := exists_between hi
  obtain ⟨q, hq, hq'⟩ := exists_between hr
  obtain ⟨c, hc, hc'⟩ := exists_between h.engine.top
  obtain ⟨b, hb, hb'⟩ := exists_between hc
  obtain ⟨a, ha, ha'⟩ := exists_between hb
  have h₁ := h.deck hs ⟨le_rfl, hi⟩ ⟨ha, ha'.trans (hb'.trans hc')⟩
  have h₂ := h.deck hs ⟨hq.le, hq'.trans hr'⟩ ⟨hb, hb'.trans hc'⟩
  have h₃ := h.deck hs ⟨hr.le, hr'⟩ ⟨hc, hc'⟩
  have ha := h.engine.shrink le_rfl hq (hq'.trans hr').le ha ha' (hb'.trans hc').le
  have hb := h.engine.shrink hq.le hq' hr'.le hb hb' hc'.le
  exact ⟨_, _, _, h₁, h₂, h₃,
    ⟨h₁.sound, h₂.sound, rfl, rfl, hq, ha.2.2⟩,
    ⟨h₂.sound, h₃.sound, rfl, rfl, hq', hb.2.2⟩⟩

theorem Laden.bend [c.Ready] {z b v} (p : Laden s E z b v)
    (h : Widens D E) (hd : s.Deck D) : Bend s D z b v where
  reg := (p.narrow h).deck_reg hd
  twist i := ⟨(p.turn i).slots, fun _ hx => (p.turn i).g (by
    rw [hd.good.lab_univ]
    exact interior_subset (landing_lab hd hx))⟩
  has i := by
    have hv := hd.host.stage
    refine Snap.has_of_reg (by unfold work; omega) (hv.compact_slice _)
      (fun _ => norm_slice hv.small) ?_
    intro x hx
    have hx₁ : X.cons 0 x 0 = 0 := by simp
    have h₁ : (work c : ℕ∞) + 1 ≤ seamOrder c := by
      norm_cast
    have ht : CAt (↑(work c) + 1) (tail₀ (v i)) (X.cons 0 x) :=
      ((p.sewn i (X.cons 0 x) hx₁).lower h₁).congr_of_eventuallyEq
        (trail_germ hd (p.reg i) (landing hd hx))
    have hi : CAt (work c) (X.cons 0) x := by unfold CAt; fun_prop
    exact ((ht.lower le_self_add).prodMk (ht.pd 0 le_rfl)).comp x hi

/-! ## A cutoff in the cusp

The only singular behavior of our shutter is between two barriers:
there dial it smoothly as a function of the barrier parameter.
Then we get depth zero almost for free.
-/

namespace Shutter
open scoped Dominance

/-- Height below barrier. -/
def head (D : Drum) (a : ℝ) (x : X 4) : ℝ := barrier D.b a (D.θ x) - D.v x

def dial (D : Drum) (a b : ℝ) (x : X 4) :=
  Real.smoothTransition ((b - (D.ρ x ^ barrierExp D.b + D.v x * D.ρ x ^ (-1 : ℝ))) / (b-a))

/-- Transition from 1 below barrier `a` to 0 above `b>a`. Set to zero on the axis. -/
def cut (D : Drum) (a b : ℝ) (x : X 4) : ℝ :=
  if 0 < D.ρ x then dial D a b x
  else if D.v x < 0 then 1 else 0

variable {a b : ℝ} {x : X 4} (hd : D.Sound)

include hd

lemma head_continuous (a) : Continuous (head D a) :=
  ((Weights.barrier_reg hd.weights a).continuous.comp D.θ_reg.continuous).sub D.v_reg.continuous

lemma head_zero (hx : ¬ 0 < D.ρ x) (a) : head D a x = -D.v x := by
  rw [hd.ρ_pos, not_not] at hx
  simp [head, hx]

lemma v_nonzero (hp : x ∈ D.punct) (hx : ¬ 0 < D.ρ x) : D.v x ≠ 0 := by
  rw [hd.ρ_pos, not_not] at hx
  intro hv
  exact rel_ne hp (X.ext_tail hv hx)

lemma head_strict (hx : x ∈ D.punct) (hab : a < b) (ha : 0 ≤ head D a x) :
    0 < head D b x := by
  by_cases hp : 0 < D.ρ x
  · refine ha.trans_lt (sub_lt_sub_right (mul_lt_mul_of_pos_left
      (sub_lt_sub_right hab _) hp) _)
  rw [head_zero hd hp] at ha ⊢
  exact ha.lt_of_ne (Ne.symm (neg_ne_zero.mpr (v_nonzero hd hx hp)))

omit hd in
lemma head_score (a) (hx : 0 < D.ρ x) :
    head D a x / D.ρ x =
      a - (D.ρ x ^ barrierExp D.b + D.v x * D.ρ x ^ (-1 : ℝ)) := by
  change ((D.ρ x * (a - D.ρ x ^ barrierExp D.b) - _) / _ = _)
  rw [Real.rpow_neg_one]
  field_simp
  ring

lemma one (hab : a < b) (hx : 0 < head D a x) : cut D a b x = 1 := by
  unfold cut; split
  · rename_i hp
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (sub_pos.mpr hab)]
    have hs := div_pos hx hp
    rw [head_score a hp] at hs
    linarith only [hs]
  · rename_i hp
    rw [head_zero hd hp] at hx
    exact ite_eq_left (neg_pos.mp hx)

lemma zero (hab : a < b) (hx : head D b x < 0) : cut D a b x = 0 := by
  unfold cut; split
  · rename_i hp
    apply Real.smoothTransition.zero_of_nonpos
    rw [← head_score b hp]
    exact div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hx.le hp.le)
      (sub_nonneg.mpr hab.le)
  · rename_i hp
    rw [head_zero hd hp] at hx
    exact ite_eq_right (neg_neg_iff_pos.mp hx).not_gt

lemma near_one (hab : a < b) (hx : 0 < head D a x) : cut D a b =ᶠ[𝓝 x] 1 :=
  ((head_continuous hd a).continuousAt.eventually (lt_mem_nhds hx)).mono
    fun _ => one hd hab

lemma near_zero (hab : a < b) (hx : head D b x < 0) : cut D a b =ᶠ[𝓝 x] 0 :=
  ((head_continuous hd b).continuousAt.eventually (gt_mem_nhds hx)).mono
    fun _ => zero hd hab

lemma near_dial (hx : 0 < D.ρ x) : cut D a b =ᶠ[𝓝 x] dial D a b :=
  (hd.ρ_reg.continuous.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hx => ite_eq_left hx

lemma smooth (hab : a < b) : COn ⊤ (cut D a b) D.punct := by
  intro x hx
  by_cases hp : 0 < D.ρ x
  · have hv : ContDiff ℝ ∞ D.v := by unfold Drum.v Drum.rel; fun_prop
    have hθ : ContDiff ℝ ∞ D.θ := by unfold Drum.θ Drum.rel; fun_prop
    have hr : CAt ⊤ D.ρ x :=
      (Weights.rho_smooth hd.weights (hd.ρ_pos.mp hp)).comp _ hθ.contDiffAt
    have hj : CAt ⊤ (dial D a b) x := by
      unfold dial
      exact Real.smoothTransition.contDiff.contDiffAt.comp _
        ((contDiffAt_const.sub ((hr.rpow_const_of_ne hp.ne').add
          (hv.contDiffAt.mul (hr.rpow_const_of_ne hp.ne')))).div_const _)
    exact hj.congr_of_eventuallyEq (near_dial hd hp)
  rcases (v_nonzero hd hx hp).lt_or_gt with hv | hv
  · exact contDiffAt_const.congr_of_eventuallyEq
      (near_one hd hab (by rwa [head_zero hd hp, neg_pos]))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (near_zero hd hab (by rwa [head_zero hd hp, neg_neg_iff_pos]))

open Gauge

lemma rho_pow_sym {x : ℋ (X 4)} (hx : Strip D x) (p : ℝ) :
    ordinary.Sym ⊤ (fun y => D.ρ y ^ p) x (D.cost x) (D.ρ x ^ p) := by
  have hp := hx.rho_pos hd
  exact (Weights.sym_rho hd.weights ordinary p (hp.mono fun h => hd.ρ_pos.mp h)).comp
    (f := D.θ) (.of_inv fun i => by
      apply Drift.sub (Drift.coord_self i.succ.succ _) (Drift.const (D.o i.succ))
      simp only [Drum.cost, wt, X.cons_succ]
      change ordinary.Dom (1 : ℋ ℝ)
        ((D.ρ x ^ (-αs D.b i))⁻¹ * D.ρ x ^ (-αs D.b i))
      dominance only [hp])

lemma v_sym {x : ℋ (X 4)} (hx : Strip D x) :
    ordinary.Sym ⊤ D.v x (D.cost x) (D.ρ x) := by
  refine Drift.sym ?_ (hx.v hd)
  refine Drift.sub (Drift.coord_self ((0 : Fin 3).succ) ?_) (Drift.const (D.o 0))
  simp only [Drum.cost, wt, X.cons_succ, X.cons_zero]
  dominance only [hx.rho_pos hd]

lemma dial_sym {x : ℋ (X 4)} (hx : Strip D x) :
    ordinary.Sym ⊤ (dial D a b) x (D.cost x) 1 := by
  let f (y) := D.ρ y ^ barrierExp D.b + D.v y * D.ρ y ^ (-1 : ℝ)
  have hf : ordinary.Sym ⊤ f x (D.cost x) 1 := by
    refine ((rho_pow_sym hd hx _).mono ?_).add
      (((v_sym hd hx).mul (rho_pow_sym hd hx _)).mono ?_)
    · dominance only [hx.rho_pos hd, hx.rho_bdd hd, Weights.barrierExp_pos hd.weights]
    · dominance only [hx.rho_pos hd]
  let g (t) := Real.smoothTransition ((b-t) / (b-a))
  have hg : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  refine hf.smooth (g := g) (S := univ) (fun _ _ => hg.contDiffAt) ?_
  obtain ⟨C, hC⟩ := hf.val
  exact Safe.of_norm_le (Safe.const (mem_univ C)) (by simpa using hC)

lemma depth (ha : D.lower < a) (hab : a < b) : Depth D 0 (cut D a b) := by
  intro t x r w hx
  simp only [Real.rpow_zero]
  cases hx with
  | band _ _ hs =>
    exact (dial_sym hd hs).congr ((hs.rho_pos hd).mono fun h => near_dial hd h)
  | low _ _ hs =>
    refine (Sym.const (Dom.refl (a := (1 : ℋ ℝ)))).congr ?_
    exact hs.mono fun hx => near_one hd hab
      (head_strict hd (bay_punct hx) ha (sub_nonneg.mpr (le_of_lt hx)))

end Shutter

/-- Shutter supported in the wedge. Applying it costs no depth. -/
structure Buoy (D : Drum) (m : X 4 → ℝ) : Prop where
  polite : Polite D m
  depth : Depth D 0 m
  supp : Function.support m ⊆ D.wedge ∩ D.punct

namespace Shutter

def box (D : Drum) := D.cove (20*D.tail)

variable {a b : ℝ} {x : X 4} (h : Widens D E)

lemma cut_same {y : X 4} (he : X.tail x = X.tail y) :
    cut D a b x = cut D a b y := by
  unfold cut dial Drum.ρ Drum.v Drum.θ Drum.rel
  rw [he]

lemma box_same {y : X 4} (he : X.tail x = X.tail y) :
    x ∈ box D ↔ y ∈ box D := by
  simp only [box, Drum.cove, mem_ofPred, Drum.v, Drum.ρ, Drum.θ, Drum.rel, he]

lemma box_near (hd : D.Sound) (t) : box D ∈ 𝓝 (D.axis t) :=
  cove_near hd _ (mul_pos (by norm_num) hd.tail_pos)

lemma patch (hd : D.Sound) :
    ∃ p : X 4 → ℝ, ContDiff ℝ ∞ p ∧
      (∀ t, p =ᶠ[𝓝 (D.axis t)] 1) ∧
      Function.support p ⊆ box D ∧
      ∀ L, Cyl.Periodic p L := by
  have hb := mem_interior_iff_mem_nhds.mpr (box_near hd 0)
  obtain ⟨q, hq, hs, he, _⟩ := cutoff_closed isClosed_singleton isOpen_interior
    (singleton_subset_iff.mpr hb)
  let f (x : X 4) := X.cons 0 (X.tail x)
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  refine ⟨q ∘ f, hq.comp hf, ?_, ?_, ?_⟩
  · intro t
    exact hf.continuous.continuousAt.eventually (he (f (D.axis t)) (by simp [f, Drum.axis]))
  · intro x hx
    refine (box_same (x := f x) (by simp [f])).mp (interior_subset (hs ?_))
    exact subset_tsupport q hx
  · intro L x; simp [f]

include h

lemma cut_one (ha : D.upper < a) (hab : a < b)
    (hx : x ∈ box D) (hd : x ∈ D.wedge ∩ D.punct) :
    cut E a b =ᶠ[𝓝 x] 1 := by
  refine near_one h.more hab (head_strict h.more (h.punct_eq ▸ hd.2) ha ?_)
  have h₁ : 0 ≤ head D D.upper x := sub_nonneg.mpr ((h.sound.wedge_on_cove hx).mp hd.1)
  simpa only [head, Drum.θ, h.rel, h.weights, h.v_eq] using h₁

end Shutter

namespace Widens

open Shutter

variable (h : Widens D E)
include h

/-- A stationary shutter, working near the axis. -/
theorem local_buoy :
    ∃ m, Buoy E m ∧ (∀ L, Cyl.Periodic m L) ∧
      ∀ t, ∀ᶠ x in 𝓝 (D.axis t), x ∈ D.wedge ∩ D.punct → m =ᶠ[𝓝 x] 1 := by
  obtain ⟨p, hp, he, hb, ht⟩ := patch h.more
  obtain ⟨a, ha, hab⟩ := exists_between h.upper
  have hd : E.lower < a := by rw [← h.lower]; linarith only [h.sound.width_pos, ha]
  let b := E.upper
  refine ⟨p * Shutter.cut E a b, ⟨?_, ?_, ?_⟩, fun L x => ?_, fun t => ?_⟩
  · exact fun x hx => hp.contDiffAt.mul (smooth h.more hab x hx.2)
  · exact (Fine.of_cd hp).limpid.depth.smul0 (depth h.more hd hab)
  · intro x hx
    obtain ⟨hp, hc⟩ := mul_ne_zero_iff.mp hx
    have hy : 0 ≤ head E b x := le_of_not_gt (fun hy => hc (zero h.more hab hy))
    refine ⟨(h.more.wedge_on_cove (hb hp)).mpr (sub_nonneg.mp hy), ?_⟩
    by_contra hz
    rw [at_axis hz] at hc
    exact hc (by simp [Shutter.cut])
  · rw [Pi.mul_apply, Pi.mul_apply, ht L x, cut_same (y := x) (by simp)]
  · rw [← h.axis] at he
    filter_upwards [(he t).eventually_nhds, box_near h.sound t] with x hx hb hd
    simpa only [mul_one] using (show p =ᶠ[𝓝 x] 1 from hx).mul (cut_one h ha hab hb hd)

/-- A shutter working on the whole (narrower) wedge.
We don't need this one to be periodic. -/
theorem outer_buoy :
    ∃ m, Buoy E m ∧ ∀ x ∈ D.wedge ∩ D.punct, m =ᶠ[𝓝 x] 1 := by
  obtain ⟨p, hp, -, he⟩ := h.local_buoy
  -- Find a smooth cutoff q covering just the part not done by p.
  let s := {x ∈ D.wedge ∩ D.punct | ¬ p =ᶠ[𝓝 x] 1}
  have hk : closure s ⊆ interior E.wedge ∩ E.punct := by
    intro x hx
    have hw : x ∈ D.wedge :=
      closure_minimal (s := s) (fun _ hx => hx.1.1) h.sound.isClosed_wedge hx
    have hx' : x ∈ D.punct := by
      by_contra hz
      rw [at_axis hz] at hx
      obtain ⟨_, ⟨hw, hn⟩, hi⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually (he _)).exists
      exact hn (hi hw)
    exact ⟨h.inside ⟨hw, hx'⟩, h.punct_eq ▸ hx'⟩
  obtain ⟨q, hq, hs, hv, _⟩ := cutoff_closed isClosed_closure
    (isOpen_interior.inter E.isOpen_punct) hk
  refine ⟨(1-q)*p + q, ⟨?_, ?_, ?_⟩, fun x hx => ?_⟩
  · exact fun x hx =>
      ((contDiffAt_const.sub hq.contDiffAt).mul (hp.polite x hx)).add hq.contDiffAt
  · exact ((Fine.of_cd (contDiff_const.sub hq)).limpid.depth.smul0 hp.depth).add
      (Fine.of_cd hq).limpid.depth
  · intro x hx
    by_cases hz : q x = 0
    · apply hp.supp
      simpa [Function.mem_support, hz] using hx
    · have h := hs (subset_tsupport q hz)
      exact ⟨interior_subset h.1, h.2⟩
  · by_cases he : p =ᶠ[𝓝 x] 1
    · filter_upwards [he] with y hy; simp [hy]
    · filter_upwards [hv x (subset_closure (s := s) ⟨hx, he⟩)] with y hy; simp [hy]

end Widens

/-! ## Cutting the Borel correction -/

section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {f : X 4 → A} {m : X 4 → ℝ} {b : ℝ}

/-- High depth plus support suffices to remove the tip. -/
lemma falls_of_depth (hd : D.Sound) {k : ℕ∞}
    (hs : Function.support f ⊆ D.wedge ∩ D.punct) (hp : Polite D f)
    (hf : ∀ j : ℕ, j ≤ k → Depth D (2+j) f) : Falls D k f := by
  have hz : ∀ t, f (D.axis t) = 0 := by
    intro t; by_contra hn
    exact (hs hn).2 (by simp [Drum.axis])
  have hs := closure_minimal (hs.trans inter_subset_left) hd.isClosed_wedge
  refine ⟨hz, hs, hp, fun t x hx hw w h => ?_⟩
  obtain ⟨_, _, hr⟩ := flare_exists hd hx hw
  simpa using (hf _ h).charge_rad hr w (by norm_num) le_rfl

namespace Buoy

variable (h : Buoy D m)
include h

lemma lift_polite (hf : Polite D f) : Polite D (m • f) :=
  fun _ hx => (h.polite _ hx).smul (hf _ hx)

lemma lift_supp : Function.support (m • f) ⊆ D.wedge ∩ D.punct :=
  (Function.support_smul_subset_left _ _).trans h.supp

lemma lift_depth (hf : Depth D b f) : Depth D b (m • f) :=
  h.depth.smul0 hf

omit h in
lemma under (hf : Under D f 0) : Under D (m • f) 0 := by
  intro t
  filter_upwards [hf t] with x hx
  simp [Pi.smul_apply', hx]

lemma reg (hd : D.Sound) (hp : Polite D f) (hf : Depth D b f)
    {k : ℕ} (hk : 2+k ≤ b) : COn k (m • f) univ := by
  refine (falls_of_depth hd h.lift_supp (h.lift_polite hp)
    (fun j hj => h.lift_depth (hf.lower ?_))).smooth
  exact (add_le_add_right (by exact_mod_cast hj : (j : ℝ) ≤ k) _).trans hk

lemma turn {z : ℂ} {L : ℝ} {u : Bool → X 4 → A} (hm : Cyl.Periodic m L)
    (he : Echo D L z u) (i) :
    shift L (m • u i) = spin z (fun j => m • u j) i := by
  funext x
  simp only [spin_apply, shift, Pi.smul_apply', hm x, spin_smul]
  by_cases hz : m x = 0
  · simp [hz]
  exact congrArg _ (he x (h.supp hz) i)

end Buoy

end

/-- On the narrower drum the remainder correction can also be taken
globally regular (to the high finite order needed here). -/
theorem Cargo.cotter [c.Ready] {z b v gs k}
    (p : Cargo s E z b v k) (q : Quay s E gs)
    (hm' : Moored s gs k (aimed v)) (htaut : ∀ i, Taut s E (v i))
    (h : Widens D E) (hz : 1 ≤ ‖z‖) : ∃ w, Cotter s D z v w := by
  obtain ⟨u, he, hu⟩ := p.vent q hm' htaut hz
  obtain ⟨m, hm, ht, ho⟩ := h.local_buoy
  refine ⟨fun i => m • u i, ?_, ?_, ?_, ?_, hm.turn (ht _) he, ?_⟩
  · exact fun i => hm.reg h.more (hu i).1 (hu i).2.2.1
      (by linarith only [(headroom q.deck.good).2])
  · exact fun i => (hm.lift_polite (hu i).1).narrow h
  · exact fun i => Buoy.under ((hu i).2.1.narrow h)
  · exact fun i => (hm.lift_depth (hu i).2.2.1).narrow h
  · intro i
    refine ((hu i).2.2.2.narrow h).congr fun t x _ _ hx => ?_
    evt [hx.cv.ev (ho t), hx.inside] with ho hx'
    have hi : m • u i =ᶠ[𝓝 x] u i := by
      filter_upwards [ho hx'] with y hy; simp [Pi.smul_apply', hy]
    filter_upwards [hi.eventually_nhds] with y hy
    simp only [Pi.sub_apply, wave_here q.deck hy]

/-- Jordan construction on a wedge (V H4), using a slightly wider one. -/
theorem Laden.obtain [c.Ready] (hc : s.Controlled)
    (hd : s.Deck D) (he : s.Deck E) (h : Widens D E)
    {z : ℂ} (hz : 1 ≤ ‖z‖) (b : Bool → s.U) : ∃ v, Laden s D z b v := by
  obtain ⟨gs, q⟩ := Quay.obtain he
  obtain ⟨v, k, p, hm, ht⟩ := Cargo.moor q hz b (Steer.AtStation.strong he.good hc)
  obtain ⟨w, hw⟩ := p.cotter q hm ht h hz
  exact ⟨_, hw.laden (p.narrow h) (q.narrow h hd) hm hz⟩

/-! ## Cutting the forces

Besides using a shutter, we'll multiply the two fields `salt`
(physical stress) and `smoke` (constraint) by a time partition.
Importantly, we do this **before** applying the gauge completion
operator `veil` (constraint to stress). Only the salt term contributes
to the final flux pairing.

First prepare some covariance statements and the effect of a time cutoff
on conservation (see `drip`). We work with compact seeds in either
lab or aligned coordinates.
-/

namespace Cut

open StableAttractors.Kernel

local notation "ĝ" => s.orbit.pull
local notation "𝕕" => s.deckPlay D

/-- Laboratory acceleration from laboratory stress. -/
def kick (s : Station c) (T : TenF) : TenF :=
  fun y => accel (s.orbit.g y) (T y)

section Geometry
open scoped Source.Config
variable [c.Ready] (h : s.Deck D)
include h

lemma diff (x) : DifferentiableAt ℝ Φ x := (h.phi _ trivial).diff (by decide)

lemma det (x) : (jac Φ x).det ≠ 0 := by
  exact (h.good.solves.charts.phi_det (by budget c []) x).ne'

lemma kick_eq (T) : s.labFromStress (pullTen Φ T) = kick s T := by
  have he : (fun x => toAccel (ĝ x) (pullTen Φ T x)) = pullTen Φ (kick s T) := by
    funext x
    have ht := jac_time (diff h x) (𝕡).phi_time
    simp only [Play.pull, pullTen_eq, kick, accel, toAccel, Raw.stressToF]
    rw [normalizer_pull (det h x) ht, map_smul, pullSym_rev (det h x), invTen_pullSym]
  rw [Station.labFromStress, he]
  funext x
  rw [← pullTen_comp (diff h _) ((h.psi _ trivial).diff le_top),
    (funext h.good.solves.charts.phi_psi : Φ ∘ Ψ = id), pullTen_id]

lemma brine_div {v : Run c ℝ} (hv : COn 3 v.g tub) {x}
    (hx : Φ x ∈ tub) : divPhys l₀ ĝ (pullTen Φ (salt s v)) x = 0 := by
  have hg : CAt 1 g₀ (Φ x) := (lab_reg3 h.good _ hx).lower (by decide)
  have hd := (h.good.temporal_inner hx).lorentz.det
  have hf : CAt 2 Φ x := (h.phi _ trivial).lower le_top
  have hp : CAt 1 ĝ x := cAt_pullTen hf hg
  have hp' : (tensor ĝ x).det ≠ 0 := by
    rw [Play.pull, tensor_pullTen, Mat.det_pull]
    exact mul_ne_zero hd (pow_ne_zero _ (det h _))
  have hm : tensor (physical l₀ ĝ) = pullMetric Φ (tensor (physical l₀ g₀)) := by
    funext x
    rw [pullMetric, ← tensor_pullTen]
    simp only [tensor, physical, Play.pull, pullTen_eq, map_smul, Cyl.ell, Play.phi_time]
  have he : tensor (pullTen Φ (salt s v)) = pullMetric Φ (tensor (salt s v)) :=
    funext (tensor_pullTen _ _)
  have hs := salt_reg h.good hv _ hx
  have hz := div_salt h.good hv hx
  have hl (x) : CAt 1 l₀ x := Cyl.ell_cAt _ _
  rw [divPhys_eq_div2 hg hd (hl _),
      smul_eq_zero_iff_right (Real.exp_pos _).ne'] at hz
  rw [divPhys_eq_div2 hp hp' (hl _), hm, he,
      div2_pull (physical_metricAt hg hd (hl _)) hs.tensor hf (det h _),
      hz, Mat.mv_zero, smul_zero]

lemma flat_pull {T : TenF} (hf : Flat D (T ∘ Φ)) : Flat D (pullTen Φ T) := by
  let f (x) := (pullSym (jac Φ x)).toContinuousLinearMap
  rw [show pullTen Φ T = fun x => f x (T (Φ x)) from funext (pullTen_eq _ _)]
  exact hf.app (g := f) (Rock.of_cOn h.sound fun x _ =>
    (jac_reg ((h.phi x trivial).lower le_top)).pullSym)

end Geometry

/-- Current incurred when multiplying stress by a time cutoff:
contract column j of the stress with the zeroth row of the inverse metric. -/
@[no_expose] def drip (g : Ten ℝ) : Ten ℝ →L[ℝ] X 4 :=
  ContinuousLinearMap.pi fun j =>
    (dotCLM _ (unpack (invTen g) 0)).comp
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj s(i, j))

lemma drip_smooth {g : Ten ℝ} (hg : Temporal (unpack g)) : CAt ⊤ drip g := by
  suffices ContDiffOn ℝ ∞ drip {u | Temporal (unpack u)} from
    this.contDiffAt (temporal_eventually hg)
  refine contDiffOn_clm_apply.mpr fun y x (h : Temporal (unpack x)) => ?_
  refine ContDiffAt.contDiffWithinAt ?_
  change ContDiffAt ℝ ∞ (fun v j => ∑ i, unpack (invTen v) 0 i * unpack y i j) x
  exact contDiffAt_pi.mpr fun j => ContDiffAt.sum fun i _ =>
    (contDiffAt_pi.mp (invTen_cAt h.lorentz.det) _).mul contDiffAt_const

lemma drip_flat [c.Ready] (h : s.Deck D) {f : TenF} (hf : Flat D f) :
    Flat D (fun x => drip (ĝ x) (f x)) :=
  hf.app ((rock_metric h [] (by simp)).post h.sound (fun _ hx => drip_smooth (h.temporal hx)))

private lemma div_time_raw (g t : Ten ℝ) (c dt : Four (Ten ℝ)) (a b : ℝ) :
    Raw.div (invTen g) c (a • t)
      (fun i => (if 0 = i then b else 0) • t + a • dt i) =
    drip g (b • t) + a • Raw.div (invTen g) c t dt := by
  funext j
  rw [Pi.add_apply, show drip g (b • t) j =
    ∑ i : Fin 4, ∑ k, unpack (invTen g) i k *
      ((if 0 = i then b else 0) * unpack t k j) by
        rw [Finset.sum_eq_single 0]
        · simp only [↓reduceIte]; rfl
        · intro i _ hi; simp [Ne.symm hi]
        · simp]
  simp only [Raw.div, unpack, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_left_comm _ a, ← mul_add, ← Finset.mul_sum]
  ring

lemma div_clock {x : X 4} {T : TenF} {p : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ p) (ht : CAt 1 T x) (g : TenF) :
    divPhys l₀ g (fun y => p (y 0) • T y) x =
      drip (g x) (deriv p (x 0) • T x) + p (x 0) • divPhys l₀ g T x := by
  have hw : DifferentiableAt ℝ (fun y => p (y 0)) x :=
    (hp.differentiable (by decide) _).comp _ (by fun_prop)
  have he : grad4 (fun y => p (y 0) • T y) x = fun i =>
      (if 0 = i then deriv p (x 0) else 0) • T x + p (x 0) • grad4 T x i := by
    funext i
    rw [grad4, pd_smul i hw ht.diff1,
      pd_comp_proj i (hp.differentiable (by decide) (x 0)).hasDerivAt]
    rfl
  unfold divPhys Frozen.div
  rw [he]
  exact div_time_raw ..

lemma div_germ {x : X 4} {T V : TenF} (he : T =ᶠ[𝓝 x] V) (g : TenF) :
    divPhys l₀ g T x = divPhys l₀ g V x := by
  exact Frozen.div_congr _ _ he

/-! ### Two-block flat forces -/

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable (s)

/-- Laboratory field with flat aligned representative on the deck,
and the required time support. -/
structure Bill (D : Drum) (f : X 4 → A) : Prop where
  flat : Flat D (f ∘ Φ)
  box (y) : y 0 ∉ Icc (-s.L) s.L → f y = 0

variable {s} {f : X 4 → A}

namespace Bill

theorem level (p : Bill s D f) : Level D (f ∘ Φ) :=
  (Fine.level (fun _ => Eventually.of_forall fun _ => p.flat.smooth _ trivial) p.flat.zero)

variable [c.Ready]

theorem smooth (p : Bill s D f) (h : s.Deck D) : ContDiff ℝ ∞ f := by
  suffices e : f = (f ∘ Φ) ∘ Ψ by
    rw [e]; exact (contDiff_iff_contDiffAt.mpr fun _ => p.flat.smooth _ trivial).comp
      (contDiff_iff_contDiffAt.mpr fun _ => h.psi _ trivial)
  exact (funext fun _ => congrArg _ (h.good.solves.charts.phi_psi _)).symm

omit [c.Ready] in
theorem make (hd : D.Sound) (hl : Level D (f ∘ Φ))
    (hp : Polite D (f ∘ Φ)) (hs : Function.support (f ∘ Φ) ⊆ D.wedge ∩ D.punct)
    (hb : ∀ y, y 0 ∉ Icc (-s.L) s.L → f y = 0) : Bill s D f := by
  refine ⟨(falls_of_depth hd hs hp (fun _ _ => hl _)).flat ?_, hb⟩
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (max s.L 1))
  intro x hx
  have ht : x 0 ∈ Icc (-s.L) s.L := by
    by_contra ht; exact hx (hb _ (by rwa [(𝕡).phi_time]))
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (wedge_norm (hs hx).1).trans (max_le_max (abs_le.mpr ht) le_rfl)

theorem supp (p : Bill s D f) (h : s.Deck D) :
    tsupport f ⊆ (𝕕).domain := by
  have hh := h.host
  apply closure_minimal _ (hh.solves.charts.domain_closed hh.stage)
  intro y hy
  obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := ⟨_, h.good.solves.charts.phi_psi _⟩
  exact ⟨x, p.flat.supp (subset_tsupport _ hy), rfl⟩

omit [c.Ready] in
private theorem touch {t} (hl : Level D f) (hd : D.Sound)
    (hc : ContinuousAt f (D.axis t)) : f (D.axis t) = 0 := by
  let : (inlet D t).IsCountablyGenerated := by unfold inlet; infer_instance
  obtain ⟨x, hx, hx'⟩ := exists_follows
    (show ∃ᶠ y in inlet D t, y ∈ bay D from Eventually.frequently self_mem_nhdsWithin)
  have h : Cv x (D.axis t) := hx.mono_right inlet_nhds
  exact tendsto_nhds_unique (h.post hc) (hl.limpid.cv (.low hd h hx'))

theorem screen {u : VecF} (p : Bill s D u) (h : s.Deck D) :
    Bill s D (veil s u) := by
  obtain ⟨_, q⟩ := Quay.obtain h
  have hl := q.veil_level p.level
  have hv : ∀ y, CAt ⊤ u y := fun _ => (p.smooth h).contDiffAt
  refine make h.sound hl ?_ ?_ (fun _ => veil_during h p.box)
  · intro x hx
    exact aboard h (veil_ca h (clear_g h hx) ((hv _).lower le_top)
      (interior_subset (landing h hx.1)))
  · intro x hx
    constructor
    · obtain ⟨y, hy, he⟩ := veil_support h (p.supp h) (subset_tsupport _ hx)
      have he : Φ y = Φ x := he
      exact Function.LeftInverse.injective h.good.solves.charts.psi_phi he ▸ hy
    · by_contra hn
      rw [at_axis hn] at hx
      have haxis := interior_subset (landing h (h.sound.axis_mem_wedge (x 0)))
      exact hx (touch hl h.sound (aboard h
        (veil_ca h (lab_reg3 h.good _ haxis) ((hv _).lower le_top) haxis)).continuousAt)

theorem transient {T : TenF} (p : Bill s D T) (h : s.Deck D) :
    Transient c (kick s T) := by
  rw [← kick_eq h]
  exact (flat_pull h p.flat).transient h

omit [c.Ready] in
theorem during {T : TenF} (p : Bill s D T) : During (Icc (-s.L) s.L) (kick s T) := by
  intro y hy
  rw [kick, p.box y hy]
  exact (accel_linear _).map_zero

theorem colorless {u : VecF} (p : Bill s D u) (h : s.Deck D) :
    Colorless s (kick s (veil s u)) u where
  transient := (p.screen h).transient h
  reg _ _ := CAt.lower (p.smooth h).contDiffAt le_top
  start := ⟨-s.L - 1, fun y _ hy => p.box y (fun hx => by linarith only [hy, hx.1])⟩
  eq _ _ := rfl

end Bill
end

/-! ### Clock cutoff -/

/-- Rises from 0 to 1 on (-L,0). -/
def rise (L : ℝ) := SmoothStep.step (-(2*L/3)) (-(L/3))

/-- Two-block pulse. -/
def gate (L t : ℝ) := rise L t - rise L (t-L)

/-- Derivative on the first block. -/
def rate (L : ℝ) := deriv (rise L)

section
variable {L t : ℝ}

lemma rise_soft (L) : ContDiff ℝ ∞ (rise L) :=
  SmoothStep.step_contDiff _ _

lemma gate_soft (L) : ContDiff ℝ ∞ (gate L) :=
  (rise_soft L).sub ((rise_soft L).comp (contDiff_id.sub contDiff_const))

lemma rate_soft (L) : ContDiff ℝ ∞ (rate L) :=
  (contDiff_infty_iff_deriv.mp (rise_soft L)).2

lemma gate_deriv (L t) : deriv (gate L) t = rate L t - rate L (t-L) :=
  let h (x) := ((rise_soft L).differentiable (by decide) x).hasDerivAt
  ((h t).sub ((h _).comp_sub_const t L)).deriv

variable (h : 0 < L)
include h

lemma rise_lo (ht : t ≤ -L) : rise L =ᶠ[𝓝 t] 0 := by
  have hu : t < -(2*L/3) := by linarith only [h, ht]
  exact (gt_mem_nhds hu).mono fun _ hx => SmoothStep.step_zero (by linarith only [h]) (le_of_lt hx)

lemma rise_hi (ht : 0 ≤ t) : rise L =ᶠ[𝓝 t] 1 := by
  have hu : -(L/3) < t := by linarith only [h, ht]
  exact (lt_mem_nhds hu).mono fun _ hx => SmoothStep.step_one (by linarith only [h]) (le_of_lt hx)

lemma gate_cover (ht : t ∈ Icc 0 L) :
    ∀ᶠ r in 𝓝 t, gate L r + gate L (r-L) = 1 := by
  have ht₂ : t-L-L ≤ -L := by linarith only [ht.2]
  have hc : ContinuousAt (fun r => r-L-L) t := by fun_prop
  filter_upwards [rise_hi h ht.1, hc.eventually (rise_lo h ht₂)] with r h₁ h₂
  simp [gate, h₁, h₂]

lemma gate_outside (ht : t ∉ Icc (-L) L) : gate L t = 0 := by
  rw [gate, sub_eq_zero]
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with hlo | hhi
  · rw [(rise_lo h hlo.le).self_of_nhds,
      (rise_lo h (by linarith only [h, hlo])).self_of_nhds]
    rfl
  · rw [(rise_hi h (h.le.trans hhi.le)).self_of_nhds,
      (rise_hi h (sub_nonneg.mpr hhi.le)).self_of_nhds]
    rfl

lemma rate_outside (ht : t ∉ Icc (-L) L) : rate L t = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with hlo | hhi
  · simp [rate, (rise_lo h hlo.le).deriv_eq]
  · simp [rate, (rise_hi h (h.le.trans hhi.le)).deriv_eq]

end

/-! ### Seed construction

Cut the `salt` and `smoke`. Output:
* Seed force = kick (cut salt + veil (cut smoke)).
* Seed sheet = pulled (cut salt).
* Flow used for telescoping divergence = drip of (another cut salt). -/

/-- Cutting data: a laden pair and a shutter for the two decks. -/
structure Ticket (s : Station c) (D E : Drum) (z : ℂ)
    (b : Bool → s.U) (v : Bool → Run c ℝ) where
  hd : s.Deck D
  he : s.Deck E
  width : Widens D E
  laden : Laden s E z b v
  m : X 4 → ℝ
  buoy : Buoy E m
  inner : ∀ x ∈ D.wedge ∩ D.punct, m =ᶠ[𝓝 x] 1

namespace Ticket

variable {z : ℂ} {b : Bool → s.U} {v : Bool → Run c ℝ} (p : Ticket s D E z b v)

def puff {A : Type} [SMul ℝ A] (q : ℝ → ℝ) (T : X 4 → A) (y : X 4) : A :=
  q (y 0) • p.m (Ψ y) • T y

def stress (i) := p.puff (gate s.L) (salt s (v i))
def gauge (i) := p.puff (gate s.L) (smoke s (v i))

def force (i) := kick s (p.stress i) + kick s (veil s (p.gauge i))
def sheet (i) := pullTen Φ (p.stress i)

def flow (i) (x) :=
  drip (ĝ x) (pullTen Φ (p.puff (rate s.L) (salt s (v i))) x)

section
variable [c.Ready] {x : X 4}

include p

lemma pos : 0 < s.L := p.hd.host.stage.pos

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

omit [c.Ready] in
lemma puff_align (q) (T : X 4 → A) :
    p.puff q T ∘ Φ = (fun x : X 4 => q (x 0)) • (p.m • (T ∘ Φ)) := by
  funext x; simp [puff, p.hd.good.solves.charts.psi_phi]

omit [c.Ready] in
lemma puff_bill {q} {T : X 4 → A} (ht : Polite E (T ∘ Φ)) (hl : Level E (T ∘ Φ))
    (hq : ContDiff ℝ ∞ q) (hb : ∀ t, t ∉ Icc (-s.L) s.L → q t = 0) :
    Bill s E (p.puff q T) := by
  have hw : ContDiff ℝ ∞ (fun x : X 4 => q (x 0)) := hq.comp (by fun_prop)
  apply Bill.make p.he.sound
  · rw [p.puff_align]
    have hd := (Fine.of_cd (D := E) hw).limpid
    exact fun r => hd.depth.smul0 (p.buoy.lift_depth (hl r))
  · rw [p.puff_align]
    exact (p.buoy.lift_polite ht).smul hw
  · rw [p.puff_align]
    exact (Function.support_smul_subset_right _ _).trans p.buoy.lift_supp
  · intro y hy; simp [puff, hb _ hy]
end

lemma salt_bill (i) : Bill s E (p.stress i) :=
  p.puff_bill (p.laden.salt_polite p.he i) (p.laden.salt_level i)
    (gate_soft _) (fun _ => gate_outside p.pos)

lemma smoke_bill (i) : Bill s E (p.gauge i) :=
  p.puff_bill (p.laden.smoke_polite p.he i) (p.laden.smoke_level i)
    (gate_soft _) (fun _ => gate_outside p.pos)

lemma drip_bill (i) : Bill s E (p.puff (rate s.L) (salt s (v i))) :=
  p.puff_bill (p.laden.salt_polite p.he i) (p.laden.salt_level i)
    (rate_soft _) (fun _ => rate_outside p.pos)

/-! ### Where the spatial shutter is open: front and back echoes -/

local notation "B" => X.cons (-s.L) (0 : X 3)

omit [c.Ready] in
lemma back_deck (hx : x ∈ D.wedge ∩ D.punct) : x + B ∈ D.wedge ∩ D.punct := by
  exact ⟨(D.wedge_echo _ (Cyl.Periodic.neg p.hd.nest.echo)).mpr hx.1, by
    simpa [Drum.punct] using hx.2⟩

omit [c.Ready] in
lemma back (x) : Φ (x + B) = Φ x + B := by
  simpa using! p.hd.good.solves.charts.phi_shift (-1) x

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {T : Bool → X 4 → A}
  (he : ∀ i, EqOn (shift s.L (T i)) (spin z T i) (interior (Cyl.tube 1)))

lemma puff_front (q) (t : X 4 → A) (hx : x ∈ D.wedge ∩ D.punct) :
    p.puff q t =ᶠ[𝓝 (Φ x)] fun y => q (y 0) • t y := by
  have hj : Tendsto Ψ (𝓝 (Φ x)) (𝓝 x) := by
    simpa [ContinuousAt, p.hd.good.solves.charts.psi_phi] using
      (p.hd.psi (Φ x) trivial).continuousAt
  filter_upwards [hj.eventually (p.inner x hx)] with y hy; simp [puff, hy]

include he

lemma puff_back (q) (hx : x ∈ D.wedge ∩ D.punct) (i) :
    spin z (fun j => shift (-s.L) (p.puff q (T j))) i =ᶠ[𝓝 (Φ x)]
      fun y => q (y 0-s.L) • T i y := by
  have hj : Tendsto (fun y => y + B) (𝓝 (Φ x)) (𝓝 (Φ (x + B))) := by
    rw [p.back]
    exact continuousAt_id.add continuousAt_const
  have hb : ∀ᶠ y in 𝓝 (Φ x), ∀ j,
      p.puff q (T j) (y+B) = q ((y+B) 0) • T j (y+B) :=
    eventually_all.mpr fun j => hj.eventually (p.puff_front _ _ (p.back_deck hx))
  filter_upwards [hb, isOpen_interior.eventually_mem (landing p.hd hx.1)] with y hb hy
  have ht := he i (tub_shift_in hy (-s.L))
  rw [shift, Reel.N_add_back, spin_apply] at ht
  have ey : (y+B) 0 = y 0 - s.L := by simp [sub_eq_add_neg]
  simp only [spin_apply, shift, hb, ey, spin_smul]
  rw [ht]

lemma puff_cover (hx : x ∈ D.wedge ∩ D.punct) (ht : x 0 ∈ Icc 0 s.L) (i) :
    T i =ᶠ[𝓝 (Φ x)] p.puff (gate s.L) (T i) +
      spin z (fun j => shift (-s.L) (p.puff (gate s.L) (T j))) i := by
  have hc : Tendsto (fun y => y 0) (𝓝 (Φ x)) (𝓝 (x 0)) :=
    (𝕡).phi_time x ▸ (continuous_apply _).continuousAt (x := Φ x)
  filter_upwards [p.puff_front (gate s.L) (T i) hx, p.puff_back he (gate s.L) hx i,
    hc.eventually (gate_cover p.pos ht)] with y h₁ h₂ h₃
  rw [Pi.add_apply, h₁, h₂, ← add_smul, h₃, one_smul]

end

/-! ### Conservation and gauge splitting

In the region of interest, by conservation and since the spatial
shutter is open (on both front and back), divergence sees only
the time cutoff. So it is a twisted echo difference. -/

lemma pull_back (x) : ĝ (x + B) = ĝ x :=
  Cyl.Periodic.neg p.hd.pull_periodic x

lemma pull_front (q) (T : TenF) (hx : x ∈ D.wedge ∩ D.punct) :
    pullTen Φ (p.puff q T) =ᶠ[𝓝 x]
      fun y => q (y 0) • pullTen Φ T y := by
  filter_upwards [(p.hd.phi _ trivial).continuousAt.eventually
    (p.puff_front q T hx)] with y hy
  rw [pullTen_eq, hy, (𝕡).phi_time, map_smul, pullTen_eq]

lemma flow_back (i) (hx : x ∈ D.wedge ∩ D.punct) :
    ∀ᶠ y in 𝓝 x, spin z (fun j => shift (-s.L) (p.flow j) y) i =
      drip (ĝ y) (rate s.L (y 0-s.L) • pullTen Φ (salt s (v i)) y) := by
  filter_upwards [(p.hd.phi _ trivial).continuousAt.eventually
    (p.puff_back (p.laden.salt_turn p.he) (rate s.L) hx i)] with y hy
  simp only [spin_apply, shift, Play.phi_time] at hy
  simp only [shift, flow, pullTen_eq, p.pull_back, jac_of_shift p.back, p.back,
    ← map_spin, ← map_smul, hy]

theorem kept : Kept s E z p.sheet p.flow where
  stress i := flat_pull p.he (p.salt_bill i).flat
  current i := drip_flat p.he (flat_pull p.he (p.drip_bill i).flat)
  div i x _ hx hgap := by
    have hx₁ := p.hd.nest.inside _ hgap
    rw [p.hd.good.solves.charts.psi_phi] at hx₁
    have hx' : x ∈ D.wedge ∩ D.punct := ⟨hx₁, p.width.punct_eq ▸ hx⟩
    have ht := (p.hd.phi x trivial).continuousAt
    filter_upwards [(p.pull_front (gate s.L) (salt s (v i)) hx').eventually_nhds,
      p.pull_front (rate s.L) (salt s (v i)) hx', p.flow_back i hx',
      ht.eventually (isOpen_interior.eventually_mem (landing p.hd hx₁))]
      with y hsheet hflow hspin hy
    change divPhys l₀ ĝ (p.sheet i) y = _
    have hy := interior_subset hy
    have hs := p.laden.reg3 i
    have ht : CAt 1 (pullTen Φ (salt s (v i))) y :=
      cAt_pullTen ((p.hd.phi _ trivial).lower le_top) (salt_reg p.hd.good hs _ hy)
    rw [sheet, stress, div_germ hsheet, div_clock (gate_soft _) ht, brine_div p.hd hs hy,
      smul_zero, add_zero, gate_deriv, sub_smul, map_sub, hspin, flow, hflow]

theorem lost (i) :
    ∃ a, Colorless s (p.force i - s.labFromStress (p.sheet i)) a := by
  rw [force, sheet, kick_eq p.he, add_sub_cancel_left]
  exact ⟨_, (p.smoke_bill i).colorless p.he⟩

/-! ### Realization on a block

For the sum of two echoes, on the block of the narrower wedge, both
cutoffs disappear. For the gauge term this involves a check for the
nonlocal part of `veil` as well. -/

omit p [c.Ready] in
lemma pair_add (F G : Bool → TenF) (i) :
    pair z s.L (F+G) i = pair z s.L F i + pair z s.L G i := by
  funext y
  simp only [pair, spin_apply, Pi.add_apply, shift, spin_add]
  exact add_add_add_comm ..

omit [c.Ready] in
lemma pair_kick (F : Bool → TenF) (i) :
    pair z s.L (fun j => kick s (F j)) i = kick s (pair z s.L F i) := by
  funext y
  have he : g₀ (y + B) = g₀ y := Cyl.Periodic.neg (Rig.g_per p.hd.good) y
  simp only [pair, spin_apply, Pi.add_apply, shift, kick, he,
    (accel_linear _).map_add, map_spin_linear z (accel_linear _)]

lemma block_salt (hx : x ∈ D.wedge ∩ D.punct) (ht : x 0 ∈ Icc 0 s.L) (i) :
    salt s (v i) (Φ x) = pair z s.L p.stress i (Φ x) :=
  (p.puff_cover (p.laden.salt_turn p.he) hx ht i).self_of_nhds

lemma block_smoke (hx : x ∈ D.wedge ∩ D.punct) (ht : x 0 ∈ Icc 0 s.L) (i) :
    smoke s (v i) =ᶠ[𝓝 (Φ x)] p.gauge i + spin z (fun j => shift (-s.L) (p.gauge j)) i :=
  p.puff_cover (p.laden.smoke_turn p.he) hx ht i

lemma block_screen (hx : x ∈ D.wedge ∩ D.punct) (ht : x 0 ∈ Icc 0 s.L) (i) :
    veil s (smoke s (v i)) (Φ x) = pair z s.L (fun j => veil s (p.gauge j)) i (Φ x) := by
  refine veil_back p.hd (fun j => (p.smoke_bill j).smooth p.he) i
    (interior_subset (landing p.hd hx.1)) (by rwa [(𝕡).phi_time]) (p.block_smoke hx ht i) ?_
  rintro y ⟨hy, hz⟩
  rcases interior_subset hy with ⟨x, ⟨hx, ht⟩, rfl⟩
  refine (p.block_smoke ⟨hx, ?_⟩ ht i).self_of_nhds
  by_contra hn
  exact hz ⟨_, ht, (ray_eq p.hd _).symm.trans (congrArg Φ (at_axis hn).symm)⟩

lemma block_punct (hx : x ∈ D.wedge ∩ D.punct) (ht : x 0 ∈ Icc 0 s.L) (i) :
    spray s (v i) (Φ x) = pair z s.L p.force i (Φ x) := by
  change _ = pair z s.L ((fun j => kick s (p.stress j)) +
    (fun j => kick s (veil s (p.gauge j)))) i _
  rw [pair_add, p.pair_kick, p.pair_kick,
    spray_eq p.hd.good (p.laden.reg3 i) (interior_subset (landing p.hd hx.1)),
    p.block_salt hx ht, p.block_screen hx ht]
  exact (accel_linear _).map_add _ _

lemma brief (i) : Transient c (p.force i) :=
  ((p.salt_bill i).transient p.he).add (((p.smoke_bill i).screen p.he).transient p.he)

lemma pair_cont (i) : Continuous (pair z s.L p.force i) := by
  have hf : Transient c (pair z s.L p.force i) :=
    (p.brief i).add ((((p.brief false).shift _).smul _).add (((p.brief true).shift _).smul _))
  obtain ⟨_, hb⟩ := hf.bounded
  exact hb.reg.continuous

lemma block (hx : x ∈ D.wedge) (ht : x 0 ∈ Icc 0 s.L) (i) :
    spray s (v i) (Φ x) = pair z s.L p.force i (Φ x) := by
  by_cases hp : x ∈ D.punct
  · exact p.block_punct ⟨hx, hp⟩ ht i
  have he : ∃ᶠ y in 𝓝 x, y 0 = x 0 ∧ y ∈ D.wedge ∩ D.punct := by
    have he := mem_closure_iff_frequently.mp (axis_adhere p.hd.sound (x 0))
    rw [← at_axis hp] at he
    exact he
  have hc := (p.hd.phi x trivial).continuousAt
  have ht₁ := (spray_reg p.hd (p.laden.reg3 i) _ (landing p.hd hx)).continuousAt
  exact tendsto_nhds_unique_of_frequently_eq (ht₁.comp hc) ((p.pair_cont i).continuousAt.comp hc)
    (he.mono fun y hy => p.block_punct hy.2 (by rw [hy.1]; exact ht) i)

theorem fed : Fed 𝕕 z v p.force where
  transient := p.brief
  during i := (p.salt_bill i).during.add ((p.smoke_bill i).screen p.he).during
  block i := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact fun _ _ => CAt.lower (p.laden.slots i).contDiffAt le_top
    · exact fun _ hx => p.laden.reg i _ (interior_subset (landing_lab p.hd hx))
    · rintro y ⟨x, ⟨hx, ht⟩, rfl⟩
      exact p.block hx ht i
    · exact fun t _ => p.laden.cruise i t

end
end Ticket
end Cut

/-- Forced Jordan construction for backward PBH. -/
theorem can_bend [c.Ready] (hs : s.Good) (hc : s.Controlled) : CanBend s := by
  intro z hz b
  obtain ⟨D, E, _, hd, he, hf, h₁, h₂⟩ := Widens.three hs
  obtain ⟨v, hv⟩ := Laden.obtain hc he hf h₂ hz b
  obtain ⟨m, hm, hi⟩ := h₁.outer_buoy
  let p : Cut.Ticket s D E z b v := ⟨hd, he, h₁, hv, m, hm, hi⟩
  exact ⟨D, E, hd, he, v, p.force, hv.bend h₁ hd, p.fed, p.sheet, p.flow, p.kept, p.lost⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH
