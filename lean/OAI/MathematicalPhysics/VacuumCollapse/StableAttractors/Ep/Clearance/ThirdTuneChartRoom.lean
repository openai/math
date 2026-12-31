module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.ThirdTuneClearance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdTuneLane
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySize

/-!
# Assembling the costs for the free legs and for print coordinates

The low pass metric g0, the host metric(s), and the wide station,
also alignment charts. Two regimes:

* Low orders (through `cut`): ordinary bounds, at regular points.
  Also comparisons (the host vs the station, the chart vs its
  station counterpart).
* High orders: cap with derivative cost and some free derivatives
  (`Plate`); action of the chart changes on these estimates.
  Metric cost sufficient to bound ray flights (`flight_cap`).
  On an off-axis clear window we use a slower cost.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance

set_option autoImplicit false

public section
noncomputable section
open scoped Dominance Price
open scoped Accelerate
open Gauge ER

/-! ## Regularity in Eulerian coordinates -/

variable [Epoch]

section

variable {f g : ℋ TenF} {x : ℋ (X 4)}
    {G : Gauge} {c : ℋ (Fin 4 → ℝ)} {r : ℋ ℝ} {k : ℕ∞}

omit [Epoch] in
theorem sym_tensor (hf : G.Sym k f x c r) : G.Sym k (tensor f) x c r :=
  hf.along_unpack

theorem Gap.tensor (h : Gap f g x r) : K.g.Sym cut (tensor f - tensor g) x 1 r :=
  sym_tensor h

abbrev g0I : ℋ (X 4 → Mat 4) := tensor g0

theorem Regular.station (h : Regular x) :
    K.g.Sym cut (g0I - stationI) x 1 (H.val ^ (-0.30 : ℝ)) := by
  refine h.gap.tensor.congr ?_
  evt [h.wide] with e
  exact e.mono fun y he => congrArg (g0I y - ·) he

variable [Ladder]

theorem big_cut : 1000 ≤ cut := by
  have : 7000 ≤ root := by price
  unfold cut; omega

/-- `cut` dwarfs any of several orders for short-path optics. -/
theorem room_for (n : ℕ∞) (h : n ≤ 1000 := by decide) : n ≤ cut :=
  le_trans h (by exact_mod_cast big_cut)

lemma roll_le : (cut+1 : ℕ∞) ≤ kHost := by
  exact_mod_cast (show cut + 1 ≤ kHost by unfold cut kHost; price only)

end

variable {x : ℋ (X 4)}

theorem Desk.base_adm (d : Desk) (x : ℋ (X 4)) : ordinary.Adm (g0I x) := by
  obtain ⟨C, h⟩ := d.low.size
  exact ⟨d.low.temporal.mono (fun h => h x), .of_temporalSize_le (h.mono fun h => h x)⟩

theorem Regular.mild [Ladder] (d : Desk) (h : Regular x) : Lens.Mild g0I x :=
  ⟨d.base_adm, (sym_tensor h.low).lower (room_for 3)⟩

/-- Tolerance for reference/host comparisons. -/
abbrev sep : ℋ ℝ := H.val ^ (-0.5 : ℝ)

theorem sep_small : ¬ K.Lo 0 sep := by unfold sep; dominance only
lemma sep_one : ordinary.Dom sep 1 := by dominance only [sep_small]

theorem host_air [Ladder] {G : ℋ TenF} (b : HostBook tuned G) :
    Lens.ClearAir (tensor G) :=
  ⟨b.regular, fun y => sym_tensor ((b.low y).lower ((room_for 3).trans cut_le_host))⟩

theorem stock_gap {G : ℋ TenF} (b : HostBook tuned G) (x : ℋ (X 4)) :
    ordinary.Sym cut (tensor G - stationI) x 1 sep :=
  read_gap ((b.close_tensor x).lower cut_le_host) (by unfold sep; dominance only)

theorem Desk.stock_low (d : Desk) (x : ℋ (X 4)) : ordinary.Sym cut stationI x 1 1 := by
  simpa using! (sym_tensor (host_ord d x)).sub ((stock_gap d.host.raw.host x).mono sep_one)

theorem Desk.air [Ladder] (d : Desk) : Lens.ClearAir stationI :=
  ⟨d.reg, fun x => (d.stock_low x).lower (room_for 3)⟩

/-! ## High order bands -/

omit [Epoch] in
/-- The view at a single point, no weight. -/
@[expose] def spot (x : ℋ (X 4)) : View K (X 4) := ⟨fun y => @y = @x, fun _ => 1⟩

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (X 4 → F)}

private theorem gain {n : ℕ} {r : ℝ}
    (lo : ordinary.Sym cut f x 1 1) (uc : UCAt ⊤ f x)
    (hi : ∀ w : List (Fin 4), cut < w.length →
      K.g.Dom (pds w f x) (K.val ^ (((w.length - n : ℕ) : ℝ) * max r 0))) :
    (spot x).Band n r 0 f := by
  refine View.Band.intro (fun y e => e ▸ uc) fun w y h => ?_
  change @y = @x at h
  subst y
  change K.g.Dom _ (1 * _)
  simp only [one_mul, zero_add]
  rcases le_or_gt w.length cut with small | large
  · exact (Dom.of_ordinary (lo.bound_one w (by exact_mod_cast small))).trans (by dominance only)
  exact hi w large

variable [Ladder]

/-- Combining the global band (through many orders, even higher than
`cut`, it pays only a fixed small power) with low regularity. -/
theorem Regular.band (d : Desk) (h : Regular x) : (spot x).Band 16 z 0 g0I := by
  refine View.Band.map (gain h.low ((d.low.sym x).uc) ?_) unpackCLM
  intro w hw
  apply (d.low.band.jet w x trivial).trans
  change K.g.Dom (1 * _) _
  have hlen : (w.length - (root - 120)) + 1 ≤ w.length - 16 := by
    have := big_cut
    unfold cut at *
    omega
  generalize w.length - (root - 120) = i, w.length - 16 = j at hlen ⊢
  dominance only [hlen]

private theorem fine
    (lo : ordinary.Sym cut f x 1 1)
    (hi : K.g.Sym ⊤ f x (fun _ => RI) 1) :
    (spot x).Band 17 (a * 0.01) 0 f := by
  refine gain lo hi.uc fun w hw => (hi.bound_iso w le_top).trans ?_
  have hlen : w.length ≤ (w.length - 17) * 2 := by have := big_cut; omega
  dominance only [hlen]

theorem Window.slow (d : Desk) (h : Window x) : (spot x).Band 16 (a * 0.01) 0 g0I :=
  ((fine h.low ((d.host.nice.host.high h.macro_at).congr h.eq_host)).map unpackCLM).lower (by decide)

end

omit [Epoch] in
theorem flight_cap {G : ℋ Lens.Field} {r : ℝ} (hr : 0 ≤ r)
    (h : (spot x).Band 16 r 0 G) :
    Lens.FlightCap K.g ⊤ (K.val ^ r) G x := by
  have b := h.lower (show 1 + 1 ≤ 16 by decide)
  have metric := (b.lower (show 1 ≤ 2 by decide)).drift hr x rfl
  have deriv := b.fderiv_free.drift hr x rfl
  exact ⟨metric.mono (by change K.g.Dom (1 * _) _; dominance only),
    deriv.mono (by change K.g.Dom (1 * _) _; dominance only)⟩

theorem Window.fly [Ladder] (d : Desk) (h : Window x) :
    Lens.FlightCap K.g ⊤ (H.val ^ (0.01 : ℝ)) g0I x := by
  simp only [H_pow]
  exact flight_cap (by price only) (h.slow d)

/-! ## Package for chart changes -/

/-- Which derivative estimates we enforce. Low orders, plus
a `View.Band` in pitch form (`top` is redundant but convenient).
In this form composition and pullback estimates can run directly
on the usual symbol calculus, retaining the lag of free derivatives. -/
inductive Light : Gauge → ℕ∞ → (ℋ ℝ) → Prop where
  | low : Light ordinary cut 1
  | wide (m : ℕ) : Light K.g m (K.val ^ View.pitch 16 z m)
  | top : Light K.g ⊤ (K.val ^ z)

/-- Bounds on a field. -/
@[expose]
def Plate {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℋ (X 4 → F)) (x : ℋ (X 4)) : Prop :=
  ∀ ⦃g n c⦄, Light g n @c → g.Sym n f x (fun _ => c) 1

variable {g : Gauge} {n : ℕ∞} {c : ℋ ℝ}

/-- Requirement for a chart: derivatives have the field bounds.
We use `Drift` to simplify composition. -/
@[expose]
def Machine (f : ℋ (X 4 → X 4)) (x : ℋ (X 4)) : Prop :=
  ∀ ⦃g n c⦄, Light g n @c → g.Drift (n+1) f x (fun _ => c) c⁻¹

theorem Light.cost (L : Light g n @c) : g.Dom (1 : ℋ ℝ) c := by
  cases L with
  | wide m => dominance only [View.pitch_nonneg 16 z m]
  | _ => dominance only [show 0 < z from Epoch.tiny_pos _]

theorem Light.identity (L : Light g n @c) (x : ℋ (X 4)) :
    g.Drift (n+1) id x (fun _ => c) c⁻¹ :=
  .of_linear (ContinuousLinearMap.id ℝ (X 4)) (fun _ => by dominance only [L.cost])

section

variable {f : ℋ (X 4 → X 4)}

theorem Machine.jacobian (h : Machine f x) : Plate (jac f) x := by
  intro g n c L
  exact (h L).along_jac_bound le_rfl (fun _ => by dominance only [L.cost])

theorem Machine.diff (h : Machine f x) : Ev (DifferentiableAt ℝ f x) :=
  (h .top).uc.diff (by simp)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem Machine.on {g' : ℋ (X 4 → F)} (h : Machine f x) (b : Plate g' (f x)) :
    Plate (g' ∘ f) x := by
  intro _ n _ L
  exact (b L).comp (((h L).lower (le_self_add ..)).fits fun _ => by dominance only [L.cost])

theorem Machine.pull {g' : ℋ (X 4 → Mat 4)} (h : Machine f x) (b : Plate g' (f x)) :
    Plate (pullMetric f g') x := by
  intro _ _ _ L
  exact (h.on b L).pull_bounded (h.jacobian L)

theorem Machine.trans (h : Machine f x) {s : ℋ (X 4 → X 4)} (b : Machine s (f x)) :
    Machine (s ∘ f) x := by
  intro _ _ _ L
  exact (b L).comp ((h L).fits fun _ => by dominance only [L.cost])

theorem Machine.add (a : ℋ (X 4)) : Machine (fun y => y + a) x := by
  intro _ _ _ L
  exact (L.identity x).add (.const a)

variable {u : ℋ (X 4 → F)}

theorem Plate.band (h : Plate u x) : (spot x).Band 16 z 0 u :=
  View.band_iff_pitch.mpr fun m y r => by
    change @y = @x at r
    subst y
    simpa [spot] using h (.wide m)

theorem Plate.of_band (lo : ordinary.Sym cut u x 1 1) (b : (spot x).Band 16 z 0 u) :
    Plate u x := by
  intro g n c L
  cases L with
  | low => exact lo
  | wide m => simpa [spot] using b.pitch_sym m x rfl
  | top => simpa [spot] using b.sym (Epoch.tiny_pos _).le x rfl

theorem Regular.plate [Ladder] (d : Desk) (h : Regular x) : Plate g0I x :=
  .of_band (sym_tensor h.low) (h.band d)

end

/-! ## Pairing the aligning charts -/

/-- Pair of coordinate changes, actual and nominal. -/
structure PairMap (f g : ℋ (X 4 → X 4)) : Prop where
  low (x : ℋ (X 4)) : ordinary.Sym kHost (f-id) x 1 1
  high (x : ℋ (X 4)) : K.g.Sym ⊤ (f-id) x (fun _ => RI) 1
  gap (x : ℋ (X 4)) : K.g.Sym ⊤ (f-g) x (fun _ => RI) (H.val ^ (-0.55 : ℝ))

abbrev AtlasMap := X 4 → X 4

/-- The maps are bounded relative to identity and the differences,
including after sliding, are `O(r)` through one derivative. -/
@[expose] def Coupled (P : Gauge) (r : ℋ ℝ) (φ ψ : ℋ AtlasMap) : Prop :=
  ∀ x y : ℋ (X 4), P.Dom (x - y) r →
    P.Mates r (φ x - x) (ψ y - y) ∧
    P.Mates r (jac φ x) (jac ψ y)

namespace PairMap
open scoped EO

variable [Ladder] {f g : ℋ (X 4 → X 4)} (p : PairMap f g)
include p

theorem machine (x : ℋ (X 4)) : Machine f x := by
  intro q k c L
  have b := (fine ((p.low x).lower cut_le_host) (p.high x)).widen (show _ ≤ z by price only)
  have D : q.Drift (k+1) (f-id) x (fun _ => c) c⁻¹ := by
    refine .of_pd_succ ((p.high x).uc.lower le_top) fun i => ?_
    have plate : Plate (pd i (f-id)) x :=
      .of_band (by simpa using (p.low x).pd i roll_le) (b.pd_free i)
    exact (plate L).mono (by dominance only [L.cost])
  simpa using! D.add (L.identity x)

theorem primary (x : ℋ (X 4)) : ordinary.Drift (cut+1) f x 1 1 := by
  simpa using! p.machine x .low

lemma soft (x : ℋ (X 4)) :
    ordinary.Sym (cut+1) (f-g) x 1 sep := by
  refine Sym.of_one_cost ((p.gap x).uc.lower le_top) fun w hw _ => ?_
  have hw' : w.length ≤ cut + 1 := by exact_mod_cast hw
  have smaller : w.length ≤ J := hw'.trans (by unfold cut; price only)
  have t : K.g.Dom (RI ^ w.length) (RI ^ J) := by dominance only [smaller]
  unfold sep
  dominance only [t, (p.gap x).bound_iso w le_top]

lemma peer (x : ℋ (X 4)) : ordinary.Sym (cut+1) (g-id) x 1 1 := by
  simpa using! ((p.low x).lower roll_le).sub ((p.soft x).mono sep_one)

lemma secondary (x : ℋ (X 4)) : ordinary.Drift (cut+1) g x 1 1 := by
  have idr : ordinary.Drift (cut+1) id x 1 1 := by simpa using! Light.low.identity x
  simpa using! (p.peer x).drift.add idr

lemma diff (x : ℋ (X 4)) : Ev (DifferentiableAt ℝ f x) :=
  (p.machine x).diff

lemma diff0 (x : ℋ (X 4)) : Ev (DifferentiableAt ℝ g x) :=
  (p.secondary x).uc.diff (by enat_omega)

lemma derivative (x : ℋ (X 4)) :
    ordinary.Sym cut (jac f - jac g) x 1 sep :=
  (p.soft x).drift.along_jac_sub (p.secondary x).uc le_rfl

variable {P : Gauge} {r : ℋ ℝ}

lemma stationary : Coupled P r g g :=
  fun _ _ d =>
    ⟨mates_one d (fun z _ => (p.peer z).of_ordinary) (by enat_omega),
     mates_one d (fun z _ => ((p.secondary z).along_jac le_rfl).of_ordinary) (room_for 1)⟩

lemma couple (budget : P.Dom sep r) : Coupled P r f g := by
  intro x y d
  obtain ⟨a, b⟩ := p.stationary x y d
  have i : P.Dom (f x - g x) r := (p.soft x).val.of_ordinary.trans budget
  exact ⟨Mates.trans ⟨(p.low x).val.of_ordinary, a.left, by simpa using i⟩ a,
    Mates.trans ⟨((p.primary x).along_jac le_rfl).val.of_ordinary, b.left,
      (p.derivative x).val.of_ordinary.trans budget⟩ b⟩

theorem mates {x y : ℋ (X 4)}
    (d : P.Dom (x-y) r) (cost : P.Dom sep r) :
    P.Mates r (fderiv ℝ f x) (fderiv ℝ g y) := by
  simp only [← jac_clm]
  exact (p.couple cost x y d).2.clm Mat.clmEquiv.toContinuousLinearMap

end PairMap

namespace Desk
variable (d : Desk)
include d

theorem forward : PairMap chart station.orbit.phi :=
  ⟨d.host.raw.maps.low_chart, d.host.raw.maps.high_chart, d.host.raw.maps.close_chart⟩

theorem reverse : PairMap chartInv station.orbit.psi :=
  ⟨d.host.raw.maps.low_inv, d.host.raw.maps.high_inv, d.host.raw.maps.close_inv⟩

end Desk

/-! ## Print ticks -/

@[expose] def step (i : ℤ) : X 4 := X.cons (mark i) 0

theorem Desk.tick (d : Desk) (i : ℋ ℤ) :
    Ev (∀ x, chart (x + step i) = chart x + step i) := by
  evt [d.host.raw.maps.periodic_chart] with h
  intro x
  have he : chart (x + step i) - (x + step i) = chart x - x := h.int_mul i x
  exact sub_eq_zero.mp (by linear_combination (norm := abel) he)

theorem vertex_tick [Cur] (late : Bool) (i : ℤ) : vertexAt late i = vertex late + step i := by
  rw [vertexAt, vertex, step, ← X.cons_add, add_zero]

theorem Desk.print_tick (d : Desk) (late : ℋ Bool) (i : ℋ ℤ) :
    Ev (∀ x, fromPrint late i x = chart (x + vertex late) + step i) := by
  evt [d.tick i] with tick
  intro x
  rw [fromPrint, vertex_tick, ← add_assoc, tick]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance
