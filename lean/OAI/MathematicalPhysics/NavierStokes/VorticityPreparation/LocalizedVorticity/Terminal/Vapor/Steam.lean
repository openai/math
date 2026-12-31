module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Terminal.Calibration
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.HeatAndShearStrokes
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Stroke
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lift
import OAI.Analysis.HeatKernel.Kernel
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PocketCash
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Passive.Statement
import OAI.Analysis.VectorCalculus.Pullback

/-!
# Steam: the final heating cable

Misting with strong per-packet estimates. This is a jumped
cable: cheap tails at the cut, accurate comparison with heat
in each lane. Putting this at the end also leaves us
an opportunity to ask for jet estimates on dark passengers;
see `Departure`.
-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LocalizedVorticity.Terminal

open Set Metric
open scoped FastVector

namespace Vapor

/-!
## Reserve a heating stroke

Request variance parameter τ in cells, from (log N)⁻¹ to 1.
-/

section

open Lens Analysis.AsymptoticField
open scoped StrokePay PocketPay CutPay

abbrev band (p : Cell) := Icc (Real.log p.N)⁻¹ 1
abbrev active (R : ℝ) := closedBall (0 : R3) (16 * R)
abbrev sigma (p : Cell) (τ : ℝ) := p.h * Real.sqrt τ
abbrev q (p : Cell) := p.N ^ (-0.001 : ℝ)

structure Boiler (p : Cell) (r : Rig) (R τ : ℝ) (S : Stroke) : Prop where
  temp : τ ∈ band p
  heated : Heated p r (active R) S.a S.b (sigma p τ) S.F
  ok : S.OK p .heat r.pay.P (active R) r.work

/-- Heating toolkit at one pocket. Last field: rent boilers (stroke,
calibration and reachability) for all desired temperatures. -/
structure Kit (p : Cell) (r : Rig) (R : ℝ) : Prop extends PocketCut p R where
  stroke : Stroke.Law p
  passive : Passive.Law (q p) (p.V ^ 20)
  dark : Dark.Law p
  block : Block.Law p
  cloud : Cloud p.N
  rent {a b τ} : b - a ∈ Icc (p.N ^ (-200 : ℝ)) 1 → τ ∈ band p →
    ∃ S : Stroke, S.a = a ∧ S.b = b ∧ Boiler p r R τ S

variable {p : Cell}

theorem temp [PocketCash p] {τ} (ht : τ ∈ band p) :
    p.N⁻¹ ≤ τ ∧ τ ≤ 1 :=
  ⟨(inv_anti₀ (Real.log_pos (by pay)) (Real.log_le_self (by pay))).trans ht.1, ht.2⟩

open Filter in
theorem kits [PocketCutAPI] [Stroke.Theory] [Passive.Theory]
    [Dark.Theory] [Block.Theory] :
    ForPockets Kit := by
  refine ⟨200, by norm_num, ?_⟩
  intro _ p r R a g s b h u
  obtain ⟨d, hd, mar⟩ := h.margin
  have pass := h.toStrokeScale.passive_of h.power_le_N
    (by norm_num : (-0.001 : ℝ) < 0) 20
  filter_upwards [pocketCut h, h.toRigScale.numbers,
    Stroke.Theory.eventual p h.toStrokeScale, pass,
    Dark.Theory.eventual p h.toStrokeScale,
    Block.Theory.eventual p h.toStrokeScale, h.tendsto_N.eventually cloud,
    RigScale.heated h.toRigScale, h.seat, mar, h.within,
    (scalePower_tendsto hd).eventually (eventually_ge_atTop 16), h.base]
    with i cut nums stroke law dark block tails heat seat hm hw big base
  refine ⟨cut, stroke, law, dark, block, tails, ?_⟩
  intro x y τ dur ht
  let := cut.cash
  have le := scalePower_mono u i
  rw [Asymptotic.Npow_mul_left_apply] at le
  have rad := cut.facts.1
  have sc : active (R i) ⊆ closedBall 0 (r i).scope :=
    closedBall_subset_closedBall (by pay [hm, big, hw, rad])
  rw [scalePower_neg, Pi.inv_apply] at heat
  obtain ⟨F, heated⟩ := heat _ sc x y (sigma (p i) τ)
    ⟨by pay [le, base, dur.1], dur.2⟩
    (by constructor <;> pay [le, base, temp ht])
  exact ⟨⟨x, y, F⟩, rfl, rfl, ht, heated,
    heated.ok (sc.trans (closedBall_subset_closedBall (by pay [seat])))
      (by constructor <;> pay [nums.facts]) ⟨by pay [dur.1], dur.2⟩⟩

end

/-!
## A heating cable

We first read a single probe, at arbitrary allowed strength up to
the stroke allowance. Two estimates on the output, both from the
'Heated' lens. First (for the cut), the sup tail, using covariance
quiet, hence short diffusion length. Second (for the main output),
an accurate comparison with true heat of the input packet.
-/

section

open Lens Passive
open scoped StrokePay PocketPay CutPay

abbrev feed (p : Cell) := p.N ^ (0.15 : ℝ)
abbrev cup (p : Cell) := p.N ^ (0.17 : ℝ)
abbrev wide (p : Cell) := p.N ^ (0.2 : ℝ)

variable {p : Cell} {r : Rig} {R τ : ℝ} {S : Stroke}

abbrev block (S : Stroke) (p : Cell) (R : ℝ) := S.block p .heat (active R)

/-- Per-lane reach between compact packet `f` and uncut exit `g`. -/
structure Cup (p : Cell) (R : ℝ) (S : Stroke) (c : R3) (f g : VF) : Prop where
  center : ‖c‖ ≤ 2 * R
  fits : p.Fits c (wide p)
  packet : IsPacket (feed p) f
  sup : SupLe f p.allowance
  reach : (block S p R).Reach (p.pack c f) g

theorem Boiler.covariance [PocketCash p] (b : Boiler p r R τ S)
    {x} (hx : x ∈ active R) :
    ‖Passive.covariance p.V S.F S.a S.b x‖ ≤ 2 * p.h ^ 2 := by
  refine (norm_le_norm_sub_add _ (sigma p τ ^ 2 • 1)).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_one, mul_one]
  exact (add_le_add_left (b.heated.calibrated x hx) _).trans (by pay [Vapor.temp b.temp])

namespace Cup

variable {c : R3} {f g : VF} (h : Cup p R S c f g) (k : Kit p r R)
  (b : Boiler p r R τ S)

include h

theorem sol : Sol g := h.reach.1.toSol

theorem packed [PocketCash p] {A} (hf : SupLe f A) :
    SupLe (p.pack c f) A :=
  h.fits.sup_pack (h.packet.supp.mono (by pay)) hf

include k

private abbrev ringRad (p : Cell) := p.h * cup p / 8
private abbrev power (p : Cell) := p.N ^ (0.01 : ℝ)

include b

private lemma quiet :
    Quiet p.V S.F S.a S.b c (ringRad p + ringRad p) (q p ^ 6 * ringRad p / power p) := by
  let := k.cash
  have hc : c ∈ active R :=
    mem_closedBall_zero_iff.mpr (by pay [h.center, k.facts])
  refine Or.inr ⟨?_, ?_⟩
  · exact (b.covariance hc).trans (by pay)
  · have sub : closedBall c (ringRad p + ringRad p) ⊆ active R :=
      closedBall_subset_closedBall' (by rw [dist_zero_right]; pay [h.center, k.facts])
    exact fun t ht y hy =>
      ((k.stroke.noise b.ok).frozen rfl _ _ sub (by pay) (by pay) t ht y hy).trans (by pay)

theorem tail (x : R3) (hx : x ∈ perBox p.L)
    (far : p.h * (cup p / 2) ≤ dist x c) :
    ‖g x‖ ≤ p.expTail 0.0091 := by
  let := k.cash
  obtain ⟨-, _, _, w, sharp, evol, start, finish⟩ := h.reach
  rw [b.heated.closed, pullVec_id] at finish
  rw [← finish]
  have est := k.passive (sharp.setup.mono (by unfold Stroke.q0; pay)
    (by unfold Stroke.q0; pay) le_rfl) evol
  have gap : ringRad p + ringRad p ≤ perDist p.L c x :=
    le_perDist_of_box hx (by pay [h.center, k.facts]) (le_trans (by pay) far)
  refine (est.outside (s := ringRad p) (m := power p) (B := p.allowance)
    (by pay) ?_ (by pay) ⟨by pay, by pay⟩ ?_ (le_refl 0) ?_ ?_
    x gap).trans ?_
  · rw [add_sub_cancel_right]
    exact ⟨by pay, by pay⟩
  · rw [add_sub_cancel_right]
    exact h.quiet k b
  · intro y hy
    have slot := h.fits.mono (A := feed p) (by pay)
    rw [start, slot.pack_eq_zero h.packet.supp (by pay [hy]), norm_zero]
  · rw [start]
    exact h.packed h.sup
  · have give : Real.log p.V + p.N ^ (0.0091 : ℝ) ≤ power p := by pay
    pay [lin% give, Real.exp_log (by pay : 0 < p.V)]

/-- Comparing the cut exit to reference heat of the original packet. -/
theorem output :
    SupLe ((p.port c).extract (cup p) g - heat τ f) (p.E ^ (-3 : ℝ)) := by
  let := k.cash
  have tt := temp b.temp
  have ht : τ ∈ Ioc 0 1 := ⟨by pay [tt], tt.2⟩
  have small : Real.exp (-(feed p)) ≤ p.V⁻¹ := by
    pay [Real.exp_log (by pay : 0 < p.V), lin% (by pay : Real.log p.V ≤ feed p)]
  refine (Port.sup_extract_sub (p.port c) (A := p.E ^ (-3.2 : ℝ))
    (by pay) h.sol.cont ?_ ?_).mono (by pay [k.cash.bog])
  · intro x hx
    -- Inside. Zoom to cell units.
    let z := c + p.h • x
    let F := fun x => p.pack c f (c + p.h • x)
    have gz : heat (sigma p τ ^ 2) (p.pack c f) z = heat τ F x := by
      rw [sigma, mul_pow, Real.sq_sqrt ht.1.le]
      exact heat_zoom ht.1 (by pay) ..
    have source : Continuous F :=
      (h.fits.pack_field (h.packet.mono (by pay))).cont.comp (by fun_prop)
    have sup : SupLe F p.allowance := fun _ => h.packed h.sup _
    -- Reference contribution of the replicas.
    have tail := k.cloud.tail ht (x := x) (sup.sub h.sup) (by
      intro y hy
      have yr : ‖y‖ ≤ wide p := by
        rw [mem_ball, dist_eq_norm_sub] at hy
        pay [hy, hx, norm_le_norm_sub_add y x]
      exact sub_eq_zero.mpr (h.fits.pack_point (h.packet.supp.mono (by pay)) yr))
    rw [heat_sub_of_bound ht.1 source sup h.packet.cont h.sup, Pi.sub_apply] at tail
    -- Comparison on actual evolution.
    have log := Real.log_le_log (by pay : 0 < p.E) (by pay : p.E ≤ p.V)
    have heaterr := b.heated.uniform (S := S) (x := z) k.passive
      (k.stroke.noise b.ok) b.ok.duration.1 ⟨by pay, by pay⟩ (by pay [log])
      ⟨by pay [tt], by pay [tt]⟩ h.reach
      (closedBall_subset_closedBall' (by
        rw [dist_zero_right]; pay [tt, hx, h.center, k.facts]))
      (h.packed h.sup)
    rw [gz] at heaterr
    rw [← sub_add_sub_cancel _ (heat τ F x) _]
    exact (norm_add_le ..).trans ((add_le_add heaterr tail).trans (by pay [small]))
  · intro x hx
    -- Outside. Reference itself tiny.
    exact (k.cloud.far ht h.packet h.sup (by pay [hx])).trans (by pay [small])

end Cup

/-! ### Cable guarantees -/

variable {ι : Type} {c : ι → R3} {e : Env} {w : Wire ι}

abbrev Valid (p : Cell) (w : Wire ι) := w.Valid p (feed p) p.allowance

variable [Fintype ι] (k : Kit p r R) (b : Boiler p r R τ S) (seat : Seated p R c)
include k seat

theorem ready (hw : Valid p w) : p.Ready (active R) c (p.packWire c w) := by
  let := k.cash
  exact k.ready seat hw (by pay) le_rfl
    (closedBall_subset_closedBall (by pay [k.facts]))

include b

theorem success (he : e.Allowed p S.score.I) (hw : Valid p w) :
    Block.Success p r.work (block S p R) e (p.packWire c w) := by
  let := k.cash
  exact k.block.activate (k.stroke.reliable b.ok (le_refl 1) (by simp [b.heated.closed]))
    (by pay) b.ok.duration he (ready k seat hw)

theorem probe (he : e.Allowed p S.score.I) (hw : Valid p w) (i : ι) :
    Cup p R S (c i) (w.f i) (p.received S.score e c w i) := by
  let := k.cash
  have fits : p.Fits (c i) (wide p) :=
    ⟨by pay, by pay, by pay [seat.inside i, k.facts]⟩
  refine ⟨seat.inside i, fits, hw.packet i, hw.sup i, ?_⟩
  rw [← p.packWire_f]
  exact (success k b seat he hw).reach ((ready k seat hw).well i)

abbrev cable (p : Cell) (S : Stroke) (c : ι → R3) := p.cut S.score c c id (cup p)

theorem works :
    (cable p S c).Works p r.pay r.work p.groupBudget
      (p.port ∘ c) (p.port ∘ c) (Valid p) := by
  let := k.cash
  exact k.works (block S p R) seat
    (k.destination seat ⟨by pay, by pay⟩)
    b.heated.play.performs (by pay) le_rfl (fun _ hw => hw)
    fun _ _ he hw => ⟨success k b seat he hw,
      fun i x hx far => (probe k b seat he hw i).tail k b x hx (far i rfl)⟩

theorem mist (he : e.Allowed p S.score.I)
    (hw : Valid p w) (i : ι) :
    let g := ((cable p S c).out e w).f i
    IsPacket (cup p) g ∧ SupLe (g - heat τ (w.f i)) (p.E ^ (-3 : ℝ)) := by
  let := k.cash
  have h := probe k b seat he hw i
  rw [Cell.cut_f, id_eq]
  exact ⟨Port.extract_isPacket _ (by pay) h.sol, h.output k b⟩

omit k seat b in
theorem ink (p : Cell) (S : Stroke) (c : ι → R3) (e : Env) (w : Wire ι) :
    ((cable p S c).out e w).ink = w.ink :=
  funext fun _ => funext fun _ => p.cut_ink ..

end

end Vapor

end VorticityPreparation.LocalizedVorticity.Terminal

end

end OAI.MathematicalPhysics.NavierStokes
