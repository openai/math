module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp.Warp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp.WarpSharp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

-- internal

/-!
# Optical graph: coarse estimates and conclusion

The interface to the whole construction is `exists_works` at the end.
See `Warp` for statement details.

Sharp estimates are already in `WarpSharp`. For long corridors we
also require the optional coarse high estimates (`Job.big`, here).

Here we return to the actual (not lifted) Hamiltonian. We already have
a low-order tube; use that with the optional high-order estimate in the
HJ solver. The additional hypothesis there asks for high bounds on
velocity drift inside that tube, after shrinking widths by another
large power of the coarse rate. The first velocity derivative comes
from the low tube. For higher derivatives the shrink gives an extra
gain, so we can just use crude symbols.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp

set_option autoImplicit false

open scoped Dominance EO

-- begin internal

open scoped Accelerate FastAdditive

open Gauge Opt.Frame
open scoped EstAuto

variable {K : Scale} {p : ℋ Panel} {k : ℕ∞} {rate : ℋ ℝ}
variable {x : ℋ (X 4)} {L : ℋ ℝ} {w : ℋ HJ.Full}

/-- All the sharp assumptions plus the coarse ones; also a choice of
basepoint in the target. -/
structure Job (K : Scale) (p : ℋ Panel) (k : ℕ∞) (x : ℋ (X 4)) (L : ℋ ℝ) :
    Prop extends Setup K p k where
  target : Ev (x ∈ p.target)
  coarse : Coarse K p L

namespace Job
open scoped Est

variable (h : Job K p k x L)
include h

local notation "D" => frame p x 1 (fast p)

lemma purse : Setup.Wallet K p x ∧ Ev (0 < L) ∧ K.g.Dom p.ℓ⁻¹ L :=
  ⟨h.cash h.target, h.coarse.1.mono (lt_trans zero_lt_one), h.coarse.2.1⟩

lemma run : Run K p k x 1 (fast p) := by
  refine ⟨h.toSetup, h.target, h.purse.1, by evt []; exact zero_lt_one, h.purse.1.2.2.1, .refl,
    ?_, by dominance only [h.purse]⟩
  evt [h.limits.1] with hℓ
  unfold fast; positivity

lemma tube :
    HJ.Tube K.g (k+7) (ham p (raw p)) p.start (base 0 0 x) D p.R⁻¹ :=
  h.run.raw_tube

open scoped SymbolEst.Linear in
lemma place_fits : K.g.Fits ⊤ place w (fun _ => L) (fun _ => L) := by
  apply Drift.fits_inv
  unfold place
  est [h.purse]

section
variable (hw : Here K p k x 1 (fast p) w)
include hw

lemma slope :
    K.g.Sym ⊤ (fun u => u.2.2.2.2) w (fun _ => L) 1 := by
  have hl : Ev (L ≠ 0) := by dominance only [h.purse]
  have hi : K.g.Drift ⊤ (fun u => u) w (fun _ => L) L⁻¹ := Fits.id.drift hl
  exact (hi.snd.snd.snd.snd.mono (by dominance only [h.purse])).sym
    (by dominance only [hw.slope, h.purse])

/-- Sharpen crude high-order bounds to `Feed` at higher cost.
Zeroth order here comes from the low-order tube. -/
lemma feed :
    Gate.Feed K.g ⊤ (fun u => gate p u (raw p u)) w (fun _ => L ^ 8) (ticket p x 1) := by
  have low := hw.feed hw.live_raw
  obtain ⟨hb, hm⟩ := h.coarse.2.2 _ hw.land
  have slot (i j) := (hm i j).comp (f := place) (m := ⊤) h.place_fits
  have hs : K.g.Sym ⊤ (fun u => (gate p u (raw p u)).slope) w (fun _ => L) L := by
    refine Sym.pi fun i => ?_
    have hu := (hb.unit (screen i)).1.comp (f := place) (m := ⊤) h.place_fits
    simpa only [mul_one] using! hu.mul ((h.slope hw).apply i)
  have hL : K.g.Dom L (L ^ 8) := by dominance only [h.purse]
  have h₀ : K.g.Dom (L * L) (1 * L ^ 8) := by dominance only [h.purse]
  have h₁ : K.g.Dom (L * L) (ticket p x 1 * L ^ 8) := by dominance only [h.purse]
  have h₂ : K.g.Dom (L * L) (ticket p x 1 ^ 2 * L ^ 8) := by dominance only [h.purse]
  exact {
    m00 := sharpen (slot 0 0) low.m00.val (fun _ => ⟨hL, h₀⟩)
    m01 := sharpen (slot 0 1) low.m01.val (fun _ => ⟨hL, h₀⟩)
    m11 := sharpen (slot 1 1) low.m11.val (fun _ => ⟨hL, h₂⟩)
    m0 := sharpen (.pi fun i => slot 0 i.succ.succ) low.m0.val (fun _ => ⟨hL, h₀⟩)
    m1 := sharpen (.pi fun i => slot 1 (screen i)) low.m1.val (fun _ => ⟨hL, h₁⟩)
    scr := sharpen (.pi fun i => .pi fun j => slot (screen i) (screen j)) low.scr.val
      (fun _ => ⟨hL, h₀⟩)
    slope := sharpen hs low.slope.val (fun _ => ⟨hL, h₁⟩)
    tiny := low.tiny
    neg := low.neg
    lapse := low.lapse
    det := low.det }

lemma velocity :
    K.g.Sym ⊤ (HJ.vel (ham p (raw p))) w (fun _ => L ^ 8) (L ^ 8) := by
  let H : ℋ HJ.Ham := ham p (raw p)
  have hh : K.g.Sym ⊤ H w (fun _ => L ^ 8) 1 :=
    (h.feed hw).root.2.mono (by dominance only [h.purse])
  have hs := (h.slope hw).cost (c' := fun _ => L ^ 8) (fun _ => by dominance only [h.purse])
  change K.g.Sym _ (HJ.vel H) _ _ _
  unfold HJ.vel HJ.Hp HJ.Hz HJ.Hy
  dsimp only
  est [h.purse]

end

lemma scale (i) : K.g.Dom ((D).full i) (L ^ 4) ∧ K.g.Dom (L ^ 4)⁻¹ ((D).full i) := by
  rcases i with _ | (_ | _ | _) | _ | _ | _ <;>
    simp only [HJ.Frame.full, HJ.Frame.state, Sum.elim_inl, Sum.elim_inr, frame] <;>
    constructor <;> dominance only [h.purse]

local notation "D'" => HJ.Frame.shrink D (L ^ 64)

/-- After shrinking further, velocity drift of arbitrary order.
The first derivative bound is the low tube one; the rest just use coarse. -/
lemma high :
    HJ.High K.g (ham p (raw p)) p.start (base 0 0 x) D ⊤ (L ^ 64) := by
  refine ⟨le_top, by dominance only [h.purse], ?_⟩
  intro w hw i
  have vlo := h.tube.velocity hw i
  have vhi := (h.velocity (h.run.here hw .zero)).coord i
  have hv (j) : K.g.Sym ⊤ (pd j (fun u => Axes.coord i (HJ.vel (ham p (raw p)) u)))
      w (D').full (((D').full (.inr i))⁻¹ * (D').full j) := by
    refine sharpen (vhi.pd j le_top)
      ((vlo.pd j (show 0+1 ≤ k+7 by enat_omega)).val.trans ?_) ?_
    · change K.g.Dom (p.R⁻¹ / (D).full (.inr i) * (D).full j) _
      simp only [HJ.shrink_full]
      dominance only [h.purse]
    · intro j'
      simp only [HJ.shrink_full]
      constructor <;> dominance only [h.purse, h.scale (.inr i), h.scale j, h.scale j']
  exact .of_pd_top vhi.uc hv

lemma base_cost (i) : K.g.Dom ((D').base i) (L ^ 72) := by
  have hs (j) : K.g.Dom ((D').full j) (L ^ 72) := by
    simp only [HJ.shrink_full]
    dominance only [h.purse, h.scale j]
  rcases i with i | i | i
  · exact hs (.inl i)
  · exact hs (.inr (.inl i))
  · exact hs (.inr (.inr (.inl i)))

open scoped SymbolEst.Linear in
lemma drift : K.g.Drift ⊤ (shift p) x (fun _ => L ^ 72) L⁻¹ := by
  have hb : K.g.Drift ⊤ (base 0 0) x (fun _ => L ^ 72) (L ^ 72)⁻¹ := by
    unfold base tail2; est [h.purse]
  have hg : K.g.Drift ⊤ (graph p) x (fun _ => L ^ 72) L⁻¹ := by
    refine Drift.congr ?_ (h.graph_eq h.target)
    refine ((h.tube.graph_high h.high).comp (f := base 0 0) (hb.fits ?_)).mono ?_
    · intro i
      dominance only [h.purse, h.base_cost i]
    · simp only [HJ.Frame.shrink, frame]
      dominance only [h.purse]
  unfold shift bump
  refine Drift.add ?_ (hg.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis (X 4) 0)))
  est [h.purse]

lemma big (s : ℋ (Set (X 4))) {C : ℋ ℝ} (hc : K.g.Dom (L ^ 72) C) :
    Big K (output p s rate) x C := by
  have hx := (h.solves h.target).mono And.left
  have hb := (h.coarse.2.2 _ (h.dom h.target)).1
  have hy := (h.coarse.2.2 _ hx).1
  have h₁ : K.g.Dom L C := by dominance only [hc, h.purse]
  have hd := h.drift.cost (fun _ => hc)
  have hf := hd.fits_inv
  have keep {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (X 4 → F)}
      (hg : K.g.Sym ⊤ f x (fun _ => L) L) : K.g.Sym ⊤ f x (fun _ => C) C :=
    (hg.cost (fun _ => h₁)).mono h₁
  refine {
    big := fun he => hb.big (h₁.trans he)
    g := ⟨keep hb.g.1, (hy.g.2.comp (f := shift p) hf).mono h₁⟩
    aux := (hy.aux.comp (f := shift p) hf).mono h₁
    j := ⟨keep hb.j.1, ?_⟩
    depth := keep hb.depth
    σ := (hy.σ.comp (f := shift p) hf).mono h₁
    dinv := hb.dinv.trans h₁
    σinv := hy.σinv.trans h₁
    unit := fun i => ⟨keep (hb.unit i).1, (hb.unit i).2.trans h₁⟩ }
  have hj : K.g.Sym ⊤ (jac (shift p)) x (fun _ => C) (L⁻¹ * C) :=
    .pi fun i => .pi fun j => (hd.pd j le_top).apply i
  refine (((hy.j.2.comp (f := shift p) hf).mm hj).mono (by dominance only [h.purse])).congr ?_
  evt [h.good, h.target] with hg hx
  filter_upwards [hg.open_target.mem_nhds hx] with z hz using hg.jac_after hz

end Job

-- end internal

/-- A single factory of graph shifts works for all panels. -/
public theorem exists_works : ∃ f, Works f := /-impl-/ by
  refine ⟨factory, 72, by decide, ?_⟩
  intro K p k hk hr rate hr₀ hr₁ hm s
  have h : Setup K p k := ⟨hr, by enat_omega, by dominance only [hr.r, hr₁, hm]⟩
  have h' : Checkout K p k rate :=
    ⟨h, hr₀, by dominance only [hr.r, hr₁], by dominance only [hr.r, hr₁, hm]⟩
  refine ⟨h'.success s, ?_⟩
  intro L C hL _ hc x hx
  exact (show Job K p k x L from ⟨h, hx, hL⟩).big s hc

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp
