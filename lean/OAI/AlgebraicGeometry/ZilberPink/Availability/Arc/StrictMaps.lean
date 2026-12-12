module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.Width
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScaledSplitting

/-! Reading strict maps over Laurent flags. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open PeriodBounds
open FlagInterpolation MarkedSystems.FormalFlags
open Nonstandard
open scoped LaurentSeries

namespace SmallDisc

variable {K : Type} [Field K]
variable [M : World] [Arith M]
variable {p : ★ℝ → Prop} {σ : K →+* ★ℂ} (l : SmallDisc p σ)
variable {i : Type} [Fintype i]

variable {q : ★ℝ → Prop} [Alcove q] {z : ★ℂ}
variable (h : InSmallDisc p z) (n : z ≠ 0) (m : BoundLE p q) (hz : Holds q z⁻¹)
include m hz

lemma eval_poly (f) : Holds q ((l.probe h n).eval f) := by
  obtain ⟨r,a,e⟩ := l.d.clear f
  apply_fun (l.probe h n).eval at e
  rw [_root_.map_mul,_root_.map_pow,Loop.Probe.eval_ex,Loop.Probe.eval_inj] at e
  change (l.eval h l.d.s)^r * _ = l.eval h _ at e
  have u := (hz.pow r).mul ((l.soft h (l.d.run a)).relax m)
  rwa [← e,l.coord, ← _root_.mul_assoc, ← mul_pow, inv_mul_cancel₀ n, one_pow, one_mul] at u

variable {j : Type} [Fintype j]
variable {F : ModuleFlag K⸨X⸩ i} {G : ModuleFlag K⸨X⸩ j} {f : Matrix j i K}

include n

lemma view_splitMono [DecidableEq i] (r : l.d.DescendsToFractionField G) (b : F.Good) (c : G.Good)
    (e : G.comap (castL f) = F) :
    SplitMono q (l.view F h) (l.view G h) (f.map σ) := by
  subst F
  simp only [l.view_ne _ _ n,Loop.Probe.view]
  have t := splitMono_scale _ (l.eval_poly h n m hz)
    ((r.comap f).deckGood b) (r.deckGood c) (r.deck_comap f).symm
  rwa [Loop.Probe.eval_base_map,l.sigma] at t

lemma view_splitEpi [DecidableEq j] (r : l.d.DescendsToFractionField F) (b : F.Good) (c : G.Good)
    (e : F.map (castL f) = G) :
    SplitEpi q (l.view F h) (l.view G h) (f.map σ) := by
  subst G
  simp only [l.view_ne _ _ n,Loop.Probe.view]
  have t := splitEpi_scale _ (l.eval_poly h n m hz)
    (r.deckGood b) ((r.map f).deckGood c) (r.deck_map f).symm
  rwa [Loop.Probe.eval_base_map,l.sigma] at t

end SmallDisc
end OAI.AlgebraicGeometry.ZilberPink.Availability
