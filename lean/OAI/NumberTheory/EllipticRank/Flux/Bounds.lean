module
public import OAI.NumberTheory.EllipticRank.Flux.Seat

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

/-- Positive, moderate and visible. -/
@[scoped trop_unfold] def RealSize (D : Scale) {G : Scale} (x : G.R) :=
  0 < x ∧ D.Mod x.val ∧ ¬ D.Tiny x.val

/-- Residue cardinal weights (use at indices in range). -/
@[scoped trop_unfold] def tier (z : Input) (n : ℕ) : z.G.R := z.G.res (Ej n)

@[scoped trop_trigger Scale.v]
theorem high_size (z : Input) [Regime z] : Ej 50 ≼ₐ[z.G.v] 1 := by
  trop only [Regime.high (z:=z)]

@[scoped trop_trigger HX.Obj.dim]
theorem tape_size (p : Job m) : RealSize compileScale p.V.dim := by
  have h : 0 < p.V.dim := by rtrop [p.ok.dim_visible,p.V.dim_nonneg]
  exact ⟨h,p.ok.dim_mod,p.ok.dim_visible⟩

@[scoped trop_trigger Request.target]
theorem target_size (p : Job m) (i) : RealSize compileScale (p.target i) :=
  ⟨p.ok.target_pos i,p.ok.target_mod i,p.ok.target_visible i⟩

@[scoped trop_trigger Request.rate]
theorem rate_size (p : Job m) (i) : payScale.Mod (p.rate i).val := p.ok.rate_mod i

@[scoped trop_trigger QGauge.lip]
theorem lip_size (m : Mill z) : (EjS 16).Mod m.lip.val ∧ Ej 14 ≤ m.lip.val := by
  rtrop [m.lip_eq,Regime.discount (z:=z), Regime.lip_bound (z:=z)]

@[scoped trop_trigger QGauge.δ]
theorem discount_size (m : Mill z) : payScale.Tiny m.δ.val ∧ 0 ≤ m.δ := by
  rtrop [m.δ_eq,Regime.discount (z:=z)]

attribute [scoped trop_trigger HX.Obj.Sub.dim] HX.Obj.Sub.dim_nonneg HX.Obj.Sub.dim_le
attribute [scoped trop_trigger charge] charge_nonneg

/-- Positions of a menu. -/
abbrev Page := HFin (EjN 19)

instance : Nonempty Page := by
  have : 0 < EjN 19 := by exact_mod_cast (show (0 : ℝˢ) < EjN 19 by rtrop)
  unfold Page
  standardize with this
  exact ⟨⟨0,this⟩⟩

instance : z.G.Small Page := Scale.small_hFin (by rtrop)

omit [Regime z] in
theorem page_tier : z.G.res (hcard Page) = tier z 19 := by
  rw [Page,hcard_hFin]
  rfl
