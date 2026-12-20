module
public import OAI.NumberTheory.EllipticRank.Flux.Potential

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

open HX.Obj
namespace Menu
variable (d : Menu p) {a b : p.Seat}

/-- Cross-tilt splice inequality: gain includes tilt gap times mass moved. -/
theorem cross (t s : z.G.R) {f : a.X ⟶ₕ b.X} (h : Moves a b f)
    (x : a.X.Sector) (y : b.X.Sector) :
    d.pot t a x + d.pot s b y + (t-s)*(x.image f).totalLeak y ≤
      d.pot t a (x ⊓ y.preimage f) + d.pot s b (x.image f ⊔ y) := by
  rw [Sector.totalLeak_sup,d.pot_change s b y t,d.pot_change s b _ t]
  linarith [d.pot_splice t h x y]

theorem cross_lattice (t s : z.G.R) (x y : a.X.Sector) :
    d.pot t a x + d.pot s a y + (t-s)*x.totalLeak y ≤
      d.pot t a (x ⊓ y) + d.pot s a (x ⊔ y) := by
  rw [Sector.totalLeak_sup,d.pot_change s a y t,d.pot_change s a _ t]
  linarith [d.pot_supermod t a x y]

namespace Peak
variable {d} {t s : z.G.R} {x y : a.X.Sector}

theorem adjust (hx : d.Peak t a x) (hy : d.Peak s a y) (st : s ≤ t) :
    d.Peak s a (x ⊔ y) := by
  apply hy.transfer
  xrtrop only [hx (x ⊓ y),d.cross_lattice t s x y,st]

/-- For visible tilt gap, high-tilt peak maps into low-tilt peak
  through fee scale. -/
theorem crossLeak {f : a.X ⟶ₕ b.X} {y : b.X.Sector} (hx : d.Peak t a x) (hy : d.Peak s b y)
    (h : Moves a b f) (st : s < t) (gap : ¬ feeScale.Tiny (t-s).val) :
    feeScale.Tiny ((x.image f).totalLeak y).val := by
  xrtrop only [d.cross t s h x y, hx (x ⊓ y.preimage f), hy (x.image f ⊔ y), st, gap]

theorem drop (hx : d.Peak t a x) (hy : d.Peak s a y)
    (st : s < t) (gap : ¬ feeScale.Tiny (t-s).val) :
    feeScale.Tiny (x.totalLeak y).val := by
  xrtrop only [d.cross_lattice t s x y, hx (x ⊓ y), hy (x ⊔ y), st, gap]

end Peak

/-- Safety of contenders at nonnegative tilt. -/
theorem safe_of_pot {t : z.G.R} {x : a.X.Sector} (ha : a.Rated) (ht : 0 ≤ t)
    (h : payScale.Mod (min (d.pot t a x) 0).val) :
    a.Safe x.lo ∧ a.Safe x.hi := by
  rw [d.safe_iff,d.safe_iff]
  rw [d.pot_change t a x 0,pot_zero] at h
  xrtrop only [ha.D_upper d x.hi, Sub.dim_mono x.le, ht,h]

/-- Top is optimal through fee scale at zero (contenders safe,
  so D nearly monotone). -/
theorem peak_zero (ha : a.Rated) : d.Peak 0 a ⊤ := by
  intro x
  rw [pot_zero_top]
  by_cases h : 0 ≤ d.pot 0 a x
  · have s := d.safe_of_pot ha le_rfl (x := x) (t := 0) (by xrtrop)
    xrtrop only [d.pot_zero_le a x, ha.D_mono d s.2 a.safe_top le_top]
  xrtrop only [h,ha.D_floor d]

namespace Peak
variable {d} {t : z.G.R} {x y : a.X.Sector}

theorem mass_tilt (hx : d.Peak t a x) (ha : a.Rated) :
    (t*x.mass).val ≤ₐ[feeScale.v] (a.X.dim/1000).val := by
  have h := d.peak_zero ha x
  rw [pot_zero_top] at h
  xrtrop only [h,hx.nonneg,d.pot_change t a x 0,ha.D_cap d]

/-- Monotonicity of the left score at peaks via the ordered-pair comparison. -/
theorem left_mono (hy : d.Peak t a y) (le : x ≤ y) :
    (d.left t a x.lo).val ≤ₐ[feeScale.v] (d.left t a y.lo).val := by
  have h := hy ⟨_,_,le.1.trans y.le⟩
  simp only [pot] at h
  xrtrop
