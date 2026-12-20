module
public import OAI.NumberTheory.EllipticRank.Flux.Cap
public import OAI.NumberTheory.EllipticRank.HX.SectorOps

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

attribute [scoped trop_trigger Sector.mass] Sector.mass_nonneg Sector.mass_le
attribute [scoped trop_trigger Sector.totalLeak] Sector.totalLeak_nonneg

namespace Menu
variable (d : Menu p)

/-- Source reward at tilt t. -/
def left (t : z.G.R) (a : p.Seat) (U : a.X.Sub) : z.G.R :=
  d.B a U + (1-t)*U.dim

/-- Destination reward at tilt t. -/
def right (t : z.G.R) (a : p.Seat) (U : a.X.Sub) : z.G.R :=
  d.B a U + d.D a U + (-1-t)*U.dim

/-- Pair potential to maximize. -/
def pot (t : z.G.R) (a : p.Seat) (x : a.X.Sector) :=
  d.left t a x.lo + d.right t a x.hi

@[legal] theorem legal_left : Legal (@left z _ m p) := by unfold left; legal
@[legal] theorem legal_right : Legal (@right z _ m p) := by unfold right; legal
@[legal] theorem legal_pot : Legal (@pot z _ m p) := by unfold pot; legal

variable (t : z.G.R)

theorem score_left : Score (d.left t) := d.score_B.add (Score.dim_rate _)
theorem score_right : Score (d.right t) := (d.score_B.add d.score_D).add (Score.dim_rate _)

variable (a : p.Seat)

@[simp] theorem left_bot : d.left t a ⊥ = 0 := (d.score_left t).bot a
@[simp] theorem right_bot : d.right t a ⊥ = 0 := (d.score_right t).bot a
@[simp] theorem pot_bot : d.pot t a ⊥ = 0 := by simp [pot]
@[simp] theorem left_top : d.left t a ⊤ = (1-t)*a.X.dim := by simp [left]

theorem right_eq (U) :
    d.right t a U = d.left t a U + d.D a U - 2*U.dim := by
  unfold left right; ring

theorem pot_change (x) (s) :
    d.pot t a x = d.pot s a x - (t-s)*x.mass := by
  unfold pot left right Sector.mass; ring

theorem pot_zero (x) :
    d.pot 0 a x = d.B a x.lo + d.B a x.hi + d.D a x.hi - (x.hi.dim - x.lo.dim) := by
  unfold pot left right; ring

theorem pot_zero_le (x) : d.pot 0 a x ≤ d.D a x.hi := by
  rw [pot_zero]
  linarith [d.B_nonpos a x.lo, d.B_nonpos a x.hi, Sub.dim_mono x.le]

theorem pot_zero_top : d.pot 0 a ⊤ = d.D a ⊤ := by simp [pot_zero]

theorem pot_supermod (x y) :
    d.pot t a x + d.pot t a y ≤ d.pot t a (x ⊓ y) + d.pot t a (x ⊔ y) := by
  unfold pot
  rw [add_add_add_comm]
  conv => rhs; rw [add_add_add_comm]
  exact add_le_add ((d.score_left t).supermod ..) ((d.score_right t).supermod ..)

theorem pot_fragment (x : (a.pow I).X.Sector) :
    d.pot t (a.pow I) x ≤ Scale.sum fun i => d.pot t a (x.fragment i) := by
  unfold pot
  rw [Scale.sum_add]
  · exact add_le_add ((d.score_left t).fragment_bound ..) ((d.score_right t).fragment_bound ..)
  all_goals legal

theorem pot_pow (x : a.X.Sector) :
    d.pot t (a.pow I) (x.pow I) = z.G.res (hcard I) * d.pot t a x := by
  rw [pot,Sector.lo_pow,Sector.hi_pow,(d.score_left t).pow,(d.score_right t).pow,← mul_add]
  rfl

theorem pot_pack {u : I → p.Seat} {f : row u ⟶ₕ a.X} (h : Packing u a f)
    (x : ∀ i, (u i).X.Sector) (hx : Legal x := by legal) :
    d.pot t a ((Sector.pi x (by have hu : Legal u := h.legal; legal) hx).image f) =
      Scale.sum fun i => d.pot t (u i) (x i) := by
  have hu : Legal u := h.legal
  unfold pot
  simp only [Sector.lo_image,Sector.lo_pi,Sector.hi_image,Sector.hi_pi]
  rw [(d.score_left t).pack h (fun i => (x i).lo), (d.score_right t).pack h (fun i => (x i).hi),
    Scale.sum_add (by legal) (by legal)]

variable {a} {b : p.Seat} {f : a.X ⟶ₕ b.X}

theorem pot_splice (h : Moves a b f) (x y) :
    d.pot t a x + d.pot t b y ≤
      d.pot t a (x ⊓ y.preimage f) + d.pot t b (x.image f ⊔ y) := by
  unfold pot
  rw [add_add_add_comm]
  conv => rhs; rw [add_add_add_comm]
  exact add_le_add ((d.score_left t).splice h ..) ((d.score_right t).splice h ..)

/-- Maximizer through the pricing scale. -/
def Peak (d : Menu p) (t : z.G.R) (a : p.Seat) (x : a.X.Sector) : Prop :=
  ∀ y, (d.pot t a y).val ≤ₐ[feeScale.v] (d.pot t a x).val

namespace Peak
variable {d t} {x y : a.X.Sector}

theorem transfer (h : d.Peak t a x)
    (k : (d.pot t a x).val ≤ₐ[feeScale.v] (d.pot t a y).val) : d.Peak t a y :=
  fun w => by xrtrop only [h w,k]

theorem nonneg (h : d.Peak t a x) : 0 ≤ₐ[feeScale.v] (d.pot t a x).val := by
  have g := h ⊥
  rw [pot_bot] at g
  exact g

/-- Peak propagation through small powers: fragment bound on competitor,
 equality for product. -/
theorem pow [feeScale.Small I] (h : d.Peak t a x) :
    d.Peak t (a.pow I) (x.pow I) := by
  intro y
  rw [pot_pow, ← Scale.sum_const]
  have g := Scale.sum_nonpos_thru (show feeScale ≤ z.G by xrtrop)
    (fun i => d.pot t a (y.fragment i) - d.pot t a x) (by legal)
    (fun i => by xrtrop only [h (y.fragment i)])
  rw [Scale.sum_sub (by legal) (by legal)] at g
  xrtrop only [g,d.pot_fragment t a y]
