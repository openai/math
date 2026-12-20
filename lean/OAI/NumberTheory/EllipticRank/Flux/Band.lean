module
public import OAI.NumberTheory.EllipticRank.Flux.Peak
public import OAI.NumberTheory.RankCircuits.NSA.Step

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
variable (d : Menu p)

/-- Leakage below activation precision. -/
def Guarded (x : p.V.Sector) :=
  ∀ {f}, Moves p.base p.base f → activateScale.Tiny ((x.image f).totalLeak x).val

/-- Selected band. South and north both stable under moves (through activation scale).
North is a peak; the potential drop to south is through fee scale
at most mass difference times a small factor,
yet left score improvement from south to north (throughput) is significant. -/
structure Band (d : Menu p) where
  n : p.V.Sector
  s : p.V.Sector
  tilt : z.G.R
  le : s ≤ n
  peak : d.Peak tilt p.base n
  floor :
    (d.pot tilt p.base n - d.pot tilt p.base s).val ≤ₐ[feeScale.v]
      ((n.mass - s.mass) / tier z 6).val
  gain :
    (n.mass - s.mass)/8 + p.V.dim/(40*tier z 6) ≤
      d.left tilt p.base n.lo - d.left tilt p.base s.lo
  guarded_n : Guarded n
  guarded_s : Guarded s
  tint : 0 ≤ tilt ∧ tilt ≤ 1

/-- Boundary marker. -/
structure Anchored (t : z.G.R) (x : p.V.Sector) : Prop where
  peak : d.Peak t p.base x
  extend {y} : x ≤ y → d.Peak t p.base y → Guarded y

theorem anchor_zero : d.Anchored 0 ⊤ where
  peak := d.peak_zero p.base_rated
  extend h _ := by
    rw [top_le_iff.mp h]
    intro f _
    simp only [Sector.totalLeak_sup,sup_top_eq,sub_self]
    xrtrop

/-- To anchor a peak, it suffices to have a predecessor
  (lower tilt, visible gap) of essentially no greater mass. -/
theorem Peak.anchor {d : Menu p} {t u : z.G.R} {x y : p.V.Sector}
    (hx : d.Peak t p.base x) (hy : d.Peak u p.base y)
    (ut : u < t) (g : ¬ feeScale.Tiny (t-u).val)
    (tiny : y.mass.val ≤ₐ[activateScale.v] x.mass.val) :
    d.Anchored t x where
  peak := hx
  extend {r} h hr {_} m := by
    rename_i f
    have a := hr.drop hy ut g
    have b := hr.crossLeak hy m ut g
    xrtrop only [a,b,tiny,Sector.mass_mono h,y.totalLeak_flip r,
      (r.image f).totalLeak_triangle y r]

/-- Source reward adjusted so a drop certifies throughput (`select`). -/
def credit (t : z.G.R) (x : p.V.Sector) :=
  d.left t p.base x.lo + 2*t*p.V.dim - x.mass/8

@[legal] theorem legal_credit : Legal d.credit := by unfold credit; legal

theorem credit_zero : d.credit 0 ⊤ = 3/4*p.V.dim := by
  simp only [credit,Sector.lo_top,Sector.mass_top]
  rw [left_top]
  change (1-0)*p.V.dim + _ - _ = _
  ring

theorem credit_late {u : z.G.R} {s : p.V.Sector}
    (hs : d.Peak u p.base s) (lu : 1/10 ≤ u) (hu : u ≤ 1/5) :
    d.credit u s < d.credit 0 ⊤ := by
  rw [credit_zero,credit,left]
  have h := hs.mass_tilt p.base_rated
  change _ ≤ₐ[feeScale.v] (p.V.dim/1000).val at h
  have l : s.lo.dim ≤ s.mass := le_add_of_nonneg_right s.hi.dim_nonneg
  xrtrop

theorem left_change (t u) (s : p.V.Sub) :
    d.left t p.base s = d.left u p.base s + (u-t)*s.dim := by
  unfold left; ring

private theorem floor_aux {t u : z.G.R} {n s : p.V.Sector}
    (hs : d.Peak u p.base s) (le : s ≤ n) (gap : u-t ≤ 1/tier z 6) :
    (d.pot t p.base n - d.pot t p.base s).val ≤ₐ[feeScale.v]
      ((n.mass - s.mass) / tier z 6).val := by
  rw [d.pot_change t p.base n u, d.pot_change t p.base s u]
  xrtrop only [Sector.mass_mono le,gap,hs n]

/-- Given two anchors with a credit drop, build a band: later anchor as south,
  join as north (still guarded by earlier anchor's extension property). -/
theorem select {t u : z.G.R} {x s : p.V.Sector}
    (ax : d.Anchored t x) (ay : d.Anchored u s)
    (ht : 0 ≤ t ∧ t ≤ 1)
    (gap : 1/(20*tier z 6) ≤ u-t ∧ u-t ≤ 1/tier z 6)
    (c : d.credit u s < d.credit t x) :
    Nonempty d.Band := by
  have lt : t < u := by xrtrop
  have pk := ay.peak.adjust ax.peak lt.le
  refine ⟨⟨s ⊔ x, s, t, le_sup_left, pk,d.floor_aux ay.peak le_sup_left gap.2,
    ?_, ax.extend le_sup_right pk,ay.extend le_rfl ay.peak,ht⟩⟩
  have dr := ay.peak.drop ax.peak lt (by xrtrop)
  rw [Sector.totalLeak_sup] at dr
  have high : (x.mass-s.mass)/8 + p.V.dim/(20*tier z 6) ≤
      d.left t p.base x.lo - d.left t p.base s.lo := by
    unfold credit at c
    rw [d.left_change t u s.lo,show p.V.dim / (20*tier z 6) =
      1 / (20*tier z 6) * p.V.dim by ring]
    linarith only [c,mul_le_mul_of_nonneg_right gap.1 p.V.dim_nonneg,
      mul_le_mul_of_nonneg_left s.lo.dim_le (sub_nonneg.mpr lt.le)]
  have l := pk.left_mono le_sup_right
  xrtrop only [l,high,dr]

/-- Select an adjacent drop by telescoping. -/
theorem chain (t : ℕˢ → z.G.R) (x : ℕˢ → p.V.Sector)
    (a : ∀ j ≤ EjN 6, d.Anchored (t j) (x j)) (start : t 0 = 0 ∧ x 0 = ⊤)
    (bounds : ∀ j ≤ EjN 6, 0 ≤ t j ∧ t j ≤ 1/5)
    (step : ∀ j < EjN 6, 1/(20*tier z 6) ≤ t (j+1)-t j ∧ t (j+1)-t j ≤ 1/tier z 6)
    (late : 1/10 ≤ t (EjN 6))
    (lt_ : Legal t := by legal) (lx : Legal x := by legal) :
    Nonempty d.Band := by
  by_contra no
  apply (d.credit_late (a _ le_rfl).peak late (bounds _ le_rfl).2).not_ge
  rw [← start.1, ← start.2]
  apply Legal.ascend (f := fun j => d.credit (t j) (x j)) (by legal) (by xrtrop)
  intro j h
  obtain ⟨l,r⟩ := bounds j h.le
  exact le_of_not_gt (fun c => no (d.select (a _ h.le)
    (a (j+1) (by standardize with h; exact h)) ⟨l,r.trans (by norm_num)⟩ (step j h) c))
