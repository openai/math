module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Shutter

/-!
# Palette: support and aperture

A small scalar API for the coat prescription in `Paint`.
With a qualitative shape property of the depth profile it yields
all the aperture implications (including canvas full at switch witnesses, given shine).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KSolve
open Ultra ZoomCalc DSL Geod
open scoped Matrix

variable [Zoom]

/-! ### Switch algebra -/

namespace Kit

/-- Using the standard kit. -/
def Pastel (k : Kit K) : Prop := k = pen

namespace Pastel

variable {k : Kit K} (h : k.Pastel) {a b x : K}
include h

theorem eq : k = pen := h

theorem rise (a b x) : k.rise a b x ∈ Set.Icc 0 1 := by
  rw [h.eq]; exact rise_tint ..

theorem up (ab : a < b) : Monotone (k.rise a b) := by
  rw [h.eq]; exact rise_mono ab

theorem down (ab : a < b) : Antitone (k.rise b a) := by
  intro x y e
  rw [h.eq]
  exact K.smoothTransition.monotone (by ksolve [e, ab])

theorem up_zero (ab : a < b) (hx : x ≤ a) : k.rise a b x = 0 := by
  rw [h.eq]
  exact not_ne_iff.mp (fun u => hx.not_gt (rise_support ab u))

theorem up_one (ab : a < b) (hx : b ≤ x) : k.rise a b x = 1 := by
  rw [h.eq]; exact rise_one ab hx

theorem up_support (ab : a < b) (hx : k.rise a b x ≠ 0) : a < x :=
  lt_of_not_ge fun e => hx (h.up_zero ab e)

theorem down_one (ab : a < b) (hx : x ≤ a) : k.rise b a x = 1 := by
  rw [h.eq]; exact fall_one ab hx

theorem band_abs (ha : 0 ≤ a) (ab : a < b) (x) :
    k.band a b x = k.rise b a |x| := by
  rw [Kit.band]
  rcases le_total 0 x with e|e
  · rw [h.down_one ab (show -x ≤ a by ksolve [e, ha]), mul_one, abs_of_nonneg e]
  · rw [h.down_one ab (show x ≤ a by ksolve [e, ha]), one_mul, abs_of_nonpos e]

theorem band (a b x) : k.band a b x ∈ Set.Icc 0 1 := by
  rw [h.eq]; exact band_tint ..

theorem band_support (ab : a < b) (hx : k.band a b x ≠ 0) : |x| < b := by
  rw [h.eq] at hx
  exact Rim.band_support ab hx

theorem band_one (ab : a < b) (hx : |x| ≤ a) : k.band a b x = 1 := by
  rw [h.band_abs (by ksolve [hx]) ab, h.down_one ab hx]

end Pastel
end Kit

/-! ### Rectangles and guards -/

namespace Pane

/-- Minimal pane data for support and guards. -/
structure Pastel (p : Pane K) : Prop where
  kit : p.k.Pastel
  L : 0 < p.m.L

namespace Pastel
variable {p : Pane K} (h : p.Pastel) {a : Coord K}
include h

theorem stretch (a) {t} (e : t ∈ Set.uIcc 0 a.2) :
    p.ink a ≤ p.ink (a.1, t) := by
  have f : |t| ≤ |a.2| := by
    rcases Set.mem_uIcc.mp e with ⟨u, v⟩|⟨u, v⟩ <;> ksolve [u, v]
  have ab : (8.3 : K) < 8.5 := by ksolve []
  unfold Pane.ink Pane.rect
  apply mul_le_mul_of_nonneg_left _ (h.kit.band ..).1
  rw [h.kit.band_abs (by ksolve []) ab, h.kit.band_abs (by ksolve []) ab]
  exact h.kit.down ab (show |t / p.m.L| ≤ |a.2 / p.m.L| by ksolve [h.L, f])

theorem hinge (a) : p.hinge a ∈ Set.Icc 0 1 :=
  h.kit.rise ..

theorem hinge_mono (l) : Monotone (fun t => p.hinge (l, t)) := by
  intro x y xy
  simp only [Pane.hinge, σ]
  exact h.kit.up (by ksolve []) (by ksolve [xy, h.L])

theorem plus (a) : p.plus a ∈ Set.Icc 0 1 :=
  h.kit.rise ..

theorem plus_mono (l) : Antitone (fun t => p.plus (l, t)) := by
  intro x y xy
  simp only [Pane.plus, σ]
  exact h.kit.down (by ksolve []) (by ksolve [xy, h.L])

theorem minus (a) : p.minus a ∈ Set.Icc 0 1 :=
  h.kit.rise ..

theorem minus_mono (l) : Monotone (fun t => p.minus (l, t)) := by
  intro x y xy
  simp only [Pane.minus, σ]
  exact h.kit.down (by ksolve []) (by ksolve [xy, h.L])

theorem guard_plus (e : p.hinge a ≠ 1) : p.plus a = 1 := by
  have f : p.σ a / p.m.L < 1 :=
    lt_of_not_ge fun v => e (h.kit.up_one (by ksolve []) v)
  exact h.kit.down_one (by ksolve []) f.le

theorem guard_minus (e : p.hinge a ≠ 0) : p.minus a = 1 := by
  have f : -1 < p.σ a / p.m.L :=
    h.kit.up_support (by ksolve []) e
  exact h.kit.down_one (by ksolve []) (by ksolve [f])

end Pastel
end Pane

/-! ### Coats -/

namespace Piece
variable {p : Piece K}

/-- Piece with small height (purely algebraic hypothesis). -/
structure Pastel (p : Piece K) : Prop extends pane : Pane.Pastel p.toPane where
  h_le : p.h ≤ 1.1
  gap : 0 < p.gap

/-- The label support of a coat. -/
structure Lower (p : Piece K) (m r : K) (l : Launch K) : Prop where
  M : m < p.M l
  U : r < p.U (p.M l)

/-- Support of a coat. -/
structure Touch (p : Piece K) (m r y : K) (a : Coord K)
    : Prop extends Lower p m r a.1 where
  time : |p.σ a| < 3
  ratio : y < p.ratio (p.pos a)

/-- The aggregate label support. -/
abbrev Root (p : Piece K) := p.Lower 0.0003 (-8)

/-- The aggregate coat support. -/
abbrev Hit (p : Piece K) := p.Touch 0.0003 (-8) 0.37

variable {l : Launch K} {a : Coord K}
variable {m n r s y z : K}

theorem Lower.root (e : p.Lower m r l) (hm : 0.0003 ≤ m) (hr : -8 ≤ r) : p.Root l :=
  ⟨hm.trans_lt e.M, hr.trans_lt e.U⟩

theorem Touch.hit (e : p.Touch m r y a) (hm : 0.0003 ≤ m) (hr : -8 ≤ r) (hy : 0.37 ≤ y) :
    p.Hit a :=
  ⟨e.toLower.root hm hr, e.time, hy.trans_lt e.ratio⟩

namespace Pastel
variable (h : p.Pastel)
include h

theorem upper (e : p.Root l) : p.M l < p.h - 42 * p.gap := by
  have f := e.U
  rw [Piece.U] at f
  ksolve [h.gap, f]

theorem depth (e : p.Root l) : |p.M l| < 1.1 := by
  ksolve [e.M, h.upper e, h.gap, h.h_le]

theorem base (m n r s l) : p.base m n r s l ∈ Set.Icc 0 1 :=
  Tint.mul (h.kit.rise ..) (h.kit.rise ..)

theorem coat (m n r s y z a) : p.coat m n r s y z a ∈ Set.Icc 0 1 :=
  Tint.mul (Tint.mul (h.base ..) (h.kit.band ..)) (h.kit.rise ..)

theorem base_support (mn : m < n) (rs : r < s) (e : p.base m n r s l ≠ 0) :
    p.Lower m r l := by
  simp only [Piece.base] at e
  exact ⟨h.kit.up_support mn (left_ne_zero_of_mul e),
    h.kit.up_support rs (right_ne_zero_of_mul e)⟩

theorem coat_support (mn : m < n) (rs : r < s) (yz : y < z)
    (e : p.coat m n r s y z a ≠ 0) : p.Touch m r y a := by
  rw [Piece.coat] at e
  rcases mul_ne_zero_iff.mp e with ⟨e, f⟩
  rcases mul_ne_zero_iff.mp e with ⟨b, t⟩
  exact ⟨h.base_support mn rs b, h.kit.band_support (by ksolve []) t, h.kit.up_support yz f⟩

theorem base_one (mn : m < n) (rs : r < s)
    (hM : n ≤ p.M l) (hU : s ≤ p.U (p.M l)) : p.base m n r s l = 1 := by
  simp only [Piece.base, h.kit.up_one mn hM, h.kit.up_one rs hU, one_mul]

theorem coat_one (mn : m < n) (rs : r < s) (yz : y < z)
    (hM : n ≤ p.M a.1) (hU : s ≤ p.U (p.M a.1))
    (ht : |p.σ a| ≤ 2) (hv : z ≤ p.ratio (p.pos a)) :
    p.coat m n r s y z a = 1 := by
  rw [Piece.coat, h.base_one mn rs hM hU, h.kit.up_one yz hv, h.kit.band_one _ ht] <;> ksolve []

theorem canvas (a) : p.canvas a ∈ Set.Icc 0 1 :=
  h.coat ..

theorem canvas_support (e : p.canvas a ≠ 0) : p.Touch 0.0007 (-4) 0.405 a :=
  h.coat_support (by ksolve []) (by ksolve []) (by ksolve []) e

theorem canvas_hit (e : p.canvas a ≠ 0) : p.Hit a :=
  (h.canvas_support e).hit (by ksolve []) (by ksolve []) (by ksolve [])

theorem canvas_one (hM : 0.0009 ≤ p.M a.1) (hU : -3 ≤ p.U (p.M a.1))
    (ht : |p.σ a| ≤ 2) (hv : 0.415 ≤ p.ratio (p.pos a)) :
    p.canvas a = 1 :=
  h.coat_one (by ksolve []) (by ksolve []) (by ksolve []) hM hU ht hv

theorem light (a) : p.light a ∈ Set.Icc 0 1 :=
  h.coat ..

theorem light_support (e : p.light a ≠ 0) : p.Touch 0.0005 (-6) 0.39 a :=
  h.coat_support (by ksolve []) (by ksolve []) (by ksolve []) e

theorem light_hit (e : p.light a ≠ 0) : p.Hit a :=
  (h.light_support e).hit (by ksolve []) (by ksolve []) (by ksolve [])

theorem light_one (hM : 0.0006 ≤ p.M a.1) (hU : -5 ≤ p.U (p.M a.1))
    (ht : |p.σ a| ≤ 2) (hv : 0.4 ≤ p.ratio (p.pos a)) :
    p.light a = 1 :=
  h.coat_one (by ksolve []) (by ksolve []) (by ksolve []) hM hU ht hv

theorem haze (a) : p.haze a ∈ Set.Icc 0 1 :=
  h.coat ..

theorem haze_support (e : p.haze a ≠ 0) : p.Touch 0.0003 (-8) 0.37 a :=
  h.coat_support (by ksolve []) (by ksolve []) (by ksolve []) e

theorem haze_hit (e : p.haze a ≠ 0) : p.Hit a :=
  h.haze_support e

theorem haze_one (hM : 0.0004 ≤ p.M a.1) (hU : -7 ≤ p.U (p.M a.1))
    (ht : |p.σ a| ≤ 2) (hv : 0.38 ≤ p.ratio (p.pos a)) :
    p.haze a = 1 :=
  h.coat_one (by ksolve []) (by ksolve []) (by ksolve []) hM hU ht hv

theorem shine (l) : p.shine l ∈ Set.Icc 0 1 :=
  h.base ..

theorem shine_support (e : p.shine l ≠ 0) : p.Lower 0.001 (-2) l :=
  h.base_support (by ksolve []) (by ksolve []) e

theorem shine_root (e : p.shine l ≠ 0) : p.Root l :=
  (h.shine_support e).root (by ksolve []) (by ksolve [])

theorem shine_one (hM : 0.002 ≤ p.M l) (hU : -1 ≤ p.U (p.M l)) :
    p.shine l = 1 :=
  h.base_one (by ksolve []) (by ksolve []) hM hU

end Pastel

/-! ### The aperture from a depth-profile criterion -/

/-- The ratio as seen along a ray. -/
def water (p : Piece K) (a : Coord K) : K :=
  p.ratio (p.pos a)

/-- A sufficient qualitative shape of the depth, relative to the piece's
tide: a high central core (through `±.01`) with decreasing shoulders.
We will derive it from quantitative control of the shot through
`±3` and the evaluation of `level` there in pocket coordinates. -/
structure Profile (p : Piece K) : Prop extends Pastel p where
  small : p.m.L ≤ 0.01
  tail {a : Coord K} : p.Hit a → |p.σ a| ≤ 2
  core {a : Coord K} : p.Root a.1 → |p.σ a| ≤ 0.01 → 1 ≤ p.water a
  left {l : Launch K} {t v} : p.Root l → -2 ≤ p.σ (l, t) → t ≤ v → p.σ (l, v) ≤ -0.01 →
    p.water (l, t) ≤ p.water (l, v)
  right {l : Launch K} {t v} : p.Root l → 0.01 ≤ p.σ (l, t) → t ≤ v → p.σ (l, v) ≤ 2 →
    p.water (l, v) ≤ p.water (l, t)

namespace Profile
variable (h : p.Profile)
include h

theorem light_of_canvas (e : p.canvas a ≠ 0) : p.light a = 1 :=
  let f := h.canvas_support e
  h.light_one (by ksolve [f.M]) (by ksolve [f.U]) (h.tail (h.canvas_hit e))
    (by ksolve [f.ratio])

theorem haze_of_light (e : p.light a ≠ 0) : p.haze a = 1 :=
  let f := h.light_support e
  h.haze_one (by ksolve [f.M]) (by ksolve [f.U]) (h.tail (h.light_hit e)) (by ksolve [f.ratio])

theorem canvas_core (e : p.shine a.1 ≠ 0) (c : |p.σ a| ≤ 0.01) :
    p.canvas a = 1 :=
  let f := h.shine_support e
  h.canvas_one (by ksolve [f.M]) (by ksolve [f.U]) (by ksolve [c])
    (le_trans (by ksolve []) (h.core (h.shine_root e) c))

theorem switch (e : p.shine l ≠ 0) :
    ∃ s t, p.canvas (l, s) = 1 ∧ p.canvas (l, t) = 1 ∧ p.hinge (l, s) = 0 ∧ p.hinge (l, t) = 1 := by
  refine ⟨-p.m.L^2, p.m.L^2, h.canvas_core e ?_, h.canvas_core e ?_, h.kit.up_zero (by ksolve []) ?_,
    h.kit.up_one (by ksolve []) ?_⟩ <;>
    simp only [Pane.σ] <;> ksolve [h.L, h.small]

/-- Quasiconcavity of the mask on each ray. -/
theorem between
    (cut : ∀ {a : Coord K}, p.coat m n r s y z a ≠ 0 → p.Hit a)
    (yz : y < z) (hz : z ≤ 1)
    (l) {u t v : K} (ut : u ≤ t) (tv : t ≤ v) :
    min (p.coat m n r s y z (l, u)) (p.coat m n r s y z (l, v)) ≤ p.coat m n r s y z (l, t) := by
  rw [min_le_iff]
  have q := (h.coat m n r s y z (l, t)).1
  by_cases eu : p.coat m n r s y z (l, u) = 0
  · exact .inl (eu.trans_le q)
  by_cases ev : p.coat m n r s y z (l, v) = 0
  · exact .inr (ev.trans_le q)
  have root : p.Root l := (cut eu).toLower
  have cu := h.tail (cut eu)
  have cv := h.tail (cut ev)
  have ct : |p.σ (l, t)| ≤ 2 := by
    simp only [Pane.σ] at cu cv ⊢
    ksolve [cu, cv, ut, tv, h.L]
  have cmp (x : K) (cx : |p.σ (l, x)| ≤ 2)
      (le : p.k.rise y z (p.water (l, x)) ≤ p.k.rise y z (p.water (l, t))) :
      p.coat m n r s y z (l, x) ≤ p.coat m n r s y z (l, t) := by
    have w : (2:K) < 3 := by ksolve []
    rw [Piece.coat, Piece.coat, h.kit.band_one w cx, h.kit.band_one w ct, mul_one]
    exact mul_le_mul_of_nonneg_left le (h.base ..).1
  rcases le_total (p.σ (l, t)) (-0.01) with ht | ht
  · exact .inl (cmp u cu (h.kit.up yz (h.left root (abs_le.mp cu).1 ut ht)))
  rcases le_total 0.01 (p.σ (l, t)) with ht' | ht'
  · exact .inr (cmp v cv (h.kit.up yz (h.right root ht' tv (abs_le.mp cv).2)))
  left
  apply cmp u cu
  rw [h.kit.up_one yz (hz.trans (h.core (a := (l, t)) root (abs_le.mpr ⟨ht, ht'⟩)))]
  exact (h.kit.rise ..).2

theorem canvas_between (l) {u t v : K} (ut : u ≤ t) (tv : t ≤ v) :
    min (p.canvas (l, u)) (p.canvas (l, v)) ≤ p.canvas (l, t) :=
  h.between (fun e => h.canvas_hit e) (by ksolve []) (by ksolve []) l ut tv

theorem light_between (l) {u t v : K} (ut : u ≤ t) (tv : t ≤ v) :
    min (p.light (l, u)) (p.light (l, v)) ≤ p.light (l, t) :=
  h.between (fun e => h.light_hit e) (by ksolve []) (by ksolve []) l ut tv

end Profile
end Piece

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
