module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Gallery
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Visible
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Leg
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.PanelBook
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Certify

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

section Saw
/-! Carrying visible values through the Bench diagram. -/

open FIN CMP Studio
open scoped NNReal

open Layer Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

namespace Yard
variable (Y : Yard A p I) (e : Edge Y.J)

structure Neat : Prop where
  nn : 0 ≤ Y.b.ribbon K e
  cp : HasCompactSupport (Y.b.ribbon K e)

abbrev splint (r : Y.Neat e) : Splint K :=
  ⟨e.x,e.y,fun h => e.ne (Subtype.ext h),_,r.nn,r.cp⟩

def node (x : ℕ) (l : Layer) : Node K A.E.R :=
  ⟨Y.warp x l, Y.b.rim K e, x⟩

abbrev SeamSec (n x l d) :=
  ((Y.node e x l).Γ d).X n

abbrev travel (d u : Holes) (n) :=
  (Y.tier.move e.x e.y (Y.b.ribbon K e) Y.b.B Y.b.C Y.b.C Y.b.C
    (fare K e.x e.y d u)).op n

end Yard

namespace Gallery

variable {Y : Yard A p I} {T : Tablet K A.E.R} (g : Gallery Y T)

variable {e : Edge Y.J} (r : Y.Neat e) (n : ℕ)

/-- Price authenticated. -/
def Onward (d u : Holes) : Prop :=
  ∀ σ, (g.L e.y wood n).Cross (g.S.sp n) (g.L e.x crown n)
    (s := Y.splint e r) (Y.travel e d u n)
    ((Y.splint e r).hue (g.P n) σ) (g.Z n σ)

def Saw (x : ↥Y.J) (l) (d)
    (u : Slice (Y.splint e r))
    (z : Y.SeamSec e n x l d) (v : I → T.M n) : Prop :=
  (g.L x l n).Visible (g.B.paper n) (g.S.sp n) (d := -drip K x d) u z v

theorem legs (D : ℝ≥0) (stock : g.Stock) {w : VPlace} (hne : w ≠ arch)
    (x : ↥Y.J) (hx : x = e.x ∨ x = e.y) (l d) :
    ∀ᶠ z in atTop,
      Conveys (g.Saw r n x l d (Y.splint e r).full)
        (seamLeg (T.j n) (g.veneer n) (Y.r D) w z e x l d) := by
  have plan := stock.planed x l
  obtain ⟨t,c⟩ := plan.canopy n
  have hit : (Y.splint e r).touches x :=
    hx.imp (congrArg Subtype.val) (congrArg Subtype.val)
  have hd (i) (h : ¬(Y.splint e r).touches i) :
      port K x d i = 0 := by
    have ne : x.val ≠ i := by rintro rfl; contradiction
    simp [port,ne]
  have z := (g.L x l n).legs (g.B.paper n) (g.S.sp n) (Y.splint e r)
    (plan.ok n) c hit hd (rect_port x d).symm hne
  rw [Reader.js] at z
  exact z

theorem left (D : ℝ≥0) (d x) :
    g.Saw r n e.x wood d (Y.splint e r).full
      (((Y.q D).leftX e d).Γ.f n x) (g.pen n e.x wood d x) := by
  have z := (g.L e.x wood n).ink_visible (g.B.paper n) (g.S.sp n) (Y.splint e r)
    (plain_port e.x d) x
  exact z
theorem right (D : ℝ≥0) (d x) :
    g.Saw r n e.y wood d (Y.splint e r).full
      (((Y.q D).rightX e d).Γ.f n x) (g.pen n e.y wood d x) := by
  have z := (g.L e.y wood n).ink_visible (g.B.paper n) (g.S.sp n) (Y.splint e r)
    (plain_port e.y d) x
  exact z

theorem zero [Stabilizers K] [SecondCountableTopology K] [HasContact K] (stock : g.Stock) (elite : (g.F.F n).Elite)
    (x l d) (v : (g.P n).G → I → T.M n) (z)
    (saw : ∀ σ, g.Saw r n x l d ((Y.splint e r).hue (g.P n) σ) z (v σ)) :
    z = 0 ↔ ∀ σ i, v σ i ∈ T.j n e.x e.y ((Y.b.ribbon K e).piece (g.P n) σ) := by
  have plan := stock.planed x l
  have q := (g.L x l n).detect (g.B.paper n) (g.S.sp n)
    (plan.ok n) (firm (Y.splint e r) (plan.canopy n).choose_spec)
    elite (plain_port x d) z (g.P n) v saw
  rw [Reader.js] at q
  exact q

namespace Saw

variable {g r n} {x : ↥Y.J} {l : Layer} {d : Holes}
  {u : Slice (Y.splint e r)} {v w : I → T.M n}

section
variable {a b : Y.SeamSec e n x l d}

theorem add (h : g.Saw r n x l d u a v) (k : g.Saw r n x l d u b w) :
    g.Saw r n x l d u (a+b) (v+w) := by
  unfold Saw at h k
  exact h.add k

theorem sub (h : g.Saw r n x l d u a v) (k : g.Saw r n x l d u b w) :
    g.Saw r n x l d u (a-b) (v-w) := by
  unfold Saw at h k
  exact h.sub k

theorem slice (h : g.Saw r n x l d (Y.splint e r).full a v) (u) :
    g.Saw r n x l d u a v := by
  unfold Saw at h
  exact h.slice u

theorem up (h : g.Saw r n x l d u a v) {d'} (le : d' ≤ d) :
    g.Saw r n x l d' u (((Y.node e x l).up le).Γ.f n a) v := by
  unfold Saw at h
  have q := h.loosen ((Y.node e x l).anti le) (plain_port x d')
  exact q

end

theorem blank : g.Saw r n x l d u 0 0 := by
  change (g.L x l n).Visible (g.B.paper n) (g.S.sp n) (d := -drip K x d) u 0 0
  unfold Lens.Visible
  filter_upwards [(g.L x l n).ample (plain_port x d)] with a h
  refine ⟨h, fun i => ⟨0,map_zero _, ?_⟩⟩
  simp only [map_zero]

theorem brickWood {a} (h : g.Saw r n x brick d u a v) (stock : g.Stock) :
    g.Saw r n x wood d u
      (((Y.tier.raise x Y.b.a Y.b.C Y.b.C Y.b.C).op n |>.cut (Set.empty_subset _) |>.diag _).cycles 0 a)
      v := by
  unfold Saw at h
  have q := h.mirror (plain_port _ _) (stock.mirror x .restore n)
  exact q

theorem enter (D : ℝ≥0) {a} (h : g.Saw r n e.x wood d u a v) (stock : g.Stock) :
    g.Saw r n e.x crown d u (((Y.q D).enter e d).Γ.f n a) v := by
  unfold Saw at h
  have q' := h.mirror (plain_port _ _) (stock.mirror e.x .climb n)
  exact q'

theorem travel (D : ℝ≥0) {σ a}
    (h : g.Saw r n e.y wood d ((Y.splint e r).hue (g.P n) σ) a v)
    {d'} (c : g.Onward r n d d') :
    g.Saw r n e.x crown d' ((Y.splint e r).hue (g.P n) σ)
      (((Y.q D).travel e d d').Γ.f n a) (apply (g.Z n σ) v) := by
  unfold Saw at h
  have q' := h.cross (c σ) (fare_le e.x e.y d d') (plain_port _ _)
  exact q'

end Saw

end Gallery

end Saw

section Gap
/-! Verification of edge-leg equation. -/

open FIN CMP Studio
open scoped NNReal

open Layer Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

namespace Gallery

variable {Y : Yard A p I} {T : Tablet K A.E.R} (g : Gallery Y T)

variable (D : ℝ≥0) (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t') (n : ℕ)

structure Crossed (r : ∀ e, Y.Neat e) : Prop where
  hot (e) : g.Onward (r e) n ((Y.r D).hot t) ((Y.r D).hot t')
  wide (e) : g.Onward (r e) n ((Y.r D).wide w t) ((Y.r D).wide w t')

abbrev entry (x : ↥Y.J) := g.pen n x wood ((Y.r D).wide w t)

/-- Wood equations on sections, with and without legs. -/
def StampLaw (s : ℝ) : Prop :=
  ∀ e x y,
  (Passes (Y.q D) w t t' le n e x y ↔
    Test (T.j n) (g.veneer n) (Y.r D) w t t' s e (g.entry D w t n e.x x) (g.entry D w t n e.y y)) ∧
  (Even (Y.q D) w t t' le n e x y ↔
    Strict (T.j n) (g.veneer n) (Y.r D) w t' s e (g.entry D w t n e.x x) (g.entry D w t n e.y y))

section
variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
variable (r : ∀ e, Y.Neat e)
  (stock : g.Stock) (elite : (g.F.F n).Elite) (cross : g.Crossed D w t t' n r)

include stock elite cross

private theorem gap (e : Edge Y.J)
    (x : Y.Section n e.x.val wood ((Y.r D).wide w t))
    (y : Y.Section n e.y.val wood ((Y.r D).wide w t)) {a b c u v j}
    (ha : g.Saw (r e) n e.x brick ((Y.r D).hot t') (Y.splint e (r e)).full a u)
    (hb : g.Saw (r e) n e.y brick ((Y.r D).hot t) (Y.splint e (r e)).full b v)
    (hc : g.Saw (r e) n e.x crown ((Y.r D).stake w t') (Y.splint e (r e)).full c j) :

    Gap (Y.q D) w t t' le n e x y a b c ↔
    ∀ σ i, (apply (g.Z n σ) (g.pen n e.y wood ((Y.r D).wide w t) y) -
      g.pen n e.x wood ((Y.r D).wide w t) x -
      (u + apply (g.Z n σ) v + j)) i ∈ T.j n e.x e.y ((Y.b.ribbon K e).piece (g.P n) σ) := by
  have hx := (((g.left (r e) n D ((Y.r D).wide w t) x).up
    ((Y.r D).wide_anti le)).enter D stock)
  have hy := g.right (r e) n D ((Y.r D).wide w t) y
  have hot : (Y.r D).wide w t' ≤ (Y.r D).hot t' := (Y.r D).wide_le_hot
  have ha' := ((ha.brickWood stock).enter D stock).up hot
  have hc' := hc.up ((Y.r D).wide_le_stake)
  have z := g.zero (r e) n stock elite e.x crown ((Y.r D).wide w t') _ _
    (fun σ => ((hy.slice ((Y.splint e (r e)).hue _ σ)).travel D (cross.wide e)).sub
      (hx.slice _) |>.sub (((ha'.slice _).add
        ((((hb.brickWood stock).slice _).travel D (cross.hot e)).up hot)).add (hc'.slice _)))
  have z' := sub_eq_zero.symm.trans z
  exact z'

theorem law (hne : w ≠ arch) : ∀ᶠ s in atTop, g.StampLaw D w t t' le n s := by
  apply eventually_all.mpr
  intro e
  filter_upwards [
    g.legs (r e) n D stock hne e.x (.inl rfl) brick ((Y.r D).hot t'),
    g.legs (r e) n D stock hne e.y (.inr rfl) brick ((Y.r D).hot t),
    g.legs (r e) n D stock hne e.x (.inl rfl) crown ((Y.r D).stake w t')
  ] with z A B C x y
  refine ⟨?_,?_⟩
  swap
  · have q {c j} (hj : g.Saw (r e) n e.x crown ((Y.r D).stake w t') (Y.splint e (r e)).full c j) :=
      g.gap D w t t' le n r stock elite cross e x y Saw.blank Saw.blank hj
    have van (σ) : apply (g.Z n σ) (0 : I → T.M n) = 0 := by
      funext i
      simp [apply]
    simp only [van, zero_add] at q
    constructor
    · rintro ⟨c,h⟩
      obtain ⟨j,jc,hj⟩ := C.forward c
      exact ⟨_,jc,(q hj).mp h⟩
    · rintro ⟨j,jc,h⟩
      obtain ⟨c,hj⟩ := C.back j jc
      exact ⟨_,(q hj).mpr h⟩
  constructor
  · rintro ⟨a,b,c,h⟩
    obtain ⟨u,ua,hu⟩ := A.forward a
    obtain ⟨v,vb,hv⟩ := B.forward b
    obtain ⟨j,jc,hj⟩ := C.forward c
    have q := (g.gap D w t t' le n r stock elite cross e x y hu hv hj).mp h
    exact ⟨u,v,j,ua,vb,jc,q⟩
  · rintro ⟨u,v,j,ua,vb,jc,h⟩
    obtain ⟨a,hu⟩ := A.back u ua
    obtain ⟨b,hv⟩ := B.back v vb
    obtain ⟨c,hj⟩ := C.back j jc
    have q := (g.gap D w t t' le n r stock elite cross e x y hu hv hj).mpr h
    exact ⟨a,b,c,q⟩

end

theorem trace (stock : g.Stock)
    (law : ∀ᶠ s in atTop, g.StampLaw D w t t' le n s) :
    g.Trace D w t t' le n := by
  filter_upwards [law] with s a e x y
  rw [← stock.pen_step n e.x _ Step.restore x,
    ← stock.pen_step n e.y _ Step.restore y]
  have q := witness (Y.q D) w t t' le n e x y
  have r := q.trans (a e _ _).1
  exact r

end Gallery

end Gap

end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
