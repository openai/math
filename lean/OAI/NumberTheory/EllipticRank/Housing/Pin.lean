module

public import OAI.NumberTheory.EllipticRank.Housing.Brick

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

open OAI.NumberTheory.EllipticRank.Wind Set

/-- Fuel travel profile for tag localization. -/
structure Ride (e : Env) (q : Momentum e.d) (a : Tags) (T : ℝ) : Prop where
  nonneg : 0 ≤ T
  low : 0 ≤ q none
  high : q none ≤ T * e.eps * e.s^10
  tags (i) : |q (some (.inr i)) - T * a i| ≤ T * e.eps * e.s^9

/-- Travel lock criterion (use with a nontrivial active tag). -/
def Locked (e : Env) (a : Tags) (i : Tag) (T : ℝ) : Prop :=
  T ≤ 2 ∧ |T - 1| * |a i| ≤ e.eps / e.s

variable {e : Env} {p q r z : Momentum e.d} {a b : Tags} {i j : Tag}
variable {T U : ℝ} {x y : Cell e.d}

/-- Two cell endpoints, two fuel travels. -/
structure Bridge (e : Env) (x y : Cell e.d) (p q r z : Momentum e.d) : Prop where
  bounded (i : Tag) : |x.tag i| ≤ e.d
  left : CellCone e x p
  right : CellCone e y z
  add : p + q + r = z
  unit : z none = 1

theorem Bridge.swap (h : Bridge e x y p q r z) : Bridge e x y p r q z :=
  {h with add := by rw [add_right_comm, h.add]}

/-- Active marker detected on one leg only. -/
structure Mark (e : Env) (x y : Cell e.d) (a b : Tags) (i : Tag) : Prop where
  far : e.eps / e.s^3 ≤ |a i|
  shift : y.tag i - x.tag i = a i
  other : b i = 0

/-- Absolute displacement error estimate, at travel scale L. -/
private theorem drift (v : e.Valid) (h : Bridge e x y p q r z)
    (hq : Ride e q a T) (hr : Ride e r b U)
    (hm : Mark e x y a b i) {L : ℝ} (hl : 1 ≤ L) (ht : T ≤ L) (hu : U ≤ L) :
    |T - 1| * |a i| ≤ e.eps / e.s * L / 2 := by
  let k : Option (Axis e.d) := some (.inr i)
  have add (d) : p d + q d + r d = z d := congrFun h.add d
  have hv : p none ≤ 1 := by cash only [add none, h.unit, hq.low, hr.low]
  have hv' : |(p none - 1)*x.tag i| ≤ e.eps * L := by
    rw [show p none - 1 = -(q none + r none) by linarith [add none,h.unit]]
    housing v [hq.low, hq.high, hr.low, hr.high, h.bounded i,
      hl, ht, hu, hq.nonneg, hr.nonneg]
  have h₁ : |p k - p none * x.tag i| ≤ e.eps * L := by
    cash only [h.left.tags i, hv, hl, v.eps_pos]
  have h₂ : |q k - T * a i| ≤ e.eps * L := by
    housing v [hq.tags i, hq.nonneg, ht, hl]
  have h₃ : |r k| ≤ e.eps * L := by
    have hi := hr.tags i
    rw [hm.other, mul_zero, sub_zero] at hi
    housing v [hi, hr.nonneg, hu, hl]
  have h₄ : |z k - y.tag i| ≤ e.eps * L := by
    cash only [h.right.tags i, h.unit, hl, v.eps_pos]
  have h₅ : |(T - 1)*a i| ≤ 5 * e.eps * L := by
    rw [abs_le] at hv' h₁ h₂ h₃ h₄ ⊢
    constructor <;> linarith only [hv', h₁, h₂, h₃, h₄, hm.shift, add k]
  rw [← abs_mul]
  exact h₅.trans (by housing v [hl])

private theorem pin_big (v : e.Valid) (h : Bridge e x y p q r z)
    (hq : Ride e q a T) (hr : Ride e r b U)
    (hm : Mark e x y a b i) (hu : U ≤ T) :
    T ≤ 2 := by
  by_contra! ht
  have hab : T/2 ≤ |T-1| := by cash only [ht]
  have hd := drift v h hq hr hm (by linarith : 1 ≤ T) le_rfl hu
  housing v [hd,hm.far,ht,hab]

private theorem pin_little (v : e.Valid) (h : Bridge e x y p q r z)
    (hq : Ride e q a T) (hr : Ride e r b U)
    (hm : Mark e x y a b i) (ht : T ≤ 2) (hu : U ≤ 2) :
    Locked e a i T := by
  refine ⟨ht, ?_⟩
  have hd := drift v h hq hr hm one_le_two ht hu
  linarith

/-- Two-step travel lock via distinct active markers. -/
theorem pin_two (v : e.Valid) (h : Bridge e x y p q r z)
    (hq : Ride e q a T) (hr : Ride e r b U)
    (hm : Mark e x y a b i) (hn : Mark e x y b a j) :
    Locked e a i T ∧ Locked e b j U := by
  obtain ⟨ht,hu⟩ : T ≤ 2 ∧ U ≤ 2 := by
    rcases le_total U T with hu | ht
    · have ht := pin_big v h hq hr hm hu
      exact ⟨ht,hu.trans ht⟩
    · have hu := pin_big v h.swap hr hq hn ht
      exact ⟨ht.trans hu,hu⟩
  exact ⟨pin_little v h hq hr hm ht hu, pin_little v h.swap hr hq hn hu ht⟩

theorem pin_one (v : e.Valid) (hx : GoodCell e x)
    (hp : CellCone e x p) (hz : CellCone e y z) (ha : p + q = z) (hu : z none = 1)
    (hq : Ride e q a T)
    (hf : e.eps / e.s^3 ≤ |a i|) (hs : y.tag i - x.tag i = a i) :
    Locked e a i T := by
  have h : Bridge e x y p q 0 z := ⟨hx.tag_bdd, hp, hz, by simpa, hu⟩
  have hr : Ride e 0 0 0 := ⟨le_rfl, le_rfl, by simp, by simp⟩
  have hm : Mark e x y a 0 i := ⟨hf,hs,rfl⟩
  exact pin_little v h hq hr hm (pin_big v h hq hr hm hq.nonneg) zero_le_two

theorem Ride.small (hq : Ride e q a T) (v : e.Valid) (ht : T ≤ 2) :
    |q none| ≤ e.s ^ 9 * e.eps := by
  housing v [hq.high,hq.low,hq.nonneg,ht]

theorem Ride.end_height (hq : Ride e q a T) (v : e.Valid) (ht : T ≤ 2)
    (ha : (p + q) none = 1) :
    |p none - 1| ≤ e.eps := by
  have : p none - 1 = -q none := by
    rw [Pi.add_apply] at ha
    linarith
  housing v [this,hq.small v ht]

theorem Ride.end_height₂ (hq : Ride e q a T) (hr : Ride e r b U)
    (v : e.Valid) (ht : T ≤ 2) (hu : U ≤ 2) (ha : (p + q + r) none = 1) :
    |p none - 1| ≤ e.eps := by
  have : p none - 1 = -(q none + r none) := by
    simp at ha
    linarith
  rw [this]
  housing v [hq.small v ht,hr.small v hu]

theorem Ride.transfer (hq : Ride e q a T) (v : e.Valid) (ht : T ≤ 2)
    {c w : ℝ} (hw : 0 < w)
    (k : Option (Axis e.d))
    (err : |q k - q none * c| ≤ e.guard * w / 10)
    (hp : |p none - 1| ≤ e.eps) (hp' : |p k - p none * c| ≤ p none * ((1-e.guard)*w/2))
    (step : p + q = z ∨ z + q = p) :
    |z k - z none * c| < z none * (w/2) := by
  have pp : 1/2 ≤ p none := by
    have he : e.eps ≤ 1/2 := by housing v
    cash only [hp,he]
  have qs : |q none| ≤ e.guard/10 := by housing v [hq.small v ht]
  rcases step with he|he
  · rw [←he, Pi.add_apply, Pi.add_apply]
    cash only [pp,qs,err,hp',hw,v.guard_pos]
  · rw [show z = p-q by rw [←he, add_sub_cancel_right], Pi.sub_apply, Pi.sub_apply]
    cash only [pp,qs,err,hp',hw,v.guard_pos]

/-- Propagate a tag constraint across a move inactive there, in either direction. -/
theorem Ride.transferTag (hq : Ride e q a T) (v : e.Valid) (ht : T ≤ 2)
    (hp : |p none - 1| ≤ e.eps) (hc : CellCone e x p e.guard)
    (step : p + q = z ∨ z + q = p) (hi : a i = 0) (hb : |x.tag i| ≤ e.d) :
    |z (some (.inr i)) - z none * x.tag i| < z none * (e.eps/2) := by
  have htag := hq.tags i
  rw [hi,mul_zero,sub_zero] at htag
  exact hq.transfer v ht v.eps_pos _
    (by housing v [htag,hq.nonneg,ht,hq.small v ht,hb]) hp (hc.tags i) step

variable {B : Brick e.d}
theorem BrickCone.ride (hq : BrickCone e B q) (v : e.Valid) (hb : GoodBrick e B) :
    Ride e q B.shift (B.travel q) where
  nonneg := hq.travel_nonneg
  low := Sector.nonneg ((hb.cone v).mpr hq)
  high := (hq.vertical_hi v).trans (by housing v [hq.travel_nonneg])
  tags k := by housing v [hq.travel_nonneg, hq.tags k]

theorem GoodBrick.far_step (hb : GoodBrick e B) (v : e.Valid) :
    e.eps / e.s^3 ≤ |B.shift B.active| := by
  rw [hb.step]; housing v

/-- Brick pin. -/
def Pinned (e : Env) (B : Brick e.d) (q : Momentum e.d) : Prop :=
  Locked e B.shift B.active (B.travel q)

theorem Pinned.tight (h : Pinned e B q) (hb : GoodBrick e B) :
    |B.travel q - 1| ≤ e.eps / e.s := by simpa only [hb.step, mul_one] using h.2

theorem Pinned.vertical (h : Pinned e B q) (v : e.Valid) (hb : GoodBrick e B)
    (hq : BrickCone e B q) :
    q none ∈ Icc ((1-e.s^8)*e.delta) ((1+e.s^8)*e.delta) := by
  have hd : |q none - e.delta| ≤ e.s^8 * e.delta := by
    housing v [h.tight hb, h.1, hq.vertical, hq.travel_nonneg, (B.travel q - 1)*e.delta]
  constructor <;> cash only [hd]

theorem pin_step (v : e.Valid) (hx : GoodCell e x) (hb : GoodBrick e B)
    (hp : CellCone e x p) (hq : BrickCone e B q) (hz : CellCone e y (p + q))
    (hu : (p + q) none = 1) (hs : y.tag B.active - x.tag B.active = B.shift B.active) :
    Pinned e B q :=
  pin_one v hx hp hz rfl hu (hq.ride v hb) (hb.far_step v) hs

variable {S : Stock e.d} {G : S.Table} {H : ℝ}
variable {x₀ z₀ : S.slot} {y₀ : S.Y}

theorem Gate.tag (hg : Gate S G) (hf : Fits e S) (he : G z₀ x₀ y₀ ≠ 0) (i : Tag) :
    ((S.place z₀).withH H).tag i - ((S.place x₀).withH H).tag i = (S.brick y₀).shift i := by
  simp only [Cell.withH_tag]; split
  · subst i; simp [hf.shift_h]
  · exact hg.tags he i

theorem Fits.good (hf : Fits e S) (v : e.Valid) (hh : |H| ≤ 1) (x : S.slot) :
    GoodCell e ((S.place x).withH H) :=
  (hf.cells _).withH v hh

/-- Range estimate for the vertical contribution of fuel on any normalized
one-gate path. -/
theorem Gate.range (hg : Gate S G) (v : e.Valid) (hf : Fits e S) (hh : |H| ≤ 1)
    (he : G z₀ x₀ y₀ ≠ 0)
    (hp : p ∈ (cellSector e ((S.place x₀).withH H)).cone)
    (hq : q ∈ (brickSector e (S.brick y₀)).cone)
    (hz : p + q ∈ (cellSector e ((S.place z₀).withH H)).cone)
    (hu : (p + q) none = 1) :
    q none ∈ Icc ((1-e.s^8)*e.delta) ((1+e.s^8)*e.delta) := by
  have hx := hf.good v hh x₀
  have hb := hf.bricks y₀
  rw [hx.cone v] at hp
  rw [hb.cone v] at hq
  rw [(hf.good v hh z₀).cone v] at hz
  exact (pin_step v hx hb hp hq hz hu (hg.tag hf he _)).vertical v hb hq

end OAI.NumberTheory.EllipticRank.Housing
