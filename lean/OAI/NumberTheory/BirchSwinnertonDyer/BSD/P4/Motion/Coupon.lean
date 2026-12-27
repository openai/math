module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlayRes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Exhibit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpPush
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Listen


/-!
## Mobile dressed slots

A coupon presents a family of dressed projective representatives of a
plain-top concentrated slot at the plot scales of one geometry. This
yields a mobile seal; slot-operation equations are tested on this plot
itself (singleton window from the point of view of cell calculus).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P4.Motion
open _root_.CategoryTheory CategoryTheory P2 SharedCat
open scoped Entries

variable {C : Context} {d J : Type} [Fintype d] [LinearOrder d]

def cash (X : J → Dress C) : Sheets C J :=
  fun j => (X j).rawG (Glass.rat C.R)

abbrev res (X Y : J → Dress C) : cash X ⟶ cash Y :=
  fun j => (Glass.rat C.R).push.map ((X j).res (Y j))

variable (z : Plot C d J)

namespace Plot

abbrev trayAt (t : Tray d) (j : J) := z.tray (z.l.word j t.w) (z.l.cuts j t.ps)
abbrev boxAt (t : Tray d) (D : TT d) (j : J) := (z.trayAt t j).box (z.l.posn j D)

lemma singleton : Subsingleton z.W.α := inferInstanceAs (Subsingleton Unit)

end Plot

structure Coupon (X : J → Dress C) where
  t : Tray d
  D : TT d
  top : z.l.Top D
  voice : z.l.Voice t.w
  cuts : ∀ p ∈ t.ps, z.l.Notch p
  valid (j) : (X j).Valid
  subset (j) : (X j).support ⊆ z.W.range ()
  addr (j) : (z.boxAt t D j).addr () = (X j).cell

variable {z} {X Y : J → Dress C}
namespace Coupon
variable (x : Coupon z X) (y : Coupon z Y)

abbrev box := z.boxAt x.t x.D

lemma sound (j) : (x.box j).Sound :=
  (x.valid j).good.sound ⟨z.singleton, x.subset j⟩ (x.addr j)

lemma sees (j) : (x.box j).Sees () (X j) :=
  ⟨(x.sound j).blank, x.valid j, x.subset j, x.addr j⟩

lemma cap (j) : (x.box j).Captures (fun _ => X j) :=
  ⟨x.sound j, fun _ => x.sees j⟩

lemma capQ (j) : (x.box j).CapturesG (Glass.rat C.R) (fun _ => X j) :=
  (x.cap j).push _

lemma good : z.l.Good x.t x.D where
  voice := x.voice
  cuts := x.cuts
  reg j := (x.capQ j).sound.blank.regular
  top := x.top
  conc j := (x.capQ j).sound.conc

include x in
lemma over (j) : (cash X j).over z.R :=
  (x.capQ j).vp.over ()

def present : z.l.sec x.t x.D ≅ z.roll (cash X) x.over :=
  Pi.isoMk (fun j => ((x.capQ j).rep.change z.dest).iso)

def touch (p : Pen z) : Touch p (cash X) :=
  ⟨x.over, (p.wrap x.good).via x.present⟩

abbrev qsec (j) := (x.box j).secG (Glass.rat C.R)

abbrev arrows (g : ∀ j, x.qsec j ⟶ y.qsec j) :
    z.l.sec x.t x.D ⟶ z.l.sec y.t y.D :=
  fun j => z.l.rdr.map (g j)

def Presents (f : cash X ⟶ cash Y) (g : ∀ j, x.qsec j ⟶ y.qsec j) : Prop :=
  ∀ j, ((x.capQ j).sees ()).send ((y.capQ j).sees ()) (g j) = f j

variable {x y} {f : cash X ⟶ cash Y} {p : Pen z}

lemma Presents.ok {g : ∀ j, x.qsec j ⟶ y.qsec j} (r : x.Presents y f g)
    (h : (p.wrap x.good).OK (p.wrap y.good) (x.arrows y g)) :
    (x.touch p).OK (y.touch p) f := by
  have lift (j) : (x.capQ j).Lifts (y.capQ j) (g j) (fun _ => f j) := fun _ => r j
  have ov (j) : (f j).over z.R := (lift j).over ()
  have eq : x.arrows y g ≫ y.present.hom =
      x.present.hom ≫ z.hear f x.over y.over ov :=
    funext fun j => (lift j).rel.change z.dest
  refine ⟨ov, ?_⟩
  have := ((p.wrap x.good).via_inv x.present).comp
    (h.comp ((p.wrap y.good).via_hom y.present))
  rw [eq, Iso.inv_hom_id_assoc] at this
  exact this

variable (x y)

abbrev fare {B : z.l.Bus x.t y.t} (hp : B.Paid x.D y.D) (j) :
    x.qsec j ⟶ y.qsec j :=
  (B.sat j).Γ.app _ _ (hp j)

lemma bill {B : z.l.Bus x.t y.t} (hp : B.Paid x.D y.D)
    (r : x.Presents y f (x.fare y hp)) (h : p.press.Safe hp) :
    (x.touch p).OK (y.touch p) f :=
  r.ok (h.ok x.good y.good)

lemma refines (j) (h : (X j).cell.Refines (Y j).cell) :
    (x.box j).Refines (y.box j) := by
  rw [← x.addr j, ← y.addr j] at h
  exact .of_addr z.singleton h

end Coupon

namespace Plot
variable (z)

lemma posnReflect (j) {D E} (h : z.l.posn j D ≤ z.l.posn j E) : D ≤ E := by
  let s := z.l.scale j
  have h1 : s.posn D ≤ s.posn E := by
    exact (LegTwist.evalHom budget ()).monotone' h
  rw [s.posn_def, s.posn_def, add_le_add_iff_left] at h1
  constructor
  · have e : s.s • D.twist ≤ s.s • E.twist := h1.1
    have e' := smul_le_smul_of_nonneg_left e (inv_nonneg.mpr s.pos.le)
    simpa only [inv_smul_smul₀ s.pos.ne'] using e'
  · exact fun i => (Leg.shift_le_shift _).mp (h1.2 i)

lemma wordReflect (j) {w v} (h : z.l.word j w = z.l.word j v) : w = v := by
  simp only [Line.word, Desk.Scale.word] at h
  simpa [WW.shift_shift] using congrArg (WW.shift (-(Real.log (z.l.scale j).s))) h

end Plot

namespace Plot
variable {x y : Tray d} {D E : TT d}

def Sends (z : Plot C d J) (x : Tray d) (D : TT d) (y : Tray d) (E : TT d) : Prop :=
  ∀ j, (z.boxAt x D j).SendsG (Glass.rat C.R) (z.boxAt y E j)

namespace Sends
variable (h : z.Sends x D y E)

@[instance_reducible]
def bus : z.l.Bus x y where
  fee j := z.l.posn j E - z.l.posn j D
  sat j := (h j).sat

lemma paid : h.bus.Paid D E := fun _ => (add_sub_cancel ..).le

include h
lemma le (j : J) : D ≤ E := z.posnReflect j (h j).d
lemma word (j : J) : x.w = y.w := z.wordReflect j (congrFun (h j).w ())

theorem safe (p : Pen z) (j : J) : p.press.Safe h.paid := by
  obtain ⟨w, ps⟩ := x
  obtain ⟨v, qs⟩ := y
  have e : w = v := h.word j
  subst v
  refine Filter.Eventually.of_forall fun s c hx hy =>
    p.press.ok_projection hx hy (add_le_add_left (h.le j) _) ?_
  funext i
  change z.l.rdr.map _ ≫ z.l.rdr.map _ = z.l.rdr.map _ ≫ z.l.rdr.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  have g := (h i).step.move.π_sat _ _ (h.paid.add (z.l.bump c s) i)
  rw [← NatTrans.naturality] at g
  have f := congrArg (sections d _).map g
  simp only [Functor.map_comp] at f
  exact congrArg z.l.rdr.map f

end Sends
end Plot

namespace Coupon
variable (x : Coupon z X) (y : Coupon z Y) (p : Pen z)

theorem ok_sends {f : cash X ⟶ cash Y}
    (h : z.Sends x.t x.D y.t y.D)
    (r : x.Presents y f (fun j => (h j).hom)) :
    (x.touch p).OK (y.touch p) f := by
  cases isEmpty_or_nonempty J with
  | inl _ => exact ((x.touch p).zero (y.touch p)).of_eq (fun j => isEmptyElim j)
  | inr j => exact x.bill y h.paid r (h.safe p j.some)

theorem ok_res (h : ∀ j, (X j).cell.Refines (Y j).cell) :
    (x.touch p).OK (y.touch p) (res X Y) := by
  have k (j) := x.refines y j (h j)
  exact x.ok_sends y p (fun j => (k j).sendsG _)
    (fun j => WX.Box.SeesG.send_resG _ _ (k j))

theorem same (y : Coupon z X) :
    (x.touch p).OK (y.touch p) (𝟙 _) := by
  refine (x.ok_res y p (fun _ => .refl _)).of_eq fun j => ?_
  change (Glass.rat C.R).push.map _ = 𝟙 _
  rw [(x.valid j).res_id]
  exact (Glass.rat C.R).push.map_id _

end Coupon

namespace Plot
variable (z)

abbrev dab (t) (j) := (z.trayAt t j).pushDab (Glass.rat C.R)

/-- Integral slot-operation families. -/
@[instance_reducible] def Wagon (x y : Tray d) :=
  Σ fee : J → Local d,
    ∀ j, Sat (z.trayAt x j).slot (z.trayAt y j).slot (fee j)

namespace Wagon
variable {z} {x y : Tray d} (w : z.Wagon x y)

abbrev fee := w.1
abbrev sat := w.2

@[instance_reducible] def bus : z.l.Bus x y where
  fee := w.fee
  sat j := (z.dab x j).sat (z.dab y j) (w.sat j)

abbrev Paid := w.bus.Paid

lemma rel (j) : ((z.trayAt x j).pushSlot (Glass.rat C.R)).Rel
    ((z.trayAt y j).pushSlot _) (w.sat j) (w.bus.sat j) := by
  rw [← WX.Tray.txn_pushDab, ← WX.Tray.txn_pushDab]
  exact (z.dab x j).rel _ _

end Wagon
end Plot

namespace Coupon
open Skip
variable (x : Coupon z X) (y : Coupon z Y)
    {w : z.Wagon x.t y.t} (h : w.Paid x.D y.D)

abbrev fareZ (j) : (x.box j).sec ⟶ (y.box j).sec :=
  (w.sat j).Γ.app _ _ (h j)

abbrev collect (j) : (X j).raw ⟶ (Y j).raw :=
  (x.sees j).send (y.sees j) (x.fareZ y h j)

lemma fare_skip (j) :
    here (x.fareZ y h j) ≫ₛ (y.box j).skip (.clear _) (Glass.rat _) =
      (x.box j).skip (.clear _) (Glass.rat _) ≫ₛ here (x.fare y h j) := by
  rw [WX.Box.skip_def, WX.Box.skip_def]
  exact (w.rel j).comm_skip rfl rfl (h j) (h j)

lemma billZ {f : cash X ⟶ cash Y} {p : Pen z}
    (eq : ∀ j, (Glass.rat C.R).push.map (x.collect y h j) = f j)
    (k : p.press.Safe h) :
    (x.touch p).OK (y.touch p) f :=
  x.bill y h (fun j =>
    ((x.sees j).send_more _ _ (x.fare_skip y h j)).symm.trans (eq j)) k

end Coupon
end BSD.P4.Motion

end

/-!
## Tunneling

Pointwise criterion for a mobile arrow on coupons. In one singleton
window it suffices that the dressed arrow comes from a paid integral
Sat arrow; that Sat arrow, after projection from ambient and optionally
further enlarging the target, runs through a calibrated primitive with
one notch (or none). The further enlargement must be regular.
-/

@[expose] public noncomputable section
namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat
open QSlot

section
variable {I T : Type*} [Finite I] [LinearOrder I]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F : C ⥤ D} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : Sh I T C} {X' Y' : Sh I T D}
  {ks ps qs : List (Cut T)} {a b : T}

def Bore (f : Sat (QSlot X ps) (QSlot Y qs) a)
    (g : Sat (QSlot X ks) (QSlot Y ks) b)
    (r : Restr Y ks qs) :=
  ∀ U V h k,
    (π X ps).app U ≫ f.app U V h =
    (π X ks).app U ≫ g.app U V k ≫ (QSlot.res _ _ _ r).app V

namespace Bore

omit [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
lemma sat_congr (p : Dab F X X') (q : Dab F Y Y') (f : Sat X Y a) (g : Sat X Y b)
    (U V h k) (e : f.app U V h = g.app U V k) :
    (p.sat q f).app U V h = (p.sat q g).app U V k := by
  apply (cancel_epi (p.iso.hom.app U)).mp
  rw [← p.sat_square, ← p.sat_square]
  congr 1
  rw [Sat.push_app, Sat.push_app, e]

lemma push {f : Sat (QSlot X ps) (QSlot Y qs) a}
    {g : Sat (QSlot X ks) (QSlot Y ks) b} {r : Restr Y ks qs}
    (w : Bore f g r) (p : Dab F X X') (q : Dab F Y Y') :
    Bore ((p.slot ps).sat (q.slot qs) f)
      ((p.slot ks).sat (q.slot ks) g) (q.restrict r) := by
  intro U V h k
  have e := sat_congr p (q.slot qs)
    (f.prepend (π X ps)) ((g.append (QSlot.res _ _ _ r)).prepend (π X ks))
    U V h k (w U V h k)
  rw [p.sat_prepend (p.slot ps), p.sat_prepend (p.slot ks),
    (p.slot ks).sat_append (q.slot ks), p.map_π, p.map_π, q.map_res] at e
  exact e

end Bore
end

lemma parallel_through {d : Type} {i j k : WKey d}
    (h : i.Parallel k) (g : j.Parallel k) : i.Parallel j := by
  cases h <;> cases g <;> constructor

structure Logo (d : Type) where
  p : Nat.Primes
  key : WKey d
  rows : Type
  cols : Type
  mark : (d → GQ) → Matrix rows cols ℤ_[p]

variable {C : Context}

/-- Tested as a payload with specified logo. -/
def Branded {W : WX C} (i : W.α) (L : Logo W.I)
    {x y : Active.Word W} {ks b} (g : Active.SatOp W x y ks b) : Prop :=
  ∃ k m, Active.Horizontal W i L.p k g m ∧ k.Parallel L.key ∧
    ∀ z, HEq (m.mat L.p z) (L.mark z)

/-- Pointwise tunnel criterion. -/
def Tunnel {W : WX C} (i : W.α) (L : Logo W.I) (ks : List (Cut W.T))
    (x y : W.Box) (z : W.T) (X Y : Dress C)
    (φ : X.rawG (Glass.rat _) ⟶ Y.rawG (Glass.rat _)) : Prop :=
  ∀ (hx : x.Sees i X) (hy : y.Sees i Y),
    ∃ (a b : W.T) (f : Sat x.slot y.slot a) (g : Active.SatOp W x.w y.w ks b)
      (r : Restr (W.station.X y.w) ks y.ps) (h : x.d + a ≤ y.d),
      Bore f g r ∧ Branded i L g ∧ x.d + b ≤ z ∧

      (Glass.rat _).push.map (hx.send hy (f.Γ.app _ _ h)) = φ ∧
      ∀ (c : Cut W.T), c.val = z - y.d → Reg y.slot c

variable {d J : Type} [Fintype d] [LinearOrder d] {z : Plot C d J}

namespace Plot.Wagon

theorem calibrated {x y ks} (g : z.Wagon ⟨x, ks⟩ ⟨y, ks⟩)
    (L : Logo d) (h : ∀ j, Branded (W := z.W) () L (g.sat j)) :
    z.Calibrated g.bus := by
  intro i j
  obtain ⟨k, m, a, b, c⟩ := h i
  obtain ⟨l, n, r, s, t⟩ := h j
  exact Panel.Badge.make ⟨k, g.sat i, m, g.rel i, a⟩ ⟨l, g.sat j, n, g.rel j, r⟩
    (parallel_through b s)
    (fun v => (c v).trans (t v).symm)

variable {x y : Tray d} {ks : List (Cut (TT d))}
    (f : z.Wagon x y) (g : z.Wagon ⟨x.w, ks⟩ ⟨y.w, ks⟩)

def Vent : Prop :=
  ∀ j, ∃ r, Bore (f.sat j) (g.sat j) r

theorem route (h : f.Vent g) : ∃ τ, f.bus.Routes g.bus τ := by
  have w (j) : ∃ r, Bore (f.bus.sat j) (g.bus.sat j) r := by
    obtain ⟨r, e⟩ := h j
    exact ⟨_, e.push (z.W.pushDab (Glass.rat _) _) (z.W.pushDab _ _)⟩
  choose r e using w
  exact ⟨⟨fun j => QSlot.res _ _ _ (r j), fun _ => QSlot.π_res ..⟩, e⟩

end Plot.Wagon

lemma clears {E Z : TT d} (t : Tray d) (e : E ≤ Z)
    (h : ∀ j (c : Cut (Local d)), c.val = z.l.posn j Z - z.l.posn j E →
      Reg (z.trayAt t j).slot c) :
    Line.Press.Clears z.l t e := by
  intro j u
  have er := (z.l.posn j).monotone e
  have r : Reg (z.l.slot j t) (Cut.ofLE er) :=
    (z.dab t j).reg (h j _ rfl)
  exact r.mono_map _ (le_of_eq (by simp only [Cut.ofLE]; abel))

open scoped Entries

namespace Coupon
variable {X Y : J → Dress C} (x : Coupon z X) (y : Coupon z Y)

/-- Pointwise tunneling at a common gate and common clearing enlargement
gives mobility. -/
theorem tunnel (p : Pen z) {ks} (s : z.Simple ks)
    {Z} (top : z.l.Top Z) (e : y.D ≤ Z) (L : Logo d)
    {φ : cash X ⟶ cash Y}
    (t : ∀ j, Tunnel () L (z.l.cuts j ks) (x.box j) (y.box j) (z.l.posn j Z)
      (X j) (Y j) (φ j)) :
    (x.touch p).OK (y.touch p) φ := by
  choose a b F G r h bore branded le eq reg
    using fun j => t j (x.sees j) (y.sees j)
  let f : z.Wagon x.t y.t := ⟨a, F⟩
  let g : z.Wagon ⟨x.t.w, ks⟩ ⟨y.t.w, ks⟩ := ⟨b, G⟩
  obtain ⟨τ, rte⟩ := f.route g (fun j => ⟨_, bore j⟩)

  have hp : f.Paid x.D y.D := h
  have spare := p.route s τ (g.calibrated L branded) rte
      (Line.Bus.Paid.trans hp e) le x.voice y.voice x.top top
  exact x.billZ y hp eq
    (spare.cancel y.good.toNice top (clears _ e reg))

end Coupon

open LegTwist

namespace Desk
omit [LinearOrder d] [Fintype d]
variable {S : Desk d} {D E : TT d}

lemma Top.rect (h : S.Top D) : D = rectangle D.twist.pole :=
  LegTwist.ext (Twist.ext rfl h.seam) h.leg

lemma Top.bound (h : S.Top D) (k : S.Top E) :
    ∃ Z, S.Top Z ∧ D ≤ Z ∧ E ≤ Z := by
  refine ⟨rectangle (D.twist.pole ⊔ E.twist.pole), S.top_rectangle ?_,
    h.rect.le.trans ((rectangle_le_rectangle ..).mpr le_sup_left),
    k.rect.le.trans ((rectangle_le_rectangle ..).mpr le_sup_right)⟩
  intro i hi
  simp [(h.focus i hi).1, (k.focus i hi).1]

end Desk

def Rectangular {W : WX C} (a : W.T) :=
  ∃ p, a = rectangle p

theorem pins_rect {W : WX C} (y : W.Box)
    (h : ∀ i (p : Cut W.P), Reg y.slot (pinCut i p))
    {a} (ha : Rectangular (W := W) a)
    (c : Cut W.T) (hc : c.val = a) : Reg y.slot c := by
  obtain ⟨p, rfl⟩ := ha
  have hp : 0 ≤ p :=
    (rectangle_le_rectangle (S := W.S) (L := W.L) 0 p).mp
      (by rw [_root_.map_zero, ← hc]; exact c.2)
  let q : W.I → Cut W.T := fun i => pinCut i ⟨p i, hp i⟩
  have eq : ∑ i, q i = c := by
    apply Subtype.ext
    have : (∑ i, q i).val = ∑ i, (q i).val :=
      map_sum Nonneg.coeAddMonoidHom q _
    rw [this, hc]
    simp only [q, coe_pinCut, unary_eq_plain, rectangle_eq_plain,
      ← map_sum, Twist.sum_unary_eq]
  rw [← eq]
  exact Finset.sum_induction q (fun c => Reg y.slot c)
    (fun _ _ => Reg.add) (reg_zero _) (fun i _ => h i _)

lemma reg_refl {W : WX C} (y : W.Box) (c : Cut W.T) (hc : c.val = y.d - y.d) :
    Reg y.slot c := by
  rw [sub_self] at hc
  have : c = 0 := Subtype.ext hc
  subst c
  exact reg_zero _

lemma Rectangular.sub {W : WX C} {a b : W.T}
    (h : Rectangular (W := W) a) (k : Rectangular (W := W) b) :
    Rectangular (W := W) (a - b) := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := k
  exact ⟨p - q, by rw [map_sub]⟩

omit [LinearOrder d] [Fintype d] in
lemma seat_rect (p : d → Pole) :
    seat d (rectangle p) = rectangle (fun i => Ctrl.const _ (p i)) :=
  LegTwist.ext (Twist.const_rectangle ..)
    (funext fun _ => ClosedLeg.ext (funext fun _ => rfl))

lemma Plot.rectangular (z : Plot C d J) {Z} (h : z.l.Top Z) (j) :
    Rectangular (W := z.W) (z.l.posn j Z) := by
  change Rectangular (W := z.W) (seat d ((z.l.scale j).posn Z))
  rw [h.rect, Desk.Scale.rect_posn]
  exact ⟨_, seat_rect _⟩

/-- Enlarging top to pay any fixed extra fee across the family. -/
theorem Coupon.drill {X Y : J → Dress C} (x : Coupon z X) (y : Coupon z Y)
    (p : Pen z) {ks} (s : z.Simple ks) (L : Logo d)
    {φ : cash X ⟶ cash Y} {A} (top : z.l.Top A)
    (t : ∀ j Z, (y.box j).d ≤ Z → (x.box j).d + (z.l.posn j).lin A ≤ Z →
      Rectangular (W := z.W) (Z - (y.box j).d) →
      Tunnel () L (z.l.cuts j ks) (x.box j) (y.box j) Z (X j) (Y j) (φ j)) :
    (x.touch p).OK (y.touch p) φ := by
  obtain ⟨Z, h, k, l⟩ := y.top.bound (x.top.add top)
  refine x.tunnel y p s h k L (fun j => t j _ ((z.l.posn j).monotone k) ?_
    ((z.rectangular h j).sub (z.rectangular y.top j)))
  exact ((z.l.posn j).add x.D A).symm.le.trans ((z.l.posn j).monotone l)

end BSD.P4.Motion

end
end OAI.NumberTheory.BirchSwinnertonDyer
