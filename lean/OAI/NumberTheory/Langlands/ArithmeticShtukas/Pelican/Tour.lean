module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Fledge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Camp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Salary

/-!
# A tour

A pair of matching camps. Bookings can be fitted
with tours on a sufficiently small joint box.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {s : ℕ → ℕ} {d : ℕ} {x y : Panel} [GeneralizedBooleanAlgebra M]

variable {c : Course M s d x y} {p : Camp c a}


set_option backward.isDefEq.respectTransparency.types false in
structure Tour (c : Course M s d x y) (u : Arc e g) where
  ax : u.Arch s d x
  ay : u.Arch s d y
  wx : u.Crew x.F
  wy : u.Crew y.F
  k : wx.Key
  jx : u.Awake x.F (joint r)
  jy : u.Awake y.F (joint r)
  aTerms : Terms M a
  oTerms : Terms M o
  moon : a.bow.Y y.F (joint r)
  pitch : (Address.mk none moon).Pitches c.D.d c.D.Q

namespace Tour

variable (t : Tour c u)

abbrev left : Camp c a :=
  ⟨t.aTerms,t.moon,t.pitch,t.ax.left,t.ay.left,t.k.k.a,t.k.l⟩

abbrev right : Camp c o :=
  ⟨t.oTerms,t.jy.echo t.moon,t.pitch,t.ax.right,t.ay.right,t.k.k.o,t.k.r⟩

abbrev booking : Booking M e x y :=
  ⟨c.Ω,t.aTerms,t.oTerms,t.moon,c.D.B,c.tx,c.ty⟩

variable [Db.Law]

abbrev Goal (δ : ℝ) :=
  ∃ h, Offer.Supplied h t.booking t.ax t.ay t.wx t.k t.wy δ

structure Good (δ : ℝ) : Prop where
  beside : e.Beside s d x y
  left : t.left.Good
  right : t.right.Good
  ax : t.ax.Paso
  ay : t.ay.Paso
  sx : Salary t.ax.antenna t.wx
  sy : Salary t.ay.antenna t.wy
  hk : t.k.Good
  narrow (v : c.D.Addressing a) :
    ‖fun i : x.F => (v.1.xword.width i : ℝ)‖ < δ

end Tour

private abbrev window (F : Face) (w : Qty) {b : ℚ} (h : 0 < b) : Crate F where
  lower i := w i - b
  upper i := w i + b
  lt _ _ := by linarith

section
omit [Serre.Available]
private lemma center_inside (F : Face) (w : Qty) {b : ℚ} (h : 0 < b) :
    (window F w h).inside w := by
  intro i _
  simp [h]

private lemma window_dist {w v : Qty} {b : ℚ} {h : 0 < b}
    (m : (window F w h).inside v) (sw : F.supports w) (sv : F.supports v) (i) :
    |v i - w i| ≤ b := by
  by_cases k : i ∈ F
  · have : w i - b < v i ∧ v i < w i + b := m i k
    rw [abs_le]
    constructor <;> linarith
  · rw [sw i k,sv i k]; simpa using h.le

end

open Cuisine Tide


theorem by_tour [ArchLaw] [Db.Law] {σ : Strait (x.twin y)}
    (b : Booking M e x y) (lic : b.License s d σ) (sound : σ.Sound)
    (extra : Strait (x.twin y) → Booking M e x y → Prop) (ok : extra σ b)
    (ax : u.Arch s d x) (ay : u.Arch s d y)
    (wx : u.Crew x.F) (k : wx.Key) (wy : u.Crew y.F)
    (hx : ax.Paso) (hy : ay.Paso) (hk : k.Good)
    (sx : Salary ax.antenna wx) (sy : Salary ay.antenna wy) (cv : wx.Convertible)
    (δ : ℝ) (pos : 0 < δ)
    (go : ∀ c : Course M s d x y, ∀ t : Tour c u,
      t.Good δ → extra c.σ t.booking → t.Goal δ) :
    ∃ h, Offer.Supplied h b ax ay wx k wy δ := by
  obtain ⟨ε,res⟩ := lic.reserve
  obtain ⟨w,pw,rw⟩ := exists_rat_btwn
    (lt_min pos (Rat.cast_pos (K := ℝ) |>.mpr res.pos))
  have bd : (w : ℝ) < δ := lt_of_lt_of_le rw (min_le_left _ _)
  have rb : w ≤ ε := Rat.cast_le.mp (rw.le.trans (min_le_right _ _))
  have wp : 0 < w := Rat.cast_pos.mp pw
  let X := window x.F 0 wp
  let Y := window y.F b.moon.width wp
  have l := lic.beside
  let c : Course M s d x y := ⟨⟨l.slots,b.crate,Address.rect X Y⟩,σ,b.Ω,b.xstop,b.ystop⟩

  let t : Tour c u := ⟨ax,ay,wx,wy,k,
    (l.xseat.toHeld.awake u .joint).some,(l.yseat.toHeld.awake u .joint).some,
    b.left,b.right,b.moon,(Address.rect_iff l.slots _ X Y).mpr
      ⟨center_inside _ _ wp,center_inside _ _ wp⟩⟩
  have small {a : Room K r} (v : c.D.Addressing a) (i) :
      |v.1.xword.width i| ≤ w := by
    have m := ((Address.rect_iff l.slots _ X Y).mp v.2).1
    simpa using window_dist m (fun _ _ => rfl) v.1.xword.has.supports i
  have payX {a : Room K r} px (hp : c.D.B.Core px) (v : c.D.Addressing a) (k : c.X) :
      let u := c.costX px v k; σ.left.Wide u ∧ b.left.lx u ∧ b.right.lx u :=
    res.left px hp _ v.1.xword.has.supports (fun i => (small v i).trans rb) k.1 k.2
  have payY {a : Room K r} (v : c.D.Addressing a) (k : c.Y) :
      let u := c.costY v k; σ.right.Wide u ∧ b.left.ly u ∧ b.right.ly u := by
    have m := ((Address.rect_iff l.slots _ X Y).mp v.2).2
    have h := v.1.right.has.supports
    have p := b.moon.has.supports
    have P := res.right (v.1.right.width - b.moon.width)
      (fun i hi => by rw [Pi.sub_apply,h i hi,p i hi,sub_zero])
      (fun i => (window_dist m p h i).trans rb) k.1 k.2
    rw [add_sub_cancel] at P
    exact P

  refine go c t ⟨l, ?_, ?_, hx, hy, sx, sy, hk, ?_⟩ ok
  · refine ⟨?_, hx.left_ready, hy.left_ready, l.xseat.air.left, l.yseat.air.left,
      l.joint.air.left,l.joint.left_warm u,sound,cv.left,cv.back_left hk,hk.latch.left,lic.one⟩
    exact ⟨fun a b c d => let ⟨h,k,_⟩ := payX a b c d; ⟨h,k⟩,
      fun c d => let ⟨h,k,_⟩ := payY c d; ⟨h,k⟩⟩
  · refine ⟨?_, hx.right_ready, hy.right_ready, l.xseat.air.right, l.yseat.air.right,
      l.joint.air.right,l.joint.right_warm u,sound,cv.right,cv.back_right hk,hk.latch.right,lic.two⟩
    exact ⟨fun a b c d => let ⟨h,_,k⟩ := payX a b c d; ⟨h,k⟩,
      fun c d => let ⟨h,_,k⟩ := payY c d; ⟨h,k⟩⟩
  · intro v
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg pw.le).mpr fun i => ?_) bd
    rw [Real.norm_eq_abs, ← Rat.cast_abs]
    exact Rat.cast_le.mpr (small v i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
