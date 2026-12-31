module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pouch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade.Reel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Exchanging tensors between pocket and Cartesian frames

Both valuations and holomorphy windows easily bear the exchange
rate. We need also to keep rotational symmetry and to descend
through the pocket covering. The last section explains how this is used at the
counter.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section
open ZoomCalc T.Glide Play Set Rotate F
open scoped Matrix ComplexConjugate

variable [Zoom]

/-- Include a real matrix. -/
def dye (m : Fr) : KM := m.map fun t : K => (t : KC)

/-- Take real part. -/
def rinse (m : KM) : Fr := m.map KC.re

/-- Real over the zoom field. -/
def Colorless (m : KM) := m.map conj = m

theorem rinse_dye (m : Fr) : rinse (dye m) = m := by ext; simp [rinse, dye]

theorem dye_rinse {m : KM} (h : Colorless m) : dye (rinse m) = m := by
  ext i j
  · simp [rinse, dye]
  · have e := congrArg (fun n => (n i j).im) h
    simp at e
    simp [dye]
    linarith only [e]

theorem color_dye (m : Fr) : Colorless (dye m) := by
  ext i j <;> simp [dye]

theorem rinse_sub (m n : KM) : rinse (m-n) = rinse m - rinse n := by
  ext; simp [rinse]

theorem rinse_add (m n : KM) : rinse (m+n) = rinse m + rinse n := by
  ext; simp [rinse]

theorem dye_zero : dye 0 = 0 := by ext <;> simp [dye]

theorem dye_sub (m n : Fr) : dye (m-n) = dye m - dye n := by
  ext <;> simp [dye]

theorem price_rinse {m : KM} {r} (hm : Price r m) : Price r (rinse m) :=
  price_matrix_iff.mpr fun i j => (price_matrix_iff.mp hm i j).re

theorem price_dye {m : Fr} {r} (hm : Price r m) : Price r (dye m) :=
  price_matrix_iff.mpr fun i j => (price_matrix_iff.mp hm i j).ofK

namespace Window.Reg

variable {w : Window}

theorem re {f : Sky → Pt → KC} (h : w.Reg f) : w.Reg fun a p => (f a p).re :=
  h.map (S:=univ) (by intros; trivial) (.re .id) (fun _ h _ => h.re)

theorem ofK {f : Sky → Pt → K} (h : w.Reg f) : w.Reg fun a p => (f a p : KC) :=
  h.map (S:=univ) (by intros; trivial) (.ofK .id) (fun _ h _ => h.ofK)

theorem rinse {f : Sky → Pt → KM} (h : w.Reg f) : w.Reg fun a p => rinse (f a p) :=
  .matrix fun i j => (h.entry i j).re

theorem dye {f : Tensor} (h : w.Reg f) : w.Reg fun a p => dye (f a p) :=
  .matrix fun i j => (h.entry i j).ofK

theorem mmC {f g : Sky → Pt → KM} (h : w.Reg f) (k : w.Reg g) :
    w.Reg fun a p => f a p * g a p :=
  ⟨h.lifts.mul k.lifts, fun _ hu => (h.hol hu).mul (k.hol hu),
   fun _ _ _ d _ hp => congrArg₂ _ (h.per d hp) (k.per d hp)⟩

theorem mulC {f g : Sky → Pt → KC} (h : w.Reg f) (k : w.Reg g) :
    w.Reg fun a p => f a p * g a p :=
  ⟨h.lifts.mul k.lifts, fun _ hu => (h.hol hu).mul (k.hol hu),
   fun _ _ _ d _ hp => congrArg₂ _ (h.per d hp) (k.per d hp)⟩

theorem smulC {f : Sky → Pt → KC} {g : Sky → Pt → KM} (h : w.Reg f) (k : w.Reg g) :
    w.Reg fun a p => f a p • g a p :=
  .matrix fun i j => h.mulC (k.entry i j)

theorem trC {f : Sky → Pt → KM} (h : w.Reg f) : w.Reg fun a p => (f a p)ᵀ :=
  .matrix fun i j => h.entry j i

end Window.Reg

/-- A frame change on a two-index tensor. -/
structure Frame where
  scalar : KC
  matrix : KM

namespace Frame

def run (k : Frame) (m : KM) : KM := k.scalar • (k.matrix * m * k.matrixᵀ)

theorem zero (k : Frame) : k.run 0 = 0 := by simp [run]

theorem add (k : Frame) (m n) : k.run (m+n) = k.run m + k.run n := by
  simp [run, mul_add, add_mul]

theorem sub (k : Frame) (m n) : k.run (m-n) = k.run m - k.run n := by
  simp [run, mul_sub, sub_mul, smul_sub]

theorem symm (k : Frame) {m : KM} (h : m.IsSymm) : (k.run m).IsSymm := by
  simp [run, Matrix.IsSymm, h.eq, mul_assoc]

theorem conjugate (k : Frame) (h : conj k.scalar = k.scalar) (hc : Colorless k.matrix) (m) :
    (k.run m).map conj = k.run (m.map conj) := by
  have e (n : KM) : (k.scalar • n).map conj = k.scalar • n.map conj := by ext <;> simp [h]
  unfold Colorless at hc
  rw [run, e, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hc]
  rfl

theorem cancel (k l : Frame) (hs : k.scalar * l.scalar = 1)
    (hm : k.matrix * l.matrix = 1) (m) : k.run (l.run m) = m := by
  rw [run, run, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hs, one_smul]
  rw [← mul_assoc, ← mul_assoc, hm, one_mul, mul_assoc, ← Matrix.transpose_mul,
    hm, Matrix.transpose_one, mul_one]

theorem turn (k l : Frame) (φ : Iso) (hs : k.scalar = l.scalar)
    (hm : k.matrix * φ.mc = l.matrix) (m) : k.run (φ.mat m) = l.run m := by
  rw [run, Iso.mat, hs, ← mul_assoc, ← mul_assoc, mul_assoc _ φ.mcᵀ, ← Matrix.transpose_mul, hm]
  rfl

theorem price {k : Frame} {p q t} (hs : Price p k.scalar) (hm : Price q k.matrix)
    {m} (h : Price t m) : Price (p + (q+t+q)) (k.run m) :=
  hs.smul ((hm.mul h).mul (price_matrix_iff.mpr fun i j => price_matrix_iff.mp hm j i))

end Frame

/-! ## Metric and density -/

inductive Form where | metric | density

def load (b : Ann K) (p : Pt) : Form → Frame
  | .metric => ⟨((b.pocketUnit : KC)^2)⁻¹, (Pouch.matrix b p)ᵀ⟩
  | .density => ⟨Pouch.volJac b p, (Pouch.matrix b p)⁻¹⟩

def send (b : Ann K) (p : Pt) : Form → Frame
  | .metric => ⟨(b.pocketUnit : KC)^2, ((Pouch.matrix b p)⁻¹)ᵀ⟩
  | .density => ⟨(Pouch.volJac b p)⁻¹, Pouch.matrix b p⟩

section
variable {b : Ann K} {p : Pt}

theorem cov (b p m) : Pouch.cov b p m = (load b p .metric).run m := by
  simp [Frame.run, load, Pouch.cov]

theorem den (b p m) : Pouch.den b p m = (load b p .density).run m := rfl

structure Return (b : Ann K) (p : Pt) : Prop where
  sound : Pouch.Sound b p
  unit : (b.pocketUnit : KC) ≠ 0

namespace Return
variable (h : Return b p)
include h

theorem left : (Pouch.matrix b p)⁻¹ * (Pouch.matrix b p) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.sound.det_ne)

theorem cancel (k) : (load b p k).scalar * (send b p k).scalar = 1 ∧
    (load b p k).matrix * (send b p k).matrix = 1 := by
  cases k <;> simp [load, send, ← Matrix.transpose_mul, h.left, h.unit, h.sound.volJac_ne]

theorem load_send (k m) : (load b p k).run ((send b p k).run m) = m :=
  Frame.cancel _ _ (h.cancel k).1 (h.cancel k).2 _

theorem send_load (k m) : (send b p k).run ((load b p k).run m) = m :=
  Frame.cancel _ _ (mul_eq_one_comm.mp (h.cancel k).1) (mul_eq_one_comm.mp (h.cancel k).2) _

theorem real (k) (m) : Colorless ((load b p k).run m) ↔ Colorless m := by
  have hm : (Pouch.matrix b p).map conj = Pouch.matrix b p := color_dye _
  have hm' : Colorless (Pouch.matrix b p)⁻¹ := by
    have i : ((Pouch.matrix b p)⁻¹).map conj * Pouch.matrix b p = 1 := by
      conv_lhs => rw [← hm]; lhs; rw [hm]
      rw [← Matrix.map_mul, h.left]
      exact (starRingEnd KC).mapMatrix.map_one
    exact left_inv_eq_right_inv i (mul_eq_one_comm.mp h.left)
  rw [Colorless, Frame.conjugate]
  · exact (Function.LeftInverse.injective (h.send_load k)).eq_iff
  · cases k <;> simp [load, Pouch.volJac]
  · cases k
    · simp [load, Colorless, Matrix.transpose_map, hm]
    · exact hm'

end Return

theorem Spin.turn_load {φ v} (sp : Spin b φ v) (hp : p ∈ b.pocketBand)
    (k m) : (load b (p+v) k).run (φ.mat m) = (load b p k).run m := by
  have em : Pouch.matrix b (p+v) = φ.mc * Pouch.matrix b p := by
    unfold Pouch.matrix
    rw [sp.jac hp]
    exact Matrix.map_mul (f:=algebraMap K KC)
  apply Frame.turn
  · cases k
    · rfl
    · have e : |φ.m.det| = 1 := by
        have he := congrArg Matrix.det φ.orth
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at he
        have r : φ.m.det = 1 ∨ φ.m.det = -1 := by
          apply sq_eq_sq_iff_eq_or_eq_neg.mp
          simp [sq, he]
        rcases r with h | h <;> simp [h]
      simp [load, Pouch.volJac, sp.jac hp, Matrix.det_mul, abs_mul, e]
  · cases k
    · simp [load, em, mul_assoc, φ.orth_mc]
    · have e : φ.mc⁻¹ = φ.mcᵀ := Matrix.inv_eq_right_inv φ.orth_mc'
      simp [load, em, Matrix.mul_inv_rev, e, mul_assoc, φ.orth_mc]

end

/-! ## Exchange rate -/

variable [Request] [Design] [Forecast] {y : Slip}

def toll (r : ℝ) := 4000*r

namespace Studio.Ready
variable {s : Studio y} {D : Dance} {r : ℝ} (h : s.Ready D r) {p : Pt} {u : Beat}
include h

variable [PouchTheory]

theorem back (hp : p ∈ s.zone) : Return s.b p :=
  ⟨PouchTheory.sound h.regular (h.band hp), by simp [h.regular.pocketUnit_pos.ne']⟩

theorem rates : Pouch.Rates s.b r := PouchTheory.rates h.regular

omit [PouchTheory] in
theorem domain (hp : p ∈ s.zone) : p ∈ Pouch.domain s.b := h.near hp

theorem jac (hp : p ∈ s.zone) : Price (-(1e3*r)) (Pouch.matrix s.b p) :=
  h.rates.matrix_rate.val _ (h.domain hp) _ mem_disc_self

theorem ijac (hp : p ∈ s.zone) : Price (-(1e3*r)) (Pouch.matrix s.b p)⁻¹ :=
  h.rates.minv_rate.val _ (h.domain hp) _ mem_disc_self

theorem vol (hp : p ∈ s.zone) : Price (-(1e3*r)) (Pouch.volJac s.b p) :=
  h.rates.volJac_rate.val _ (h.domain hp) _ mem_disc_self

theorem ivol (hp : p ∈ s.zone) : Price (-(1e3*r)) (Pouch.volJac s.b p)⁻¹ :=
  h.rates.vinv_rate.val _ (h.domain hp) _ mem_disc_self

omit h [PouchTheory] [Request] [Design] [Forecast] in
private theorem tr_p {m : KM} {q} (a : Price q m) : Price q mᵀ :=
  price_matrix_iff.mpr fun i j => price_matrix_iff.mp a j i

omit [PouchTheory] h [Request] [Design] [Forecast] in
private theorem bid {f : Frame} (a : Price (-(1e3*r)+ -(1e3*r)) f.scalar)
    (b : Price (-(1e3*r)) f.matrix) {m q} (hm : Price q m) :
    Price (q-toll r) (f.run m) :=
  (f.price a b hm).mono (by unfold toll; linarith only)

theorem on_load (k) (hp : p ∈ s.zone) {m q} (hm : Price q m) :
    Price (q-toll r) ((load s.b p k).run m) := by
  cases k
  · refine bid ?_ (tr_p (h.jac hp)) hm
    have i := h.rates.unit.inv.ofK
    simpa [load, sq] using i.mul i
  · exact bid ((h.vol hp).mono (by linarith only [h.regular.width])) (h.ijac hp) hm

theorem on_send (k) (hp : p ∈ s.zone) {m q} (hm : Price q m) :
    Price (q-toll r) ((send s.b p k).run m) := by
  cases k
  · refine bid ?_ (tr_p (h.ijac hp)) hm
    have i := h.rates.unit.val.ofK
    simpa [send, sq] using i.mul i
  · exact bid ((h.ivol hp).mono (by linarith only [h.regular.width])) (h.jac hp) hm

omit [PouchTheory] in
theorem adapted {A R : Type} [Arcs A] [Reps A R] {f : Pt → A}
    (ha : Adapted (1e3*r) (Pouch.domain s.b) f) :
    (h.window u).free.Reg (fun _ => f) := by
  refine ⟨ha.lifts.comp (.snd .id) (fun _ hp => h.domain hp.2), ?_, fun _ _ _ d => d.elim⟩
  rintro _ ⟨p, hp, a, i, _, rfl⟩
  exact (ha.hol p (h.domain hp)).comp (.snd .id) fun _ hz => h.prep.patch h.toGood hp i hz.2

variable {f : Sky → Pt → KM}

theorem reg_load (k) (hf : (h.window u).free.Reg f) :
    (h.window u).free.Reg fun a p => (load s.b p k).run (f a p) := by
  cases k
  · have a := (h.adapted (u:=u) h.rates.matrix_rate.toAdapted).trC
    exact .smulC (.const _) ((a.mmC hf).mmC a.trC)
  · have a := h.adapted (u:=u) h.rates.minv_rate.toAdapted
    exact .smulC (h.adapted h.rates.volJac_rate.toAdapted) ((a.mmC hf).mmC a.trC)

theorem reg_send (k) (hf : (h.window u).free.Reg f) :
    (h.window u).free.Reg fun a p => (send s.b p k).run (f a p) := by
  cases k
  · have a := (h.adapted (u:=u) h.rates.minv_rate.toAdapted).trC
    exact .smulC (.const _) ((a.mmC hf).mmC a.trC)
  · have a := h.adapted (u:=u) h.rates.matrix_rate.toAdapted
    exact .smulC (h.adapted h.rates.vinv_rate.toAdapted) ((a.mmC hf).mmC a.trC)

/-- Incoming fields need only satisfy active probes locally.
Their lifts may also be provided locally. -/
theorem receive {A R : Type} [Arcs A] [Reps A R] {g : Sky → Pt → A}
    (lift : LiftsOn (Function.uncurry g) (univ ×ˢ scan y s.b))
    (probe : ∀ ⦃i α P⦄, Wx.Probe s.b (s.scope u i) α P → MapsTo P delta s.zone →
      Arc (fun t => g (α t) (s.b.pocketChart (P t)))) :
    (h.window u).free.Reg fun a p => g a (s.b.pocketChart p) :=
  h.free_of_active (lift.comp
    (.pair (.fst .id) (h.adapted (u:=u) h.rates.chart.toAdapted).lifts)
    (fun _ hp => ⟨trivial, h.sees hp.2⟩)) probe

end Studio.Ready

/-! ## Casework interface

We will use this for incoming fields (metric and residual) and for
outgoing demands (metric and desired density). A match has no regularity
requirements; we can compose matches to track prices in either frame.
-/

abbrev Field := Sky → Pt → KM

namespace Studio

def Match (s : Studio y) (k : Form) (X : Field) (F : Tensor) : Prop :=
  ∀ a, ∀ p ∈ s.zone, (load s.b p k).run (X a (s.b.pocketChart p)) = dye (F a p)

variable {s : Studio y} {k : Form} {X Y : Field} {F G : Tensor}
  {p : Pt} {a : Sky} {D : Dance} {r q : ℝ} {u v : Beat}

namespace Match

theorem sub (f : s.Match k X F) (g : s.Match k Y G) : s.Match k (X-Y) (F-G) := by
  intro a p hp
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Frame.sub, f a p hp, g a p hp, dye_sub]

theorem add (f : s.Match k X F) (g : s.Match k Y G) : s.Match k (X+Y) (F+G) := by
  intro a p hp
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Frame.add, f a p hp, g a p hp]
  ext <;> simp [dye]

theorem rinse_eq (f : s.Match k X F) (hp : p ∈ s.zone) (a) :
    rinse ((load s.b p k).run (X a (s.b.pocketChart p))) = F a p := by
  rw [f a p hp, rinse_dye]

theorem symm (f : s.Match k X F) (hp : p ∈ s.zone) (m : (X a (s.b.pocketChart p)).IsSymm) :
    (F a p).IsSymm :=
  f.rinse_eq hp a ▸ ((load _ _ k).symm m).map _

variable [PouchTheory] (f : s.Match k X F) (h : s.Ready D r)
include f h

theorem send_eq (hp : p ∈ s.zone) (a) :
    (send s.b p k).run (dye (F a p)) = X a (s.b.pocketChart p) := by
  rw [← f a p hp, (h.back hp).send_load]

theorem color (hp : p ∈ s.zone) (a) : Colorless (X a (s.b.pocketChart p)) :=
  ((h.back hp).real k _).mp (by rw [f a p hp]; exact color_dye _)

theorem zero (hp : p ∈ s.zone) (z : F a p = 0) : X a (s.b.pocketChart p) = 0 := by
  rw [← f.send_eq h hp a, z, dye_zero, Frame.zero]

theorem symm' (hp : p ∈ s.zone) (m : (F a p).IsSymm) : (X a (s.b.pocketChart p)).IsSymm := by
  rw [← f.send_eq h hp a]
  exact Frame.symm _ (m.map _)

theorem pocket (hp : p ∈ s.zone) (m : Price q (X a (s.b.pocketChart p))) :
    Price (q-toll r) (F a p) := by
  rw [← f.rinse_eq hp a]; exact price_rinse (h.on_load _ hp m)

theorem cart (hp : p ∈ s.zone) (m : Price q (F a p)) :
    Price (q-toll r) (X a (s.b.pocketChart p)) := by
  rw [← f.send_eq h hp a]; exact h.on_send _ hp (price_dye m)

end Match

/-- Incoming Cartesian tensor. -/
def inside (s : Studio y) (k : Form) (X : Field) : Tensor :=
  fun a p => rinse ((load s.b p k).run (X a (s.b.pocketChart p)))

def reference (b : Ann K) : Field := fun _ x => dye (b.gCart x)

namespace Ready

variable [PouchTheory] (h : s.Ready D r)
include h

theorem receive_match (color : ∀ a, ∀ x ∈ scan y s.b, Colorless (X a x)) (k) :
    s.Match k X (s.inside k X) :=
  fun a _ hp => (dye_rinse (((h.back hp).real k _).mpr (color a _ (h.sees hp)))).symm

theorem receive_reg
    (reg : (h.window u).free.Reg fun a p => X a (s.b.pocketChart p))
    (move : ∀ a c φ, D a c φ → ∀ x ∈ scan y s.b, X c (φ.pos x) = φ.mat (X a x)) (k) :
    (h.window u).Reg (s.inside k X) := by
  have m := (h.reg_load k reg).rinse
  refine ⟨m.lifts, m.hol, ?_⟩
  intro a c v d p hp
  obtain ⟨φ, t, sp⟩ := h.spin d
  unfold inside
  rw [sp.pos (h.band hp), move a c φ t _ (h.sees hp), sp.turn_load (h.band hp)]

theorem ref : s.Match .metric (reference s.b) s.nominal := by
  intro a p hp
  rw [← cov]
  exact (h.back hp).sound.pull_cart

end Ready

/-- Receipt for an outgoing update. -/
structure Ticket (s : Studio y) (D : Dance) (u : Beat) (k : Form)
    (X : Field) (F : Tensor) (q : ℝ) : Prop where
  ok : s.Match k X F
  scan {a x} : X a x ≠ 0 → x ∈ scan y s.b
  symm (a x) : (X a x).IsSymm
  color (a x) : Colorless (X a x)
  price (a x) : Price q (X a x)
  lifts : Lifts (Function.uncurry X)
  active : Wx.Test s.b (Wx.active y (s.down u)) X
  carries : Carries Iso.mat D X

open Geo in
theorem Ready.ticket [Locate] [StaffTheory] [PocketTheory] [PouchTheory]
    (h : s.Ready D r) (data : Partition.Data (h.window u) q F)
    (loc : s.Local (s.edit u v) F) (k) :
    ∃ X, Ticket s D u k X F (q-toll r) := by
  let g : Sky → Pt → KM := fun a p => (send s.b p k).run (dye (F a p))
  have port : Port s D u Iso.mat g := by
    refine h.port Iso.mat_zero Iso.mat_ident (h.reg_send k data.reg.dye.release) (v:=v) ?_ ?_
    · intro a p hp f
      unfold g
      rw [loc a p hp f, dye_zero, Frame.zero]
    · intro a c φ v d sp p hp
      have t := h.slide d sp
      have hp' := (h.deck_zone t).mpr hp
      apply Function.LeftInverse.injective ((h.back hp').send_load k)
      rw [sp.turn_load (h.band hp), (h.back hp').load_send, (h.back hp).load_send, data.reg.per t hp]
  have m : s.Match k (s.cart g) F := by
    intro a p hp
    rw [port.eq a p hp]
    exact (h.back hp).load_send _ _
  refine ⟨_, m, port.scan, ?_, ?_, ?_, port.lifts, port.active, port.carries⟩
  all_goals
    intro a x
    by_cases hx : x ∈ scan y s.b
    obtain ⟨p, hp, rfl⟩ := h.represent hx
    swap
    rw [h.outside hx]
  · rfl
  · exact m.symm' h hp (data.symm _ _ hp)
  · rw [← dye_zero]; exact color_dye _
  · exact m.color h hp a
  · exact .zero
  · exact m.cart h hp (data.paid _ _ hp)

/-! ## Exchange of bare EE and divergence -/

open Cal Filter

def cosm (s : Studio y) (Λ : K) := s.b.pocketUnit^2 * Λ

def vacuum (Λ : K) (g : Field) : Field := fun a => Raw.E Λ (g a)

/-- Metric conditions at all replacements of scan points. -/
structure Status (s : Studio y) (g : Field) : Prop where
  ok (a : Sky) (p : Pt) : p ∈ s.zone → EE.Spot.IsMetricAt (g a) (s.b.pocketChart p)
  neg (a : Sky) (p : Pt) : p ∈ s.zone → (g a (s.b.pocketChart p)).det.re < 0

structure Quality (s : Studio y) (F : Field) : Prop where
  nice (a : Sky) (p : Pt) : p ∈ s.zone → niceM (F a) (s.b.pocketChart p)
  symm (a : Sky) (p : Pt) : p ∈ s.zone → ∀ᶠ x in hood (s.b.pocketChart p), (F a x).IsSymm

theorem legal_eq (h : s.Ready D r)
    (e : s.Match .metric X F) (e' : s.Match .metric X G)
    (l : (h.window u).Legal F) : (h.window u).Legal G := by
  have m (a) : ∀ p ∈ s.zone, F a p = G a p :=
    fun _ hp => (e.rinse_eq hp _).symm.trans (e'.rinse_eq hp _)
  refine ⟨l.reg.congr m, ?_, ?_⟩
  · exact fun a p hp => m a p hp ▸ l.ok a p hp
  · exact fun a p hp => m a p hp ▸ l.symm a p hp

structure DivRate (q : ℝ) (c : Fin 4 → KC) (v : Pt) : Prop where
  pocket {p : ℝ} : Price p c → Price (p-q) v
  cart {p : ℝ} : Price p v → Price (p-q) c

structure Swap (h : s.Ready D r) : Prop where
  vac {u : Beat} {g m} : s.Match .metric g m → (h.window u).Legal m → s.Status g →
    ∀ Λ, s.Match .density (vacuum Λ g) (bare (s.cosm Λ) m)
  div {u v : Beat} {g m e f} : s.Match .metric g m → (h.window u).Legal m → s.Status g →
    s.Match .density e f → (h.window v).Reg f → s.Quality e →
    ∀ a p, p ∈ s.zone →
      DivRate (toll r) (Raw.div (g a) (e a) (s.b.pocketChart p)) (Game.divergence m f a p)

open EE.Spot

section
omit [Request] [Design] [Forecast]
variable [ZoomTheory] {g g' f f' : Ext.MF}

private theorem E_congr (hg : niceM g p) (e : g =ᶠ[hood p] g') (Λ) :
    Raw.E Λ g p = Raw.E Λ g' p := by
  unfold Raw.E density Raw.vol
  rw [dm_congr hg e, ddm_congr hg e, hood_self e]

theorem div_congr (hg : niceM g p) (hf : niceM f p)
    (e : g =ᶠ[hood p] g') (k : f =ᶠ[hood p] f') :
    Raw.div g f p = Raw.div g' f' p := by
  unfold Raw.div divDen christ
  rw [dm_congr hg e, dm_congr hf k, hood_self e, hood_self k]

omit [ZoomTheory] in
private theorem nice_dye {w : Window} (m : w.Reg F) (a) (hp : p ∈ w.zone) :
    niceM (fun p => dye (F a p)) p :=
  fun i j => ⟨_, (m.dye.entry i j).localHol a hp⟩

end

namespace Ready

variable (h : s.Ready D r)
include h

theorem mem (hp : p ∈ s.zone) : s.zone ∈ hood p := (h.window 0).mem hp

theorem germ (m : s.Match .metric X F) (hp : p ∈ s.zone) (a) :
    (fun x => dye (F a x)) =ᶠ[hood p] Pouch.pull s.b (X a) := by
  filter_upwards [h.mem hp] with p hp
  rw [Pouch.pull, cov, m _ _ hp]

theorem germ_den (m : s.Match .density X F) (hp : p ∈ s.zone) (a) :
    (fun x => dye (F a x)) =ᶠ[hood p] Pouch.pullDen s.b (X a) := by
  filter_upwards [h.mem hp] with p hp
  exact (m _ _ hp).symm

variable [PouchTheory]

theorem rate {c : Fin 4 → KC} {n : Pt} (hp : p ∈ s.zone)
    (e : (fun i => (n i : KC)) =
      Pouch.volJac s.b p • ((Pouch.matrix s.b p)⁻¹ *ᵥ c)) :
    DivRate (toll r) c n := by
  have low (p) : p-toll r ≤ -(1e3*r)+(-(1e3*r)+p) := by
    unfold toll; linarith only [h.regular.width]
  constructor
  · intro q f
    have b : Price (q-toll r) (fun i => (n i : KC)) := e.symm ▸
      ((h.vol hp).smul ((h.ijac hp).mulVec f)).mono (low _)
    exact price_pi_iff.mpr fun i => by simpa using (b.apply i).re
  · intro q f
    have b : Price q (fun i => (n i : KC)) := price_pi_iff.mpr fun i => (f.apply i).ofK
    have g := ((h.ivol hp).smul ((h.jac hp).mulVec b)).mono (low _)
    rwa [e, Matrix.mulVec_smul, Matrix.mulVec_mulVec, mul_eq_one_comm.mp (h.back hp).left,
      Matrix.one_mulVec, inv_smul_smul₀ (h.back hp).sound.volJac_ne] at g

theorem swap [ZoomTheory]
    (E_map : ∀ (Λ : K) {g : Grade.MF} {p}, HolAt g p → (g p).det < 0 →
      Raw.E Λ (fun x => dye (g x)) p = dye (density Λ (EE.Spot.vol g) g p))
    (div_map : ∀ {g f : Grade.MF} {p}, HolAt g p → HolAt f p → (g p).det < 0 →
      Raw.div (fun x => dye (g x)) (fun x => dye (f x)) p =
        fun i => ((divDen g f p i : K) : KC)) :
    Swap h where
  vac m ok status Λ a p hp := by
    change Pouch.pullDen s.b (Raw.E Λ _) p = _
    rw [← (h.back hp).sound.pull_E _ (status.ok _ _ hp) (status.neg _ _ hp),
      ← E_congr (nice_dye ok.reg _ hp) (h.germ m hp a)]
    rw [show Pouch.cosm s.b Λ = (s.cosm Λ : KC) from by simp [Pouch.cosm, cosm]]
    exact E_map _ ⟨_, ok.reg.localHol _ hp⟩ (ok.ok _ _ hp).sign
  div m ok status n reg quality a p hp := by
    apply h.rate hp
    rw [← (h.back hp).sound.pull_div (status.ok _ _ hp) (quality.nice _ _ hp)
        (quality.symm _ _ hp),
      ← div_congr (nice_dye ok.reg _ hp) (nice_dye reg _ hp) (h.germ m hp a) (h.germ_den n hp a)]
    exact (div_map ⟨_, ok.reg.localHol _ hp⟩ ⟨_, reg.localHol _ hp⟩ (ok.ok _ _ hp).sign).symm

end Ready
end Studio
end

/-!
# Closing the arena with Cartesian transactions

The counter is the dividing line. On the arena side we measure
the magnitudes of interest and build and iterate corrections. On
the other side we realize actual packet transactions, which can be
re-valued at the counter.

The two sides use different frames. In moving back and forth between
pocket frame and Cartesian frame there are fixed, small **exchange
fees**. One must budget these even on iterations whose step may be
much smaller than that fee. The solution is to do this for complete
transactions (with their actual guarantees on long-chord matches and
on the vacuum response to a soft metric change), keeping **all**
iteration on the arena side. The latter needs no fee for the optical
jet, a scalar with finite labels.
-/

open scoped XPay

open ZoomCalc Geo T.Glide Play Set Rotate F

variable [Request] [Design] [Forecast] [Zoom]
variable {y : Slip} {ω : Type} {A : Type*}

namespace Studio

variable (s : Studio y)

/-- View Cartesian data at pocket points. -/
def atPt {B : Type} (X : Sky → Pt → B) (a : Sky) (p : Pt) := X a (s.b.pocketChart p)

def goal : Pass → Beat → Set Pt
  | .deep, _ => s.deep
  | .shallow, v => s.long v

/-- Terms on a general Cartesian demand.
Measure support **at every** pocket representative in the zone.
We can do this because our deck for the arena accounts for all
the representations. -/

structure Bid {B R : Type} [Zero B] [Prices B] [Reps B R] [Arcs B]
    (act : Iso → B → B) (D : Dance) (u : Beat) (U : Set Pt)
    (q : ℝ) (X : Sky → Pt → B) : Prop where
  scan {a x} : X a x ≠ 0 → x ∈ scan y s.b
  region {a p} : p ∈ s.zone → X a (s.b.pocketChart p) ≠ 0 → p ∈ U
  price (a x) : Price q (X a x)
  lifts : Lifts (Function.uncurry X)
  active : Wx.Test s.b (Wx.active y (s.down u)) X
  carries : Carries act D X

abbrev JetBid (D : Dance) (u : Beat) (U : Set Pt) (q : ℝ) (X : Sky → Ray ω) :=
  s.Bid (fun _ x => x) D u U q X

structure MatBid (D : Dance) (u : Beat) (U : Set Pt) (q : ℝ) (X : Field) : Prop
    extends s.Bid Iso.mat D u U q X where
  color (a x) : Colorless (X a x)
  symm (a x) : (X a x).IsSymm

/-- Incoming tensor conditions, on the arena zone only. -/
structure Receives (D : Dance) (u : Beat) (X : Field) : Prop where
  lifts : LiftsOn (Function.uncurry X) (univ ×ˢ scan y s.b)
  probe ⦃i α P⦄ : Wx.Probe s.b (s.scope u i) α P → MapsTo P delta s.zone →
    Arc (fun t => X (α t) (s.b.pocketChart (P t)))
  move : ∀ a c φ, D a c φ → ∀ x ∈ scan y s.b, X c (φ.pos x) = φ.mat (X a x)
  color : ∀ a, ∀ x ∈ scan y s.b, Colorless (X a x)
  symm : ∀ a, ∀ x ∈ scan y s.b, (X a x).IsSymm

end Studio

/-- Progress data; jet residual at pocket points (possibly compared
against a target). -/
structure Counter (ω : Type) (A : Type*) where
  live : Beat → A → Prop
  g : A → Field
  E : A → Field
  jet : A → Sky → Ray ω
  venue : Field
  Λ : K

namespace Counter

open Studio Play.Game
variable (o : Counter ω A) {s : Studio y} {D : Dance} {r : ℝ}
variable (h : s.Ready D r) (occ : Occupancy y) (c : Stakes)

def div (g F : Field) := fun a => Raw.div (g a) (F a)

/-- Current actor's position. -/
structure Credit (u : Beat) (a : A) : Prop where
  metric : s.Receives D u (o.g a)
  close : Paid s.zone (10000*c.b) (s.atPt (o.g a - o.venue))
  good : s.Status (o.g a)
  residual : s.Receives D u (o.E a)
  quality : s.Quality (o.E a)
  focus : (h.window u).Reg (o.jet a)
  recovers : ∀ q ∈ Icc c.low c.high,
    Paid (s.watch u) (q-c.b) (s.atPt (o.E a)) →
    Paid (s.watch u) (q+3000*c.b) (s.atPt (div (o.g a) (o.E a)))
  cold : Paid (s.watch u \ s.hot u) (c.high+3000*c.b) (s.atPt (o.E a))
  cold_light : Paid (s.watch u \ s.hot u) c.high (o.jet a)

/-- Counter terms with Cartesian transactions. -/
structure Opens : Prop where
  mono {u v a} : u ≤ v → o.live u a → o.live v a
  credit {u a} : o.live u a → o.Credit h c u a
  lambda : Price (-(fee y)) (s.cosm o.Λ)
  nominal : ∀ a, ∀ x ∈ scan y s.b, o.venue a x = reference s.b a x
  venue : s.Status o.venue
  quality {u v i q X} : s.MatBid D u (s.lane occ u v i) q X → s.Quality X
  shield : ∀ q ∈ Icc c.low c.high, ∀ {j u v} (i : Seat), u < v → ∀ {X},
    s.MatBid D u (s.lane occ u v i) (wage c q j-c.b) X →
    Paid (s.guard j u v) (ward c q j-c.b) (s.atPt (div o.venue X)) →
    ∀ a, o.live v a → ∃ b, o.live v b ∧
      Paid (s.goal j v) (ward c q j - 5*c.b) (s.atPt (o.E b - o.E a - X)) ∧
      Paid s.zone (wage c q j - 5*c.b) (s.atPt (o.E b - o.E a)) ∧
      Paid s.zone (expo c q) (o.jet b - o.jet a)
  adopt : ∀ q ∈ Icc c.low c.high, ∀ {u v}, u < v → ∀ {X},
    s.MatBid D u (s.edit u v) (q - 2*c.b) X →
    ∀ a, o.live u a → ∃ b, o.live v b ∧ o.g b = o.g a + X ∧
      Paid s.zone (q+2000*c.b)
        (s.atPt (o.E b - o.E a - (vacuum o.Λ (o.g b) - vacuum o.Λ (o.g a)))) ∧
      Paid s.zone (expo c q) (o.jet b - o.jet a)
  scroll : ∀ q ∈ Icc c.low c.high, ∀ {u v} (i : Band y.page × Seat), u < v → ∀ {X : Sky → Ray ω},
    s.JetBid D u (s.route occ u v i) (expo c q) X →
    ∀ a, o.live v a → ∃ b, o.live v b ∧
      Paid s.zone (q + 2*c.m) (s.atPt (o.E b - o.E a)) ∧
      Paid s.zone (expo c q + c.step) (o.jet b - o.jet a - s.atPt X)

/-- Setup, geometry, and exchange fees. -/
structure Allows (s : Studio y) (r : ℝ) (occ : Occupancy y) (c : Stakes) : Prop where
  ok : c.Ok
  fee : fee y ∈ Icc c.step c.b
  toll : toll r ≤ c.b
  width : broad y ≤ c.b / 4
  cover : s.Coverage occ

theorem Allows.pos {s : Studio y} {r occ c} (l : Allows s r occ c) : 0 < c.b :=
  l.ok.pos.trans_le l.ok.step

def game (o : Counter ω A) (s : Studio y) : Game ω A where
  live := o.live
  error a := s.inside .density (o.E a)
  jet := o.jet
  g a := s.inside .metric (o.g a)
  Λ := s.cosm o.Λ
  ref := s.nominal

end Counter

/-! ## Supply of bids -/

namespace Studio.Ready

variable {s : Studio y} {D : Dance} {r : ℝ} (h : s.Ready D r)
variable {u v : Beat} {U : Set Pt} {q q' : ℝ} {F : Tensor}
include h

omit h in
theorem local_mono {B : Type} [Zero B] {f : Sky → Pt → B}
    (small : U ⊆ s.edit u v) (loc : s.Local U f) :
    s.Local (s.edit u v) f :=
  fun a p hp n => loc a p hp fun m => n (small m)

theorem lane {occ i} : s.lane occ u v i ⊆ s.edit u v :=
  fun _ hp => ⟨hp.2.watch, h.hot_slot hp.2⟩

theorem route {occ i} : s.route occ u v i ⊆ s.edit u v :=
  fun _ hp => ⟨hp.watch, h.hot_slot hp⟩

variable [Locate] [StaffTheory] [PocketTheory]

theorem mat [PouchTheory] (small : U ⊆ s.edit u v)
    (data : Partition.Data (h.window u) q F)
    (loc : s.Local U F) (qq : q' ≤ q-toll r) (k) :
    ∃ X, s.MatBid D u U q' X ∧ s.Match k X F := by
  obtain ⟨X, t⟩ := h.ticket data (local_mono small loc) k
  refine ⟨X, ⟨⟨t.scan, ?_, fun a x => (t.price a x).mono qq, t.lifts, t.active, t.carries⟩,
    t.color, t.symm⟩, t.ok⟩
  intro a p hp n
  exact by_contra fun hf => n (t.ok.zero h hp (loc a p hp hf))

theorem jet {f : Sky → Ray ω} (small : U ⊆ s.edit u v)
    (reg : (h.window u).Reg f) (pay : Paid s.zone q f)
    (loc : s.Local U f) :
    ∃ X : Sky → Ray ω, s.JetBid D u U q X ∧ ∀ a, ∀ p ∈ s.zone, s.atPt X a p = f a p := by
  have t := h.port (act:=fun _ x => x) (fun _ => rfl) (fun _ => rfl)
    reg.release (local_mono small loc)
    (fun _ _ _ _ d sp p hp => reg.per (h.slide d sp) hp)
  refine ⟨_, ⟨t.scan, ?_, ?_, t.lifts, t.active, t.carries⟩, t.eq⟩
  · intro a p hp
    rw [t.eq a p hp]
    exact not_imp_comm.mp (loc a p hp)
  · intro a x
    by_cases hx : x ∈ scan y s.b
    · obtain ⟨p, hp, rfl⟩ := h.represent hx
      rw [t.eq a p hp]; exact pay _ _ hp
    · rw [h.outside hx]; exact .zero

end Studio.Ready

/-! ## Bring credit into the game -/

open Studio Play.Game

theorem Studio.Receives.reg [PouchTheory] {s : Studio y} {D u X r} (h : s.Ready D r)
    (i : s.Receives D u X) (k) : (h.window u).Reg (s.inside k X) :=
  h.receive_reg (h.receive i.lifts i.probe) i.move _

namespace Counter.Opens

variable {s : Studio y} {D : Dance} {r : ℝ} {h : s.Ready D r}
variable {occ : Occupancy y} {c : Stakes} {o : Counter ω A}
variable (terms : o.Opens h occ c) (l : Allows s r occ c)
variable {a : A} {u v : Beat} (ha : o.live u a)

variable [PouchTheory]

include terms

theorem ref : s.Match .metric o.venue s.nominal := by
  intro b p hp
  rw [terms.nominal b _ (h.sees hp)]
  exact h.ref b p hp

include ha

theorem g : s.Match .metric (o.g a) ((o.game s).g a) :=
  h.receive_match (terms.credit ha).metric.color _

theorem error : s.Match .density (o.E a) ((o.game s).error a) :=
  h.receive_match (terms.credit ha).residual.color _

include l

theorem near : (h.window u).Pays (9000*c.b) ((o.game s).g a - s.nominal) :=
  fun b p hp => (((terms.g ha).sub terms.ref).pocket h hp ((terms.credit ha).close b p hp)).mono
    (by linarith only [l.toll, l.pos])

theorem legal : (h.window u).Legal ((o.game s).g a) :=
  h.prep.vary _ (mul_pos (by norm_num) l.pos)
    ((terms.credit ha).metric.reg h _) (terms.near l ha)
    fun b _ hp => (terms.g ha).symm hp ((terms.credit ha).metric.symm b _ (h.sees hp))

variable (swap : Swap h)
include swap

theorem recovers {q : ℝ} (hq : q ∈ Icc c.low c.high)
    (m : Paid (s.watch u) q ((o.game s).error a)) :
    Paid (s.watch u) (q+2000*c.b) (divergence ((o.game s).g a) ((o.game s).error a)) := by
  have i := terms.credit ha
  have e := terms.error ha
  have n := i.recovers q hq (fun b p hp =>
    ((e.cart h hp.1) (m b p hp)).mono (sub_le_sub_left l.toll _))
  intro b p hp
  have d := swap.div (terms.g ha) (terms.legal l ha) i.good e (i.residual.reg h _) i.quality b p hp.1
  exact (d.pocket (n b p hp)).mono (by linarith only [l.toll, l.pos])

variable [Cal.ZoomTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]

theorem ready : (o.game s).Ready c (h.stage occ) u a where
  reg := (terms.credit ha).residual.reg h _
  light := (terms.credit ha).focus
  symm b _ hp := (terms.error ha).symm hp ((terms.credit ha).residual.symm b _ (h.sees hp))
  cold b p hp := ((terms.error ha).pocket h hp.1.1 ((terms.credit ha).cold b p hp)).mono
    (by linarith only [l.toll, l.pos])
  cold_light := (terms.credit ha).cold_light
  recovery q hq m := by
    have recov := terms.recovers l ha swap hq m
    refine ⟨?_, recov⟩
    intro b p hp
    have d := (terms.legal l ha).near_div (h.prep.legal _ _) (terms.near l ha) b hp.1
      (F:=(o.game s).error a b) (m b p hp)
    have k : q+2000*c.b ≤ 9000*c.b-broad y+q := by linarith only [l.width, l.pos]
    have e := (recov b p hp).sub (d.mono k)
    simp only [divergence, sub_sub_cancel] at e; exact e
  lambda _ _ := terms.lambda
  sound _ _ := h.prep.sound (terms.legal l ha) (terms.near l ha)
    (by linarith only [l.width, l.pos])
  impulse_ok _ _ _ _ m := (terms.legal l ha).impulse_ok _ (fun _ => rfl) m (sub_le_self _ l.pos.le)

omit ha

variable [Locate] [StaffTheory] [PocketTheory]
theorem rules : (o.game s).Rules c (h.stage occ) where
  mono uv ha := terms.mono uv ha
  ready ha := terms.ready l ha swap
  wrench u := ⟨_, h.prep.easy h.toGood u⟩
  shield q hq {j u v} i uv {F} data loc paid a ha := by
    obtain ⟨X, bid, m⟩ := h.mat (h.lane (occ:=occ) (i:=i)) data loc
      (sub_le_sub_left l.toll _) .density
    have d := swap.div terms.ref (h.prep.legal h.toGood u) terms.venue m data.reg (terms.quality bid)
    obtain ⟨b, hb, on, through, jets⟩ := terms.shield q hq i uv bid (fun t p hp =>
      ((d t p hp.1).cart (paid t p hp)).mono (sub_le_sub_left l.toll _)) a ha
    refine ⟨b, hb, ?_, ?_, jets⟩
    · have eq : (h.stage occ).goal j v = s.goal j v := by cases j <;> rfl
      rw [eq]
      intro t p hp
      have z : p ∈ s.zone := by cases j <;> exact hp.1
      exact ((((terms.error hb).sub (terms.error ha)).sub m).pocket h z (on t p hp)).mono
        (by linarith only [l.toll, l.pos])
    · exact fun t p hp => (((terms.error hb).sub (terms.error ha)).pocket h hp (through t p hp)).mono
        (by linarith only [l.toll, l.pos])
  adopt q hq {u v} uv {k} data loc a ha := by
    obtain ⟨X, bid, m⟩ := h.mat (u:=u) (v:=v) (q':=q-2*c.b) Subset.rfl data loc
      (by linarith only [l.toll]) .metric
    obtain ⟨b, hb, e, on, jets⟩ := terms.adopt q hq uv bid a ha
    refine ⟨b, hb, ?_, jets⟩
    have before := swap.vac (terms.g ha) (terms.legal l ha) (terms.credit ha).good o.Λ
    have f := (terms.g ha).add m
    rw [← e] at f
    have after := swap.vac f (legal_eq h (terms.g hb) f (terms.legal l hb)) (terms.credit hb).good o.Λ
    have g := ((terms.error hb).sub (terms.error ha)).sub (after.sub before)
    exact fun t p hp => (g.pocket h hp (on t p hp)).mono (by linarith only [l.toll, l.pos])
  scroll q hq {u v} i uv {f} reg paid loc a ha := by
    obtain ⟨X, bid, m⟩ := h.jet (h.route (occ:=occ) (i:=i)) reg paid loc
    obtain ⟨b, hb, on, jets⟩ := terms.scroll q hq i uv bid a ha
    refine ⟨b, hb, ?_, ?_⟩
    · exact fun t p hp => (((terms.error hb).sub (terms.error ha)).pocket h hp (on t p hp)).mono
        (by linarith only [l.toll, l.pos, l.ok.b])
    · intro t p hp
      rw [Pi.sub_apply, Pi.sub_apply, ← m t p hp]
      exact jets t p hp

/-- Reach the high price, from the counter opening terms and
an initial live actor with ingress bounds. -/
theorem reach [Room.Radial.Theory] [IntegrationTheory]
    [GenericAPI.BoundTheory] [Finite ω]
    (live : o.live u a)
    (start : Paid (s.watch u) (c.low+100*c.b) (s.atPt (o.E a)))
    (focus : Paid (s.watch u) (expo c c.low) (o.jet a))
    (uv : u < v) :
    ∃ b, o.live v b ∧ Paid (s.watch v) (c.high-c.b) (s.atPt (o.E b)) ∧
      Paid (s.watch v) (expo c c.high) (o.jet b) := by
  have d := h.toGood.ok l.cover l.fee l.width
  have low : (o.game s).Score c (h.stage occ) u a c.low := by
    refine ⟨live, ?_, ?_, focus⟩
    · exact fun t p hp => ((terms.error live).pocket h hp.1 (start t p hp)).mono
        (by linarith only [l.toll, l.pos])
    · exact fun t p hp => ((terms.error live).pocket h hp.1 (start t p (d.long u hp))).mono
        (by linarith only [l.toll, l.pos])
  obtain ⟨b, z⟩ := Game.attain l.ok d (terms.rules l swap) low uv
  refine ⟨b, z.live, ?_, z.jet⟩
  exact fun t p hp => ((terms.error z.live).cart h hp.1 (z.watch t p hp)).mono
    (sub_le_sub_left l.toll _)

end Counter.Opens

/-! ## Prices for the compact year

For a current slip and a **successor** year scale, use the latter
only to set a high target (the still higher entrance price outside
the active zone permits going all the way to it). All other prices
here, including the step, use the current menu.
-/

variable (y)

abbrev buffer := y.f * y.page.v 205
abbrev media := y.f * y.page.v 221

abbrev premium := y.f * y.page.v 233.94
abbrev floorPrice := y.f * y.page.v 233.97
abbrev low := y.f * y.page.v 233.98
abbrev ingress := y.f * y.page.v 233.99
abbrev step := y.f / y.page.v 243.1
abbrev high (z : Year) := 9.69*z.P 2

@[reducible]
def stakes (z : Year) : Stakes where
  b := buffer y
  m := media y
  step := step y
  low := low y
  high := high z

structure Tabs (z : Year) : Prop where
  ok : (stakes y z).Ok
  premium_pos : 0 < premium y
  minimum : premium y ≤ floorPrice y
  floor : floorPrice y ≤ low y - 5*media y
  start : low y + 100*buffer y ≤ ingress y
  cost : media y ≤ 0.001*z.P 2

theorem tabs (z : Year) (pages : y.page.Next z.menu) (rate : z.x = y.f) : Tabs y z := by
  have n : (2 : Year.Rank).val = 2 := rfl
  constructor
  · constructor
    · change 1000*buffer y ≤ low y
      xpay y.pos []
    · change low y ≤ high z
      rw [high, Year.P, Year.p, n]; xpay y.pos [pages, rate]
    · change 0 < step y
      xpay y.pos []
    · change step y ≤ buffer y
      xpay y.pos []
    · change 10000*buffer y ≤ media y
      xpay y.pos []
  · xpay y.pos []
  · xpay y.pos []
  · xpay y.pos []
  · xpay y.pos []
  · rw [Year.P, Year.p, n]; xpay y.pos [pages, rate]

theorem fee_range : fee y ∈ Icc (step y) (buffer y) := by
  rw [fee, ink', Band.scope_zero, show (1e8 : ℝ) = 100000000 by norm_num]
  constructor <;> xpay y.pos []

theorem broad_pay : broad y ≤ buffer y / 4 := by
  change 10 * (y.f * db y.page) ≤ _
  xpay y.pos []

variable {y} {s : Studio y} {D : Dance} {r : ℝ} {z : Year}

theorem Studio.Ready.allows (h : s.Ready D r) (t : Tabs y z)
    {occ} (cover : s.Coverage occ) : Counter.Allows s r occ (stakes y z) where
  ok := t.ok
  fee := fee_range y
  toll := by
    change 4000*r ≤ buffer y
    have w : y.nextDialPrices.W ≤ buffer y := by
      change Depth.W y.x ≤ _
      xpay y.pos []
    linarith only [w, h.cheap, h.regular.width]
  width := broad_pay y
  cover := cover

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade
