module

public import OAI.NumberTheory.BSD.C07.Local.Assembly.Roof
public import OAI.NumberTheory.BSD.C07.Local.Cube.Tariff

/-!
# Side sheet

Use either horizontal port; single-parameter horizontal factor at
a width depending on the address. The two sides of the cube
correspond to `loftL` and `loftR` width choices.
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open ShaFiniteness Stage Obj Sheet

section
variable {E : Geo}

def loftL (p : Nat.Primes) (a : Addr) := Frob.leftW p (a ax) (a az)
def loftR (p : Nat.Primes) (a : Addr) := Frob.rightW p (a ax) (a az)

def Grid.Warm (g : Grid E) : Prop := ∀ i, 0 < g.o i

theorem cubeWarm {q : ℚ} (hq : 0 < q) : (cube E q).Warm := fun _ => hq

def Hot (a : Addr) : Prop := ∀ i, 0 < a i

variable {g : Grid E}

theorem Grid.Warm.hot (h : g.Warm) {a} (ha : g.Live a) : Hot a :=
  fun i => (h i).trans_le (ha.le i)

theorem Grid.Warm.sub (h : g.Warm) {t} (sub : Grid.Sub t g) : t.Warm :=
  h.hot sub.base

theorem Hot.loftL {a} (h : Hot a) (p : Nat.Primes) :
    a ax ≤ loftL p a :=
  le_add_of_nonneg_right (div_nonneg (h _).le (by positivity))
theorem Hot.loftR {a} (h : Hot a) (p : Nat.Primes) :
    a az ≤ loftR p a :=
  le_add_of_nonneg_left (mul_nonneg (by positivity) (h _).le)

structure Deck (g : Grid E) (m : Axis) (f : Addr → ℚ) : Prop where
  port : Port m
  scope : g.J = {ay,m}
  diff {a} (ha : g.Live a) : f a - f g.o = a m - g.o m

theorem deck_lo (p : Nat.Primes) (e : g.J = {ay,ax}) : Deck g ax (loftL p) := by
  refine ⟨port_x,e,fun ha => ?_⟩
  unfold loftL Frob.leftW
  rw [ha.off (i := az) (by simp [e,x_ne_z.symm,y_ne_z.symm]),
    add_sub_add_right_eq_sub]

theorem deck_hi (p : Nat.Primes) (e : g.J = {ay,az}) : Deck g az (loftR p) := by
  refine ⟨port_z,e,fun ha => ?_⟩
  unfold loftR Frob.rightW
  rw [ha.off (i := ax) (by simp [e,x_ne_z,y_ne_x.symm]),
    add_sub_add_left_eq_sub]

variable {m : Axis} {f : Addr → ℚ}

theorem Deck.delta (h : Deck g m f) {a c} (ha : g.Live a) (hc : g.Live c) :
    f a - f c = a m - c m := by
  rw [← sub_sub_sub_cancel_right (f a) (f c) (f g.o), h.diff ha, h.diff hc,
    sub_sub_sub_cancel_right]

theorem Deck.off (h : Deck g m f) {a c} (k : g.Step ay a c) :
    f a = f c :=
  sub_eq_zero.mp ((h.delta k.src k.tgt).trans (sub_eq_zero.mpr (k.axis _ h.port.ne.symm)))

theorem Deck.base_le (h : Deck g m f) {a} (ha : g.Live a) : f g.o ≤ f a :=
  sub_nonneg.mp (by rw [h.diff ha]; exact sub_nonneg.mpr (ha.le _))

end

open RankCircuits EC
open scoped Quaternion

variable {S : ArithSys} {E : Geo} {p : goodPrimes E}
variable {ω : ((S.goodEnv E).place p).Eval}

namespace Beacon

variable (b : Beacon S E p ω)

abbrev horiz := Frob.horizontal S b.pt
abbrev march := Frob.action S E b.pt

@[implicit_reducible] def beam (m : Axis) (f : Addr → ℚ) : Sheet b.pt.D where
  obj a := b.horiz (f a)
  op i a c s :=
    if i = ay then slide b.horiz (f a) (f c)
    else b.march m (f a) (f c) s

theorem beam_y (m f a c s) :
    (b.beam m f).op ay a c s = slide b.horiz (f a) (f c) :=
  ite_eq_left rfl

theorem beam_h {m : Axis} (h : Port m) (f a c s) :
    (b.beam m f).op m a c s = b.march m (f a) (f c) s :=
  ite_eq_right h.ne.symm

variable [RFClosed] {κ : Type} [Finite κ] (D : Kit S E ⊤ κ) (v : Veil κ)
variable (m : Axis) (f : Addr → ℚ)

abbrev pit (q w : ℚ) := (v.pole b D).obj q ⊗ₒ b.horiz w

abbrev side := hall ay (v.pole b D) (b.beam m f)

abbrev lamp : Set Phase → (b.side D v m f).End :=
  prism ay (b.beam m f) (v.lower b D)

end Beacon
end OAI.NumberTheory.BSD.C07.Local
