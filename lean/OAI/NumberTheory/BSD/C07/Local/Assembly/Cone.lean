module

public import OAI.NumberTheory.BSD.C07.Local.Assembly.Side
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs

/-!
# Primal form of cone kernels
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open RankCircuits

structure Ray where
  l : ℝ
  e : ℝ
  τ : Dyad

abbrev Ray.tri (r : Ray) (B : Box) := TriIdx B r.l r.e

namespace Veil

variable {κ : Type} (v : Veil κ)

abbrev u := Col.axis v.i

theorem col : PktMode.axial.Column v.u := PktMode.column_axis ..

theorem pd {q : ℚ} (h : 0 < q) : PktMode.axial.PD (v.width q) :=
  ⟨PktMode.width_diag .., Herm.pd_diag_iff.mpr (v.fill_pos h)⟩

theorem span [Finite κ] {q : ℚ} (h : 0 < q) : (v.width q).span (v.u.vec ℚ) = q := by
  classical
  rw [width, u, Herm.span, Herm.inv_diag (fun j => (v.fill_pos h j).ne'), Col.vec_axis,
    Herm.quad_single, Herm.diag_diag, inv_inv, fill_i]

end Veil

open ShaFiniteness Stage Obj Sheet OrderDual
open RankCircuits EC
open scoped Quaternion

variable {S : ArithSys} {E : Geo} {p : goodPrimes E}
variable {ω : ((S.goodEnv E).place p).Eval}
variable [RFClosed] {κ : Type} [Finite κ]
variable (b : Beacon S E p ω) (D : Kit S E ⊤ κ) (v : Veil κ)

namespace Beacon

abbrev pitV (q : ℚ) (g : Dyad) (d : ℝ) : ((v.pole b D).obj q).Cut :=
  b.pt.spec _ (ofDual (D.pkt.Y (v.width q) v.B v.w v.u g d))

abbrev pitH (w : ℚ) := Frob.siteK S E b.pt w

abbrev pitBox (q : ℚ) (C : Box) : ((v.pole b D).obj q).Cut :=
  b.pt.spec _ (ofDual ((D.pkt.R (v.width q)).slotCut v.B v.w C))

def stone (q w : ℚ) (r : Ray) (g : Dyad) (k : r.tri v.B) :
    (b.pit D v q w).Cut :=
  Cut.cross (b.pitBox D v q k.b ⊔ b.pitV D v q g k.d) (b.pitH w (g + r.τ) k.k)

def kernel (q w : ℚ) (r : Ray) : (b.pit D v q w).Cut :=
  ⨅ g, ⨅ k, b.stone D v q w r g k

abbrev trench (m : Axis) (f : Addr → ℚ) (r : Ray) : (b.side D v m f).Part :=
  fun a => b.kernel D v (a ay) (f a) r

end Beacon
end OAI.NumberTheory.BSD.C07.Local
