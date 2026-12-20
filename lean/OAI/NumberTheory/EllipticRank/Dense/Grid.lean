module
public import OAI.NumberTheory.RankCircuits.Rectangle.Sheets
public import OAI.NumberTheory.RankCircuits.Glaze.Trim

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX Glaze NumberField
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params)

/-- Square real matrices on `coords`. -/
@[internal] def realGrid : NSA.Obj :=
  ★[I := z.coords](Matrix I I ℝ)

/-- Square integer matrices on `coords`. -/
@[internal] def intGrid : NSA.Obj :=
  ★[I := z.coords](Matrix I I ℤ)

@[internal] def Scoped (u : ℝˢ) (A : z.realGrid) := ★(Guard u A)

@[internal] def gloss (A : z.intGrid) : z.realGrid := ★(pushZ A)

instance : CoeFun z.realGrid (fun _ => z.coords → z.coords → ℝˢ) where
  coe A i j := ★(A i j)

instance : Zero z.realGrid := ⟨★(0)⟩
open Classical in
instance : One z.realGrid := ⟨★(1)⟩
instance : Neg z.realGrid := ⟨fun A => ★(-A)⟩
instance : Add z.realGrid := ⟨fun A B => ★(A+B)⟩
instance : _root_.Sub z.realGrid := ⟨fun A B => ★(A-B)⟩
instance : Mul z.realGrid :=
  ⟨fun A B => ★[fin := z.finite](letI := @Fintype.ofFinite _ fin; A*B)⟩
instance : SMul ℕˢ z.realGrid :=
  ⟨fun a A => ★(a • A)⟩
instance : Zero z.intGrid := ⟨★(0)⟩
open Classical in
instance : One z.intGrid := ⟨★(1)⟩
instance : Neg z.intGrid := ⟨fun A => ★(-A)⟩
instance : Add z.intGrid := ⟨fun A B => ★(A+B)⟩
instance : _root_.Sub z.intGrid := ⟨fun A B => ★(A-B)⟩
instance : Mul z.intGrid :=
  ⟨fun A B => ★[fin := z.finite](letI := @Fintype.ofFinite _ fin; A*B)⟩
instance : SMul ℕˢ z.intGrid :=
  ⟨fun a A => ★(a • A)⟩

/-- `M` represents the integral `A` in kit coordinates. -/
@[internal] def Represents (M : z.intGrid) (A : z.mat) : Prop :=
  z.OK A ∧ ★[k := z.k, L := z.L, kit := z.kit, fin := z.finite](
    letI := @Fintype.ofFinite _ fin
    ∀ x, M.mulVec (kit.coord L x) = kit.coord L (Track.act A x))

end Params

/-- Grid action on the ambient wire. -/
structure GridMotor (z : Chassis) where
  strut : z.intGrid → z.sigX.Arr z.w z.w
  legal_strut : Legal strut
  strut_one : strut 1 = Knobs.id _
  strut_add (M N) : strut (M+N) = strut M + strut N
  strut_mul (M N) : strut (M*N) = (strut M).comp (strut N)
  strut_track {M A} : z.Represents M A → strut M = z.track A

attribute [legal] GridMotor.legal_strut

/-- Motor respecting the denominator and the section filtration (with shift). -/
structure GridAction {plain : Bool} (z : Sheets plain) extends GridMotor z.toChassis where
  den_img (M) : z.den.image (strut M) ≤ z.den
  image_strut {M x y u} :
    z.Scoped u (z.gloss M) → z.Width x → z.Width y → x + u/z.n ≤ₐ[z.sharp.v] y →
    (z.v x).image (strut M) ≤ z.v y

end OAI.NumberTheory.RankCircuits.Square
