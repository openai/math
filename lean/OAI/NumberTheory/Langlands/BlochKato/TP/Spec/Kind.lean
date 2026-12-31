module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Model
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Gap
public import OAI.NumberTheory.Langlands.BlochKato.TP.BandBasic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Packet kinds in tests

With the bits option, we can ask for variables of bit kind.
Still, for *testing* vanishing we need only target rectangles:
testing a bit amounts to testing its upper projection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

structure Bit (ι : Type) where
  p : Plain ι
  q : Plain ι
  nonneg : 0 ≤ q
  le : p ≤ (1/2 : ℝ) • q

inductive Kind (ι : Type) (bits : Prop)
  | rect (P : Rect ι)
  | bit (h : bits) (b : Bit ι)

variable {ι C T X : Type} {bits : Prop}

def Bit.P (b : Bit ι) : Rect ι :=
  ⟨_, _, Band.high_pos, Band.high.lo_le_hi, b.p⟩

def Kind.P : Kind ι bits → Rect ι
  | .rect P => P
  | .bit _ b => b.P

def Rect.band (P : Rect ι) : Band :=
  ⟨P.lo,P.hi,P.pos.le,P.le,P.pos.trans_le P.le⟩

theorem Rect.mass_nonneg [Fintype ι] (P : Rect ι) : 0 ≤ P.mass :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr (inv_anti₀
    (pow_pos P.pos _) (pow_le_pow_left₀ P.pos.le P.le _))) (Nat.cast_nonneg _))
    (Finset.prod_nonneg fun _ _ => le_max_right _ _)

variable [AddCommGroup C] [Lattice C] [CommRing X]

def Model.eval (M : Model C T X) {σ : Type} (g : σ → X) : Term T σ → X :=
  Term.eval (fun b => M.B.cut b) M.actor g

theorem Model.quiet_zero (M : Model C T X) : M.quiet 0 := fun _ _ => map_zero _

theorem Model.quiet_slice {M : Model C T X} {x} (hx : M.quiet x) (P : Rect ι) :
    M.B.slice P.band x = 0 :=
  M.B.slice_zero_of_below (hx _ P.pos)

variable [Module ℝ C]

def Model.packet (M : Model C T X) (F : Frame ι C) (P : Rect ι) :=
  M.B.wire P.band (F.j P.box)

structure Model.BitCondition (M : Model C T X) (F : Frame ι C) (b : Bit ι) (x : X)
    : Prop where
  below : M.B.cut 1 x = x
  eqn : M.B.cut 1 (x*x) = x
  high : M.B.slice .high x ∈ M.packet F b.P
  cone : ∀ a : ℝ, 0 < a → a ≤ 1 → M.B.cut a x ∈ M.B.box (a • F.j b.q)

def Model.domain (M : Model C T X) (F : Frame ι C) : Kind ι bits → Set X
  | .rect P => M.packet F P
  | .bit _ b => {x | M.BitCondition F b x}

theorem Model.zero_mem (M : Model C T X) (F : Frame ι C) (k : Kind ι bits) :
    0 ∈ M.domain F k := by
  cases k with
  | rect P => exact (M.packet F P).zero_mem
  | bit => constructor <;> simp

variable {M : Model C T X} {F : Frame ι C} {charge : T → C} {eqs : Set (Word T)}
    {k : Kind ι bits} {x : X}

theorem Model.slice_eq {P : Rect ι} (hx : x ∈ M.packet F P) : M.B.slice P.band x = x :=
  hx.1

theorem Model.slice_mem (hx : x ∈ M.domain F k) :
    M.B.slice k.P.band x ∈ M.packet F k.P := by
  cases k with
  | rect P => change x ∈ M.packet F P at hx; exact (M.slice_eq hx).symm ▸ hx
  | bit _ b => exact (show M.BitCondition F b x from hx).high

theorem Model.Valid.quiet_iff (h : M.Valid F charge eqs bits) (hx : x ∈ M.domain F k) :
    M.quiet x ↔ M.B.slice k.P.band x = 0 := by
  refine ⟨fun q => M.quiet_slice q _, fun hs => ?_⟩
  cases k with
  | rect P =>
    rw [(M.slice_eq (show x ∈ M.packet F P from hx)).symm.trans hs]
    exact M.quiet_zero
  | bit hbit b =>
    change M.BitCondition F b x at hx
    apply h.idem hbit
    change M.B.cut 1 x - M.B.cut (1/2) x = 0 at hs
    rw [hx.below] at hs
    have lo : M.B.Below (1/2) x := (sub_eq_zero.mp hs).symm
    have mul := lo.mul lo
    rw [add_halves] at mul
    exact mul.eq.symm.trans hx.eqn

theorem Model.Valid.quiet_eval (h : M.Valid F charge eqs bits)
    {σ : Type} (p : Term T σ) (g : σ → X) (hg : ∀ i, M.quiet (g i)) :
    M.quiet (M.eval g p) := by
  unfold eval
  induction p with
  | var i => exact hg i
  | atom t => exact fun _ hb => (h.static t).below hb
  | int n =>
    have hs := M.B.mem_static.mp (intCast_mem M.B.static n)
    exact fun _ hb => hs.below hb
  | add _ _ hp hq =>
    intro b hb; rw [Term.eval,map_add,hp b hb,hq b hb]
  | mul _ _ hp hq =>
    intro b hb
    have e := M.B.mul_below_pos (half_pos hb) (half_pos hb)
      (hp _ (half_pos hb)) (hq _ (half_pos hb))
    rwa [add_halves] at e
  | cut _ _ hp =>
    intro b hb; rw [Term.eval, M.B.cut_comm, hp b hb]

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
