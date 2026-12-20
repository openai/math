module
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Shape
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Defs
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Bare
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.WaveCfg
public import OAI.NumberTheory.BSD.RADCOM.C12.FrameSet

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Ferry
open Sheet Diag
open scoped Quaternion

/-! ## Displays -/

variable {D : Coh} [D.Strict]
variable {S T R : Shell D.G}

/-- Displaying a chart c after padding by Q on the left.
The last three properties follow (on lawful charts) from the others. -/
structure Display (Q : D.G.Ob) (c : Chart S ℝ) (d : S.F → D.C.Ob) : Prop where
  rk : Q.rk = 1
  form {A} : S.Ok A → D.Form (d A) (Q * S.η A)
  reg {A x} : c.Reg A x → D.Reg (d A) (Q.full * x)
  deg {A x} : c.Reg A x → D.deg (d A) (Q.full * x) = c.deg A x
  plus {A B} : S.Ok A → S.Ok B →
    D.Isom (d (S.plus A B)) (d A ⊞ d B) (Q.mulPlus (S.η A) (S.η B))
  integral {A B f} : c.Integral A B f → D.Integral (d A) (d B) (Q.id * f)
  tight {A B f} : c.Tight A B f → D.chart.Tight (d A) (d B) (Q.id * f)
  isom {A B f} : c.Isom A B f → D.Isom (d A) (d B) (Q.id * f)

/-- Product compatibility of displays with pads Q, Q', Q * Q'. -/
def Pairs (Q Q' : D.G.Ob) (b : S.Box T R)
    (d : S.F → D.C.Ob) (d' : T.F → D.C.Ob) (m : R.F → D.C.Ob) : Prop :=
  ∀ ⦃A B⦄, S.Ok A → T.Ok B →
    D.Isom (m (b.box A B)) (d A * d' B) (Q.interchange Q' (S.η A) (T.η B))

variable {ι : Type*} {G : QGroup}

section Pack

variable [UPTheory] [Small.{1} ι] {U : Ultrafilter ι} {W V : Coh} [W.Strict] [V.Strict]
variable {F : W.Strong V} {L : Joint U V D}

/-- Packs for a displayed chart. -/
structure Packed (Q : D.G.Ob) (c : Chart S ℝ) (d : S.F → D.C.Ob)
    (p : S.F → Pack F L) : Prop where
  tgt {A} : S.Ok A → (p A).tgt = d A
  wit {A x} : c.Reg A x → (p A).Wit (Q.full * x)
  plus {A B} : S.Ok A → S.Ok B →
    (p (S.plus A B)).Isom (p A + p B) (Q.mulPlus (S.η A) (S.η B))
  graph {A B f} : c.Integral A B f → (p A).Graph (p B) (Q.id * f)
  isom {A B f} : c.Isom A B f → (p A).Isom (p B) (Q.id * f)

def PackPairs (Q Q' : D.G.Ob) (b : S.Box T R)
    (p : S.F → Pack F L) (p' : T.F → Pack F L) (n : R.F → Pack F L) : Prop :=
  ∀ ⦃A B⦄, S.Ok A → T.Ok B →
    (n (b.box A B)).Isom (p A * p' B) (Q.interchange Q' (S.η A) (T.η B))

end Pack

/-! ## Dials -/

abbrev Dial (G : QGroup) (ι : Type*) := WaveCfg (ZSeq G ι) ℍˣ

namespace Dial

/-- Effective quaternion. -/
def val (m : Dial G ι) (U : Ultrafilter ι) : ℍ :=
  match m with
  | .blank => 0
  | .H q => q.val
  | .V q z => q.val * (z.lim U).s

variable (U : Ultrafilter ι)

@[simp] lemma val_blank : val (G := G) .blank U = 0 := rfl

@[simp] lemma val_H (q) : val (G := G) (.H q) U = q.val := rfl

@[simp] lemma val_V (q) (z : ZSeq G ι) : val (.V q z) U = q.val * (z.lim U).s := rfl

lemma val_V_one (q) : val (G := G) (.V q 1) U = q.val := by simp

end Dial

@[simp] def _root_.OAI.NumberTheory.BSD.RADCOM.C12.Setting.dial : C12.Setting (ZSeq G ι) → Dial G ι
  | .hor q => .H q
  | .vert q z => .V q z

@[simp] lemma _root_.OAI.NumberTheory.BSD.RADCOM.C12.Setting.val_dial (ρ : C12.Setting (ZSeq G ι))
    (U : Ultrafilter ι) :
    ρ.dial.val U = ρ.val fun z => (z.lim U).s := by
  cases ρ <;> rfl

/-! ## Palette -/

open OAI.NumberTheory.HeckeWeil.AR in
/-- Prefix criterion: H call agrees with vertical
at a common witnessed optimizer. -/
structure PrefixAt {α : Type*} [Len α] [Preorder α] [Nonempty α]
    (d h v : Deg α ℝ) (out : α → Prop) (t : ℝ) : Prop where
  lhs : h.lo t = h.hi t
  rhs : v.lo t = v.hi t
  call {x} : out x → h.Opt t x → v.Opt t x → h.H t = d.H t

variable [UPTheory] [Small.{1} ι] {U : Ultrafilter ι} {W V : Coh} [W.Here] [V.Strict]

/-- A family of unary and pair displays, with witnessing packs
(on H/blank choices) and shift (for readiness). -/
structure Palette (G : QGroup) (F : W.Strong V) (L : Joint U V D)
    (S T : Shell D.G) where
  Q : D.G.Ob
  unary : Dial G ι → S.F → D.C.Ob
  pair : Dial G ι → Dial G ι → T.F → D.C.Ob
  pack : Dial G ι → S.F → Pack F L
  pairPack : Dial G ι → Dial G ι → T.F → Pack F L
  shift : ℍˣ → ι → ℝ

namespace Palette

variable {F : W.Strong V} {L : Joint U V D} {Φ : CoreAction W G}
variable (p : Palette G F L S T)

structure Valid (M : Rig F L Φ)
    (c : ℍ → Chart S ℝ) (d : ℍ → ℍ → Chart T ℝ)
    (b : S.Box S T) : Prop where
  unary (m : Dial G ι) : Display p.Q (c (m.val U)) (p.unary m)
  pair (m n : Dial G ι) : Display (p.Q * p.Q) (d (m.val U) (n.val U)) (p.pair m n)
  pairs (m n) : Pairs p.Q p.Q b (p.unary m) (p.unary n) (p.pair m n)
  pack (m : Dial G ι) : m.IsH → Packed p.Q (c (m.val U)) (p.unary m) (p.pack m)
  pairPack (m n : Dial G ι) : m.IsH → n.IsH →
    Packed (p.Q * p.Q) (d (m.val U) (n.val U)) (p.pair m n) (p.pairPack m n)
  packPairs (m n : Dial G ι) : m.IsH → n.IsH →
    PackPairs p.Q p.Q b (p.pack m) (p.pack n) (p.pairPack m n)
  nl {A} : S.Ok A → (p.pack .blank A).NL
  ready {A} : S.Ok A → ∀ q,
    M.Ready (p.shift q) (p.pack .blank A) (fun z => p.unary (.V q z) A)
  dense_prefix {A} : S.Ok A →
    _root_.Dense {t | PrefixAt ((c 1).D A)
      (D.D (p.unary (.H 1) A)) (D.D (p.unary (.V 1 1) A))
      (p.pack .blank A).Wit t}

def Neutral (A : S.F) : Prop := ∀ m, D.Neutral (p.unary m A)

end Palette
end OAI.NumberTheory.BSD.RADCOM.C11.Ferry
