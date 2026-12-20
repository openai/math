module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkOps
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Core
public import OAI.NumberTheory.BSD.RADCOM.C09.Relax.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology

variable {ι : Type*} (U : Ultrafilter ι) (W : ι → Coh) (V : Coh)

/-- Admissibility for the bundle limit. -/
structure Adm (A : ∀ i, (W i).C.Ob) : Prop where
  bundle : ∀ᶠ i in U, (W i).Bundle (A i)
  ui : SLaw.UI (fun i => (W i).slope (A i)) U

variable [Small.{1} ι] [UPTheory]

/-- Raw criterion on the bundle passing relation relative to a
prescribed generic cone. -/
structure Ultra.PassLaw (g : (UP U (fun i => (W i).G)).Map V.G)
    [g.Total] [g.PP] [g.Sym]
    (Pass : ((i : ι) → (W i).C.Ob) → g.UPLink → V.C.Ob → Prop) : Prop where
  typed {A l B} : Pass A l B →
    Adm U W A ∧ (∀ᶠ i in U, (W i).η.ob (A i) = l.src i) ∧
      V.Bundle B ∧ V.η.ob B = l.tgt
  exists_pass {A} (h : Adm U W A) (l : g.UPLink)
    (e : ∀ᶠ i in U, (W i).η.ob (A i) = l.src i) : ∃ B, Pass A l B
  exists_src {B} : V.Bundle B → ∃ A l, Pass A l B
  relax {A l B} : Pass A l B →
    Deg.Relax U l.Cut (fun i => (W i).D (A i)) (V.D B)
  pass_zero : Pass 0 0 0
  pass_one : Pass 1 1 1
  pass_mul {A l B C m D} :
    Pass A l B → Pass C m D → Pass (A * C) (l*m) (B * D)
  pass_plus {A l B C m D} :
    Pass A l B → Pass C m D → Pass (fun i => A i ⊞ C i) (l.plus m) (B ⊞ D)

/-- A witness for V as ultraproduct of (W i) (raw interface).

The generic functor g is a length-preserving equivalence from
the generic UP. `Pass A l B` if B is the limit bundle of
the admissible family A using link l over it.

Use under Core throughout. -/
structure Ultra where
  g : (UP U (fun i => (W i).G)).Map V.G
  [total : g.Total]
  [pp : g.PP]
  [sym : g.Sym]
  [isEquiv : g.IsEquiv]
  [lp : g.LengthPreserving]
  Pass : ((i : ι) → (W i).C.Ob) → g.UPLink → V.C.Ob → Prop
  passLaw : Ultra.PassLaw U W V g Pass

namespace Ultra
attribute [instance] total pp sym isEquiv lp

variable {U W V} (L : Ultra U W V)

/-- Bundle link: passing bundle data in the limit L.

Src and tgt generic typing oriented from generic fiber of bundle
to link, see `eta_src`, `eta_tgt`. -/
structure BLink where
  src : ∀ i, (W i).C.Ob
  tgt : V.C.Ob
  g : L.g.UPLink
  pass : L.Pass src g tgt

variable {L}
namespace BLink

variable (a b : L.BLink)

theorem ext {a b : L.BLink} (hs : a.src = b.src) (ht : a.tgt = b.tgt)
    (hg : a.g = b.g) : a = b := by
  cases a; cases b; cases hs; cases ht; cases hg; rfl

theorem adm : Adm U W a.src := (L.passLaw.typed a.pass).1

theorem bundle_src : ∀ᶠ i in U, (W i).Bundle (a.src i) := a.adm.bundle

theorem bundle_tgt : V.Bundle a.tgt := (L.passLaw.typed a.pass).2.2.1

theorem eta_src : ∀ᶠ i in U, (W i).η.ob (a.src i) = a.g.src i := (L.passLaw.typed a.pass).2.1

theorem eta_tgt : V.η.ob a.tgt = a.g.tgt := (L.passLaw.typed a.pass).2.2.2

theorem relax : Deg.Relax U a.g.Cut (fun i => (W i).D (a.src i)) (V.D a.tgt) :=
  L.passLaw.relax a.pass

/-- Recovering representatives of a regular generic cut. -/
structure Recover (X : ∀ i, (W i).G.Cut) (Y : V.G.Cut) : Prop where
  cut : a.g.Cut X Y
  reg : V.Reg a.tgt Y
  ev : ∀ᶠ i in U, (W i).Reg (a.src i) (X i)
  lim : Tendsto (fun i => (W i).deg (a.src i) (X i)) U (𝓝 (V.deg a.tgt Y))

theorem recover_iff {X Y} : a.Recover X Y ↔
    Deg.Recover U a.g.Cut (fun i => (W i).D (a.src i)) (V.D a.tgt) X Y :=
  ⟨fun h => ⟨h.cut, h.reg, h.ev, h.lim⟩, fun h => ⟨h.rep, h.reg, h.ev, h.lim⟩⟩

theorem exists_recover {Y} (h : V.Reg a.tgt Y) : ∃ X, a.Recover X Y := by
  obtain ⟨X, hX⟩ := a.relax.upper h
  exact ⟨X, a.recover_iff.mpr hX⟩

/-- The limit of bundle arrows. -/
structure Arr (f : ∀ i, (W i).C.Arr) (g : V.C.Arr) : Prop where
  host : ∀ᶠ i in U, f i :ₒ a.src i ⟶ b.src i
  on : g :ₒ a.tgt ⟶ b.tgt
  eta : a.g.Arr b.g (fun i => (W i).η.arr (f i)) (V.η.arr g)

def arr (f : ∀ i, (W i).C.Arr) : V.C.Arr :=
  V.lift a.tgt b.tgt (a.g.arr b.g (fun i => (W i).η.arr (f i)))

instance : Zero L.BLink := ⟨⟨_, _, _, L.passLaw.pass_zero⟩⟩
instance : One L.BLink := ⟨⟨_, _, _, L.passLaw.pass_one⟩⟩

instance : Mul L.BLink := ⟨fun a b => ⟨_, _, _, L.passLaw.pass_mul a.pass b.pass⟩⟩

def plus (a b : L.BLink) : L.BLink := ⟨_, _, _, L.passLaw.pass_plus a.pass b.pass⟩

@[simp] theorem src_zero : (0 : L.BLink).src = 0 := rfl
@[simp] theorem tgt_zero : (0 : L.BLink).tgt = 0 := rfl
@[simp] theorem g_zero : (0 : L.BLink).g = 0 := rfl
@[simp] theorem src_one : (1 : L.BLink).src = 1 := rfl
@[simp] theorem tgt_one : (1 : L.BLink).tgt = 1 := rfl
@[simp] theorem g_one : (1 : L.BLink).g = 1 := rfl
@[simp] theorem src_mul : (a * b).src = a.src * b.src := rfl
@[simp] theorem tgt_mul : (a * b).tgt = a.tgt * b.tgt := rfl
@[simp] theorem g_mul : (a * b).g = a.g * b.g := rfl
@[simp] theorem src_plus : (a.plus b).src = fun i => a.src i ⊞ b.src i := rfl
@[simp] theorem tgt_plus : (a.plus b).tgt = a.tgt ⊞ b.tgt := rfl
@[simp] theorem g_plus : (a.plus b).g = a.g.plus b.g := rfl

instance : Monoid L.BLink where
  mul_assoc _ _ _ := ext (mul_assoc ..) (mul_assoc ..) (mul_assoc ..)
  one_mul _ := ext (one_mul _) (one_mul _) (one_mul _)
  mul_one _ := ext (mul_one _) (mul_one _) (mul_one _)

end BLink

/-- A.e. passing family and a link over it give a bundle link. -/
def mkBLink (L : Ultra U W V) {A} (h : Adm U W A) (l : L.g.UPLink)
    (e : ∀ᶠ i in U, (W i).η.ob (A i) = l.src i) : L.BLink :=
  ⟨A, _, l, (L.passLaw.exists_pass h l e).choose_spec⟩

theorem surj_tgt (L : Ultra U W V) {B} (h : V.Bundle B) : ∃ a : L.BLink, a.tgt = B := by
  obtain ⟨A,l,p⟩ := L.passLaw.exists_src h
  exact ⟨⟨A,B,l,p⟩, rfl⟩

end Ultra
end OAI.NumberTheory.BSD.RADCOM.Coh
