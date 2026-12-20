module

public import OAI.NumberTheory.BSD.C06.Decor.Form
public import OAI.NumberTheory.BSD.C03.Form.Prod
public import OAI.NumberTheory.BSD.C06.Lex.Width
public import OAI.NumberTheory.BSD.C06.Lex.Sec
public import OAI.NumberTheory.BSD.AG.Marks.Defs

-- For performance of Module Kalg synthesis.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD
open AG

section

variable {E : Geo} {J : Scope}

namespace LexMod

variable {C : Stage} (F : LexMod (widthChart E J) C)

abbrev stepCol (W : Width) (i : Axis) :
    F.eval W ⟶ₒ F.eval (W + 2 • i.sq) ×ₒ F.eval (W + 2 • i.sq) :=
  (F.act W _ (markZ E i ^ 2)).prod (F.act W _ (markX E i))

/-- The pencil row with leftmost width W. Source object at the next width. -/
abbrev stepRow (W : Width) (i : Axis) :
    F.eval (W + 2 • i.sq) ×ₒ F.eval (W + 2 • i.sq) ⟶ₒ
    F.eval (W + 2 • i.sq + 2 • i.sq) :=
  (F.act _ _ (-markX E i)).desc (F.act _ _ (markZ E i ^ 2))

end LexMod

variable {A : AC} {F : LexMod (widthChart E J) A.G}

namespace BLex.Form

variable (m : Form A F)

abbrev eval (W : Width) : A.Form (F.eval W) := m.obj (.ofTag W)

theorem integral_act (U V : Width) (s : MarkVal) :
    (m.eval U).Integral (m.eval V) (F.act U V s) :=
  m.map_integral _ _ _

theorem integral_stepCol (W : Width) (i : Axis) :
    let y := m.eval (W + 2 • i.sq)
    (m.eval W).Integral (y.prod y) (F.stepCol W i) :=
  (m.integral_act ..).prod (m.integral_act ..)

theorem integral_stepRow (W : Width) (i : Axis) :
    let y := m.eval (W + 2 • i.sq)
    (y.prod y).Integral (m.eval (W + 2 • i.sq + 2 • i.sq)) (F.stepRow W i) :=
  (m.integral_act ..).desc (m.integral_act ..)

abbrev IsAcyclic (W : Width) : Prop := m.toBLex.over.IsAcyclic W
abbrev Good (W : Width) : Prop := m.toBLex.over.Good W
abbrev GoodPD : Prop := m.toBLex.over.GoodPD
abbrev HasGood : Prop := m.toBLex.over.HasGood

variable {m} {W : Width}

theorem IsAcyclic.gen (h : m.IsAcyclic W) : F.IsAcyclic W :=
  Acyclic.gen h

theorem Good.gen (h : m.Good W) : F.Good W :=
  ⟨h.valid, fun d => IsAcyclic.gen (h.acyclic_add d)⟩

theorem GoodPD.gen (h : m.GoodPD) : F.GoodPD :=
  fun V hv hp => Good.gen (h V hv hp)

theorem HasGood.gen (h : m.HasGood) : F.HasGood :=
  h.imp fun _ => Good.gen

end BLex.Form

namespace AC.Decor

variable {D : A.Decor}

namespace Lift

variable (d : D.Lift F)

abbrev eval (W : Width) : D.Mark (F.eval W) := d.obj (.ofTag W)

theorem allows_act (U V : Width) (s : MarkVal) :
    (d.eval U).Allows (d.eval V) (F.act U V s) :=
  d.map_allows _ _ _

end Lift

namespace Coat

variable {m : BLex.Form A F} (c : D.Coat m)

abbrev eval (W : Width) (h : m.IsAcyclic W) : D.Mark (F.eval W) :=
  c.obj (.ofTag W) h

theorem allows_act (U V : Width) (hU : m.IsAcyclic U) (hV : m.IsAcyclic V) (s : MarkVal) :
    (c.eval U hU).Allows (c.eval V hV) (F.act U V s) :=
  c.map_allows _ _ _ _ _

@[simp] theorem form_eval (W : Width) (h : m.IsAcyclic W) :
    (c.eval W h).form = m.eval W :=
  c.form_obj _ _

end Coat
end AC.Decor

end

section

variable {E : Geo} {J : Scope} {A : AC}

structure DecorGridFacts (F : LexMod (widthChart E J) A.G) : Prop where
  short {W : Width} {i : Axis} :
    GoodWidthIn J W → i ∈ J → F.IsAcyclic W →
    (F.stepCol W i).Short (F.stepRow W i)
  embeds (m : BLex.Form A F) {W : Width} {i : Axis} :
    GoodWidthIn J W → i ∈ J →
    let y := m.eval (W + 2 • i.sq)
    (m.eval W).Embeds (y.prod y) (F.stepCol W i)
  projects {m : BLex.Form A F} {W : Width} {i : Axis} :
    GoodWidthIn J W → i ∈ J → m.IsAcyclic W →
    let y := m.eval (W + 2 • i.sq)
    (y.prod y).Projects (m.eval (W + 2 • i.sq + 2 • i.sq)) (F.stepRow W i)
  acyclic (m : BLex.Form A F) {R : Set Width} (h : IsGrid J R) :
    (∀ W ∈ R, ∀ i : Axis, i ∈ J →
      let y := m.eval (W + 2 • i.sq)
      (y.prod y).Projects (m.eval (W + 2 • i.sq + 2 • i.sq)) (F.stepRow W i)) →
    ∀ W ∈ R, m.IsAcyclic W
  exact_grid (m : BLex.Form A F) {R : Set Width} :
    IsGrid J R →
    (∀ W ∈ R, ∀ i : Axis, i ∈ J → W - 2 • i.sq ∈ R) →
    (∀ W ∈ R, m.IsAcyclic W) →
    m.Exact
  extend {R : Set Width} (h : IsGrid J R) (x : ∀ W ∈ R, A.Form (F.eval W)) :
    (∀ U V hU hV s, s ∈ marks E (V - U) →
      (x U hU).Integral (x V hV) (F.act U V s)) →
    (∀ W hW (i : Axis) (hi : i ∈ J),
      let y := x _ (h.step hW hi)
      (x W hW).IsStrict (y.prod y) (F.stepCol W i)) →
    ∃ m : BLex.Form A F, ∀ W hW, m.eval W = x W hW

end

class DecorGridAPI : Prop where
  cogen (E : Geo) {J : Scope} {R : Set Width} :
    IsGrid J R → LexMod.Cogen (fun W : R => widthTag E J W)
  marker {E : Geo} {J : Scope} {U V : Width} :
    GoodWidthIn J U → GoodWidthIn J V →
    ∀ f, ∃ s ∈ marks E (V - U),
      decodeHom (tagLine E J U) (tagLine E J V) s = f
  facts {E : Geo} {J : Scope} {A : AC} (F : LexMod (widthChart E J) A.G) :
    DecorGridFacts F

end OAI.NumberTheory.BSD
