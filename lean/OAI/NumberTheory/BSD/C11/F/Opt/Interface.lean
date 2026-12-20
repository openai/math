module

public import OAI.NumberTheory.BSD.C11.C.Lift.TransverseRep
public import OAI.NumberTheory.BSD.C11.F.ColProbe
public import OAI.NumberTheory.BSD.C11.F.Line
public import OAI.NumberTheory.BSD.C11.F.Resolve.Defs
public import OAI.NumberTheory.BSD.C11.H.W.Pale
public import OAI.NumberTheory.BSD.C11.Script.QWindows
public import OAI.NumberTheory.BSD.C12.Action.Defs
public import OAI.NumberTheory.BSD.Prob.Degree.Splits

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BSD.C11
open ShaFiniteness Stage AG AuxGeom MeasureTheory
open scoped Quaternion AuxFast

section

variable {ι : Type} [Fintype ι] {G : Stage} [G.Full] {X : G.Obj}
    (β : Set.Ioc (0 : ℝ) 1)
    (D : QColumn (ι × Fin 2) X)
    {F : LexMod (powChart (ι × Fin 2)) G} (A : F.Rep D.domain)

structure FValid : Prop where
  pale : D.Pale β
  tv : TransverseRep D.win A
  base_iso : ∃ e : F.base ≅ₒ X, ∀ p, (D.win.probe p).Isom A.base.expr D.port.expr e

lemma FValid.valid {β D A} (h : FValid (F := F) (X := X) β D A) : A.QValid D.win :=
  h.tv.valid

lemma FValid.exact {β D A} (h : FValid (F := F) (X := X) β D A) : F.Exact :=
  h.tv.exact

variable {α : Type} [MeasurableSpace α] [Nonempty α]

structure FResolved (x : Label F.base.Cut α) (v : α → Score ι) : Prop where
  homRank : F.HomRank
  act : F.Act x
  splits (V) (p) : (F.label x V).All ((D.wd (A.obj V)).probe p).Splits
  integrable : Integrable v x.mass
  measurable : Measurable v
  score_ae : ∀ᵐ a ∂x.mass, IsScore (v a)
  resolved (r : Frame2) (L K : Double ι) (z : ι → ℍ) :
    ((D.wd (A.sec (r.pure L K).line)).probe (colProbe r.x z)).Resolved
      (F.label x (.ofVB (r.pure L K).line.vb)) (fun a => Score.test z L (v a))

variable {D A}

lemma FResolved.splits_base {x : Label F.base.Cut α} {v : α → Score ι} (h : FResolved D A x v)
    (p) : x.All ((D.wd A.base).probe p).Splits := by
  rw [← h.act.label_base h.homRank]
  exact h.splits _ p

end

class PureResolution : Prop where
  exists_resolved {ι : Type} [Fintype ι] [Nonempty ι] {G : Stage} [G.Full] {X : G.Obj}
    {β : Set.Ioc (0 : ℝ) 1} {D : QColumn (ι × Fin 2) X}
    {F : LexMod (powChart (ι × Fin 2)) G} {A : F.Rep D.domain}
    (h : FValid β D A) {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    (y : Label F.base.Cut α) (hy : F.Act y) (sy : ∀ p, y.All ((D.wd A.base).probe p).Splits) :
    ∃ x : Label F.base.Cut (Score ι × α), x.map Prod.snd = y ∧ FResolved D A x Prod.fst

section

variable {ι : Type} [Fintype ι] {G : Stage} [G.Full] {X Y : G.Obj}
    (β : Set.Ioc (0 : ℝ) 1)
    (D : QColumn ι X)

structure ClearPane (w : D.Win Y) : Prop where
  neutral : (D.wd w).Neutral
  ei : ((D.wd w).real β).EI 0
  sub {Z : G.Obj} (v : D.Win Z) (f : Z ⟶ₒ Y)
    (hf : ∀ p, (D.win.probe p).SatMono v.expr w.expr f)
    (hz : (D.wd w).d f.range = 0) :
    (D.wd v).Neutral ∧ ((D.wd v).real β).EI 0

end

class PureEI : Prop where
  clear {ι : Type} [Fintype ι] {G : Stage} [G.Full] {X : G.Obj}
    {β : Set.Ioc (0 : ℝ) 1} {D : QColumn (ι × Fin 2) X}
    {F : LexMod (powChart (ι × Fin 2)) G} {A : F.Rep D.domain}
    (h : FValid β D A) (V) (n : ℕ) (e : V ≃ᵥ VB.pi (fun _ : Fin n => Line.vb 0)) :
    ClearPane β D (A.on V)

end OAI.NumberTheory.BSD.C11
