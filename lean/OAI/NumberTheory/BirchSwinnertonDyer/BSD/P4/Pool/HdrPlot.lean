module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HdrLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP.TensorCoherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Armed

/-!
# Plotting horizontal identifications
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory Log

/-- Parameters for plotting a horizontal identification. -/
structure Layout (C : Context) {I : Type} (b : Budget I) where
  pool : I → Pool C
  spur : I → Set ℝ
  disjoint i : Disjoint (spur i) (pool i).supp
  light : b.Light

namespace Layout

variable {C : Context} {I : Type} {b : Budget I} (q : Layout C b)

local notation "M" => C.R.paletteAQ.live
local notation "L" => C.R.W.plotAQ

abbrev Slot := VP L b (fun i => M (q.spur i))

theorem cross (i) :
    Cross (M (q.spur i)) (M (q.pool i).supp) (M (q.spur i ∪ (q.pool i).supp)) :=
  (M).crossUnion (q.disjoint i)

theorem showsFactor (V : Primary) :
    (L).ShowsObj b (fun i => M (q.pool i).supp) (fun i => ((q.pool i).D V).rational) :=
  ((showsD C V).pull q.pool (Pack.zero_le q.light) (fun _ => le_rfl)).map C.R.W.aAQHom
    (fun _ _ => C.R.aAQ_mem_aqSupport.mpr)

abbrev factor (V : Primary) := (q.showsFactor V).vp

abbrev PackIso (V : Primary) (X Y : q.Slot) :=
  (VP.tensor q.cross).obj X (q.factor V) ≅
  (VP.enlarge (fun i => (q.cross i).left)).obj Y

abbrev Cue (V : Primary) (X Y : q.Slot) :=
  ∀ i, Native C V (X.raw i) (Y.raw i)

abbrev tens (V : Primary) (X : q.Slot) :=
  (VP.tensor q.cross).obj X (q.factor V)

abbrev wide (Y : q.Slot) :=
  (VP.enlarge (fun i => (q.cross i).left)).obj Y

variable (V : Primary) (X Y : q.Slot)

/-- An AQ VP isomorphism given by the canonical knots. -/
structure HdrPlot (j : q.Cue V X Y) : Prop where
  law i : (q.pool i).HdrLaw (j i) (q.spur i)
  hom : VP.Good (q.tens V X) (q.wide Y) (fun i => (law i).tight.iso.hom)
  inv : VP.Good (q.wide Y) (q.tens V X) (fun i => (law i).tight.iso.inv)

variable {q V X Y} {j : q.Cue V X Y}

namespace HdrPlot

variable (h : q.HdrPlot V X Y j)
include h

def iso : q.PackIso V X Y where
  hom := ⟨fun i => (h.law i).tight.iso.hom, fun i => (h.law i).over.hom, h.hom⟩
  inv := ⟨fun i => (h.law i).tight.iso.inv, fun i => (h.law i).over.inv, h.inv⟩
  hom_inv_id := VP.Hom.ext fun i => (h.law i).tight.iso.hom_inv_id
  inv_hom_id := VP.Hom.ext fun i => (h.law i).tight.iso.inv_hom_id

theorem hom_matrix (i) :
    (h.iso.hom.raw i).matrix = ((q.pool i).hdr (j i)).hom.matrix := rfl

theorem inv_matrix (i) :
    (h.iso.inv.raw i).matrix = ((q.pool i).hdr (j i)).inv.matrix := rfl

theorem tame (hx : X.IsConcrete) (hy : Y.IsConcrete) :
    Knot.Tame L b (fun i => (q.pool i).hdr (j i)) := by
  have xx : (q.tens V X).IsConcrete := hx.tensor q.cross rfl
  have yy : (q.wide Y).IsConcrete := hy.enlarge _
  exact ⟨(VP.good_iff_concrete xx yy _).mp h.hom, (VP.good_iff_concrete yy xx _).mp h.inv⟩

end HdrPlot

variable (q)

/-- Knot associated to a prospective isomorphism. -/
@[instance_reducible]
def knot (e : q.PackIso V X Y) (i : I) :
    Knot (X.raw i) ((q.pool i).D V).rational (Y.raw i) :=
  Knot.ofIso (q.cross i) (A := X.overObj i) (B := (q.factor V).overObj i)
    ((VP.eval i).mapIso e)

theorem knot_tight (e : q.PackIso V X Y) (i) :
    (q.knot e i).Tight :=
  Knot.tight_ofIso (q.cross i) (A := X.overObj i) (B := (q.factor V).overObj i)
    ((VP.eval i).mapIso e)

theorem knot_over (e : q.PackIso V X Y) (i) :
    (q.knot e i).Over (M (q.spur i ∪ (q.pool i).supp)) :=
  ⟨e.hom.over i,e.inv.over i⟩

theorem plot_of_reads (e : q.PackIso V X Y)
    (hr : ∀ i, (q.pool i).Reads (j i) (q.knot e i))
    (ho : ∀ i, (j i).Over (q.spur i)) :
    q.HdrPlot V X Y j := by
  have eq i := (hr i).hdr_eq (q.disjoint i) (ho i).src
  have law i : (q.pool i).HdrLaw (j i) (q.spur i) :=
    ⟨(hr i).horizontal, ho i, q.disjoint i, (eq i).symm ▸ q.knot_over e i⟩
  have h1 : e.hom.raw = fun i => (law i).tight.iso.hom :=
    funext fun i => Proj.Hom.ext_matrix (congrArg (·.hom.matrix) (eq i).symm)
  have h2 : e.inv.raw = fun i => (law i).tight.iso.inv :=
    funext fun i => Proj.Hom.ext_matrix (congrArg (·.inv.matrix) (eq i).symm)
  exact ⟨law, by rw [← h1]; exact e.hom.good, by rw [← h2]; exact e.inv.good⟩

end Layout
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
