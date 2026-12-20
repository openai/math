module

public import OAI.NumberTheory.BSD.Central.Point.RegularOps
public import OAI.NumberTheory.BSD.C03.SyncProj
public import OAI.NumberTheory.BSD.Prob.Scaling

/-!
# Specializing labels at a point
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj MeasureTheory
open AC

variable {A : AC} [A.Tensor]
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

namespace AC.Point

variable (P : A.Point) (B : A.Bundle)

theorem spec_grade : ShaFiniteness.Grade 1 (P.spec B) where
  nonneg := zero_le_one
  top := P.spec_top B
  mono := P.spec_mono B
  len_eq _ := by simp

theorem adapted_iff_rigid (p : Cell B.Cut) :
    p.Adapted (P.spec B) ↔ P.Rigid B p.yes p.no := by
  rw [(P.spec_grade B).adapted_iff_sup, Rigid, p.sup_eq_top, spec_top]

theorem regular_proj_iff (p : Cell B.Cut) :
    P.Regular B B p.proj ↔ p.Adapted (P.spec B) :=
  (P.chart.exists_sync_proj_iff p).trans <|
    ⟨fun h => ⟨h.inf_eq_bot, h.sup_eq_top⟩,
     fun h => ⟨disjoint_iff.mpr h.1,codisjoint_iff.mpr h.2⟩⟩

theorem sync_proj (p : Cell B.Cut) (h : p.Adapted (P.spec B)) :
    P.Sync B B p.proj (p.push (P.spec B)).proj := by
  refine (P.chart.sync_proj_iff p).mpr ⟨?_, (Cell.ker_proj _).trans h.no⟩
  change Hom.IsProj _ (P.spec B p.yes)
  rw [← h.yes]
  exact Cell.isProj _

end AC.Point

namespace Label

def AtPoint (P : A.Point) (B : A.Bundle) (x : Label B.Cut α) : Prop :=
  x.All (Cell.Adapted (P.spec B))

def atPoint (P : A.Point) (B : A.Bundle) (x : Label B.Cut α) :
    Label (P.obj B).Cut α :=
  (P.spec_grade B).label x

variable {P : A.Point} {B D : A.Bundle} {x : Label B.Cut α}

theorem atPoint_iff_regular :
    x.AtPoint P B ↔ ∀ s, P.Regular B B (x.proj s) :=
  forall_congr' fun _ => (P.regular_proj_iff ..).symm

theorem atPoint_iff_rigid :
    x.AtPoint P B ↔ ∀ s, P.Rigid B (x.cell s).yes (x.cell s).no :=
  forall_congr' fun _ => P.adapted_iff_rigid ..

theorem atPoint_of_generateFrom {S : Set (Set α)}
    (hg : ‹MeasurableSpace α› = MeasurableSpace.generateFrom S)
    (h : ∀ s ∈ S, (x.cell s).Adapted (P.spec B)) :
    x.AtPoint P B :=
  all_of_generateFrom hg (P.spec_grade B).adapted_closed h

@[simp] theorem const_all_atPoint (P : A.Point) (B : A.Bundle) (a : α) :
    (const a).AtPoint P B :=
  const_all a (P.spec_grade B).adapted_closed

@[simp] theorem gen_all_atPoint (B : A.Bundle) (x : Label B.Cut α) :
    x.AtPoint A.genPoint B :=
  atPoint_iff_regular.mpr (fun _ => Point.gen_regular ..)

namespace AtPoint

variable (h : x.AtPoint P B)

include h

theorem push : x.Push (P.spec B) (x.atPoint P B) :=
  (P.spec_grade B).push_label h

theorem ev (s) : (x.atPoint P B).ev s = P.spec B (x.ev s) := h.push.ev s

theorem regular (s) : P.Regular B B (x.proj s) :=
  atPoint_iff_regular.mp h s

theorem sync_proj (s) : P.Sync B B (x.proj s) ((x.atPoint P B).proj s) := by
  rw [Label.proj, Label.proj, h.push.cell]
  exact P.sync_proj B _ (h s)

theorem rhom_proj (s) :
    P.rhom B B (x.proj s) = (x.atPoint P B).proj s :=
  (h.sync_proj s).rhom_eq

theorem mass : (x.atPoint P B).mass = x.mass := by
  simp [h.push.mass_grade (P.spec_grade B)]

theorem law : (x.atPoint P B).law = x.law := by
  unfold Label.law
  rw [h.mass]

theorem comm {y : Label B.Cut β} (hy : y.AtPoint P B) (hc : x.Comm y) :
    (x.atPoint P B).Comm (y.atPoint P B) :=
  h.push.comm_grade (P.spec_grade B) hy.push hc

theorem preserves {U : B.Cut} (hu : x.Preserves U) :
    (x.atPoint P B).Preserves (P.spec B U) :=
  h.push.preserves_grade (P.spec_grade B) hu

theorem spec_inf_ev {U : B.Cut} (hu : x.Preserves U) (s) :
    P.spec B (U ⊓ x.ev s) = P.spec B U ⊓ (x.atPoint P B).ev s :=
  h.push.inf_ev_grade (P.spec_grade B) hu s

theorem intertwines {y : Label D.Cut α} (hy : y.AtPoint P D)
    {f : B.fiber ⟶ₒ D.fiber} {g : P.obj B ⟶ₒ P.obj D}
    (hf : P.Sync B D f g) (hi : x.Intertwines f y) :
    (x.atPoint P B).Intertwines g (y.atPoint P D) := by
  intro s hs
  rw [h.ev, hy.ev]
  exact hf.respect (hi s hs)

variable {f : α → β}

theorem map' (hf : AEMeasurable f x.mass) : (x.map f).AtPoint P B :=
  All.map' h hf

theorem map (hf : Measurable f) : (x.map f).AtPoint P B :=
  h.map' hf.aemeasurable

theorem atPoint_map' (hf : AEMeasurable f x.mass) :
    (x.map f).atPoint P B = (x.atPoint P B).map f :=
  (h.map' hf).push.unique (h.push.map' hf)

theorem atPoint_map (hf : Measurable f) :
    (x.map f).atPoint P B = (x.atPoint P B).map f :=
  h.atPoint_map' hf.aemeasurable

end AtPoint

theorem _root_.OAI.NumberTheory.BSD.AC.Point.Inherits.atPoint {Q : A.Point} (h : P.Inherits Q)
    (hx : x.AtPoint Q B) : x.AtPoint P B :=
  atPoint_iff_regular.mpr fun s => h.regular (hx.regular s)

@[simp] theorem gen_atPoint (B : A.Bundle) (x : Label B.Cut α) :
    x.atPoint A.genPoint B = x :=
  (gen_all_atPoint B x).push.unique x.push_id

@[simp] theorem const_atPoint (P : A.Point) (B : A.Bundle) (a : α) :
    (const a).atPoint P B = const a := by
  refine (const_all_atPoint P B a).push.unique fun s hs => ?_
  classical
  rw [ev_const hs, ev_const hs]
  split <;> simp

end Label
end OAI.NumberTheory.BSD
