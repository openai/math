module

public import OAI.NumberTheory.BSD.C07.Local.Cube.Panel
public import OAI.NumberTheory.BSD.C06.LexCut.Width
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.C06.LexCut.ShortHom

/-!
# Panel accounting is portable

Keep also validity on the through spaces, so we can transfer
without reasoning about gate hypotheses.
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open ShaFiniteness Stage Obj

namespace Sheet

variable {E : Geo} {C : Stage} [C.Tensor]

structure Tariff (y x : Axis) (d : Gauge E C) (g : Grid E)
    (X : Sheet C) (U : X.Part) (p : Set Phase → X.End) : Prop where
  valid : X.Valid g d.r
  cut : X.GoodCut g d.r U
  through {s} (hs : MeasurableSet s) : X.GoodCut g d.r (X.through U (p s))
  stable {s} (hs : MeasurableSet s) {a} (ha : g.Live a) :
    (p s a).map (U a) ≤ U a
  margin : Marginal y x (fun s => X.pay d g U (p s))

variable {y x : Axis} {d : Gauge E C} {g : Grid E}

theorem Tariff.panel [C.Full] {Y : Pole C} {Z : Sheet C}
    {U : (hall y Y Z).Part} {L : Lamp Y}
    (h : Tariff y x d g (hall y Y Z) U (prism y Z L)) :
    Panel y Z x d U L g :=
  ⟨h.valid,h.cut,h.stable,h.margin⟩

variable {X Y : Sheet C} {U : X.Part} {V : Y.Part}

section
variable (ι : Type) [Finite ι]

abbrev copies (X : Sheet C) := pi (fun _ : ι => X)
abbrev copiesPart (U : X.Part) : (copies ι X).Part :=
  fun a => Cut.pi (fun _ => U a)
abbrev copiesEnd (p : X.End) : (copies ι X).End :=
  fun a => Hom.piMap (fun _ => p a)

omit [C.Tensor] in
private theorem copies_through (p : X.End) :
    (copies ι X).through (copiesPart ι U) (copiesEnd ι p) =
      copiesPart ι (X.through U p) :=
  funext fun _ => Cut.piMap_comap_pi ..

end

variable [C.TensorFlat] [C.TensorVol] [ChorusAPI] [MarkAPI] [Probes.ShortAPI]

private theorem via
    (h : X.Valid g d.r) (f : MapOn g X Y) (mono : f.Mono)
    (range : ∀ {a} (ha : g.Live a), (f.hom ha).range = V a) :
    Y.GoodCut g d.r V ∧ (Y.cut V).charge d g = X.charge d g := by
  obtain ⟨s, ⟨e⟩⟩ := f.showsCut mono range
  exact ⟨⟨s,h.iso e.symm⟩,(h.iso_charge e.symm).symm⟩

private theorem of_copy [Probes.API] (ι : Type) [Fintype ι] (h : X.GoodCut g d.r U) :
    (copies ι X).GoodCut g d.r (copiesPart ι U) ∧
    ((copies ι X).cut (copiesPart ι U)).charge d g = ∑ _ : ι, (X.cut U).charge d g := by
  let f : MapOn g (copies ι (X.cut U)) (copies ι X) :=
    .pi fun i => h.stable.incl.comp (piEval _ i)
  rw [← Valid.charge_pi (fun _ : ι => h.child)]
  refine via (.pi fun _ => h.child) f ?_ ?_
  · intro a ha v w eq
    exact funext fun i => h.stable.mono_incl ha (congrFun eq i)
  · intro a ha
    change (Hom.piMap (fun _ : ι => (U a).incl)).range = _
    rw [Cut.piMap_range, Cut.range_incl]

omit [ChorusAPI] [MarkAPI] [Probes.ShortAPI] in
private theorem margin_sum {f} (h : Marginal y x f) {ι : Type} (t : Finset ι) :
    Marginal y x (fun s => ∑ _ ∈ t, f s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact h.add ih

theorem Tariff.copies [Probes.API] (ι : Type) [Fintype ι]
    {p} (h : Tariff y x d g X U p) :
    Tariff y x d g (copies ι X) (copiesPart ι U) (fun s => copiesEnd ι (p s)) where
  valid := .pi fun _ => h.valid
  cut := (of_copy ι h.cut).1
  through hs := by rw [copies_through]; exact (of_copy ι (h.through hs)).1
  stable {s} hs {a} ha := by
    unfold copiesPart copiesEnd
    rw [Cut.piMap_map_pi]
    exact Cut.pi_mono (fun _ => h.stable hs ha)
  margin := by
    refine (margin_sum h.margin (Finset.univ (α := ι))).congr (fun _ hs _ => ?_)
    unfold pay
    rw [Finset.sum_sub_distrib, copies_through, (of_copy ι (h.through hs)).2,
      ← Valid.charge_pi (fun _ : ι => h.valid)]

private theorem pull (h : X.GoodCut g d.r U) (e : IsoOn g Y X)
    (cut : ∀ {a} (ha : g.Live a), (e.iso ha).hom.comap (U a) = V a) :
    Y.GoodCut g d.r V ∧ (Y.cut V).charge d g = (X.cut U).charge d g := by
  refine via h.child (e.symm.map.comp h.stable.incl)
    (fun _ ha => (e.symm.mono ha).comp (h.stable.mono_incl ha)) ?_
  intro a ha
  rw [← cut ha]
  ext y
  rw [Hom.mem_range]
  constructor
  · rintro ⟨v,rfl⟩
    change e.iso ha ((e.iso ha).symm v.1) ∈ U a
    rw [Iso.apply_symm_apply]
    exact v.2
  · intro hy
    exact ⟨⟨e.iso ha y,hy⟩, (e.iso ha).symm_apply_apply y⟩

theorem Tariff.iso {p} {q : Set Phase → Y.End} (h : Tariff y x d g X U p) (e : IsoOn g Y X)
    (cut : ∀ {a} (ha : g.Live a), (e.iso ha).hom.comap (U a) = V a)
    (proj : ∀ {a} (ha : g.Live a) {s}, MeasurableSet s →
      Sq (e.iso ha).hom (e.iso ha).hom (q s a) (p s a)) :
    Tariff y x d g Y V q := by
  have eq {s} (hs : MeasurableSet s) {a} (ha : g.Live a) :
      (e.iso ha).hom.comap (X.through U (p s) a) = Y.through V (q s) a := by
    rw [Sheet.through, Sheet.through, ← Hom.comp_comap, ← (proj ha hs).w, Hom.comp_comap, cut ha]
  refine ⟨h.valid.iso e.symm, (pull h.cut e cut).1,
    fun hs => (pull (h.through hs) e (eq hs)).1, ?_, ?_⟩
  · intro s hs a ha
    rw [Hom.gc]
    change V a ≤ Y.through V (q s) a
    rw [← eq hs ha, ← cut ha]
    exact (e.iso ha).hom.comap_mono ((Hom.gc ..).mp (h.stable hs ha))
  · refine h.margin.congr (fun _ hs _ => ?_)
    unfold pay
    rw [(pull (h.through hs) e (eq hs)).2, h.valid.iso_charge e.symm]

variable [Probes.API] [AG.stage.GradeAPI] [AG.EncodeAPI] [Probes.SubstAPI]

set_option backward.isDefEq.respectTransparency false in
theorem cut_hc {J : Scope} {F : LexMod (widthChart E J) C} {W}
    (win : Window g J W) (lin : F.IsLinear d.r) (e : IsoOn g (eval F W) X)
    {N : F.Cut} (good : N.Good (W g.o))
    (cut : ∀ {a} (ha : g.Live a), (e.iso ha).hom.map (N.eval (W a)) = U a) :
    X.GoodCut g d.r U ∧ (X.cut U).HC d g (d.P.H N.sub (W g.o)) := by
  have hc := hc_eval (d := d) win (lin.cut N) good
  let i : MapOn g (eval N.sub W) (eval F W) :=
    { hom := fun _ => (N.eval _).incl
      sq := fun _ => ⟨rfl⟩ }
  have hh := via (V := U) hc.valid (e.map.comp i)
    (fun _ ha => (e.mono ha).comp (Cut.incl_injective _))
    (fun {a} ha => by
      change ((e.iso ha).hom ∘ₒ (N.eval (W a)).incl).range = _
      rw [Hom.range_comp]
      exact (congrArg (e.iso ha).hom.map (N.eval (W a)).range_incl).trans (cut ha))
  exact ⟨hh.1,hh.1.child,by rw [hh.2]; exact hc.matchOn⟩

end Sheet
end OAI.NumberTheory.BSD.C07.Local
