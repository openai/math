module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Sheets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PCat.EvalFlag

/-!
Upgrade pointwise evaluation to retain both analytic tests.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Chart Depth SharedCat

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  [Linear ℝ C] [CostLinear ℝ C] {I : Type}

namespace P6

variable {W : C} {x y : I → RList}

lemma PMatrix.Bound.receipt
    {F : PMatrix (End (Formal.of W)) y x} {b : PBase W I} {a K : ℝ}
    (hf : F.Bound b a (drop a) K)
    (hx : PFormat b.u x) (hy : PFormat b.u y) (hK : 1 ≤ K) :
    Receipt b.u (b.label a hK) a F.mat := by
  have h := hf.eWt hx hy hK
  intro s hs
  refine ⟨h.source,h.target,h.regular,h.entries,?_⟩
  have hm := hf.pmWt hx hy hK
  have ht := pm_tilt hm.entries.pmweight (bid s) (a-bid s) (sub_pos.mpr hs)
    (fun _ => (add_sub_cancel ..).le)
    ((((Poly.const _ K).mul b.poly_roof).comp Entry.i).mono (Entry.poly b.u))
  exact ht.of_le_add (.const _ (3*bid s)) (fun _ => (sub_add_cancel ..).ge)


end P6

namespace Depth.TwinLift

def Ticket (a : ℝ) {X Y : EntNCat C} (f : X ⟶ Y) : Prop :=
  ∃ l : Label, a ≤ l.a ∧ Receipt (fun _ : Unit => 0) (fun _ => l) a (fun _ => f.hom.mat)

namespace Ticket

abbrev obj (X : EntNCat C) : TwinN C := ⟨⟨X.obj.seq⟩,⟨X.nonneg⟩⟩

abbrev hom {X Y : EntNCat C} {f : X ⟶ Y} (h : ∃ a, Ticket a f) : obj X ⟶ obj Y :=
  ⟨⟨f.hom.mat,by
    obtain ⟨_,l,_,h⟩ := h
    obtain ⟨_,hs⟩ := h.test
    exact DBound.isPropagator hs⟩⟩

lemma ext {X Y : EntNCat C} {f g : obj X ⟶ obj Y}
    (h : (monoLensN C).map f = (monoLensN C).map g) : f = g :=
  ObjectProperty.hom_ext _ (MatSystem.hom_ext (congrArg (fun u : X ⟶ Y => u.hom.mat) h))

end Ticket

variable {A : Type*} [Category* A] [Preadditive A] [FDel A]

structure Lifts (F : A ⥤ FKar (EntNCat C)) : Prop where
  preserves {X Y : A} {a : ℝ} {f : X ⟶ Y} (hf : Del a f) :
    Ticket a (F.map f).f

namespace Lifts

variable {F : A ⥤ FKar (EntNCat C)} (h : Lifts F)
include h

lemma fast (X : A) : Ticket 0 (F.obj X).p := by
  have e := h.preserves (Del.id X)
  rw [F.map_id] at e
  exact e

lemma ticket {X Y : A} (f : X ⟶ Y) : ∃ a, Ticket a (F.map f).f :=
  (exists_del f).imp fun _ => h.preserves

abbrev lift : A ⥤ FKar (TwinN C) where
  obj X := {
    X := Ticket.obj (F.obj X).X
    p := Ticket.hom ⟨_,h.fast X⟩
    idem := Ticket.ext (F.obj X).idem
    fast := h.fast X }
  map f := FKar.mkHom (Ticket.hom (h.ticket f))
    (Ticket.ext (F.map f).pre) (Ticket.ext (F.map f).post)
  map_id X := FKar.hom_ext (Ticket.ext (congrArg FKar.Hom.f (F.map_id X)))
  map_comp f g := FKar.hom_ext (Ticket.ext (congrArg FKar.Hom.f (F.map_comp f g)))

instance : PreservesDel h.lift where
  map_del hf := h.preserves hf

instance [F.Additive] : h.lift.Additive where
  map_add {_ _ f g} := FKar.hom_ext (Ticket.ext (congrArg FKar.Hom.f (F.map_add (f := f) (g := g))))

end Lifts

end Depth.TwinLift

open Depth.TwinLift

namespace P6.PCat

variable {W : C}

lemma lifts_evalEnt (b : PBase W I) (i : I) : Lifts (evalEnt b i) where
  preserves {X Y _ _} hf := by
    obtain ⟨K,hK,_,h⟩ := hf
    have r := h.receipt X.format Y.format hK
    exact ⟨_,le_rfl,fun s hs => (r s hs).toBound i⟩

abbrev evalTwin (b : PBase W I) (i : I) : PCat b ⥤ FKar (TwinN C) :=
  (lifts_evalEnt b i).lift

end P6.PCat

namespace P3.Vol.FlagBan

variable (P : Probe) [P.Saturated]

private lemma commute {X Y : Formal (FlagBan ℝ P)} (f : X ⟶ Y) (b : ℝ) :
    twirl b ((Formal.map (U ℝ P)).map f) =
      (Formal.map (U ℝ P)).map (twirl b f) := by
  funext n
  simp [twirl_eq]

private lemma twinU_iff {X Y : I → Formal (FlagBan ℝ P)} {F : ∀ i, X i ⟶ Y i}
    {u r w} :
    (twinSys _).Good u r w (fun i => (Formal.map (U ℝ P)).map (F i)) ↔
    (twinSys _).Good u r w F := by
  change (_ ∧ (sixth.sys _).Good _ _ _ _) ↔ _
  simp -proj only [commute]
  rfl

lemma twinU_preserves :
    (twinSys.{0} _).Preserves (twinSys _) (Formal.map (U ℝ P)) id where
  continuous := (U_preserves.{0} ℝ P).pentire.continuous
  good := (twinU_iff P).mpr

lemma twinU_reflects : (twinU_preserves P).Reflects where
  good := (twinU_iff P).mp

abbrev twinU : Twin (FlagBan ℝ P) ⥤ Twin (Ban ℝ P) :=
  (twinU_preserves P).lift

end P3.Vol.FlagBan

namespace P6.PCat

open FlagBan

variable {P : Probe} [P.Saturated] (W : FlagBan ℝ P)
  (b : PBase W.obj I) (i : I)
  (h : (b.S i : Set _) ⊆ {f : End W.obj | W.Pres W f})

lemma lifts_evalFlag : Lifts (evalFlag W b i h) where
  preserves hf :=
    let ⟨l,hl,r⟩ := (lifts_evalEnt b i).preserves hf
    ⟨l,hl,fun s hs => (twinU_reflects P).dBound (r s hs)⟩

abbrev evalTwinFlag : PCat b ⥤ FKar (TwinN (FlagBan ℝ P)) :=
  (lifts_evalFlag W b i h).lift

end P6.PCat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
