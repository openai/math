module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Gala
import OAI.NumberTheory.Langlands.FundamentalCurve.ReflectLift
import OAI.NumberTheory.Langlands.FundamentalCurve.Pennant.MapLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedCovers
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.LiftArrows
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.MoveConstruction
import OAI.NumberTheory.Langlands.ED.PencilBasic

/-! # Lifted parades on code intervals, translation -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {d : Type} [Fintype d]
variable {D : Set (Width d)} {F : Parade P L G d}
local notation "here" => m.D.sub.stage false
local notation "tr" => m.D.translate false
local notation "mark" => m.D.sub.hvec s false

variable (h : Gardenia l m s D F)
variable (k : ∀ W, (F W).LiftKit l m false)
variable (turf : Terrain l m s)
variable {f : Profile G}

include k
lemma ready (hf : l.SlotOK 0 f) (W) :
    (F W).Ready here l f := (k W).ready hf

include h turf in
lemma lanes : Lanes l m s D F where
  tape {w} hd := refl_pencil false turf.valid (h.tape hd)
    ((h.TCmp_natural w).mono Set.inter_subset_right |>.isoOn (fun _ hx => h.TCmp_isIso hx.2))
  slot w _ hf := refl_pencil false turf.valid (h.slot w hf)
    ((h.slotCmp_natural w (ready k hf)).mono (Set.subset_univ _) |>.isoOn
      fun W _ => (ready k hf W).cmp_iso w)
  eval w _ hf := h.evalH_natural w (ready k hf)
  res w _ _ hf hg := h.resH_natural w (ready k hf) (ready k hg)
  rad hp huw hf := h.radH_natural hp huw (ready k hf)
  tape_iso := h.TCmp_isIso
  tape_cmp := h.TCmp_natural
  slot_iso w _ hf W := (ready k hf W).cmp_iso w
  slot_cmp w _ hf := h.slotCmp_natural w (ready k hf)
  eval_cmp _ _ hf {W} := h.covers_eval (ready k hf W)

include h
variable {w : ℝ} {W : Width d}

private lemma evaluated (hf : l.SlotOK 0 f) (hw : W ∈ F.domain w)
    (n : WireClass.all.OK ((F W).T w)) (i : Mor (F.Twires w W) n.inN)
    (ei : R.nIncl.map i = F.TwiresCmp w W) :
    F.evalH here w f W =
      (show Mor _ _ from (here).H.obj.map ((here).F.map i) ≫ₐ
        (here).eval (F W).label _ f n) := by
  have a := ready k hf W
  have c := ((here).covers_wire i).seq (a.stage.covers_eval (a.ok _) (le_of_lt hw) n)
  apply (here).faithful
  apply (a.cmp_iso w).monic.cancel.mp
  refine (h.covers_eval a hw).eq.trans (Eq.trans ?_ c.eq.symm)
  rw [Parade.TCmp, Mor.seq_assoc, ← ei]
  rfl

lemma wander : Wander l m F where
  tape_iso z w W := ((tr z).iso.app _).hom_isIso
  tape z w := fun _ _ _ _ f => (tr z).iso.natural ((F.Twires w).map f)
  slot_iso z w _ hf W :=
    (ready k hf W).move_iso (ready k ((k 0).slotOK_right hf z) W) ((k W).translate hf z) w
  slot z w _ hf :=
    h.slotMove_natural w (ready k hf) (ready k ((k 0).slotOK_right hf z))
      (fun W => (k W).translate hf z)
  eval z w _ hf W hw := by
    have a := ready k hf W
    have hg := (k W).slotOK_right hf z
    have b := ready k hg W
    let n : WireClass.all.OK ((F W).T w) := h.neutral hw
    let i : Mor (F.Twires w W) n.inN := F.TwiresCmp w W
    rw [evaluated h k hf hw n i rfl, evaluated h k hg hw n i rfl]
    refine ⟨((tr z).iso.app _).hom_isIso,
      (ready k hf W).move_iso b ((k W).translate hf z) w,?_⟩
    exact (((tr z).covers_wire i).seq
      (((k W).translate hf z).covers_eval (a.ok _) (b.ok _) (le_of_lt hw) n)).eq
  res z w _ _ hf hg le W := by
    have a := ready k hf W
    have b := ready k hg W
    have c := ready k ((k W).slotOK_right hf z) W
    have d := ready k ((k W).slotOK_right hg z) W
    refine ⟨a.move_iso c ((k W).translate hf z) w, b.move_iso d ((k W).translate hg z) w,?_⟩
    exact (((k W).translate hg z).covers_res ((k W).translate hf z)
      ⟨a.stage,a.stage,a.ambient,fun _ => (h.obj W).tape.neutral⟩
      ⟨b.ok _,a.ok _,le⟩ ⟨d.ok _,c.ok _,fun _ => le _⟩).eq

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
