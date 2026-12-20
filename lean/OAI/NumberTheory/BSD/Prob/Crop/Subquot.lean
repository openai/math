module
public import OAI.NumberTheory.BSD.Prob.Crop.Basic
public import OAI.NumberTheory.BSD.Prob.Degree.RegularUSC
public import OAI.NumberTheory.BSD.Prob.Degree.LawDefs
public import OAI.NumberTheory.BSD.C09.Chart.Subquot
import OAI.NumberTheory.BSD.Prob.Degree.Law

/-!
# Interval views for subquotients, and slope laws on intervals
-/

public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Degree.Crops

variable {L M : Type*} [RankLat L] [RankLat M]
variable {D : Degree L} {E : Degree M} {b : ℝ} {f : L → M} {x y : L}
variable (h : E.Crops f D b)

include h

lemma regularUSC (he : E.RegularUSC) : D.RegularUSC := by
  rw [h.unique (restrict_shift h.toFolio h.reg_bot h.reg_top b)]
  exact (he.restrict h.continuous).shift b

lemma lawBetween (he : E.RegularUSC) (hx : D.reg x) (hxy : x ≤ y) (hy : D.reg y) :
    D.lawBetween x y = (E.lawBetween (f x) (f y)).shift b := by
  refine Law.ext_call fun s => ?_
  rw [Law.call_shift, (h.regularUSC he).call_lawBetween hx hxy hy,
    he.call_lawBetween (h.reg hx) (h.mono hxy) (h.reg hy), h.callBetween hx]

lemma law (he : E.RegularUSC) :
    D.law = (E.lawBetween (f ⊥) (f ⊤)).shift b :=
  h.lawBetween he D.reg_bot bot_le D.reg_top

end OAI.NumberTheory.BSD.Degree.Crops

open OAI.NumberTheory.ShaFiniteness.Stage Obj

variable {C : Stage} [C.Full] {X Y : C.Obj}

lemma OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot.pull_folio (q : X.Subquot Y) : OAI.NumberTheory.BSD.Folio q.pull where
  le_iff := q.pull_le_pull
  surj hlo hhi := ⟨_, q.pull_part_of hlo hhi⟩
  len_eq := q.len_pull

namespace OAI.NumberTheory.BSD.Folio

variable {f : X ⟶ₒ Y}

lemma map (hf : Function.Injective f) : Folio f.map := by
  rw [← funext (Subquot.mono_pull f hf)]
  exact Subquot.pull_folio _

lemma comap (hf : Function.Surjective f) : Folio f.comap := by
  rw [← funext (Subquot.epi_pull f hf)]
  exact Subquot.pull_folio _

lemma cut (e : X ≅ₒ Y) : Folio (fun x => e.cut x) :=
  map e.injective

end OAI.NumberTheory.BSD.Folio
