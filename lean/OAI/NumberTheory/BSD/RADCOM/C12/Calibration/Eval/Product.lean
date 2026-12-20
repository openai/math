module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Eval.Sandwich
public import OAI.NumberTheory.BSD.RADCOM.Pencil.BLimit.Grid
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.API
import OAI.NumberTheory.BSD.RADCOM.Pencil.BLimit.API
import OAI.NumberTheory.BSD.RADCOM.Pencil.BLimit.Linear
import OAI.NumberTheory.BSD.RADCOM.Pencil.BLimit.Exact
import OAI.NumberTheory.BSD.RADCOM.Pencil.HomBox
import OAI.NumberTheory.BSD.RADCOM.Pencil.Domain
import OAI.NumberTheory.BSD.RADCOM.Pencil.BoxDom
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-! Sandwich families and external comparison for limits. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C12
open Sheet Coh Pen Filter

variable {T : Tower} {κ : Type*} {W D : Coh} {H : Ultrafilter κ} {S : Finset ℕ}
  [Small.{1} κ] [UPTheory] [T.Laws] [Pen.Laws]
  [W.Core] [D.Core] [D.Linear KB]
  (M : Limit H (fun _ => W) D)

lemma Sandwich.family [W.Linear KB] [M.Linear KB] {F : κ → Pen T W.C}
    (h : Sandwich W H F S) :
    (blimit M.toUltra F S (all S)).Family :=
  let p := h.admissible.bPass M.toUltra S
  ⟨BPass.ex p h.toEvEx, BPass.linear p h.toEvLinear, p.bun (fun _ => id), rfl⟩

variable {M} [FamilyService]

lemma d_prod_of_joint
    {F G P : κ → Pen T W.C} {x y z : HMat ℕ → M.BLink} {a}
    {F' G' P' : Pen T D.C}
    (pf : BPass M.toUltra F F' F'.dom x) (pg : BPass M.toUltra G G' G'.dom y)
    (pp : BPass M.toUltra P P' P'.dom z)
    (hf : F'.Family) (hg : G'.Family) (hp : P'.Family)
    (dis : Disjoint F'.supp G'.supp) (eq : P'.supp = F'.supp ∪ G'.supp)
    (e : EvJoint H P F G a (all F'.supp) (all G'.supp))
    {u : HMat ℕ} (hu : u.Width P'.supp) :
    D.d ((F'.prod G').obj u) = D.d (P'.obj u) := by
  have j := (hf.product hg dis).toJoint
  have k := hf.prod hg dis
  have dom : (F'.prod G').dom = P'.dom := by rw [k.dom, hp.dom, eq, j.supp]
  have sub : boxDom F'.dom G'.dom ⊆ P'.dom := fun _ hw => hp.mem (by
    rw [eq]; exact (hf.toWidths.boxDom hg.toWidths).width hw)
  rw [← hf.dom, ← hg.dom] at e
  have box := e.isoBox pf pg (pp.mono sub) j
  have co : Cofinal P'.supp (boxDom F'.dom G'.dom) := by
    rw [hf.dom, hg.dom, eq]
    exact (cofinal_all _).boxDom (cofinal_all _) dis
  have i := (box.extend hf.toWidths hg.toWidths dis k.lex hp.lex
    (by rw [dom, Set.inter_self]; exact sub) co).1
  have mem : u ∈ (F'.prod G').dom ∩ P'.dom := by
    rw [dom, Set.inter_self]
    exact hp.mem hu
  exact D.d_iso (i.on mem) (i.isIso mem)

end OAI.NumberTheory.BSD.RADCOM.C12
