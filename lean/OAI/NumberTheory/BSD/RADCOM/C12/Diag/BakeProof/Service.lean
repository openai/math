module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BakeTheory
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BakeProof.Ops
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.HereComp
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts

/-!
# Horizontal and vertical ovens
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh
set_option linter.unusedSectionVars false

section
variable [BareTheory.{1}] [ChartTheory] [UPTheory]
variable {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
variable {W D : Coh} [W.Here] [D.Here] {G : QGroup}
variable {L : Joint U W D} [Shifted L] (i : L.Const)
variable {Φ : CoreAction W G} [Φ.Optimal]
local notation "F" => Strong.id W
variable (M : Rig (Strong.id W) L Φ)

local instance horiz_laws : (horiz F L).Laws where
  bundle h z := h z ▸ Pack.bundle _
  base h z := congrArg D.η.ob (h z)
  plus h k z := by dsimp only; rw [h z, k z]; rfl
  mul h k z := by dsimp only; rw [h z, k z]; rfl
  blank _ _ := rfl
  pre h w _ z := by dsimp only; rw [h z, w.pre_tgt]
  post h w _ z := by dsimp only; rw [h z, w.post_tgt]
  tight h k on gr sat := by
    rw [h 1, k 1] at on
    refine ⟨gr, (D.chart_tight).mpr ⟨gr.integral, ?_⟩⟩
    rwa [D.lift_eta (Pack.bundle _) (Pack.bundle _) on, ← on.tgt]

local instance vert_laws : M.vert.Laws := by
  constructor
  all_goals unfold Rig.vert; dsimp only
  · exact fun h => h.bundle
  · exact fun h => h.eta
  · exact fun h k => h.plus k
  · exact fun h k => h.mul k
  · exact fun n => M.blank n
  · exact fun h => h.pre
  · exact fun h => h.post
  · exact fun h k _ gr _ => h.nl.tight k.nl gr

private theorem bun (A : W.N.Ob) : W.Bundle (W.NIncl.ob A) :=
  A.property.bundle

private def blank (i : L.Const) (A : W.N.Ob) : Pack F L where
  b := i.blink (bun A)
  n _ := W.NIncl.ob A
  fit := .of_ae (.of_forall fun _ => ⟨A.property,rfl⟩)

private theorem blank_graph {A B : W.N.Ob} {f} (hf : f :ₒ A ⟶ B) :
    (blank i A).Graph (blank i B) (D.η.arr (i.c.arr (W.NIncl.arr f))) := by
  have on := W.NIncl.arr_on hf
  have int := W.integral (bun A) (bun B) on rfl
  exact Pack.Graph.of_link (fs := fun _ => W.η.arr (W.NIncl.arr f))
    (i.const_blink (bun A) (bun B) on).eta
    (.of_forall fun _ => int) (.of_forall fun _ => int)

variable {T : Tower}

private theorem heat {Z : Type 1} [One Z] (S : Flavor F L Z) [S.Laws] (Y : Tests T W.N) :
    (S.oven T).Heat ((Y.push W.NIncl).push i.c) := by
  constructor
  intro ev _
  change Bake S (fun _ => ((Y ev).push W.NIncl).push i.c)
  refine Bake.make 0 (fun u => blank i ((Y ev).obj u)) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · exact fun _ => Flavor.Laws.blank ⟨.of_forall fun _ => rfl⟩
  · exact fun _ _ _ => ⟨_, blank_graph i ((Y ev).map_on ..), fun _ => rfl⟩

private theorem stable : (M.vertical T).Stable (fun z => (z.lim U).s) := by
  constructor
  intro Y z u h eq hu
  change Bake M.vert Y at h
  obtain ⟨c,b,a⟩ := h.lenses
  have k := a.fits hu
  have ready : M.Ready c (b u).pack (b u).obj := k.valid
  have iso w := D.d_iso (k.on w) (k.iso w)
  rw [← iso z, ← iso 1, ready.d z, ← Z.norm_s_sq, eq, one_pow, one_mul]

private theorem ready [Pen.Laws] [T.Laws] [D.Linear KB] :
    ReadyOvens T i M where
  hor := Flavor.oven_laws T _
  vert := Flavor.oven_laws T _
  heat_h := heat i _
  heat_v := heat i _
  stable := stable M

end

public theorem bakeTheory [BareTheory.{1}] [ChartTheory] [Pen.Laws] :
    BakeTheory where
  ready := by intros; apply ready

end OAI.NumberTheory.BSD.RADCOM.Diag
