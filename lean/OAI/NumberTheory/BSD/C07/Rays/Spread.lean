module

public import OAI.NumberTheory.BSD.C06.Lex.Width
public import OAI.NumberTheory.BSD.AG.Marks.Defs
public import OAI.NumberTheory.BSD.C14.DCut

/-!
# Section spreads on dual cuts

The join of all section images, high width to low width.
-/

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

set_option autoImplicit false

public section
noncomputable section
namespace OAI.NumberTheory.BSD

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open RankCircuits.EC (Geo)

variable {C : Stage}

structure Burst (L H : C.Obj) (ι : Type*) where
  hom : ι → (L ⟶ₒ H)

namespace Burst
variable [C.Full] {ι : Type*} {L H : C.Obj} (b : Burst L H ι)

/-- The join of the dual images under all the arrows. -/
def send (X : H.DCut) : L.DCut :=
  ⨆ i, (b.hom i).dmap X

lemma send_eq (X) : b.send X = ⨆ i, (b.hom i).dmap X := by rfl

lemma le_send (X) (i) : (b.hom i).dmap X ≤ b.send X :=
  le_iSup (fun j => (b.hom j).dmap X) i

lemma send_le {X Y} (h : ∀ i, (b.hom i).dmap X ≤ Y) : b.send X ≤ Y :=
  iSup_le h

lemma mono : Monotone b.send :=
  fun _ _ h => iSup_mono fun _ => Hom.dmap_mono _ h

lemma send_iSup {α : Sort*} (X : α → H.DCut) :
    b.send (⨆ i, X i) = ⨆ i, b.send (X i) := by
  refine le_antisymm (b.send_le fun i => ?_) (iSup_le fun i => b.mono (le_iSup _ i))
  rw [(b.hom i).dgc.l_iSup]
  exact iSup_mono fun _ => b.le_send _ i

lemma dmap_send {L' H'} (c : Burst L' H' ι)
    (f : L' ⟶ₒ L) (g : H' ⟶ₒ H)
    (h : ∀ i, (b.hom i).comp f = g.comp (c.hom i))
    (X) :
    f.dmap (b.send X) = c.send (g.dmap X) := by
  simp only [send_eq, f.dgc.l_iSup]
  refine iSup_congr fun i => ?_
  rw [← Hom.comp_dmap, h, Hom.comp_dmap]

variable {H' : C.Obj} {κ : Type*}

@[expose] def thenBurst (c : Burst H H' κ) : Burst L H' (ι × κ) where
  hom p := (c.hom p.2).comp (b.hom p.1)

lemma then_send (c : Burst H H' κ) (X) :
    (b.thenBurst c).send X = b.send (c.send X) := by
  rw [send_eq, iSup_prod, send_eq]
  refine iSup_congr fun i => ?_
  rw [send_eq, (b.hom i).dgc.l_iSup]
  exact iSup_congr fun _ => Hom.comp_dmap ..

end Burst

structure RayKey (E : Geo) (W : Width) where
  val : MarkVal
  prop : val ∈ marks E W

namespace LexMod
variable {E : Geo} {J : Scope}
variable (F : LexMod (widthChart E J) C)

/-- Section spread with an arbitrary name for the increment. -/
@[expose] def spreadBy (U V W : Width) :
    Burst (F.eval U) (F.eval V) (RayKey E W) where
  hom s := F.act _ _ s.val

abbrev spread (U V : Width) := F.spreadBy U V (V-U)

lemma spreadBy_send [C.Full] (U V W : Width) (X) : (F.spreadBy U V W).send X =
    ⨆ s, ⨆ _ : s ∈ marks E W, (F.act U V s).dmap X := by
  let b := F.spreadBy U V W
  refine le_antisymm (b.send_le fun i => le_iSup₂_of_le _ i.prop le_rfl)
    (iSup_le fun s => iSup_le fun h => ?_)
  exact b.le_send X ⟨s,h⟩

end LexMod
end OAI.NumberTheory.BSD
