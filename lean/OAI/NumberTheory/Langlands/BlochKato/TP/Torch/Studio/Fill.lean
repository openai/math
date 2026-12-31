module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Song
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Chart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Machine

/-!
# Subobjects from literal subscripts

Through a chart into a script D on a first Machine, get a represented
object of the generic category. Any charted subscript S maps in; the
kernel of the associated arrow gives the desired primal element (dual
to a subobject).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis OrderDual Stage
open scoped Ac

variable {g : ℕ} {Λ : PlaceTower} (M : First.Machine (frame g) Λ)

section Steps
variable {A B C : Bass} (a : Chart g A) (b : Chart g B) (c : Chart g C)

abbrev layers : Type := (Sb (M.gen b.node))ᵒᵈ

def lead : Tune A B →+ Mor (M.gen b.node) (M.gen a.node) :=
  AddMonoidHom.mk' (fun t => M.gen.map (a.line b t)) fun _ _ => by
    rw [map_add, AF.map_add]

lemma lead_id : lead M a a (.id A) = aid (M.gen a.node) := by
  change M.gen.map (a.line a _) = _
  rw [a.line_id, AF.map_aid]

lemma lead_comp (t : Tune B C) (s : Tune A B) :
    lead M a c (t.comp s) = lead M b c t ≫ₐ lead M a b s := by
  change M.gen.map (a.line c _) = _
  rw [a.line_comp b, AF.map_seq]; rfl

lemma lead_iso_size {t : Tune A B} (h : t.Bij) :
    len M.G (M.gen a.node) = len M.G (M.gen b.node) :=
  ((len M.G).iso (M.gen.iso (a.iso b h))).symm

end Steps

variable {V : Type} [AddCommGroup V] {S S' D : Script V}
variable (b : Chart g (song g D))

/-- Totalize by taking the join over all charted subscripts.
Thus monotone everywhere. -/
def fill (S : Script V) : layers M b :=
  ⨆ S', ⨆ (_ : S' ≤ S), ⨆ (e : S' ≤ D), ⨆ a, toDual (lead M a b (rise g e)).ker

lemma le_fill (a : Chart g (song g S)) (h : S ≤ S') (e : S ≤ D) :
    toDual (lead M a b (rise g e)).ker ≤ fill M b S' :=
  le_iSup_of_le S (le_iSup_of_le h (le_iSup_of_le e (le_iSup_of_le a le_rfl)))

lemma fill_mono (h : S ≤ S') : fill M b S ≤ fill M b S' :=
  iSup_le fun _ => iSup_le fun k => iSup_le fun _ =>
    iSup_le fun _ => le_fill M b _ (k.trans h) _

lemma fill_eq (a : Chart g (song g S)) (e : S ≤ D) :
    fill M b S = toDual (lead M a b (rise g e)).ker := by
  refine le_antisymm (iSup_le fun _ => iSup_le fun h => iSup_le fun _ => iSup_le fun _ => ?_)
    (le_fill M b a le_rfl e)
  rw [rise_comp h e, lead_comp M _ a]
  exact Mor.ker_le_seq ..

lemma fill_all : fill M b D = ⊤ := by
  rw [fill_eq M b b le_rfl,rise_id,lead_id,Mor.ker_aid]
  rfl

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
