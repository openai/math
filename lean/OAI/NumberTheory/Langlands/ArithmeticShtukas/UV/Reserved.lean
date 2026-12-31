module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Regional naturality of boxes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT
open scoped Ac
variable {B : Bench} {p : Lamp B} {X Y Z : B.N} {r : B.S.Region}

def patchBox (p : Lamp B) (U : p.Cut X) (V : p.Cut Y) : p.Cut (X ⊗ₒ Y) :=
  p.wr U _ ⊔ (p.eval.map (tBraid _ _).hom).push (p.wr V _)

def Reserved (p : Lamp B) (U : p.Cut X) (r : B.S.Region) : Prop :=
  ∀ {Y Z : B.N} (e : IsoA (B.F Y) (B.F Z)), B.s.Supports r e.hom →
    (p.eye.active.wl X (p.eye.map e.hom)).push (p.wr U Y) = p.wr U Z

variable (g : p.Bright)
include g

private lemma reserved_range {f : B.Arr X X} {s : B.S.Region}
    (hf : B.s.Supports s f) (d : Disjoint s r) :
    Reserved p (p.eye.map f).range r := by
  intro Y Z e he
  have h := hf.commute he d
  rw [g.wr_range_map, g.wr_range_map, ← p.eye.map_wl, ← Mor.range_seq, ← p.eye.map_seq,
    h, p.eye.map_seq]
  exact (p.eye.view.iso (B.A.wlIso X e)).hom_epic.range_seq _

lemma patch_wl (U : p.Cut X) (V : p.Cut Y) (e : IsoA (B.F Y) (B.F Z))
    (he : B.s.Supports r e.hom) (h : Reserved p U r) :
    (p.eye.map (B.A.wl X e.hom)).push (patchBox p U V) =
      patchBox p U ((p.eye.map e.hom).push V) := by
  rw [p.eye.map_wl, patchBox, patchBox, Mor.push_sup, h e he, g.wr_push,
    ← Mor.seq_push, ← Mor.seq_push, p.eye.active.wr_braid]

lemma patch_wr (U : p.Cut X) (V : p.Cut Y) (e : IsoA (B.F X) (B.F Z))
    (he : B.s.Supports r e.hom) (h : Reserved p V r) :
    (p.eye.map (B.A.wr e.hom Y)).push (patchBox p U V) =
      patchBox p ((p.eye.map e.hom).push U) V := by
  rw [p.eye.map_wr, patchBox, patchBox, Mor.push_sup, g.wr_push,
    ← Mor.seq_push, ← p.eye.active.wl_braid, Mor.seq_push, h e he]


omit g in
private lemma tiny_sup {S : Store} {ι : Type*} {r : ι → S.Region} (h : ∀ j, S.Tiny (r j))
    (d : Finset ι) : S.Tiny (d.sup r) := by
  classical
  induction d using Finset.induction_on with
  | empty => simpa using S.tiny_bot
  | insert a d _ ih =>
    rw [Finset.sup_insert]
    exact (h a).sup ih

omit g in
lemma reserve {ι : Type*} [Finite ι] (U : ι → p.Cut X) :
    ∃ r, B.S.Bank r ∧ (p.Bright → ∀ j, Reserved p (U j) r) := by
  let := Fintype.ofFinite ι
  by_cases g : p.Bright
  swap
  · exact ⟨⊤, B.S.bank_top, fun h => (g h).elim⟩
  choose f hf using fun j => g.rich.range (U j)
  choose s hs h using fun j => B.s.exists_tiny (f j)
  refine ⟨_, B.S.bank_top.sdiff (tiny_sup hs Finset.univ), fun _ j => ?_⟩
  rw [← hf j]
  exact reserved_range g (h j)
    (disjoint_sdiff_self_right.mono_left (Finset.le_sup (Finset.mem_univ j)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
