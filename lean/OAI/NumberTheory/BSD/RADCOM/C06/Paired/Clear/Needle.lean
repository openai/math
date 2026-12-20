module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Clear.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core

import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Range
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Exact
import OAI.NumberTheory.BSD.RADCOM.Pencil.Narrow

/-! Once one generic value is clear, lift the full family
and realize codimensions in neutrals. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Paired
open OAI.NumberTheory.HeckeWeil.AR Sheet

variable {W : Coh} [W.Linear KB]
variable {T : Tower} [T.Laws] [Pen.Steps]
variable {S : Finset ℕ} {D : Set (HMat ℕ)} {F : Pen T W.C}
variable {X : HMat ℕ → W.G.Cut} {u : HMat ℕ}

lemma ForClear.lift (h : ForClear S D F X)
    (hu : u ∈ D) (hc : W.Clear (F.obj u) (X u)) :
    ∃ G : Pen T W.N, G.Fine ∧ G.supp = S ∧ G.dom = D ∧
      ∀ v ∈ D, (G.obj v).rk = W.r (F.obj v) - len (X v) := by
  rw [← h.dom] at hu
  let N := F.narrow W.Neutral
  have hf : N.Fine := h.sound.narrow
  have eo : F.gen.EqOn (N.push W.νη) F.dom :=
    { obj := fun hv => congrArg W.η.ob (h.sound.all.widen_narrow_obj hv).symm
      map := fun hv hw _ => congrArg W.η.arr (h.sound.all.widen_narrow_map hv hw _).symm }
  have hn := h.flat.change (show (N.push W.νη).dom ⊆ F.gen.dom from le_rfl) eo
  have cn : W.Clear (N.obj u).widen (X u) := by
    rwa [h.sound.all.widen_narrow_obj hu]
  obtain ⟨Y,hy,e⟩ := Pen.lift_flatCut W.νη hf.domain (N.all_dom _) hn hu
    ((W.clear_iff_νη _ _).mp cn)
  refine ⟨N.quot Y, ⟨hy.quot hf.ex, hf.linear.quot hy.toStable, hf.nonempty⟩,
    h.supp, h.dom, ?_⟩
  rw [← h.dom]
  intro v hv
  rw [Pen.quot_obj, Ob.rk_quot (hy.le hv), ← e v hv,
      W.νη.len_cut (W.νη.dom_all _) (hy.le hv),
      ← W.r_widen, h.sound.all.widen_narrow_obj hv]

end OAI.NumberTheory.BSD.RADCOM.Paired
