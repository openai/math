module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Interval
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Plus
import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso

/-!
# Bundle arrows have spans of arrows that pass

A target arrow f : A → B, with source and target bundles represented
by any chosen links, need not lift. But f∘g always lifts along
a lifting arrow g that is an iso (in target; the lifts needn't be!).
Indeed use the saturated graph.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

variable [L.BundleLaws] [∀ i, (W i).Strict] [V.Strict]

omit [UPTheory] in
private theorem projections {S : Sheet} [S.Reg] {A B : S.Ob} {f i : S.Arr}
    (on : f :ₒ A ⟶ B) (t : i.tgt = A ⊞ B) (m : i.Mono) (e : i.im = f.graph) :
    (A.fst B ⊚ i).Iso ∧ f ⊚ (A.fst B ⊚ i) = A.snd B ⊚ i := by
  rw [Arr.graph, on.src] at e
  have n : (A.id.pair f).Mono := A.mono_id.pair_left f
  have ti : i.tgt = (A.id.pair f).tgt := by wt
  rw [← Arr.comp_into n ti e.le]
  constructor
  · rwₒ [← Arr.comp_assoc, Arr.fst_comp_pair, Arr.id_comp]
    exact Arr.iso_into m n ti e
  · rwₒ [← Arr.comp_assoc (g := A.id.pair f),
      Arr.fst_comp_pair, Arr.id_comp, ← Arr.comp_assoc (g := A.id.pair f), Arr.snd_comp_pair]

public theorem BLink.span (a b : L.BLink) {f} (on : f :ₒ a.tgt ⟶ b.tgt) :
    ∃ c : L.BLink, ∃ g g' h, c.Arr a g g' ∧ c.Arr b h (f ⊚ g') ∧ g'.Iso := by
  have r := V.reg_graph on a.bundle_tgt b.bundle_tgt
  obtain ⟨X, k⟩ := (a.plus b).exists_recover r
  have p := projections on (V.tgt_inc ..) (V.mono_inc ..)
    (r.im_inc.trans (V.sat_graph on b.bundle_tgt))
  exact ⟨k.pre, _, _, _, (BLink.Arr.fst a b).comp k.inc,
    p.2.symm ▸ (BLink.Arr.snd a b).comp k.inc, p.1⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
