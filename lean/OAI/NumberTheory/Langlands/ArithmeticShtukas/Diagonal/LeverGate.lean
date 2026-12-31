module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Predawn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Key.Opens
public import OAI.NumberTheory.Langlands.CutsRealization
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.PortholeRealization
import OAI.NumberTheory.Langlands.WireSys.Preamp
import OAI.NumberTheory.Langlands.WireSys.Amplifier.AmpLever
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor

/-!
# Battery swap as horizontal gate and handle
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

namespace Console
open WireSys WireSys.Amplifier

variable [HasRealizations.{0}]
  {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S}
  {M : PackOn B K} {P Q : WireSys K} {G H : Stock K S}
  (g : Console M P G) (h : Console M Q H)
  (r : P.Spec Q) (j : Q.Emb P)

/-- Swap with the stored battery, realizing the passive fork.
Reuse the amplifier lever via a porthole realization. -/
private theorem lever (i : B.Chart) :
    ∃ f, G.stored.IsHandle (B.loc i) f ∧
      G.F.graphSb f = g.amp.close i (P.fork (tBraid (M.bat i) _).hom) ∧
      ∀ {X} (p : P.pred (M.bat i ⊗ₒ X)),
        (G.A.wr f X).push (G.sys.ten.lcyl (M.bat i) (g.amp.close i p)) = g.amp.base p := by
  obtain ⟨C,_,_,F,p,e,_,_,s,_⟩ := P.exists_porthole
  let A := g.amp.pre (e.inv s)
  have full : A.Full := g.full.pre fun p => ⟨e p,e.inv_app s p⟩
  refine ⟨A.lever i, lever_handle full G.ctrl (g.dances.pre _) _, ?_, ?_⟩
  · rw [Amplifier.lever,tick_graph,pre_close, Emb.app_fork]
  · intro X u
    have k := A.lever_close i (e u)
    rw [pre_close,pre_base,e.inv_app] at k
    rw [← k, ← Mor.seq_push, ← Active.wr_seq, lever_sq,Active.wr_aid,Mor.aid_push]

theorem gate (i : B.Chart) :
    ∃ f, Key.Gate g (g.tie h r j) i f ∧
      G.stored.IsHandle (B.loc i) ((g.tie h r j).inc.map f.hom) := by
  obtain ⟨a,ha,hga,_⟩ := h.lever i
  obtain ⟨b,hb,hgb,hc⟩ := g.lever i
  have e : (g.tie h r j).inc.map a = b := by
    apply G.F.graphSb_inj.mp
    rw [← (g.tie h r j).inc.graph,hga,hgb]
    change (h.full.liftEmb g.amp j) (h.amp.close i _) = _
    rw [liftEmb_close,j.app_fork]
  refine ⟨⟨a,a,ha.invol,ha.invol⟩,?_,by exact e.symm ▸ hb⟩
  intro X p
  exact e.symm ▸ hc p

theorem handles : (g.tie h r j).Handles := by
  intro a ha
  obtain ⟨i,rfl⟩ := B.exists_loc ha
  obtain ⟨f,_,hf⟩ := g.gate h r j i
  exact ⟨M.bat i, (H.port.mass_eq _).symm.trans
    ((h.amp.base.mass_eq _).symm.trans (h.amp.small i)), f.hom, hf⟩

end Console

theorem HandleKit.of [HasRealizations.{0}] : HandleKit :=
  ⟨fun g h r j => g.handles h r j⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
