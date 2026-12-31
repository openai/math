module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Desk
public import OAI.NumberTheory.Langlands.ToriEdge

/-!
# Pitch at any lane
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections

open LatticeModifications _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {S : Finset Nat.Primes} {s : Stage g.d.N}
    {I : Type} (W : Pallas g) (U : UFrame I)

namespace Hall

variable {T : WireSys W.bg.N}
    (e : Excursion g W.T.K s I) (hd : e.d.p ∉ g.S₀) (hs : e.d.p ∉ S)
    (μ : (W.parquet S s).Spec T)
    (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
    (r : Mission.Run (fun _ : I => T) (W.o e.d hd) (W.scope e.d hd)
      (fun _ => g.slot (W.scope e.d hd)))

variable {W U e hd hs μ x r}
    {w : I → s.Packet → Idele g.E}
    (edge : g.EdgeLaw S U.f)
include edge

lemma rig_shares {e' : Excursion g W.T.K s I}
    {w' : I → s.Packet → Idele g.E}
    {hd' : e'.d.p ∉ g.S₀} (hs : e.d.p ∉ S) (hs' : e'.d.p ∉ S)
    (hw : e.Lift U (Bandstand.rep W.T g) w)
    (hw' : e'.Lift U (Bandstand.rep W.T g) w')
    (ho : ∀ i, g.setup.Overlap S (w i) (w' i)) :
    (g.stageMaple s).Shares S U.f
      (e.rig (W.scope e.d hd) w) (e'.rig (W.scope e'.d hd') w') := by
  refine edge.stage _ _ _ _ _ _ _ hs hs' ?_ (.of_forall ho)
  obtain ⟨a,ha⟩ := hw.lim
  obtain ⟨b,hb⟩ := hw'.lim
  obtain ⟨K,hc,hk⟩ := exists_compact_mem_nhds (a/b)
  exact ⟨K,hc,(ha.div' hb) hk⟩

variable [HaveKinematics] [ScopeAPI W.T] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Picard W.T.K] [VelocityKit.{0}]

lemma Lane.pitch (h : Lane W U e hd hs μ x r)
    (hw : e.Lift U (Bandstand.rep W.T g) w)
    {L} (hL : Hired W U x μ L) :
    (W.lookout U e hd x r w).Pitch W.good U x.shape S (g.stageMaple s) L where
  toPolar := h.polar w
  sub := le_rfl
  welcome := .mk e.d hd
  self := edge.self _ _
  hears := by
    obtain ⟨D,hD⟩ := hL
    refine ⟨D,?_⟩
    filter_upwards [hD,h.meets hw] with i hi hm
    exact hi _ (W.has _ hd S hs) hm _

end Hall
end OAI.NumberTheory.Langlands.ArithmeticShtukas
