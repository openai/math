module
public import OAI.NumberTheory.BSD.C10.Twins.Builder
public import OAI.NumberTheory.BSD.C10.Twins.Device.Mid.Spec
public import OAI.NumberTheory.BSD.C12.Diag.Spec
import OAI.NumberTheory.BSD.C10.Twins.Device.Mine
public import OAI.NumberTheory.BSD.C10.Reactor.Reactor
import OAI.NumberTheory.BSD.C10.Twins.Projection
import OAI.NumberTheory.BSD.C10.Twins.Show

/-!
# Building simultaneous realizations

We get the synchronization estimates by applying the scan hypotheses
to the particular low-level representatives chosen by the darkroom.
We form the latter via the board over the plot ledger.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C10

open ShaFiniteness Stage
variable {G : PhaseGroup} {A D : Deck G} {ι : Type} {s : D.Shop ι}

private theorem sync {a : Actual A} {Ω : Sample} {X : XSystem a.engine Ω} {forget : ι → Ind}
    {P : Carrier a.engine.L s.M} {O : Outer X P}
    (S : Darkroom A s forget a.engine.P P)
    (h : S.σ.Success S.spool s.u O) :
    S.Sync O where
  pressure c t r p := by
    simp only [Penalty.push_push]
    exact h.pressure c t p (fun i a => S.back i (O.embed r a)) (fun _ => S.rel_back _)
  lift := by
    intro I _ E f x r U d hu
    simpa only [probes_plains] using h.liftable (plains f x) f (fun _ => rfl) hu
  shadow := by
    intro I _ E x t l hl ht r p d hd ε he
    simp only [Penalty.push_push]
    exact h.shadow x hl ht p (fun i a => S.back i (O.embed r a)) (fun _ => S.rel_back _) d hd ε he

private theorem rate_base {u : Ultrafilter ι} [UFree u] {v : Deck.ScreenRate ι}
    (h : v = ⟨u, BareRate.base u⟩) : v.rate = BareRate.base v.u := h.symm ▸ rfl

public theorem twinBuilder [Recovery] [ReactorAPI] [Mold.Laws] [DiagramAPI] [LedgerSpec] :
    TwinBuilder where
  build := by
    intro G A D a _ _ _ Ω X ι forget u _ p s b P _ O _ sq S σ hrate hm hc hs
    have he : s.u = u := congrArg Deck.ScreenRate.u hrate
    subst u
    obtain ⟨L, hg⟩ := LedgerSpec.exists_ledger p s.toScreen (rate_base hrate)
    let R : Darkroom A s forget a.engine.P P := {
      ultraT := a.engine.ultra
      U := b.PM
      ultraU := b.ultra_PM
      B := L.board b
      board_good := hg.good_board b
      sq := sq
      monoidal := hm
      spool := S
      compat := hc
      σ := σ
      basic := hs.toBasic
      light := fun c E => hs.toBasic.light_wordMask S c E b.ultra_PM
    }
    obtain ⟨π, hf, good, hp⟩ := (sync R hs).exists_profile
    exact ⟨π, hf, good, ⟨hp.display⟩⟩

end OAI.NumberTheory.BSD.C10
