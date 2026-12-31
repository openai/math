module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.API
public import OAI.NumberTheory.Langlands.OpWire
public import OAI.NumberTheory.Langlands.TransverseWire
import OAI.NumberTheory.Langlands.SeedTransport
import OAI.NumberTheory.Langlands.LawBattery
import OAI.NumberTheory.Langlands.TFun.Compresses.PromoteMeasured
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.StableWire
import OAI.NumberTheory.Langlands.PropagationOfSplitting
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.Dual
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete

/-! Richness and splitting for opposite models. -/

noncomputable section


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw

open Transverse WireSys Filter
open scoped Ac

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {S : WireSys N} (m : S.Model)

section

variable (h : m.wire.Compresses (len N))
include h

theorem mass_eventually : ∀ᶠ W in batteryFilter (len N), len m.cat (m.wire W) = 1 :=
  (batteryFilter.mass _).mono fun W hw => (h.mass W).trans hw

theorem absorbs (D : m.cat) (hd : len m.cat D = 1) :
    ∀ᶠ W in batteryFilter (len N), Nonempty (IsoA (D ⊗ₒ m.wire W) (m.wire W)) :=
  (h.iso (m.dense D) (m.dense (tUnit _)) (hd.trans (len_tUnit _).symm)).mono fun _ =>
    Nonempty.map (fun i => i.trans (tLUnit _))

theorem cofinal :
    Tendsto m.wire (batteryFilter (len N)) (batteryFilter (len m.cat)) := by
  intro s hs
  obtain ⟨D,hd,hD⟩ := (batteryFilter.mem_iff (len_tUnit _) len_tObj).mp hs
  exact ((absorbs m h D hd).and (mass_eventually m h)).mono fun W hw => hD _ ⟨_,hw.1⟩ hw.2

variable [TensorMeasured N]

theorem rich (t : BatterySequences N) : BatteryRich m.cat := by
  have := t.countable
  have := h.neBot
  refine ⟨fun X Y l => ?_, fun {X Y} f fm => ?_, fun D hd => ?_⟩
  · obtain ⟨_,mass,p⟩ :=
      ((mass_eventually m h).and (h.iso (m.dense X) (m.dense Y) l)).exists
    exact ⟨_,mass,p⟩
  · obtain ⟨_,mass,p⟩ :=
      ((mass_eventually m h).and (h.mono (m.dense Y) fm)).exists
    exact ⟨_,mass,p⟩
  · obtain ⟨W,mass,p⟩ :=
      ((mass_eventually m h).and (eventually_countable_forall.mpr
        (fun n => absorbs m h (D n) (hd n)))).exists
    exact ⟨fun _ => m.wire W, fun _ => mass, fun n => (p n).map IsoA.symm⟩

end

public theorem stocked [TensorMeasured N] [QLinear N] [S.Complete] (s : m.wire.Scales 1)
    (g : Strong (len N)) (t : BatterySequences N) (seed : HasSeed N) :
    Stocked m := by
  have h := g.universal.compresses (j := m.wire) (fun X => by rw [s.len_mul, one_mul])
  exact {
    scales := s
    complete := inferInstance
    allLengths := ⟨fun x hx => by
      obtain ⟨X,p⟩ := g.all_sizes x hx
      exact ⟨m.wire X, (h.mass X).trans p⟩⟩
    compresses := h
    cofinal := cofinal m h
    batteryRich := rich m h t
    hasSeed := seed.transport s zero_lt_one
    transverse := g.universal.hasTransverse _ (funext fun X =>
      (mass_ofCategory (X := m.wire X)).trans (h.mass X))
  }

public theorem split [S.Attained] (s : m.wire.Scales 1)
    (g : Strong (len N)) (e : S.AllSplit) :
    (ofCategory m.cat).AllSplit := by
  have h := g.universal.compresses (j := m.wire) (fun X => by rw [s.len_mul, one_mul])
  have := m.cut.independent
  have : m.wire.wireSys.Attained :=
    (m.cut.inv m.surjective).attained (by
      rw [Emb.surjective_iff.mp (m.cut.inv_surjective m.surjective)]
      exact Sub.attainClosed_top)
  have := h.attained m.dense
  refine allSplit_of_pull m.wire ?_ (e.transfer m.cut m.surjective)
  intro Y _
  have := h.neBot
  obtain ⟨W,mass,X,t⟩ := ((mass_eventually m h).and (h.iso_some (m.dense Y))).exists
  exact ⟨m.wire W,X, by rw [mass_ofCategory, mass]; exact zero_lt_one,t⟩

public theorem split_retro [S.Attained] (k : S.op.Model) (s : k.retro.wire.Scales 1)
    (g : Strong (len N)) (e : S.AllSplit) :
    (ofCategory k.cat).AllSplit := by
  apply allSplit_of_op
  have h : (ofCategory k.cat.op).AllSplit := split k.retro s g e
  exact h.transfer ((retroSb k.cat).inv (retroSb_surj _)) ((retroSb k.cat).inv_surjective _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw
