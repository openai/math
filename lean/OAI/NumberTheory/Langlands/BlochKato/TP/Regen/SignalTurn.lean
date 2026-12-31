module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Signal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Circuit
import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Answering
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Shank

/-!
# Turning the wheel
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen
open Studio Fabric Scale Local

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {A : Aura K} {R : Rates K} (h : A.Shines R)
variable {I : Batch} (q : QBatch I)
    {s t : HD I K} {s' t' : RowSeq I (Paint K)}

private lemma answers_wand (ds : A.Tableau s s') (dt : A.Tableau t t')
    {f} (w : (A.dust I).Wand f)
    {fee} (k : (A.ink.F I).Carries (A.ink.F I) f fee) (e : s + fee ≤ t) :
    Answers h.toStageLights q ds.draw dt.draw (h.table q ds) (h.table q dt)
      (k.Wmap e) (((w.carriesX k).op ∅).Wmap e) := by
  rw [Carries.op_Wmap]
  intro v x hv
  exact (h.table_rep q dt).mpr (w.rep_light _ _ k e Den.one ((h.table_rep q ds).mp hv))

private lemma answers_jewel (ds : A.Tableau s s') (b : A.Bindery) :
    Answers h.toStageLights q ds.draw ds.draw (h.table q ds) (h.table q ds)
      (listen h.toStageLights s) (Op.Wdiag s (jewel (b.sky I).spin)) :=
  answers_wand h q ds ds ((b.stir I).wand I.e)
    ((A.ink.spin I b.ink_ok).acts_all I.e (fun _ => .e)) (add_zero s).le

variable {G : ℕ → Globe} {g : A.D.Gnomon G} {m : A.L.Meridian g}
    {p : ℕ} [Fact p.Prime] {x : ℕ}

private lemma answers_both (ds : A.Tableau s s') (dt : A.Tableau t t')
    {a} (d : (A.hbed I).Drape x a s t)
    (ret : (signal m p x).Returns)
    (e : s + (dime K x).charge I ≤ t) :
    Answers h.toStageLights q ds.draw ds.draw (h.table q ds) (h.table q ds)
      (dip (A.ink.F I) s t (mark x a) t ∘ₗ resing h.toStageLights m x e)
      (dip (A.dust I).X s t (mark x a) t ∘ₗ (ret.XOp I).Wmap e) := by
  intro v y hv
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  exact answers_dip h q ds dt d _ _
    (answers_wand h q ds dt (ret.wand I) (ret.darkRaw_carries I) e v y hv)

include h q in
public lemma signal_circuit (bal : g.Balanced A.dye)
    (ret : (signal m p x).Returns) (b : A.Bindery) :
    Circuit A.quay (b.sky I).spin x (ret.XOp I) := by
  intro s t a eq d cs ct y
  have l := (h.ink_use q).loom
  have ds : A.Tableau s (reps s) :=
    ⟨d.rect, ⟨fun _ => by rw [d.rect]; exact zero_mem _, d.high⟩, draw s⟩
  have dt : A.Tableau t (reps t) :=
    ⟨d.rect', ⟨fun _ => by rw [d.rect']; exact zero_mem _,
      fun i => (d.high i).trans (l.ok.w_mono d.le i)⟩, draw t⟩
  obtain ⟨z, hz⟩ := turn h.toStageLights m q h.bright.ready.toPrimed bal d
    (l.readway rfl d) eq ds.draw cs ct (h.table q ds)
    (answers_both h q ds dt d ret eq.le) (answers_jewel h q ds b) y
  exact ⟨z, (dip_same _).symm.trans hz⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
