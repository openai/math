module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.FetchAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Loopback

/-!
# Concrete tables respect the dip
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen
open Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {A : Aura K} {R : Rates K} (h : A.Shines R)
variable {I : ℕ → Type} (q : QBatch I)
    {s t u : HD I K} {s' u' : RowSeq I (Paint K)}

lemma answers_dip (ds : A.Tableau s s') (du : A.Tableau u u') {x p}
    (d : (A.hbed I).Drape x p s t) :
    Answers h.toStageLights q du.draw ds.draw (h.table q du) (h.table q ds)
      (dip (A.ink.F I) s t (mark x p) u) (dip (A.dust I).X s t (mark x p) u) := by
  intro v y hv
  have b := h.boarded q
  exact (h.table_rep q ds).mpr (dip_rep _ _ Den.one
    (b.raw.loom.readway rfl d) (b.X_use.loom.readway rfl d)
    ((b.fog_use _).loom.readway rfl d) ((h.table_rep q du).mp hv))

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma vol_change {s' : RowSeq I (Paint K)} (ds : Draw s s')
    (v : POL (uf.cls fun n => ∑ᶠ i, Raw.vol A.P A.b (reps s n i))) :
    POL' (fun n => ∑ᶠ i, Raw.vol A.P A.b (s' n i)) := by
  have eq : uf.cls (fun n => ∑ᶠ i, Raw.vol A.P A.b (reps s n i)) =
      uf.cls (fun n => ∑ᶠ i, Raw.vol A.P A.b (s' n i)) := by
    rw [uf.cls_eq]
    filter_upwards [ds.eventually] with n hn
    rw [funext hn]
  unfold POL'
  rw [← eq]
  exact v

lemma answering : FetchAPI K := by
  intro R A h I q s u t s' u' ds du x p d vol ut
  have loan := loan_dip h.toStageLights q h.bright.ready.toPrimed ds du d
    ((h.ink_use q).loom.readway rfl d) ut (vol_change ds.draw vol)
    (answers_dip h q ds du d)
  rw [dip, dite_eq_left ut] at loan
  exact loan

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
