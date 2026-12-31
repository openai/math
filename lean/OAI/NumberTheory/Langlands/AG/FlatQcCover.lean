module

public import OAI.NumberTheory.Langlands.AG.FlatDefs
public import OAI.NumberTheory.Langlands.Fpqc
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.AG.QuasiCompact
import OAI.NumberTheory.Langlands.AG.ChartFin

/-!
# Flat surjections cover under quasi-compactness
-/

namespace OAI.NumberTheory.Langlands.AG

open Langlands
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k}

public lemma fpqcSurj_of_flat_qc {f : X ⟶ Y} (h : Flat f) (hc : QuasiCompact f)
    (hs : Function.Surjective (ptMap f)) : FpqcSurj f := by
  intro A y
  have sq := pb.isPullback f (ofPoint y)
  have := h.representable sq
  have := (hc sq).compact
  obtain ⟨n, c, hc⟩ := Chart.fin_cover (pb f (ofPoint y))
  let a : FlatCover A := {
    I := Fin n
    B := fun i => (c i).A
    f := fun i => (c i).x.val.2
    flat := fun i => (h.pb_snd _).onCharts _ (c i).isChart
    cover p := by
      obtain ⟨x, hx⟩ := hs (ptMap (ofPoint y) ((ptSpec A).symm p))
      obtain ⟨z, -, hz⟩ := sq.exists_pt _ _ hx
      obtain ⟨i, q, rfl⟩ := hc z
      refine ⟨i, q, ?_⟩
      have hq := congrArg (ptSpec A) hz
      rw [ptMap_point, ptSpec_point, Homeomorph.apply_symm_apply] at hq
      exact hq }
  refine ⟨a, fun i _ α => ⟨X.map α (c i).x.val.1, ?_⟩⟩
  rw [Y.map_comp, f.naturality, (c i).x.property]
  rfl

end OAI.NumberTheory.Langlands.AG
