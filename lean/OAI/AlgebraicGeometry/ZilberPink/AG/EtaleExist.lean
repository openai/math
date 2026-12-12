module

public import OAI.AlgebraicGeometry.ZilberPink.AG.RawEval
public import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleCoord
import OAI.AlgebraicGeometry.ZilberPink.AG.QSmoothPt
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothAn
import OAI.AlgebraicGeometry.ZilberPink.AG.LocalOps

/-!
# Existence of étale coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X ι : Type} [Var X] [Finite ι] {x : X}

lemma etaleCoord_rawVal (z : ι → (model X).X.Raw)
    (hz : ∀ i, (model X).X.RegAt (supp x) (z i))
    (hc : (model X).π.Chart (supp x) (fun i => z i (supp x))) :
    EtaleCoord (fun x i => rawVal x (z i)) x :=
  ⟨hc.smoothAt, .pi (fun i => morphAt_rawVal (hz i)),
   (hc.holIsoAt_an (x := points X x) z hz).comp (holIsoAt_points x)⟩

lemma SmoothPt.exists_etaleCoord (h : SmoothPt x) :
    ∃ (n : ℕ) (z : X → Fin n → ℂ), EtaleCoord z x := by
  obtain ⟨z,hz,hc⟩ := (smoothPt_iff.mp h).exists_chart_raw
  exact ⟨_,_,etaleCoord_rawVal z hz hc⟩

variable [QForm X]

lemma etaleCoord_qrawVal (z : ι → (qmodel X).X.Raw)
    (hz : ∀ i, (qmodel X).X.RegAt (qsupp x) (z i))
    (hc : (qmodel X).π.Chart (qsupp x) (fun i => z i (qsupp x))) :
    EtaleCoord (fun x i => qrawVal x (z i)) x ∧
    QMorphAt (fun x i => qrawVal x (z i)) x := by
  refine ⟨?_, .pi (fun i => qmorphAt_qrawVal (hz i))⟩
  rw [qsupp_eq] at hz hc
  simp only [qrawVal_eq]
  exact etaleCoord_rawVal _ (fun i => .map _ _ (hz i)) (hc.baseChange (qcart X).pb)

lemma SmoothPt.exists_etaleCoord_q (h : SmoothPt x) :
    ∃ (n : ℕ) (z : X → Fin n → ℂ), EtaleCoord z x ∧ QMorphAt z x := by
  obtain ⟨z,hz,hc⟩ := (smoothPt_q_iff.mpr h).exists_chart_raw
  exact ⟨_,_,etaleCoord_qrawVal z hz hc⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
