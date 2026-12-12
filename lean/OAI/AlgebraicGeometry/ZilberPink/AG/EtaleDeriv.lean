module

public import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleOpen
import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleAffine
import OAI.AlgebraicGeometry.ZilberPink.AG.ChartTangent
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineOpen
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothAn

/-!
# Derivatives in étale coordinates are regular
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Filter
variable {X ι : Type} [Var X] [Fintype ι] {x : X}
variable {z v : X → ι → ℂ} {f : X → ℂ}

lemma ZO.chartDeriv {s : Set X} [Fact (ZLC s)] (hs : ZO s)
    {x : s} (hz : EtaleCoord z x.val) (f : X → ℂ) :
    AG.chartDeriv (s.domRestrict z) (s.domRestrict f) x = AG.chartDeriv z f x.val :=
  chartDeriv_comp (hs.openImm_val.holIsoAt x) hz.holIsoAt f

private lemma affine [IsAffine (model X).X] (hz : ∀ x, EtaleCoord z x)
    (hf : Morph f) (hv : Morph v) :
    Morph (fun x => chartDeriv z f x (v x)) := by
  let h := morph_of_forall_etaleCoord hz
  obtain ⟨b,hb⟩ := exists_chartDeriv_val (h.formalChart hz) valΓ (fun a => (morph_valΓ a).holAt)
    (by simp) (by simp) (fun x => (hz x).holIsoAt) hv.coords hf.section
  exact (morph_valΓ b).congr (fun x => by simpa using hb x)

lemma EtaleCoord.morphAt_chartDeriv (hz : EtaleCoord z x)
    (hf : MorphAt f x) (hv : MorphAt v x) :
    MorphAt (fun x => chartDeriv z f x (v x)) x := by
  obtain ⟨s,_,hs,hx,h,_⟩ :=
    exists_affine_open (hz.eventually.and (hf.eventually.and hv.eventually))
  apply MorphAt.mk hs hx
  exact (affine (fun y => hs.etaleCoord_iff.mpr (h y.property).1)
    (morph_restrict (fun _ hy => (h hy).2.1))
    (morph_restrict (fun _ hy => (h hy).2.2))).congr
      (fun y => by rw [hs.chartDeriv (h y.property).1]; rfl)

variable [QForm X]

private lemma qaffine [IsAffine (qmodel X).X] (hz : ∀ x, EtaleCoord z x)
    (h : QMorph z) (hf : QMorph f) (hv : QMorph v) :
    QMorph (fun x => chartDeriv z f x (v x)) := by
  obtain ⟨b,hb⟩ := exists_chartDeriv_val (h.formalChart hz) qvalΓ
    (fun a => (qmorph_qvalΓ a).morph.holAt)
    (by simp) (by simp) (fun x => (hz x).holIsoAt) hv.coords hf.section
  exact (qmorph_qvalΓ b).congr (fun x => by simpa using hb x)

lemma EtaleCoord.qmorphAt_chartDeriv (hz : EtaleCoord z x) (qz : QMorphAt z x)
    (hf : QMorphAt f x) (hv : QMorphAt v x) :
    QMorphAt (fun x => chartDeriv z f x (v x)) x := by
  obtain ⟨s,_,_,hs,hx,h,_⟩ := exists_affine_open_q
    (((hz.eventually_q qz).and qz.eventually).and (hf.eventually.and hv.eventually))
  apply QMorphAt.mk hs hx
  exact (qaffine (fun y => hs.etaleCoord_iff.mpr (h y.property).1.1)
    (qmorph_restrict (fun _ hy => (h hy).1.2))
    (qmorph_restrict (fun _ hy => (h hy).2.1))
    (qmorph_restrict (fun _ hy => (h hy).2.2))).congr
      (fun y => by rw [hs.chartDeriv (h y.property).1.1]; rfl)

end OAI.AlgebraicGeometry.ZilberPink.AG
