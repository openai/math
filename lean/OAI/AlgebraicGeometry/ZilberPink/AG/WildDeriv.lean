module

public import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleDeriv
import OAI.AlgebraicGeometry.ZilberPink.AG.ChartTangent
import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleAffine
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineOpen
import Mathlib.RingTheory.Unramified.Field

/-!
# Arithmetic derivatives in étale coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {K : Type*} [CommSemiring K] [Algebra K ℂ]

lemma deriv_qbar (d : Derivation K ℂ ℂ) (a : qbar) :
    d (algebraMap qbar ℂ a) = 0 := by
  let t : (algebraMap ℚ qbar).Tangent (algebraMap qbar ℂ) :=
    .mk (fun x => d (algebraMap qbar ℂ x)) (by simp) (by simp [d.leibniz]) (fun r => by
      simpa [Algebra.smul_def] using map_rat_smul d r (1 : ℂ))
  have h : (algebraMap ℚ qbar).UnramCoord Empty.elim :=
    RingHom.unramCoord_empty.mpr (RingHom.formallyUnramified_algebraMap.mpr
      (.of_isSeparable ..))
  have e : t = 0 := h.ext_tangent (fun i => i.elim)
  exact DFunLike.congr_fun e a

private lemma liftDeriv {S R A ι : Type} [CommRing S] [CommRing R] [CommRing A]
    {g : S →+* R} {c : R →+* A} {Z : ι → A} (h : c.FormalCoord Z) (v : g.Tangent c) :
    ∃ t : (c.comp g).Tangent (RingHom.id A), (∀ r, t (c r) = v r) ∧ ∀ i, t (Z i) = 0 := by
  obtain ⟨b,hb,bc,bz⟩ := h.lift (p := DualNumber.red A) DualNumber.red_surjective
    DualNumber.red_nilpotent
    (a := RingHom.id A) v.red_comp_dualHom (fun i => ⟨Z i,0⟩) (fun _ => rfl)
  obtain ⟨t,rfl⟩ := RingHom.Tangent.exists_dualHom (f := c.comp g) b hb (by
    rw [← RingHom.comp_assoc, bc, RingHom.Tangent.dualHom_comp,RingHom.id_comp])
  exact ⟨t,fun r => congrArg TrivSqZeroExt.snd (RingHom.congr_fun bc r),
           fun i => congrArg TrivSqZeroExt.snd (bz i)⟩

variable {X ι : Type} [Var X] [Fintype ι] {z : X → ι → ℂ} {x : X} {f : X → ℂ}
  (d : Derivation K ℂ ℂ)

omit [Fintype ι] in
private lemma lift_complex {A : Type} [CommRing A] {c : ℂ →+* A} {Z : ι → A}
    (h : c.FormalCoord Z) :
    ∃ t : (c.comp (algebraMap qbar ℂ)).Tangent (RingHom.id A),
      (∀ r, t (c r) = c (d r)) ∧ ∀ i, t (Z i) = 0 :=
  liftDeriv h (.mk (fun a => c (d a)) (by simp) (by simp [d.leibniz])
    (fun a => by rw [deriv_qbar,map_zero]))

private lemma wild_affine [IsAffine (model X).X] (hz : ∀ x, EtaleCoord z x) (hf : Morph f) :
    Morph (fun x => d (f x) - chartDeriv z f x (fun i => d (z x i))) := by
  let h := morph_of_forall_etaleCoord hz
  have hc := h.formalChart hz
  obtain ⟨t,tc,tz⟩ := lift_complex d hc.formalCoord
  apply (morph_valΓ (t hf.section)).congr
  intro x
  let u : (Sp.adj (model X).π).Tangent (valΓ x) := .mk
    (fun a => d (valΓ x a) - valΓ x (t a))
    (by simp; intros; ring)
    (by simp [t.leibniz,d.leibniz]; intros; ring)
    (by simp [tc])
  have e := chartDeriv_eq_tangent hc valΓ (fun a => (morph_valΓ a).holAt x)
    (by simp) (by simp) (hz x).holIsoAt u (fun i => d (z x i)) (by simp [u,tz]) hf.section
  simp only [Morph.valΓ_section,u,RingHom.Tangent.mk_apply] at e
  rw [e, sub_sub_cancel]

lemma EtaleCoord.morphAt_wild (hz : EtaleCoord z x) (hf : MorphAt f x) :
    MorphAt (fun x => d (f x) - chartDeriv z f x (fun i => d (z x i))) x := by
  obtain ⟨s,_,hs,hx,h,_⟩ := exists_affine_open (hz.eventually.and hf.eventually)
  apply MorphAt.mk hs hx
  exact (wild_affine d (fun y => hs.etaleCoord_iff.mpr (h y.property).1)
    (morph_restrict (fun _ hy => (h hy).2))).congr
      (fun y => by rw [hs.chartDeriv (h y.property).1]; rfl)

variable [QForm X]

private lemma wild_qaffine [IsAffine (qmodel X).X] (hz : ∀ x, EtaleCoord z x)
    (h : QMorph z) (hf : QMorph f) :
    d (f x) = chartDeriv z f x (fun i => d (z x i)) := by
  let t : (Sp.adj (qmodel X).π).Tangent (qvalΓ x) :=
    .mk (fun a => d (qvalΓ x a)) (by simp) (by simp [d.leibniz])
      (fun a => by rw [qvalΓ_const]; exact deriv_qbar d a)
  simpa [t] using (chartDeriv_eq_tangent (h.formalChart hz) qvalΓ
    (fun a => (qmorph_qvalΓ a).morph.holAt x)
    (by simp) (by simp) (hz x).holIsoAt t (fun i => d (z x i)) (by simp [t]) hf.section).symm

lemma EtaleCoord.wild (hz : EtaleCoord z x) (qz : QMorphAt z x) (hf : QMorphAt f x) :
    d (f x) = chartDeriv z f x (fun i => d (z x i)) := by
  obtain ⟨s,_,_,hs,hx,h,_⟩ := exists_affine_open_q
    (((hz.eventually_q qz).and qz.eventually).and hf.eventually)
  have e := wild_qaffine d (x := (⟨x,hx⟩ : s))
    (fun y => hs.etaleCoord_iff.mpr (h y.property).1.1)
    (qmorph_restrict (fun _ hy => (h hy).1.2))
    (qmorph_restrict (fun _ hy => (h hy).2))
  rw [hs.chartDeriv (h hx).1.1] at e
  exact e

end OAI.AlgebraicGeometry.ZilberPink.AG
