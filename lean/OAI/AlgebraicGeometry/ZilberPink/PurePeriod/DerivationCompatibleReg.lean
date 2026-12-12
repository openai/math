module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.DerivationCompatibleChange
public import OAI.AlgebraicGeometry.ZilberPink.AG.WildDeriv
import OAI.AlgebraicGeometry.ZilberPink.AG.ChartTangent
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothAn
import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleAffine
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineOpen

/-!
# Regular functions are calm

The commutator is a tangent vector killing the coordinates. Cf. the proofs
of regularity of wild derivatives (AG.WildDeriv, AG.EtaleDeriv; analogous
reduction to affine, tangent computation).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic AG
open _root_.AlgebraicGeometry

variable {X I : Type} [Var X] [Fintype I] {x : X} {z : X → I → ℂ} {f : X → ℂ}

lemma scalarDeriv_reg (hz : EtaleCoord z x) (hf : MorphAt f x) (δ : CDer) :
    MorphAt (scalarDeriv z δ f) x :=
  hz.morphAt_wild δ hf

variable [DecidableEq I]

private lemma affine [IsAffine (model X).X] (hz : ∀ x, EtaleCoord z x) (hf : Morph f)
    (δ : CDer) (i) :
    clash z (fun _ => sc δ) i f x = 0 := by
  let h := morph_of_forall_etaleCoord hz
  have iso := (hz x).holIsoAt
  have p a := (morph_valΓ a).holAt x
  have q a := (scalarDeriv_reg (hz x) ((morph_valΓ a).morphAt x) δ).holAt
  let t : (Sp.adj (model X).π).Tangent (valΓ x) :=
    .mk (fun a => clash z (fun _ => sc δ) i (fun y => valΓ y a) x)
      (fun a b => by simp only [map_add]; exact clash_add iso (p a) (p b) (q a) (q b) i)
      (fun a b => by
        simp only [map_mul]
        refine (clash_smul iso (p a) (p b) (q a) (q b) i).trans ?_
        simp only [smul_eq_mul]; rw [mul_comm _ (valΓ x b)])
      (fun a => by simpa using (calm_const z (sc δ) a x).no_clash i)
  have e : t = 0 := by
    refine (h.formalChart hz).unramCoord.ext_tangent fun j => ?_
    simpa [t] using (calm_coord iso δ j).no_clash i
  simpa [t] using DFunLike.congr_fun e hf.section

lemma calm_reg (hz : EtaleCoord z x) (hf : MorphAt f x) (δ : CDer) : ScalarCompatible z δ f x := by
  refine .mk' hf.holAt (scalarDeriv_reg hz hf δ).holAt fun i => ?_
  obtain ⟨s,_,hs,hx,h,_⟩ := exists_affine_open (hz.eventually.and hf.eventually)
  exact (clash_pull (hs.openImm_val.holIsoAt ⟨x,hx⟩) hz.holIsoAt (fun _ => sc δ) i f).symm.trans
    (affine (fun y => hs.etaleCoord_iff.mpr (h y.property).1)
      (morph_restrict (fun _ hy => (h hy).2)) δ i)

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
