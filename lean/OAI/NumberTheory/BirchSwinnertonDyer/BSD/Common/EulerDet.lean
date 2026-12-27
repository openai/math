module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GoodAt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Control
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Open
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CrisImpl.Cris
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.LeftExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DSES

/-!
# Euler determinant at good places

Application to the Bloch coefficient, exact sequence with a torus.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory Function P4

section

variable {k U V W : Type} [Field k]
  [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  {a : Module.End k U} {b : Module.End k V} {c : Module.End k W}

lemma det_equiv (e : U ≃ₗ[k] V) (h : ∀ x, b (e x) = e (a x)) :
    b.det = a.det := by
  have hb : b = e.conj a := by
    apply LinearMap.ext; intro y
    exact (congrArg b (e.apply_symm_apply y).symm).trans (h _)
  rw [hb]
  exact LinearMap.det_conj a e

lemma det_extension [Module.Finite k V] {f : U →ₗ[k] V} {j : V →ₗ[k] W}
    (hi : Injective f) (he : Exact f j) (hs : Surjective j)
    (hf : ∀ x, b (f x) = f (a x)) (hj : ∀ x, c (j x) = j (b x)) :
    b.det = a.det * c.det := by
  have hb : j.ker ≤ j.ker.comap b := by
    intro x hx
    change j (b x) = 0
    rw [← hj, LinearMap.mem_ker.mp hx,map_zero]
  rw [LinearMap.det_eq_det_mul_det j.ker b hb]
  congr 1
  · exact det_equiv ((LinearEquiv.ofInjective f hi).trans
      (LinearEquiv.ofEq _ _ he.linearMap_ker_eq.symm)) (fun x => Subtype.ext (hf x))
  · symm
    apply det_equiv (j.quotKerEquivOfSurjective hs)
    intro y
    obtain ⟨x,rfl⟩ := j.ker.mkQ_surjective y
    exact hj x

end

open Hodge

variable {p : Nat.Primes}

namespace Hodge

variable {U V W : CRep ℚ_[p] (Gp p)}

/-- Determinant of one minus crystalline Frobenius. -/
abbrev correction (V : CRep ℚ_[p] (Gp p)) : ℚ_[p] :=
  LinearMap.det (1 - Cris.phi (base p) V)

lemma one_sub_phi_map (i : U ⟶ V) (x) :
    (1 - Cris.phi (base p) V) (Cris.map (base p) i x) =
      Cris.map (base p) i ((1 - Cris.phi (base p) U) x) := by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, Cris.phi_map, map_sub]; rfl

lemma correction_iso (e : U ≅ V) : correction U = correction V :=
  (det_equiv (D.mapIso .cris (base p) e) (one_sub_phi_map e.hom)).symm

lemma correction_extension [Module.Finite ℚ_[p] V]
    (h : IsCris (base p) V)
    {i : U ⟶ V} {j : V ⟶ W}
    (hi : Injective i.hom) (he : Exact i.hom j.hom) (hs : Surjective j.hom) :
    correction V = correction U * correction W := by
  exact det_extension (D.map_injective .cris hi) (D.map_exact .cris hi he)
    (h.map_surjective hs)
    (one_sub_phi_map i) (one_sub_phi_map j)

end Hodge

namespace GS

public lemma correction_split (p : Nat.Primes) (n : ℕ) :
    LinearMap.det (1 - Cris.phi (base p) ((GS.splitTorus ℚ (Fin n)).cof.localRep p).V) =
      (1 - (p.val : ℚ_[p])⁻¹) ^ n := by
  let T := splitTorus ℚ_[p] (Fin n)
  let V := T.VpRep p
  have h : ∀ g, V.ρ g = algebraMap ℤ_[p] ℚ_[p] (cyc ℚ_[p] p g).val • 1 :=
    fun g => LinearMap.ext fun x => splitTorus_rho (base p) _ g x
  have hd : Module.finrank ℚ_[p] (Cris (base p) V) = n :=
    (tate_isCris_weights (K := base p) (V := V) h).1.finrank_eq.trans
      ((piVp p (fun _ : Fin n => Gm ℚ_[p])).finrank_eq.trans (by
        rw [Module.finrank_pi_fintype]
        simp only [Gm.finrank_Vp]; simp))
  have e : 1 - Cris.phi (base p) V = (1 - (p.val : ℚ_[p])⁻¹) • 1 := by
    rw [sub_smul,one_smul, sub_right_inj]
    exact LinearMap.ext (CrisImpl.cyc_phi p V h)
  refine (correction_iso ((splitTorus ℚ (Fin n)).vpCofIsoAt p p)).trans ?_
  change correction V = _
  rw [correction,e,LinearMap.det_smul,hd,map_one,mul_one]

end GS

namespace AV

variable {A : AV ℚ} [A.BlochSetup]

public theorem G_goodAtImpl (h : A.GoodAt (ratPlace p)) : A.G.cof.GoodAt p :=
  A.smoothExact_G.cof_goodAt h

public theorem mark_goodAtImpl (h : A.GoodAt (ratPlace p)) (i : A.MarkIdx) :
    (A.mark i).cof.GoodAt p :=
  (A.mark i).cof_goodAt (G_goodAtImpl h) (A.mark_bounded p i)

public theorem G_det_crisImpl (h : A.GoodAt (ratPlace p)) :
    LinearMap.det (1 - Cris.phi (base p) (A.G.cof.localRep p).V) =
    LinearMap.det (1 - Cris.phi (base p) ((GS.splitTorus ℚ (Fin A.rank)).cof.localRep p).V) *
    LinearMap.det (1 - Cris.phi (base p) (A.cof.localRep p).V) := by
  have hc := (Coeff.goodAt_iff_rational.mp (G_goodAtImpl h)).1
  obtain ⟨hi,he,hs⟩ := Coeff.V_exact A.smoothExact_G.cofSplitting p p
  exact correction_extension hc hi he hs

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
