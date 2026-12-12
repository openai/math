module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveHeight
public import OAI.AlgebraicGeometry.ZilberPink.AG.QLocal
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveHeightEval

/-!
# Altitude of projective points

In particular, on a variety with an injection to projective space
(morphism over Qbar), a rational function has log norm
at most linear in altitude, over a fixed number field.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Arith
open Analytic AG Set _root_.AlgebraicGeometry.PSpace

variable {ι κ : Type}

def Over (p : CP ι) (K : IntermediateField ℚ ℂ) :=
  ∃ v, Rep p v ∧ ∀ i, v i ∈ K

def elev (p : CP ι) := alt (exists_rep p).choose

lemma elev_nonneg (p : CP ι) : 0 ≤ elev p := projectiveHeight_nonneg _

variable {p : CP ι} {v : ι → ℂ} [Finite ι]

lemma seen_rep (h : Rep p v) (hp : QPt p) : Seen v := by
  obtain ⟨w,r,q⟩ := qpt_cp.mp hp
  obtain ⟨a,rfl⟩ := h.exists_unit_smul r
  exact seen_qpt a.ne_zero q

lemma elev_eq (h : Rep p v) (hp : QPt p) : elev p = alt v := by
  obtain ⟨a,r⟩ := h.exists_unit_smul (exists_rep p).choose_spec
  rw [elev,← r]
  exact alt_smul (seen_rep h hp) a.ne_zero

variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]

lemma Over.qpt (h : Over p K) : QPt p := by
  obtain ⟨v,r,q⟩ := h
  exact qpt_cp.mpr ⟨v,r,qpt_pi_iff.mpr fun i => qpt_complex.mpr (le_algebraicClosure ℚ ℂ K (q i))⟩

private lemma Over.small (h : Over p K) :
    ∃ w, Rep p (inflate w) ∧
      jointDegree w ≤ Module.finrank ℚ K ∧ affineHeight w = elev p := by
  have hp := h.qpt
  obtain ⟨v,r,q⟩ := h
  obtain ⟨i,n⟩ := Function.ne_iff.mp (CP.rep_ne_zero r)
  let f := IntermediateField.inclusion (show K ≤ qbar from le_algebraicClosure ℚ ℂ K)
  let z j : K := ⟨_, K.div_mem (q j) (q i)⟩
  let w j := f (z j)
  have d : Discerns v w := ⟨_,inv_ne_zero n,fun j => div_eq_inv_mul ..⟩
  refine ⟨w,?_,?_,?_⟩
  · have : inflate w = (v i)⁻¹ • v := funext fun j => div_eq_inv_mul ..
    rw [this]
    exact CP.rep_smul r (inv_ne_zero n)
  · let : NumberField K := ⟨⟩
    exact (jointDegree_map f z).trans_le (jointDegree_le z)
  · rw [elev_eq r hp,d.eq]
    exact affineHeight_of_one ⟨i,Subtype.ext (div_self n)⟩

variable {X : Type} [Var X] [QForm X] {φ : X → CP ι}
variable (K)

private lemma elev_log_all (h : QMorph φ) (i : Function.Injective φ)
    {f : X → ℂ} (hf : QMorph f) :
    ∃ B, 0 ≤ B ∧ ∀ x, Over (φ x) K → |Real.log ‖f x‖| ≤ B * (1 + elev (φ x)) := by
  let S := {z : X × (ι → ℂ) | Rep (φ z.1) z.2}
  have hs : ZK S := zlc_rep.zk.preimage ((h.morph.comp morph_fst).prodMk morph_snd)
  have field z (hz : z ∈ S) : f z.1 ∈ fld z.2 := by
    have le : fld (φ z.1) ≤ fld z.2 :=
      fld_le_fld_iff.mpr fun σ r => (qconj_rep σ hz).unique (by rwa [r])
    rw [h.fld_eq i] at le
    exact le (hf.mem_fld _)
  obtain ⟨B,b,e⟩ := fld_log_bound hs morph_snd (hf.morph.comp morph_fst)
    field (Module.finrank ℚ K)
  refine ⟨B,b,fun x n => ?_⟩
  obtain ⟨w,r,d,a⟩ := n.small
  rw [← a]
  exact e (x,inflate w) r _ d rfl

lemma elev_log (h : QMorph φ) (i : Function.Injective φ)
    (f : X → ℂ) :
    ∃ B, 0 ≤ B ∧ ∀ x, QMorphAt f x → Over (φ x) K →
      |Real.log ‖f x‖| ≤ B * (1 + elev (φ x)) := by
  let s := {x | QMorphAt f x}
  have : Fact (ZLC s) := ⟨zo_qmorphAt.zlc⟩
  have : Fact (Defined s) := ⟨defined_qmorphAt⟩
  have hf : QMorph (s.domRestrict f) := qmorph_restrict (fun _ h => h)
  obtain ⟨B,b,e⟩ := elev_log_all K (h.comp qmorph_val) (i.comp Subtype.val_injective) hf
  exact ⟨B,b,fun x hx => e ⟨x,hx⟩⟩

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
