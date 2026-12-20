module

import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Det
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.TwistRank
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.JacobianSampling.Hit
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.JacobianSampling.Power
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.JacobianSampling.Nonspecial
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.VB
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.OfEquiv
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi

/-!
# A small sampler: one divisor point
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Sample

open ModSh
attribute [local instance] IsProjective.isProper

variable {X : Scheme.{0}} {k : Type} [Field k]

section
variable (π : X ⟶ Sp k) [IsProper π] (hd : Order.krullDim X ≤ 1)

lemma _root_.OAI.NumberTheory.Transcendence.ModSh.degree_free (r : ℕ) :
    (X.𝒪.free (Fin r)).degree π r = 0 := by
  rw [(freePi ..).degree_eq, degree,
    euler_pi _ (fun _ ↦ X.𝒪.vbOfRank_self.fp)]
  simp

lemma syzygy_rank {A : X.Line} (hg : A.toMod.Generated)
    {r : ℕ} (hr : A.toMod.h π 0 = r + 1) :
    (A.toMod.syzygy π).VBOfRank r := by
  have (x : X) : Nontrivial (X.𝒪 x) := inferInstanceAs (Nontrivial (X.Os x))
  obtain ⟨e⟩ := A.fp.nonempty_pbFwdEquiv π hr
  have h := (X.𝒪.vbOfRank_free (Nat.card_fin _)).of_equiv e.symm
  have s := syzygy_shortExact π (hg.surjective_evaluation π)
  have hv := s.vb_left h.vb A.vb
  refine vbOfRank_iff_vb_finrank.mpr ⟨hv, fun x ↦ ?_⟩
  have hrk := s.finrank_middle hv A.vb x
  rw [h.finrank, A.vbOfRank.finrank] at hrk
  omega

include hd in
lemma sampler_degree {A : X.Line} (hg : A.toMod.Generated)
    {r : ℕ} (hr : A.toMod.h π 0 = r + 1) :
    (A.toMod.syzygy π).dual.degree π r = A.degree π := by
  obtain ⟨e⟩ := A.fp.nonempty_pbFwdEquiv π hr
  have h := (X.𝒪.vbOfRank_free (Nat.card_fin _)).of_equiv e.symm
  have s := syzygy_shortExact π (hg.surjective_evaluation π)
  have hv := syzygy_rank π hg hr
  obtain ⟨_, _, t⟩ := s.dual hv.fp h.fp A.vb
  have := t.degree_add π A.vb.dual.fp hv.dual.fp 1 r
  rw [add_comm 1 r, (e.dual.trans (freeDual ..)).degree_eq, degree_free,
    (lineDual _).degree_eq, degree_line, LineBundle.degree_inv π hd] at this
  omega

end

lemma FreeAt.eval_bijective (π : X ⟶ Sp k) [IsProper π] {A : X.Line} {x : X}
    (hf : FreeAt A x) (h1 : A.toMod.h π 0 = 1) :
    Bijective (A.toMod.evaluation π x) := by
  obtain ⟨e⟩ := A.fp.eval_one π h1
  let f : X.Os x →ₗ[X.Os x] X.Os x :=
    (A.toMod.evaluation π x).comp (e x).toLinearMap
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := exists_evaluation π s x
  obtain ⟨a₀, rfl⟩ := (e x).surjective t
  let a : X.Os x := a₀
  have u : IsUnit (f 1) := by
    have h : IsUnit (f (a • (1 : X.Os x))) := by
      rw [smul_eq_mul, mul_one]
      exact show IsUnit (f a) from (show f a = _ from ht).symm ▸ hs
    rw [map_smul, smul_eq_mul] at h
    exact isUnit_of_mul_isUnit_right h
  have : Bijective f := by
    rw [show ⇑f = (· * f 1) from funext fun x ↦ by simpa using f.map_smul x 1]
    exact u.unit.mulRight_bijective
  exact ((e x).bijective.of_comp_iff _).mp this

variable {π : X ⟶ Sp k} [IsProper π]

theorem tracks_step {ι : Type*} (b : ι → X) (P : Point π)
    (r : ℕ) (hr : 1 ≤ r) (A : X.Line)
    (hfp : (A.toMod.syzygy π).FP)
    (ha : (A * (P.L⁻¹)^r).toMod.Acyclic)
    (h1 : (A * (P.L⁻¹)^r).toMod.h π 0 = 1)
    (hf : ∀ i, FreeAt (A * (P.L⁻¹)^r) (b i)) :
    Tracks b P.L.toMod r (A.toMod.syzygy π).dual := by
  obtain ⟨T, u, v, h, t⟩ := P.syzygy_power A r hr
  have s : Hit b (A.toMod.syzygy π) (T.syzygy π) :=
    ⟨v.syzygy π, fun i ↦ h.syzygy_bijective π ha _ ((hf i).eval_bijective π h1)⟩
  refine ⟨_, (t.dual (LineBundle.vb _)).equiv_layer ?_,
    s.dual hfp (t.vb (LineBundle.vb _)).fp⟩
  simpa only [inv_inv] using lineDual P.L⁻¹

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Sample
