module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Dyadic.Group
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace.Extend
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTopology

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Dyadic

open OAI.NumberTheory.Transcendence Groups Arith.Local Pink Matrix Set Trace

variable (G : QGrp)

local instance : Algebra ℚ_[2] ℂ := (stdEmb 2).toAlgebra

lemma range (p : G) : p ∈ Set.range (emb G) ↔ p ∈ G.pts ℚ_[2] := by
  refine ⟨?_,?_⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  · rintro ⟨x,hx⟩
    change dmap x = p.val at hx
    exact ⟨⟨_,(mem_iff G).mpr (hx.symm ▸ p.property)⟩,Subtype.ext hx⟩

lemma conj_eq (c : G.Centerless) (a b : G) (S : Set G)
    (d : (G.sub : Set _) ⊆ zClosure (Subtype.val '' S))
    (h : ∀ x ∈ S, a * x * a⁻¹ = b * x * b⁻¹) : a = b := by
  have z : ZClosed {x | x * (a⁻¹*b).val = (a⁻¹*b).val * x} :=
    (regular_id.mul regular_const).zClosed_eq (regular_const.mul regular_id)
  rw [← inv_mul_eq_one]
  apply (show Subgroup.center G ≤ ⊥ from le_of_eq c)
  refine Subgroup.mem_center_iff.mpr fun g =>
    Subtype.ext (zClosure_minimal ?_ z (d g.property))
  rintro _ ⟨x,hx,rfl⟩
  change _ = _
  exact congrArg Subtype.val (show x * (a⁻¹*b) = a⁻¹*b * x by
    apply mul_left_cancel (a := a)
    rw [← mul_assoc x, ← mul_assoc, ← mul_assoc,h x hx]
    group)

public theorem adelic (c : G.Centerless) : Adelic (emb G) where
  inj := injective_emb _
  pair {Z} h := by
    have cont : @Continuous _ _ _ (zariski _)
        (fun p : group G × group G => ((emb G p.1).val, (emb G p.2).val)) := by
      apply Embedded.continuous (stdEmb 2)
      let := Embedded.test (stdEmb 2) (group G × group G)
      exact (Embedded.regular_gl _ (continuous_subtype_val.comp continuous_fst)).prodMk
        (Embedded.regular_gl _ (continuous_subtype_val.comp continuous_snd))
    let := zariski (GL G.n ℂ × GL G.n ℂ)
    exact IsClosed.preimage cont h
  sat p S d h := by
    simp only [range,QGrp.mem_pts_iff] at h ⊢
    intro σ hσ
    refine conj_eq G c _ _ S d fun x hx => ?_
    have e := (h _ hx).2 σ hσ
    have gal_mul (x y) : G.gal σ (x*y) = G.gal σ x * G.gal σ y :=
      Subtype.ext (twist_mul _ _ _)
    have gal_inv (x) : G.gal σ x⁻¹ = (G.gal σ x)⁻¹ :=
      Subtype.ext (twist_inv _ _)
    rw [gal_mul, gal_mul, gal_inv, (h _ hx).1 σ hσ] at e
    exact e

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Dyadic
