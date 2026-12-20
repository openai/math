module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.JacobianSampling.Syzygy
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.JacobianSampling.Point
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.IterExt
import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.JacobianSampling.Octa

/-!
# Syzygy of torsion powers filtered by point lines
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Sample

open ModSh

namespace Point

variable {X : Scheme.{0}} {k : Type} [Field k]
  {π : X ⟶ Sp k} [IsProper π] (P : Point π)

lemma syzygy_Q : Nonempty ((P.L⁻¹).toMod.Equiv (P.Q.syzygy π)) := by
  obtain ⟨_, _, h⟩ := P.cutO
  exact syzygy_of_one π h P.fp P.h0

omit [IsProper π] in
lemma generated : P.Q.Generated := by
  obtain ⟨_, _, h⟩ := P.cutO
  exact X.𝒪.generated_self.of_surjective _ h.surj

theorem syzygy_power (A : X.Line) (r : ℕ) (hr : 1 ≤ r) :
    ∃ (T : X.Mod) (u : (A * (P.L⁻¹) ^ r).toMod.Hom A.toMod)
      (v : A.toMod.Hom T), ShortExact u v ∧
      IterExt (P.L⁻¹).toMod r (T.syzygy π) := by
  induction r, hr using Nat.le_induction with
  | base =>
      rw [pow_one]
      obtain ⟨u, v, h, _⟩ := P.cutExact A
      exact ⟨_, u, v, h, .one P.syzygy_Q.some⟩
  | succ r _ ih =>
      obtain ⟨T, u, v, h, iter⟩ := ih
      obtain ⟨w, z, g, _⟩ := P.cutExact (A * (P.L⁻¹) ^ r)
      have s := (u.comp w).shortExact_coker fun x ↦ (h.inj x).comp (g.inj x)
      obtain ⟨i, j, t, _⟩ := g.octa h s
      rw [pow_succ, ← mul_assoc]
      refine ⟨_, _, _, s, ?_⟩
      rw [add_comm]
      exact .add (t.syzygy π P.acyclic (P.generated.surjective_evaluation π)) (.one P.syzygy_Q.some) iter

end Point

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Sample
