module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Vault.Backing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitTransport

/-!
# Renaming a backing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L : Type}

namespace Vault

open Template

variable [Finite L] {c : LocalScene p N}
variable {d : Cap c.s p N L} {z : d.Signal}
variable {cash fund : Probe c.D.data L}

namespace Backing

variable [Helpers] [Process] {e : Backing c d}

lemma Cert.rename (h : e.Cert z cash fund) (r : Equiv.Perm Var) :
    ∃ e' : Backing c d, e'.Cert z cash fund ∧ e'.K = e.K.rename r := by
  obtain ⟨caps,hcaps⟩ := Caps.surjective_pull r e.caps
  have hb :
      ∃ (u : Iso (c.frame.lhs (e.K.osc.rename r) noPenalty caps)
          (c.frame.lhs e.K.osc noPenalty e.caps))
        (v : Iso (c.frame.rhs (e.K.osc.rename r) noPenalty caps)
          (c.frame.rhs e.K.osc noPenalty e.caps)),
      ∀ l i y x (P : Poly p Var),
        c.frame.kernel (e.K.osc.rename r) caps l i y x (MvPolynomial.rename r P) =
          c.frame.kernel e.K.osc e.caps l i (v.row i y) (u.row i x) P := by
    rw [← hcaps]
    exact c.frame.kernel_rename _ _ _ r
  obtain ⟨u,v,hb⟩ := hb
  let e' : Backing c d := {
    K := e.K.rename r
    stampVal := (e.stamp.rename r).val
    caps := caps
    src := .trans (.iso u.symm) e.src
    dst := .trans (.iso v.symm) e.dst
    actual := fun j l => MvPolynomial.rename r (e.actual j l) }
  have eq : e'.stamp = e.stamp.rename r :=
    (congrArg (Stamp.mk _ _) (Rack.rename_nil (s := c.s) (p := p) (L := _) r).symm)
  refine ⟨e', ⟨h.good.rename _, by rw [eq]; exact h.legal.rename h.good.toValid _,
      (fun j => (h.live j).rename h.good _), (fun j => (h.supply j).rename _), ?_,
      by rw [eq]; exact (total_rename h.good h.legal r).trans_le h.bound⟩, rfl⟩
  intro l t i b a P
  have hs : e'.subst l = (MvPolynomial.rename r).comp (e.subst l) := by
    ext
    simp [subst,e']
  rw [h.agrees l t, hs, AlgHom.comp_apply]
  change _ = 1 * e.dst.factor i b * (1 * e.src.factor i a) *
    c.frame.kernel (e.K.osc.rename r) caps l i
      ((v.row i).symm (e.dst.row i b)) ((u.row i).symm (e.src.row i a))
      (MvPolynomial.rename r (e.stampVal l t i) * MvPolynomial.rename r (e.subst l P))
  rw [← map_mul, hb, Equiv.apply_symm_apply, Equiv.apply_symm_apply, one_mul, one_mul]

end Backing

end Vault

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
