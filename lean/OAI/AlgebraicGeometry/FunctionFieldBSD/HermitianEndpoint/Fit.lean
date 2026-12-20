module

import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Panel
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Fit
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Exact
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FPExt

/-!
# Stability of the fit condition
-/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.Fit

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d}
variable {c c' : ℤ} {r s : ℕ} {M N : (P.D 1).Mod}

theorem mono (h : P.Fit c r M) (le : c ≤ c') : P.Fit c' r M where
  fp := h.fp
  regular := h.regular.mono le
  basis := h.basis
  euler_le := h.euler_le.trans (by gcongr)


open ModSh

theorem equiv (h : P.Fit c r M) (e : M.Equiv N) : P.Fit c r N where
  fp := h.fp.of_bijective e.toHom fun _ ↦ (e _).bijective
  regular n hn :=
    (acyclic_iff_of_bijective (e.toHom.twist _) fun _ ↦ (e _).bijective).mp (h.regular n hn)
  basis b := (h.basis b).map fun u ↦ u.map (e _)
  euler_le := by rw [← e.euler_eq]; exact h.euler_le

theorem extension {E : (P.D 1).Mod} {i : M.Hom E} {j : E.Hom N} (e : ShortExact i j)
    (hM : P.Fit c r M) (hN : P.Fit c s N) :
    P.Fit c (r + s) E where
  fp := e.fp_middle hM.fp hN.fp
  regular n hn := (e.twist _).acyclic_mid (hM.regular n hn) (hN.regular n hn)
  basis b := by
    intro p
    obtain ⟨u⟩ := hM.basis b
    obtain ⟨v⟩ := hN.basis b
    have : Module.Free ((P.D 1).𝒪.stalk p) (N.stalk p) := Module.Free.of_basis v
    obtain ⟨g, _⟩ := (((e.exact p).split_tfae (e.inj p) (e.surj p)).out 1 3).mp
      (Module.projective_lifting_property (j p) LinearMap.id (e.surj p))
    exact ⟨((u.prod v).reindex finSumFinEquiv).map g.symm⟩
  euler_le := by
    rw [e.euler_add _ hM.fp hN.fp, Nat.cast_add, mul_add, add_mul]
    exact add_le_add hM.euler_le hN.euler_le

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.Fit
