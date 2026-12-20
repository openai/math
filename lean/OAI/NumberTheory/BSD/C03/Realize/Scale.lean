module

public import OAI.NumberTheory.BSD.C03.Realize.Embedding
public import OAI.NumberTheory.BSD.C03.Strong.Scalable
import OAI.NumberTheory.BSD.C03.Realize.Braid
import OAI.NumberTheory.BSD.C03.Form.Maps
import OAI.NumberTheory.BSD.Cat.Exact

/-! Rank scalers from an embedding. -/

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model

variable {P : AddSeed} [P.Tensor] {G : Stage} [G.Tensor]

theorem braid_self (m : P.Model G) [m.Monoidal] {x : P.Obj}
    (h : P.braid x x = .refl _) :
    (m.obj x).braid (m.obj x) = .refl _ := by
  rw [← (m.tensIso x x).fixed_iff (Monoidal.braid x x), h]
  exact m.map_id _

end OAI.NumberTheory.ShaFiniteness.AddSeed.Model

namespace OAI.NumberTheory.BSD.Realize.Raw.Embedding

variable {V : Type} {ν : V → ℝ} {R : Raw ν} {A : AC} [A.Tensor] (S : R.Embedding A)
open ShaFiniteness.AddSeed

theorem braid_self {x : R.P.Obj} (h : R.P.braid x x = .refl _) :
    (S.form x).obj.braid (S.form x).obj = .refl _ :=
  (S.form x).bundle.braid_self_iff.mpr (S.j.braid_self (R.F.braid_self h))

theorem transport_iso {x y : R.P.Obj} (e : x ≅ₚ y) :
    (S.form x).transport (S.j.mapIso (R.F.mapIso e)) = S.form y := by
  refine AC.Form.transport_eq_of_integral (S.integral e.hom) ?_
  rw [AC.Form.mass, AC.Form.mass, (S.neutral y).1, (S.neutral x).1, zero_mul, zero_mul]

include S in
theorem scalable [hR : R.Base] : A.Scalable := by
  constructor
  intro r hr
  obtain ⟨x,y,hx,⟨e⟩,bx,by'⟩ := hR.scaler r hr
  let et := (S.j.mapIso (R.F.tensIso x y)).trans (S.j.tensIso _ _)
  let eu := (S.j.mapIso R.F.unitIso).trans S.j.unitIso
  let U := (S.form x).bundle
  let W := (S.form y).bundle
  have et' : (U ⊗ᵦ W).form.transport et.symm = S.form (x ⊗ₚ y) := by
    change ((S.form x).tens _).transport _ = _
    rw [← S.tens]
    exact AC.Form.transport_transport_symm ..
  let e' := (U ⊗ᵦ W).transportFormIso A.unit
    ((et.symm.trans (S.j.mapIso (R.F.mapIso e))).trans eu) (by
      rw [AC.Form.transport_trans, AC.Form.transport_trans _ et.symm, et', S.transport_iso]
      exact S.unit)
  have rU : U.rank = r := (S.j.vol_obj _).trans hx
  have rW : W.rank = r⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [← rU, ← AC.Bundle.rank_tens, e'.rank_eq, AC.Bundle.rank_unit])
  exact ⟨U, W, rU, rW, S.neutral x, S.neutral y, S.braid_self bx, S.braid_self by', e'⟩

end OAI.NumberTheory.BSD.Realize.Raw.Embedding
