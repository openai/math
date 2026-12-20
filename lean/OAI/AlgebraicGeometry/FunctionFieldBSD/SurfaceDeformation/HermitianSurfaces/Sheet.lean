module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.HermitianSurfaces.Integral
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Sheet
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Making a Sheet

The corners split into d distinct k-points for d invertible.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Fermat

open Plane BFlag

variable {k : Type} [Field k] {d : ℕ}

private lemma roots [IsAlgClosed k] (pos : 0 < d) (hd : (d : k) ≠ 0)
    (c : k) (hc : c ≠ 0) :
    ∃ v : Fin d → k, Function.Injective v ∧ ∀ i, v i ^ d = c := by
  have : NeZero (d : k) := ⟨hd⟩
  obtain ⟨a,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c pos
  have ha : a ≠ 0 := fun h => hc (by rw [h,zero_pow pos.ne'])
  obtain ⟨ζ,h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k d
  refine ⟨fun i => a * ζ^i.val, fun {i j} e => ?_, fun i => ?_⟩
  · exact Fin.ext (h.pow_inj i.isLt j.isLt (mul_left_cancel₀ ha e))
  · rw [mul_pow,pow_right_comm ζ,h.pow_eq_one,one_pow,mul_one]

def Equation (S : Sheet k d) : Prop := Casts (F (Sp k)).H (poly k d) S.p S.u

abbrev ofSheet (S : Sheet k d) (h : Equation S) : Model k d :=
  ⟨S.X, S.p, S.u, h, S.cover⟩

lemma sheet [Spectral] [IsAlgClosed k] (two : 2 ≤ d) (hd : (d : k) ≠ 0) :
    ∃ S : Sheet k d, Equation S := by
  have pos : 0 < d := by omega
  obtain ⟨M⟩ := Model.exists_model (k := k) pos
  obtain ⟨ix,id⟩ := M.integral pos hd
  let c : Side → k
    | .Y => (-1)^d
    | .W => -1
  choose v inj hv using fun b => roots pos hd (c b) (by cases b <;> simp [c])
  have r (b : Side) (i : Fin d) :
      ∃ a, a ≫ M.p = corner (Sp k) b ∧ a.rawMap M.t = Sp.raw (v b i) := by
    apply M.cast_ok.lift
    · rw [corner_H]
      exact fun z => (Sp.regAt_raw _ z).line
    rw [eval,form, ← map_pow,hv,flag,pull_x,corner_x,pull_y,pull_w]
    have e := corner_axis (Sp k) b
    have e' := corner_other (Sp k) b
    cases b <;> simp only [Side.other,axis_Y,axis_W] at e e' <;> simp [c,e,e',zero_pow pos.ne']
  exact ⟨⟨M.X,M.p,M.cover,two,ix,id,M.t,M.cast_ok.reg,v,inj,r⟩,M.cast_ok⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Fermat
