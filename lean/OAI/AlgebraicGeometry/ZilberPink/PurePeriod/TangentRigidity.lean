module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TwistedFrame
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsTwist

/-!
# TwistedFrame tangent rigidity
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG _root_.AlgebraicGeometry.PSpace
variable {s : PureDomain} {V : PeriodQuotient s}
namespace SNCModel
variable {C : SNCModel V} {N : ℕ} {x : C.T} {d : s.D} {i : C.ι}
variable {I : Type} [Fintype I] {z : C.T → I → ℂ} {b : Finset I} {δ : CDer}
lemma EquivariantDerivation.act_B (W : C.EquivariantDerivation δ) (d) (E F : Mat s.n) :
    (Eᵀ * s.B.Q * F).map δ =
      Eᵀ * s.B.Q * (ms δ (W.β d) 0).act F +
      ((ms δ (W.β d) 0).act E)ᵀ * s.B.Q * F := by
  have a : (ms δ 0 (-(W.β d)ᵀ)).act Eᵀ = ((ms δ (W.β d) 0).act E)ᵀ := by
    simp only [ms_act,zero_mul,mul_zero,mul_neg,sub_neg_eq_add,add_zero,sub_zero,transpose_add,
      transpose_mul]
    rfl
  have q : QPt s.B.Q := qpt_iff_isRationalPoint.mpr (s.B_rat.mono (L := qbar))
  have b : (ms δ (-(W.β d)ᵀ) (W.β d)).act s.B.Q = 0 := by
    rw [ms_act,δ_zero_mat δ q,zero_add,neg_mul,sub_eq_add_neg,← neg_add,W.skew,neg_zero]
  have t (M : Mat s.n) : (ms δ 0 0).act M = M.map δ := by simp [ms_act]
  rw [← t,ms_mul δ _ (W.β d),ms_mul δ _ (-(W.β d)ᵀ),a,b,mul_zero,add_zero,add_comm]

namespace TwistedFrame
variable [DecidableEq I] (f g : C.TwistedFrame N)

def beat (i : C.ι) (z : C.T → I → ℂ) : Option I → s.D → Mat s.n
  | none => f.markedFrame i
  | some k => ax (z ∘ C.p) k (f.markedFrame i)

lemma hol_beat (hi : C.projModel.v (C.p d) i ≠ 0)
    (hz : HolIsoAt (z ∘ C.p) d) (k) :
    HolAt (f.beat i z k) d := by
  cases k with
  | none => exact f.hol hi
  | some k => exact ax_hol hz (f.hol hi) k

def beatLin (hi : C.projModel.v (C.p d) i ≠ 0)
    (hz : HolIsoAt (z ∘ C.p) d) (k : Option I) :
    C.TwistedFrame N →ₗ[ℂ] Mat s.n where
  toFun v := v.beat i z k d
  map_add' a b := by
    cases k with
    | none => exact map_add (tensorSystem i d) a b
    | some k =>
      exact (ax_congr hz (.of_forall fun y => map_add (tensorSystem i y) a b) k).trans
        (ax_add hz (a.hol hi) (b.hol hi) k)
  map_smul' c a := by
    cases k with
    | none => exact map_smul (tensorSystem i d) c a
    | some k =>
      simp only [beat,RingHom.id_apply]
      rw [ax_congr hz (f := (c • a).markedFrame i) (g := fun y => c • a.markedFrame i y)
          (.of_forall fun y => map_smul (tensorSystem i y) c a),
        ax_smul hz regAt_const (a.hol hi),ax_const,zero_smul,add_zero]

def pairedDerivative (i) (z : C.T → I → ℂ) (k) (d) :=
  (f.markedFrame i d)ᵀ * s.B.Q * g.beat i z k d

def SkewAt (i : C.ι) (z : C.T → I → ℂ) (d : s.D) : Prop :=
  ∀ k, pairedDerivative f g i z k d + pairedDerivative g f i z k d = 0

omit [DecidableEq I] in
private lemma skewAt_aux {F G F' G' : Mat s.n} (u : IsUnit F)
    (h : Fᵀ * s.B.Q * G + Gᵀ * s.B.Q * F = 0)
    (k : Fᵀ * s.B.Q * G' + Gᵀ * s.B.Q * F' = 0) :
    G' = G * F⁻¹ * F' := by
  apply (((isUnit_transpose _).mpr u).mul s.B.isUnit).mul_right_inj.mp
  rw [eq_neg_of_add_eq_zero_left k,← mul_assoc,← mul_assoc,
    eq_neg_of_add_eq_zero_left h,neg_mul,mul_assoc _ F,mat_mul_inv u,mul_one,neg_mul]

lemma flat_of_skewAt (hi : C.projModel.v (C.p d) i ≠ 0)
    (hz : HolIsoAt (z ∘ C.p) d) (u : IsUnit (f.markedFrame i d))
    (h : SkewAt f g i z d) (k) :
    ax (z ∘ C.p) k (fun y => g.markedFrame i y * (f.markedFrame i y)⁻¹) d = 0 := by
  have e : ax (z ∘ C.p) k (g.markedFrame i) d =
      g.markedFrame i d * (f.markedFrame i d)⁻¹ * ax (z ∘ C.p) k (f.markedFrame i) d :=
    skewAt_aux u (h none) (h k)
  let r y := g.markedFrame i y * (f.markedFrame i y)⁻¹
  have inv : g.markedFrame i =ᶠ[𝓝 d] fun y => r y * f.markedFrame i y := by
    filter_upwards [unit_near (f.hol hi) u] with y hy
    simp only [r,mul_assoc,mat_inv_mul hy,mul_one]
  have hr : HolAt r d := (g.hol hi).lit_matmul ((f.hol hi).lit_matInv u)
  change _ = r d * _ at e
  rw [ax_congr hz inv,ax_matmul hz hr (f.hol hi)] at e
  apply u.mul_left_inj.mp
  rw [zero_mul]
  exact add_eq_right.mp e

lemma zero_of_skewAt (B : HasHeckeForms V) (hi : C.projModel.v (C.p d) i ≠ 0)
    (hz : HolIsoAt (z ∘ C.p) d) (u : IsUnit (f.markedFrame i d))
    (h : ∀ᶠ y in 𝓝 d, SkewAt f g i z y) : g = 0 := by
  have un := unit_near (f.hol hi) u
  have eq := const_of_ax hz ((g.hol hi).lit_matmul ((f.hol hi).lit_matInv u)) (by
    filter_upwards [h,hz.eventually,un,(C.continuous.tendsto d).eventually (C.projModel.open_v hi)]
      with y hy t v b
    exact flat_of_skewAt _ _ b t v hy)
  obtain ⟨a,e⟩ := f.scalar B hi g (g.markedFrame i d * (f.markedFrame i d)⁻¹) (by
    filter_upwards [eq,un] with y ey v
    rw [← ey,mul_assoc,mat_inv_mul v,mul_one])
  have p := h.self_of_nhds none
  have k : g.markedFrame i d = a • f.markedFrame i d := by rw [e]; exact map_smul (tensorSystem i d) ..
  have n := ((((isUnit_transpose _).mpr u).mul s.B.isUnit).mul u).ne_zero
  simp only [pairedDerivative,beat,k,transpose_smul,Matrix.mul_smul,Matrix.smul_mul,← add_smul,
    ← two_mul a,smul_eq_zero,mul_eq_zero] at p
  rw [e,(p.resolve_right n).resolve_left two_ne_zero,zero_smul]

end TwistedFrame
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
