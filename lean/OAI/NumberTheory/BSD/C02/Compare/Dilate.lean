module

public import OAI.NumberTheory.BSD.C02.Spray.Basic

/-!
# Dilation of row tensors commutes with basic operations

These are actual equalities of sparse formats.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

variable {K : Type} {A B C D : Slot}

namespace Spray

theorem ext_fixed
    {V W : ExtendedRiemannHypothesis.View Arena2 C}
    {f g : C → ℝ} {T U : C → B → A → K}
    {sV : V.Separates} {sW : W.Separates} {hf : V.Score f} {hg : W.Score g}
    (h : V = W) (e : ∀ i, f i = g i) (t : T = U) :
    (⟨⟨C,V,f,sV,hf⟩,T⟩ : Spray K B A) = ⟨⟨C,W,g,sW,hg⟩,U⟩ := by
  subst W U
  obtain rfl := funext e
  rfl

theorem dilate_one (x : Spray K B A) : x.dilate 1 = x := by
  refine ext_fixed ?_ (fun _ => one_mul _) rfl
  simp only [one_smul]
  exact ExtendedRiemannHypothesis.View.map_id _

theorem dilate_dilate (x : Spray K B A) (r s : ℝ) :
    (x.dilate r).dilate s = x.dilate (s*r) := by
  refine ext_fixed ?_ (fun _ => (mul_assoc ..).symm) rfl
  refine (x.fmt.view.map_map _ _).trans ?_
  simp only [Function.comp_def, mul_smul]
  rfl

theorem dilate_kron [Mul K] (x : Spray K B A) (y : Spray K C D) (r : ℝ) :
    (x.kron y).dilate r = (x.dilate r).kron (y.dilate r) :=
  ext_fixed (x.fmt.view.map_prod ..) (fun _ => mul_add ..) rfl

theorem dilate_reindex (e : A ≃ D) (x : Spray K B A) (r : ℝ) :
    (x.reindex e).dilate r = (x.dilate r).reindex e := rfl

theorem dilate_remap (e : B ≃ C) (x : Spray K B A) (r : ℝ) :
    (x.remap e).dilate r = (x.dilate r).remap e := rfl

theorem dilate_core (S : Slot) (w : S → ℝ) (t : S → B → A → K) (r : ℝ) :
    (core S w t).dilate r = core S (fun i => r * w i) t := by
  refine ext_fixed ?_ (fun _ => rfl) rfl
  simpa only [smul_zero] using! ExtendedRiemannHypothesis.View.map_atom (0 : Arena2) S (r • ·)

end Spray

theorem Spit.dilate_prod [Mul K] (x : Spit K A) (y : Spit K D) (r : ℝ) :
    (x.prod y).dilate r = Spit.prod (x.dilate r) (y.dilate r) := by
  rw [Spit.prod, Spray.dilate_remap, Spray.dilate_kron]
  rfl

end OAI.NumberTheory.BSD.C02
