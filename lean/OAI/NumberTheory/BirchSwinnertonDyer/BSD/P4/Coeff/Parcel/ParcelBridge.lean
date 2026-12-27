module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Voucher
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.RationalImpl

/-! Integral Galois compatibilities of a parcel. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Common TruncPath
open scoped _root_.Matrix Analytic
namespace P4.Coeff

namespace Parcel

variable {A : Coeff} (v : Parcel A)
variable (ℓ : Nat.Primes)

lemma gal_integral (γ : ArchSector) (x : RatP v.X ℤ_[ℓ] v.d v.a v.b) :
    v.label.read _ (RatIntegral.move v.X v.d v.a v.b ℓ baseEmb γ.emb.toRingHom x) =
      A.act ℓ γ.gal *ᵥ v.label.read _ x := by
  ext i
  apply_fun (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  · rw [← Label.read_extend, RingHom.map_mulVec]
    have hg := v.gal ℓ _ γ.property (extend ℚ_[ℓ] x)
    have read : v.label.read _ (extend ℚ_[ℓ] x) =
        (algebraMap ℤ_[ℓ] ℚ_[ℓ]) ∘ v.label.read _ x :=
      funext fun _ => Label.read_extend ..
    rw [RatIntegral.gal_ext, actQ_apply, read] at hg
    exact congrFun hg i
  · exact Subtype.val_injective

open Spool

lemma gal_per (γ : ArchSector) (e : ℕ) (x : RatP v.X (B ℓ e) v.d v.a v.b) :
    v.label.read _ (RatFinite.move v.X v.d _ v.a v.b baseEmb γ.emb.toRingHom x) =
      (A.act ℓ γ.gal).map (algebraMap ℤ_[ℓ] (B ℓ e)) *ᵥ v.label.read _ x := by
  induction x using P.inductionOn with
  | cls x =>
    rw [← extend_cls (R := ℤ_[ℓ]), ← RatIntegral.mod_eq]
    ext i
    rw [Label.read_extend,v.gal_integral,RingHom.map_mulVec]
    have h : v.label.read (B ℓ e) (extend (B ℓ e) (cls ℤ_[ℓ] v.d x)) =
        (algebraMap ℤ_[ℓ] (B ℓ e)) ∘ v.label.read _ (cls ℤ_[ℓ] v.d x) :=
      funext fun _ => Label.read_extend ..
    rw [h]
  | zero => simp
  | add _ _ u v => rw [map_add,map_add,u,v,map_add,Matrix.mulVec_add]
  | smul _ _ u => rw [map_smul,map_smul,u,map_smul,Matrix.mulVec_smul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Parcel
