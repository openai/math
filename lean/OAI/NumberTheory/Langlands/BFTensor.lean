module

public import OAI.NumberTheory.Langlands.BF.BFLoc
public import OAI.NumberTheory.Langlands.FB.FBTensor
public import OAI.NumberTheory.Langlands.Serre.Data.FractionsTensor

/-!
# Tensor descends to bounded arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

variable (C : Ac) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [SemTensor C] [TailTensor C]

namespace BF

theorem monoidal : (data C).Monoidal Denom := by
  intro A B D s h
  cases h
  rw [← FB.tau_tensor]
  exact (loc C).inverts (.base ..)

instance : Tensor (BF C) := (loc C).tensor (monoidal C)

end BF

@[instance_reducible] def bdT : TFun (FB C) (BF C) :=
  (BF.loc C).tFun (BF.monoidal C)

namespace BF

variable {C} {A A' B B' : FB C}

theorem bd_tensor (f : Mor A A') (g : Mor B B') :
    (bd C).map (f ⊗ₐ g) = (bd C).map f ⊗ₐ (bd C).map g :=
  ((loc C).tensor_map (monoidal C) f g).symm

theorem tau_tensor (t : ℝ) (X Y : BF C) :
    tau t (X ⊗ₒ Y) = X ◁ₐ tau t Y := by
  change (bd C).map (tau t (rep X ⊗ₒ rep Y)) = _
  rw [FB.tau_tensor, bd_tensor, bd_tau, AF.map_aid]
  rfl

theorem tau_tensor_right (t : ℝ) (X Y : BF C) :
    tau t (X ⊗ₒ Y) = tau t X ▷ₐ Y := by
  change (bd C).map (tau t (rep X ⊗ₒ rep Y)) = _
  rw [FB.tau_tensor_right, bd_tensor, bd_tau, AF.map_aid]
  rfl

theorem tauIso_tensor (s t : ℝ) (X Y : BF C) :
    (tauIso (s+t) (X ⊗ₒ Y)).hom = (tauIso s X).hom ⊗ₐ (tauIso t Y).hom := by
  rw [tauIso_add, IsoA.trans_hom, ← wr_seq_wl]
  exact congrArg₂ Mor.seq
    ((tRight Y).map_tauIso (fun _ _ => (tau_tensor_right ..).symm) s).symm
    ((tLeft X).map_tauIso (fun _ _ => (tau_tensor ..).symm) t).symm

theorem Bound.tensor {f : Mor (bd C A) (bd C A')} {g : Mor (bd C B) (bd C B')} {s t : ℝ}
    (hf : Bound f s) (hg : Bound g t) :
    Bound (A := A ⊗ₒ B) (B := A' ⊗ₒ B') (f ⊗ₐ g) (s+t) :=
  ⟨hf.lift ⊗ₐ hg.lift, by
    change _ = _ ≫ₐ (tauIso _ (bd C A' ⊗ₒ bd C B')).hom
    rw [bd_tensor, hf.bd_lift, hg.bd_lift, tauIso_tensor, tMap_seq]⟩

end BF
end OAI.NumberTheory.Langlands
