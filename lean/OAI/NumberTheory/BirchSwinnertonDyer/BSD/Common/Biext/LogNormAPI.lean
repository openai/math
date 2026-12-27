module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNormExists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Side

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace Biext

variable {F : Type} [NormedField F]

theorem logAtBase_flip {A B : GS F} [A.IsAV] [B.IsAV] (P : Biext A B) :
    P.flip.logAtBase = P.logAtBase :=
  P.flip.existsUnique_isLogNorm.unique P.flip.isLogNorm_logAtBase
    { smul := P.isLogNorm_logAtBase.smul
      horiz := P.isLogNorm_logAtBase.vert
      vert := P.isLogNorm_logAtBase.horiz
      bdd := P.isLogNorm_logAtBase.bdd }

variable {K : Type} [Field K] {A B : GS K} [A.IsAV] [B.IsAV] (P : Biext A B) (f : K →+* F)

theorem isLogNorm_logNorm : (P.bc f).IsLogNorm (P.logNorm f) :=
  (P.bc f).isLogNorm_logAtBase

@[simp] theorem logNorm_smul (a : Fˣ) (x) :
    P.logNorm f (a • x) = Real.log ‖(a : F)‖ + P.logNorm f x :=
  (P.isLogNorm_logNorm f).smul a x

@[simp] theorem logNorm_flip : P.flip.logNorm f = P.logNorm f :=
  (P.bc f).logAtBase_flip

theorem logNorm_ratio {x y} (h : (P.obj f).fst x = (P.obj f).fst y)
    (k : (P.obj f).snd x = (P.obj f).snd y) :
    Real.log ‖((P.obj f).ratio x y : F)‖ = P.logNorm f x - P.logNorm f y := by
  rw [eq_sub_iff_add_eq, ← logNorm_smul, (P.obj f).ratio_smul h k]

variable {ι : Type} [Fintype ι]
open FrameGrid.Side

@[simp] theorem logNorm_h_add {x y} (e : (P.obj f).snd x = (P.obj f).snd y) :
    P.logNorm f ((P.obj f).h.add x y) = P.logNorm f x + P.logNorm f y :=
  (P.isLogNorm_logNorm f).horiz e

def logNorm_h (b) : (P.obj f).h.Slice b →+ ℝ :=
  AddMonoidHom.mk' (fun x => P.logNorm f x.val) (fun _ _ => P.logNorm_h_add f (by simp))

theorem logNorm_h_apply (b x) : P.logNorm_h f b x = P.logNorm f x.val := rfl

@[simp] theorem logNorm_h_zero (b) : P.logNorm f ((P.obj f).h.zero b) = 0 :=
  map_zero (P.logNorm_h f b)

@[simp] theorem logNorm_h_neg (x) :
    P.logNorm f ((P.obj f).h.neg x) = -P.logNorm f x :=
  map_neg (P.logNorm_h f _) ⟨x,rfl⟩

@[simp] theorem logNorm_h_mul (n x) :
    P.logNorm f ((P.obj f).h.mul n x) = n • P.logNorm f x := by
  simpa only [logNorm_h_apply,val_zsmul] using map_zsmul (P.logNorm_h f _) n ⟨x,rfl⟩

@[simp] theorem logNorm_h_sum {b} {x : ι → (P.obj f).E} (e : ∀ i, (P.obj f).snd (x i) = b) :
    P.logNorm f ((P.obj f).h.sum b x) = ∑ i, P.logNorm f (x i) := by
  simpa only [logNorm_h_apply,val_sum] using map_sum (P.logNorm_h f b) (fun i => ⟨_,e i⟩) Finset.univ

@[simp] theorem logNorm_v_add {x y} (e : (P.obj f).fst x = (P.obj f).fst y) :
    P.logNorm f ((P.obj f).v.add x y) = P.logNorm f x + P.logNorm f y :=
  (P.isLogNorm_logNorm f).vert e

def logNorm_v (a) : (P.obj f).v.Slice a →+ ℝ :=
  AddMonoidHom.mk' (fun x => P.logNorm f x.val) (fun _ _ => P.logNorm_v_add f (by simp))

theorem logNorm_v_apply (a x) : P.logNorm_v f a x = P.logNorm f x.val := rfl

@[simp] theorem logNorm_v_zero (a) : P.logNorm f ((P.obj f).v.zero a) = 0 :=
  map_zero (P.logNorm_v f a)

@[simp] theorem logNorm_v_neg (x) :
    P.logNorm f ((P.obj f).v.neg x) = -P.logNorm f x :=
  map_neg (P.logNorm_v f _) ⟨x,rfl⟩

@[simp] theorem logNorm_v_mul (n x) :
    P.logNorm f ((P.obj f).v.mul n x) = n • P.logNorm f x := by
  simpa only [logNorm_v_apply,val_zsmul] using map_zsmul (P.logNorm_v f _) n ⟨x,rfl⟩

@[simp] theorem logNorm_v_sum {a} {x : ι → (P.obj f).E} (e : ∀ i, (P.obj f).fst (x i) = a) :
    P.logNorm f ((P.obj f).v.sum a x) = ∑ i, P.logNorm f (x i) := by
  simpa only [logNorm_v_apply,val_sum] using map_sum (P.logNorm_v f a) (fun i => ⟨_,e i⟩) Finset.univ

theorem logNorm_bdd {J : Type} (x : (P.obj ((bddArrays.const J F).comp f)).E) :
    ∃ c : ℝ, ∀ i : J, |P.logNorm f (P.map (bddArrays.evalRingHom i) rfl x)| ≤ c :=
  (P.isLogNorm_logNorm f).bdd x

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
