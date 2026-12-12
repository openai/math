module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Transversality
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.InheritingTransversality

/-! # FlagObject operations -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

universe u

open MatrixApprox

namespace FlagCategory

variable {K : Type} [Field K] (C : FlagCategory K)
  {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  {L : Type} [DecidableEq L] [Fintype L]

lemma map_zero_mat (X : C.Obj I) (Y : C.Obj J) : C.Map X Y 0 := by
  have h := C.map_comp (C.map_snd X Y) (C.map_inl X Y)
  rwa [matSnd_mul_matInl] at h

lemma map_add_mat {X : C.Obj I} {Y : C.Obj J} {f g}
    (hf : C.Map X Y f) (hg : C.Map X Y g) : C.Map X Y (f + g) := by
  simpa using C.map_sub hf (C.map_sub (C.map_zero_mat X Y) hg)

variable [CharZero K]

lemma test_one : C.one.Test (ModuleFlag.jump 0) := by
  refine ⟨C.lr_unit, fun _ i v hv => ?_⟩
  simp only [ModuleFlag.jump] at hv ⊢
  by_cases h : i - 1 ≤ 0
  · simp [h]
  · rw [ite_eq_right (by omega), Submodule.mem_bot] at hv
    simp [hv]

variable {C}

namespace FlagObject

variable (X : C.FlagObject I) (Y : C.FlagObject J)

lemma hasTest : ∃ F, X.Test F := X.playable

def plus : C.FlagObject (I ⊕ J) where
  obj := C.sum X.obj Y.obj
  conn := cPlus X.conn Y.conn
  playable := by
    obtain ⟨F, hF, hf⟩ := X.playable
    obtain ⟨G, hG, hg⟩ := Y.playable
    exact ⟨_, C.lr_plus hF hG, fun d => griff_l_plus (hf d) (hg d)⟩

def tensor : C.FlagObject (I × J) where
  obj := C.tensor X.obj Y.obj
  conn := cTensor X.conn Y.conn
  playable := by
    obtain ⟨F, hF, hf⟩ := X.playable
    obtain ⟨G, hG, hg⟩ := Y.playable
    exact ⟨_, C.lr_tensor hF hG, fun d => griff_l_tensor (hf d) (hg d)⟩

def dual : C.FlagObject I where
  obj := C.dual X.obj
  conn := cDual X.conn
  playable := by
    obtain ⟨F, hF, hf⟩ := X.playable
    exact ⟨_, C.lr_dual hF, fun d => griff_l_dual (C.lr_good hF).anti (hf d)⟩

lemma hom_fst : (X.plus Y).Hom X (matFst I J K) :=
  ⟨C.map_fst X.obj Y.obj, horizontal_fst _ _⟩

lemma hom_snd : (X.plus Y).Hom Y (matSnd I J K) :=
  ⟨C.map_snd X.obj Y.obj, horizontal_snd _ _⟩

lemma hom_inl : X.Hom (X.plus Y) (matInl I J K) :=
  ⟨C.map_inl X.obj Y.obj, horizontal_inl _ _⟩

lemma hom_inr : Y.Hom (X.plus Y) (matInr I J K) :=
  ⟨C.map_inr X.obj Y.obj, horizontal_inr _ _⟩

lemma hom_zero : X.Hom Y 0 := ⟨C.map_zero_mat _ _, horizontal_zero _ _⟩

lemma hom_one : X.Hom X 1 := ⟨C.map_id _, horizontal_one _⟩

lemma hom_ev : (X.tensor X.dual).Hom C.one (matEv I K) :=
  ⟨C.map_ev X.obj, horizontal_ev X.conn⟩

lemma hom_unitor : (C.one.tensor X).Hom X (basisMap K (Equiv.punitProd I)) :=
  ⟨C.map_unitor X.obj, horizontal_unitor X.conn⟩

variable {X Y} {F : ModuleFlag K⸨X⸩ I} {G : ModuleFlag K⸨X⸩ J}

lemma Hom.tensor {f} (hf : X.Hom Y f) (Z : C.FlagObject L) :
    (X.tensor Z).Hom (Y.tensor Z) (f ⊗ₖ 1) :=
  ⟨C.map_tens Z.obj hf.1, horizontal_tensor_one Z.conn hf.2⟩

lemma Hom.comp {Z : C.FlagObject L} {f g} (hg : Y.Hom Z g) (hf : X.Hom Y f) :
    X.Hom Z (g * f) := ⟨C.map_comp hg.1 hf.1, horizontal_mul hg.2 hf.2⟩

lemma Hom.sub {f g} (hf : X.Hom Y f) (hg : X.Hom Y g) :
    X.Hom Y (f-g) := ⟨C.map_sub hf.1 hg.1, horizontal_sub hf.2 hg.2⟩

lemma Hom.add {f g} (hf : X.Hom Y f) (hg : X.Hom Y g) : X.Hom Y (f+g) := by
  simpa using hf.sub ((X.hom_zero Y).sub hg)

lemma Test.good (h : X.Test F) : F.Good := C.lr_good h.1

lemma Test.plus (h : X.Test F) (h' : Y.Test G) : (X.plus Y).Test (F.plus G) :=
  ⟨C.lr_plus h.1 h'.1, fun d => griff_l_plus (h.2 d) (h'.2 d)⟩

lemma Test.tensor (h : X.Test F) (h' : Y.Test G) : (X.tensor Y).Test (F.tensor G) :=
  ⟨C.lr_tensor h.1 h'.1, fun d => griff_l_tensor (h.2 d) (h'.2 d)⟩

lemma Test.dual (h : X.Test F) : X.dual.Test (dualF F) :=
  ⟨C.lr_dual h.1, fun d => griff_l_dual h.good.anti (h.2 d)⟩

lemma Test.map (h : X.Test F) {f} (hf : X.Hom Y f) (epi : Function.Surjective f.mulVec) :
    Y.Test (F.map (castL f)) :=
  ⟨C.lr_map hf.1 epi h.1, fun d => (h.2 d).map (hf.2.covL_mulVec d)⟩

lemma Test.comap (h : Y.Test G) {f} (hf : X.Hom Y f) (mono : Function.Injective f.mulVec) :
    X.Test (G.comap (castL f)) :=
  ⟨C.lr_comap hf.1 mono h.1, fun d => (h.2 d).comap (hf.2.covL_mulVec d)⟩

end FlagObject
end FlagCategory
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
