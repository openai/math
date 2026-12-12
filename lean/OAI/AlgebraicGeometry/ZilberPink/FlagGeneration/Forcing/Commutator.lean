module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Loss
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Operations
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.GraphClosure
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic
import Mathlib.RingTheory.Nakayama

/-!
# The coordinate commutator lowers filtration loss
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

universe u

variable {K : Type} [Field K] [CharZero K] {n : Type}

def coordCommutator (a : K⟦X⟧) : Op K n →ₗ[ℚ] Op K n where
  toFun T := T.comp (a • LinearMap.id) - a • T
  map_add' T S := by rw [LinearMap.add_comp, smul_add, add_sub_add_comm]
  map_smul' x T := by rw [LinearMap.smul_comp, smul_comm a x, smul_sub]; rfl

lemma notch_apply (a : K⟦X⟧) (T : Op K n) (v) :
    coordCommutator a T v = T (a • v) - a • T v := rfl

lemma notch_comm (a b : K⟦X⟧) (T : Op K n) :
    coordCommutator a (coordCommutator b T) = coordCommutator b (coordCommutator a T) := by
  refine LinearMap.ext fun v => ?_
  simp only [notch_apply, smul_sub, smul_comm a b]
  abel

section
variable {S : Set K⟦X⟧} {T : Op K n} {F : ModuleFlag K⸨X⸩ n} {l : ℤ}

open PowerSeries IsLocalRing in
lemma notch_extend [Finite n] (s : Rich S) (A B : Submodule K⟦X⟧ (n → K⟦X⟧))
    (h : ∀ a ∈ S, ∀ v ∈ A, coordCommutator a T v ∈ B) (a) :
    ∀ v ∈ A, coordCommutator a T v ∈ B := by
  intro v hv
  let P := Submodule.span K⟦X⟧ (Set.range (fun b => coordCommutator b T v))
  have mem (b) : coordCommutator b T v ∈ P := Submodule.subset_span ⟨b,rfl⟩
  suffices P ≤ B from this (mem a)
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (jacobson_eq_maximalIdeal _ bot_ne_top).ge (Submodule.span_le.mpr ?_)
  rintro _ ⟨b,rfl⟩
  obtain ⟨c,hc,e⟩ := s.onto (constantCoeff b)
  obtain ⟨u,hu⟩ := s.uniformizer
  let t := X * u.val
  have ht : t ∈ maximalIdeal K⟦X⟧ := by
    change ¬ IsUnit _
    simp [isUnit_iff_constantCoeff,t]
  have dvd : t ∣ X := by simp [t]
  obtain ⟨d,hd⟩ : t ∣ b-c := dvd.trans (X_dvd_iff.mpr (by simp [e]))
  exact Submodule.mem_sup.mpr ⟨_,
    B.add_mem (h c hc v hv) (h t hu _ (A.smul_mem d hv)), _,
    Submodule.smul_mem_smul ht (mem d), by
      rw [sub_eq_iff_eq_add.mp hd]
      simp only [notch_apply, smul_sub, add_smul, mul_smul, map_add]
      abel⟩

private def readOff (a : K⟦X⟧) : (PairIx × n → K⸨X⸩) →ₗ[K⸨X⸩] (n → K⸨X⸩) where
  toFun v i := v (.inr (), i) - a * v (.inl (), i)
  map_add' v w := by funext; simp; ring
  map_smul' c v := by funext; simp; ring

private lemma graph_drop (hf : Antitone F) (a)
    (loss : Loss l ((ModuleFlag.graph a).tensor F) (copies T)) :
    Loss (l-1) F (coordCommutator a T) := by
  have le (h) : (ModuleFlag.graph a).tensor F h ≤ (F h).comap (readOff a) := by
    refine convSub_le fun i j e => Submodule.map₂_le.mpr fun x hx y hy => Submodule.mem_comap.mpr ?_
    have eq : readOff a (vecTensor x y) = (x (.inr ()) - a * x (.inl ())) • y := by
      funext; simp [readOff, vecTensor_apply]; ring
    rw [eq]
    rcases lt_trichotomy i 1 with hi|rfl|hi
    · exact hf (by omega : h ≤ j) ((F j).smul_mem _ hy)
    · rw [ModuleFlag.mem_graph.mp hx, sub_self, zero_smul]
      exact (F h).zero_mem
    · rw [ModuleFlag.graph_bot _ hi, Submodule.mem_bot] at hx
      simp [hx]
  intro i v hv
  let w : PairIx × n → K⟦X⟧ := fun j => Sum.elim (fun _ => v j.2) (fun _ => a * v j.2) j.1
  let x : PairIx → K⸨X⸩ := Sum.elim (fun _ => 1) (fun _ => a)
  have hw : latticeCoord w ∈ (ModuleFlag.graph a).tensor F (1+i) := by
    have e : latticeCoord w = vecTensor x (latticeCoord v) := by
      ext ⟨j,k⟩ : 1
      cases j <;> simp [latticeCoord_apply, vecTensor_apply, w, x]
    rw [e]
    exact apply_mem_convSub _ (ModuleFlag.mem_graph.mpr (by simp [x])) hv
  have out : readOff a (latticeCoord (copies T w)) ∈ F (1+i-l) :=
    le _ (ModuleFlag.mem_integral.mp (loss _ _ (ModuleFlag.mem_integral.mpr hw)))
  have e : latticeCoord (coordCommutator a T v) = readOff a (latticeCoord (copies T w)) := by
    funext; simp [readOff, copies, latticeCoord_apply, w, notch_apply]
    rfl
  rwa [ModuleFlag.mem_integral, e, show i - (l-1) = 1+i-l by omega]

end

namespace FlagCategory

variable {C : FlagCategory K} [DecidableEq n] [Fintype n] {m : ℤ}

open MatrixApprox

-- As `LowPrecision.double`.
private lemma FilteredOperator.double (T : C.FilteredOperator m) (X : C.FlagObject n) :
    T.op ((C.one.plus C.one).tensor X) = copies (T.op X) := by
  apply LinearMap.ext; intro v
  funext ⟨i,j⟩
  let q : Matrix Unit PairIx K := .of fun _ k => if k = i then 1 else 0
  have hq : (C.one.plus C.one).Hom C.one q := by
    cases i
    · have : q = matFst Unit Unit K := by
        ext _ (_|_) <;> simp [q, matFst, one_apply]
      exact this.symm ▸ C.one.hom_fst C.one
    · have : q = matSnd Unit Unit K := by
        ext _ (_|_) <;> simp [q, matSnd, one_apply]
      exact this.symm ▸ C.one.hom_snd C.one
  have proj (u) : castA (basisMap K (Equiv.punitProd n) * (q ⊗ₖ (1 : Matrix n n K))) *ᵥ u =
      fun a => u (i,a) := by
    rw [basisMap_mul]
    funext a
    cases i <;> simp [castA, q, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, one_apply,
      apply_ite (PowerSeries.C (R := K))]
  have e := T.natural (X.hom_unitor.comp (hq.tensor X)) v
  rw [proj, proj] at e
  exact congrFun e.symm j

def FilteredOperator.drop (T : C.FilteredOperator m) (rich : C.Rich) (a : K⟦X⟧) : C.FilteredOperator (m-1) where
  op X := coordCommutator a (T.op X)
  natural := by
    intro _ _ _ _ _ _ _ _ _ hf v
    rw [notch_apply, notch_apply, ← mulVec_smul, T.natural hf, T.natural hf,
        mulVec_sub, mulVec_smul]
  loss := by
    intro n _ _ X F h i
    apply notch_extend rich
    intro b hb
    have t : (C.one.plus C.one).Test (ModuleFlag.graph b) := by
      refine ⟨hb, fun _ j v hv => ?_⟩
      rcases le_or_gt j 1 with hj | hj
      · rw [ModuleFlag.graph_top _ (by omega)]
        exact Submodule.mem_top
      · rw [ModuleFlag.graph_bot _ hj, Submodule.mem_bot] at hv
        rw [hv, map_zero]
        exact Submodule.zero_mem _
    have l := T.loss (t.tensor h)
    rw [T.double] at l
    exact graph_drop h.good.anti b l i

end FlagCategory
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
