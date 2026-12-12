module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.GenerationRules.Basic
public import OAI.AlgebraicGeometry.ZilberPink.Availability.DiagramReindexing
import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Convolution

/-!
# InductionSystem tensor closure

Adapted from FormalFlags.Combined in the release; here for ComparisonFamily language,
and keeping track of gauges.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

open Function PeriodBounds.MarkedSystems.FormalFlags
open scoped LaurentSeries

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {p : V → Prop} {R : Diagram}

namespace InductionSystem

variable {i j k l : Type}
variable [Fintype i] [DecidableEq i]
variable [Fintype j] [DecidableEq j]
variable [Fintype k] [DecidableEq k]
variable [Fintype l] [DecidableEq l]
variable {C : InductionSystem R p}
variable {X : ComparisonFamily R i} {Y : ComparisonFamily R j}

variable {F : ModuleFlag R.K⸨X⸩ i} {D : R.Pick → GL i V}

lemma LReal.dual (h : C.LReal X F D) (r : C.Rules) :
    C.LReal X.dual (FlagGeneration.dualF F) (fun t => glDual (D t)) := by
  induction h with
  | fuel h => exact .fuel (r.dual h)
  | plus _ _ u v =>
    simp only [ComparisonFamily.dual_sum, FlagGeneration.dualF_plus, glDual_glSum]
    exact u.plus v
  | map _ hf hs cost u =>
    obtain ⟨_,hf⟩ := hf.realizes
    rw [FlagGeneration.dualF_map]
    exact u.comapVia hf.dual (minj_transpose.mpr hs) (fun t => (cost t).dual)
  | comap _ hf hi cost u =>
    obtain ⟨_,hf⟩ := hf.realizes
    rw [FlagGeneration.dualF_comap]
    exact u.mapVia hf.dual (msurj_transpose.mpr hi) (fun t => (cost t).dual)

lemma LR.dual (h : C.LR X F) (r : C.Rules) :
    C.LR X.dual (FlagGeneration.dualF F) := h.elim fun _ a => (a.dual r).forget

open MatrixApprox
variable [Alcove p]

lemma lReal_reindex_iff (e : i ≃ j) :
    C.LReal (X.reindex e) (F.map (basisMap _ e)) (fun t => glReindex e (D t)) ↔
      C.LReal X F D := by
  constructor
  · intro h
    have l := h.comapVia (D := D) (X.realizes_reindex e) (mbij_basisMap e).1
      (fun t => by rw [basisMap_map]; exact inherit_reindex (D t) e)
    rw [castL, basisMap_map] at l
    have hc : (F.map (basisMap _ e)).comap (basisMap _ e) = F := funext fun _ =>
      Submodule.comap_map_eq_of_injective (mbij_basisMap e).1 _
    rwa [hc] at l
  · intro h
    have l := h.mapVia (X.realizes_reindex e) (mbij_basisMap e).2
      (E := fun t => glReindex e (D t))
      (fun t => by rw [basisMap_map]; exact descend_reindex (D t) e)
    rwa [castL,basisMap_map] at l

section
variable {G : ModuleFlag R.K⸨X⸩ j} {E : R.Pick → GL j V}

private lemma tensor_swap
    (h : C.LReal (X.tensor Y) (F.tensor G) (fun t => glTens (D t, E t))) :
    C.LReal (Y.tensor X) (G.tensor F) (fun t => glTens (E t, D t)) := by
  have e : (X.tensor Y).reindex (Equiv.prodComm ..) = Y.tensor X := by
    apply ComparisonFamily.ext <;> funext <;> apply glReindex_prodComm
  simpa only [e, glReindex_prodComm, ModuleFlag.tensor_swap] using
    (lReal_reindex_iff (Equiv.prodComm ..)).mpr h

private lemma tensor_step (r : C.Rules)
    (seed : ∀ {k : Type} [DecidableEq k] [Fintype k] {Z : ComparisonFamily R k} {F D},
      C.ThermalInput Z F D →
      C.LReal (Z.tensor Y) (F.tensor G) (fun t => glTens (D t,E t)))
    (h : C.LReal X F D) :
    C.LReal (X.tensor Y) (F.tensor G) (fun t => glTens (D t,E t)) := by
  induction h with
  | fuel h => exact seed h
  | plus _ _ u v =>
    rw [← lReal_reindex_iff (Equiv.sumProdDistrib ..)]
    simp only [ComparisonFamily.reindex_sumProdDistrib, ModuleFlag.tensor_plus, glReindex_sumProdDistrib]
    exact u.plus v
  | @map _ _ _ _ _ _ _ _ _ _ _ D _ hf hs cost u =>
    obtain ⟨_,hf⟩ := hf.realizes
    have w := u.mapVia (E := fun t => glTens (D t,E t))
      (hf.tensor (ComparisonFamily.realizes_id Y)) (msurj_kronecker hs msurj_one)
      (fun t => by
        rw [ComparisonFamily.map_kron, Matrix.map_one _ (map_zero _) (map_one _)]
        exact (cost t).tens (q := p) .id)
    rwa [castL,ComparisonFamily.map_kron, Matrix.map_one _ (map_zero _) (map_one _),
      ModuleFlag.map_tensor, ModuleFlag.map_one_mat] at w
  | @comap _ _ _ _ _ _ _ _ _ _ D _ h hf hi cost u =>
    obtain ⟨_,hf⟩ := hf.realizes
    have w := u.comapVia (D := fun t => glTens (D t,E t))
      (hf.tensor (ComparisonFamily.realizes_id Y)) (minj_kronecker hi minj_one)
      (fun t => by
        rw [ComparisonFamily.map_kron, Matrix.map_one _ (map_zero _) (map_one _)]
        exact (cost t).tens (q := p) .id)
    rwa [castL,ComparisonFamily.map_kron, Matrix.map_one _ (map_zero _) (map_one _),
      ModuleFlag.comap_tensor_left (h.good r) G ((injective_mulVec_map_iff ..).mpr hi)] at w

lemma LReal.tensor (h : C.LReal X F D) (l : C.LReal Y G E) (r : C.Rules) :
    C.LReal (X.tensor Y) (F.tensor G) (fun t => glTens (D t,E t)) :=
  tensor_step r (fun a => tensor_swap (tensor_step r
    (fun b => .fuel (r.tensor b a)) l)) h

lemma LR.tensor (h : C.LR X F) (l : C.LR Y G) (r : C.Rules) :
    C.LR (X.tensor Y) (F.tensor G) :=
  h.elim fun _ a => l.elim fun _ b => (a.tensor b r).forget

end
end InductionSystem
end OAI.AlgebraicGeometry.ZilberPink.Availability
