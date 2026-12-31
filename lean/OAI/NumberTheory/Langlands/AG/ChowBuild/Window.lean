module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.Section
public import OAI.NumberTheory.Langlands.AG.ChowBuild.PointRR
public import OAI.NumberTheory.Langlands.AG.FrobeniusAbsolute
public import OAI.NumberTheory.Langlands.AG.QC.Free

public import OAI.NumberTheory.Langlands.AG.ChowBuild.QDim
import OAI.NumberTheory.Langlands.AG.Reduced.Smooth
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Smooth places with pure RR-unit
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Langlands

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}


variable [ChowField k]
local notation "p" => ringChar k

def FrFree (X : Space k) : Prop :=
  ∃ n : ℕ, Nonempty ((QC.frobPush p X).obj (QC.unit X) ≅ QC.free X (Fin n))

variable [ChowBM k] [BMLibrary k] [QP X] [Refinement k] [GBasic k] [GFrAPI k]

lemma FrFree.scalar (h : FrFree X) :
    ∃ a : ℚ, G.fr _ (gUnit X) = a • gUnit X := by
  obtain ⟨n,h⟩ := h
  let F := QC.free (pt k) (Fin n)
  let τ := G.rr _ (G.cl Set.univ F)
  have hx : ptDeg k τ • gUnit (pt k) = G.cl _ F := by
    apply (G.rr_bijective _).injective
    rw [map_smul]
    change _ • rrClass _ = τ
    rw [rrClass_pt,ptDeg_spec]
  refine ⟨ptDeg k τ,?_⟩
  rw [← pull_gUnit (flat_base X), ← map_smul,hx,pull_gUnit (flat_base X),
    GFrAPI.isFr _ p (unit_coh X),
    G.pull_cl (flat_base X) (Set.subset_univ _) (show F.CohOn Set.univ from
      (show F.IsFinite from fun _ _ => inferInstanceAs (Module.Finite _ (_ →₀ _))).cohOn)]
  exact G.cl_iso _ h.some

lemma FrFree.pure (h : FrFree X) {i} (hn : topClass X i ≠ 0) :
    topClass X i = rrClass X := by
  obtain ⟨a,ha⟩ := h.scalar
  have ne : gradeProj (G.grading X) i (gUnit X) ≠ 0 := by
    intro hh
    exact hn (by rw [topClass,rrClass,G.proj_rr,hh,map_zero])
  have e : a = G.weight k i := by
    apply smul_left_injective ℚ ne
    dsimp only
    rw [← map_smul, ← ha, ← (G.split X).map_proj (G.split X)]
    · exact G.mem_eig.mp ((G.split X).proj_mem ..)
    · intro j x hx
      rw [G.mem_eig.mp hx]; exact Submodule.smul_mem _ _ hx
  rw [e] at ha
  rw [topClass,rrClass,G.proj_rr,(G.split X).proj_self (G.mem_eig.mpr ha)]

variable (k) in
class LocalFr : Prop where
  local_free {Y : Space k} [QP Y] (hy : Smooth (toPt Y)) (y : Y.Pt) :
    ∃ (X : Space k) (a : X ⟶ Y), OpenImm a ∧ y ∈ Set.range (ptMap a) ∧ FrFree X

variable [LocalFr k] [OpenQP k] [GLengthAPI k]

theorem windowAPI [PerfectField k] : WindowAPI k := by
  constructor
  · intro T _ n h
    obtain ⟨x,-,g⟩ := h.generic
    obtain ⟨A,u,j,e,hs⟩ := h.reduced.smooth_chart
      (FTSep.finiteType _).locallyFiniteType (x := x) (fun y _ => g y)
    let := j.mono
    have := OpenQP.qp j
    obtain ⟨z,hz⟩ := e
    refine ⟨_,this,_, j.locally _, fibersPureDim_mono _,h.openImm j ((ptSpec A).symm z),?_⟩
    have h1 : Smooth (Spec.map (fromBase A)) :=
      locally_spec.mpr (RingHom.smooth_algebraMap.mpr hs)
    rw [Subsingleton.elim (toPt (Spec A)) (Spec.map (fromBase A) ≫ (ptIso k).inv)]
    exact h1.comp ((OpenImm.of_isIso _).locally _)
  · intro T Y _ _ n ht hs g hg d hd i
    obtain ⟨n,rfl,hnt⟩ := ht.pure
    obtain ⟨t,-⟩ := ht.generic
    obtain ⟨X,a,ha,he,hfr⟩ := LocalFr.local_free
      ((Subsingleton.elim (g ≫ toPt T) (toPt Y)) ▸ hg.comp hs) (ptMap i t)
    obtain ⟨U,b,j,sq⟩ := obtain_pb i a
    have hb := ha.base sq.flip
    let := ha.mono
    have hX := OpenQP.qp ha
    have hU := OpenQP.qp hb
    have hpt : t ∈ Set.range (ptMap b) := by rw [sq.range_ptMap]; exact he
    obtain ⟨u,-⟩ := hpt
    have haf : Flat a := ha.locally _
    have had := fibersPureDim_mono a
    refine ⟨_,hX,_,hU,_,_,_,sq,haf,had,ht.openImm hb u,hfr.pure ?_⟩
    obtain ⟨hj,htop⟩ := pure_dim (qpure haf had (qpure hg.flat hd hnt)) (ptMap j u)
    simpa only [zero_add,Nat.cast_add,add_comm (d : ℤ)] using hj.top_ne htop

end ChowBuild
end OAI.NumberTheory.Langlands.AG
