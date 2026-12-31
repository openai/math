module

public import OAI.NumberTheory.Langlands.AG.Devissage.PushDevissage
public import OAI.NumberTheory.Langlands.AG.SerreAPI
public import OAI.NumberTheory.Langlands.AG.ChowLemma
import OAI.NumberTheory.Langlands.AG.SerreProof.Coherent
import OAI.NumberTheory.Langlands.AG.FTSepTools
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.QC.PushBase
import OAI.NumberTheory.Langlands.AG.PushScheme
import OAI.NumberTheory.Langlands.AG.QC.PushComp
import OAI.NumberTheory.Langlands.AG.PushMapAt
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
import OAI.NumberTheory.Langlands.AG.QCFlat

/-!
# Proper coherence by dévissage to quasi-projective sources
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Devissage

open Space QC

variable {k : Type} [Field k] {X : Space k} {s : Set X.Pt}
    {M N : QC X}

open Filter
variable {Y Z U : Space k} {f : X ⟶ Y} {g : Y ⟶ Z}

variable (k) in
public class RedClosedAPI : Prop where
  closed {X : Space k} [FTSep X] {s : Set X.Pt} (h : IsClosed s) : ClosedImm (X.red s).ι

section Adj

variable {A : CommAlgCat.{0} k}

lemma mate_bij [HasPush f] {Q : QC Y} {a : (pull f).obj Q ⟶ M}
    (x : X A) (h : Function.Bijective (a.app x))
    (hc : Function.Bijective ((pushCounit f M).app x)) :
    Function.Bijective ((pushHomEquiv f _ _ a).app (f.app x)) := by
  let b := pushHomEquiv f _ _ a
  have hab : Function.Bijective ((pushCounit f M).app x ∘ b.app (f.app x)) := by
    rw [← pushHomEquiv_counit a] at h
    exact h
  exact ⟨hab.1.of_comp, fun y => let ⟨z,e⟩ := hab.2 ((pushCounit f M).app x y); ⟨z,hc.1 e⟩⟩

variable [FTSep X] [FTSep Y] [FTSep Z]
  {i : U ⟶ X} {j : U ⟶ Y}

lemma counit_iso (hj : OpenImm j) (sq : IsPullback i (𝟙 U) f j) (M : QC X) :
    IsIso ((pull i).map (pushCounit f M)) := by
  have := hasPush_of_iso (𝟙 U)
  have := hj.scheme
  have ha := Affine.of_isIso (𝟙 U)
  have := isIso_pullPushMap_flat (M := M) (shortOver f) sq ha.shortOver (hj.locally _)
  have := isIso_pushCounit ha ((pull i).obj M)
  rw [← isIso_comp_left_iff (pullComm sq.toCommSq _).inv, ← pullPushMap_counit]
  infer_instance

lemma lift_mate (hj : OpenImm j) (sq : IsPullback i (𝟙 U) f j)
    (hg : ClosedImm g) {N' : QC Z} {a : (pull (f ≫ g)).obj N' ⟶ M}
    (x : U A) (h : Function.Bijective (a.app (i.app x))) :
    ∃ b : N' ⟶ (push (f ≫ g)).obj M, Function.Bijective (b.app (g.app (f.app (i.app x)))) := by
  have := counit_iso hj sq M
  have h' := mate_bij (f := f) (Q := (pull g).obj N') (a := a) _ h
    (appEquiv (asIso ((pull i).map (pushCounit f M))) x).bijective
  have := hg.mono
  have := isIso_pushCounit hg.affine ((push f).obj M)
  have h'' := mate_bij (f := g) _ h' (appEquiv (asIso _) _).bijective
  exact ⟨pushHomEquiv g N' _ (pushHomEquiv f _ _ a) ≫ ((pushComp f g).app M).inv,
    (appEquiv ((pushComp f g).app M).symm _).bijective.comp h''⟩

end Adj

lemma dense_singleton {X' : Space k} (j : X' ⟶ X) (hj : ClosedImm j)
    (x : X'.Pt) (hr : Set.range (ptMap j) = closure {ptMap j x}) :
    Dense ({x} : Set X'.Pt) := by
  intro y
  have he : closure {ptMap j x} ⊆ ptMap j '' closure {x} :=
    closure_minimal (Set.singleton_subset_iff.mpr ⟨x, subset_closure rfl,rfl⟩)
      (hj.pt.isClosedMap _ isClosed_closure)
  obtain ⟨z,hz,e⟩ := he (hr.subset (Set.mem_range_self y))
  rwa [←hj.pt.injective e]

variable [FTSep X]

open TopologicalSpace


lemma geometry [RedClosedAPI k] [ChowLemma] (x : X.Pt) :
    ∃ (Z Y U : Space k) (j : Z ⟶ X) (r : Y ⟶ Z) (i : U ⟶ Y) (l : U ⟶ Z) (u : U.Pt),
      ClosedImm j ∧ Set.range (ptMap j) = closure {x} ∧ Proper r ∧ QP Y ∧
      OpenImm l ∧ IsPullback i (𝟙 U) r l ∧ ptMap j (ptMap r (ptMap i u)) = x := by
  let Z := (redPt x).space
  let j : Z ⟶ X := (redPt x).ι
  have hj : ClosedImm j := RedClosedAPI.closed isClosed_closure
  have hz : Set.range (ptMap j) = closure {x} := range_red _
  obtain ⟨z,e⟩ := hz.symm.subset (subset_closure (Set.mem_singleton x))
  have hd := dense_singleton j hj z (by rw [e]; exact hz)
  have hi : IrreducibleSpace Z.Pt := by
    rw [irreducibleSpace_def]
    change IsIrreducible Set.univ
    rw [← hd.closure_eq]
    exact isIrreducible_singleton.closure
  have := hj.ftSep
  obtain ⟨Y,r,h⟩ := ChowLemma.modification IsAffine.pt (reduced_red _)
    hi (FTSep.finiteType Z) (separated _)
  have hY : QP Y := h.qp .pt (by
    rw [show toPt (pt k) = 𝟙 _ from rfl]
    exact .of_isIso _)
  obtain ⟨U,l,i,hl,hl',sq⟩ := h.birational
  obtain ⟨_, ⟨u,rfl⟩,hu⟩ := hd.inter_open_nonempty _ hl.isOpen (Dense.nonempty hl')
  refine ⟨Z,Y,U,j,r,i,l,u,hj,hz,h.proper,hY,hl,sq,?_⟩
  have : ptMap r (ptMap i u) = z := by
    rw [← ptMap_comp, sq.w, Category.id_comp]
    exact hu
  rw [this,e]

variable [AmpleAPI] [HigherAPI] [SerreAPI]

omit [FTSep X] [HigherAPI] [SerreAPI] in
public lemma qp_projMap [QP X] [FTSep Y] (hf : Proper f) : ProjMap f :=
  let ⟨L,h⟩ := QP.exists_ample X
  ⟨hf,L,h.relAmple (separated _)⟩

public lemma Stable.of_push_high [GLengthAPI k] [GBasic k] [RedClosedAPI k] [ChowLemma]
    {P : QC X → Prop} (hp : Stable s P)
    (high : ∀ {Y : Space k} [QP Y] (f : Y ⟶ X), Proper f → Set.range (ptMap f) ⊆ s →
      ∀ (M : QC Y), M.IsFinite → ∀ (L : Line Y), Ample L →
      ∀ᶠ n in atTop, P ((push f).obj (M.twist L n)))
    (hm : M.CohOn s) : P M := by
  refine hp.of_fiberwise ?_ hm
  intro M hm x hx
  obtain ⟨Z,Y,U,j,r,i,l,u,hj,hz,hr,hY,hl,sq,e⟩ := geometry x
  have := hj.ftSep
  let p := r ≫ j
  let N := (pull p).obj M
  have hn := hm.finite.pull p
  have hf : Proper p := hr.comp hj.finiteMap.proper
  have hs : Set.range (ptMap p) ⊆ M.smallSupport := by
    have : closure {x} ⊆ M.smallSupport :=
      closure_minimal (Set.singleton_subset_iff.mpr hx) hm.finite.isClosed_smallSupport
    rw [← hz] at this
    rintro _ ⟨y,rfl⟩
    rw [ptMap_comp]
    exact this ⟨_,rfl⟩
  obtain ⟨L,hL⟩ := QP.exists_ample Y
  obtain ⟨n,h,g⟩ := ((high p hf (hs.trans hm.support) N hn L hL).and (high_generated hL)).exists
  have hd := SerreProof.finite_twist hn L n
  have hd' : ((push p).obj (N.twist L n)).CohOn M.smallSupport :=
    ⟨(qp_projMap hf).coherence hd 0, (rpush_support hf hd 0).trans
      ((Set.image_subset_range ..).trans hs)⟩
  induction u using Pt.inductionField with
  | point K v =>
    obtain ⟨a,ha⟩ := generated_map g N (i.app v)
    obtain ⟨b,hb⟩ := lift_mate hl sq hj (N' := M) (a := a) v ha
    exact ⟨_,b,hd',h,K,_,_,_,e,hb⟩

open SerreProof

public theorem proper_coherence [FTSep Y] [GLengthAPI k] [GBasic k]
    [RedClosedAPI k] [ChowLemma]
    (hf : Proper f) (hm : M.IsFinite) (i : ℕ) :
    ((rpush f i).obj M).IsFinite := by
  suffices Coherent f M from this i
  have hc : Stable Set.univ (Coherent f) := {
    zero := fun _ h => Coherent.zero f h
    middle _ _ _ _ _ ses _ := Coherent.middle ses
    left _ _ _ _ _ ses _ := Coherent.left ses }
  refine hc.of_push_high ?_ ⟨hm,Set.subset_univ _⟩
  intro W _ g hg _ N hn L hL
  filter_upwards [SerreAPI.vanishing hg hn (hL.relAmple (separated _))] with n hv
  exact (Coherent.push hv f).mpr
    ((qp_projMap (hg.comp hf)).coherence (finite_twist hn L n))

end Devissage
end OAI.NumberTheory.Langlands.AG
