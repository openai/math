module

public import OAI.NumberTheory.Langlands.AG.Devissage
public import OAI.NumberTheory.Langlands.AG.HigherAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.AG.FTSepTools
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.AG.QC.FiniteSES
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
import OAI.NumberTheory.Langlands.AG.High

/-!
# High twists and support of proper pushforward
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Devissage

open Space QC

variable {k : Type} [Field k] {X : Space k} {s : Set X.Pt}
    {M N : QC X}

open Filter

lemma rpush_support [HigherAPI] [FTSep X] {Y : Space k} [FTSep Y] {f : X ⟶ Y}
    (hf : Proper f) (hm : M.IsFinite) (i : ℕ) :
    ((rpush f i).obj M).smallSupport ⊆ ptMap f '' M.smallSupport := by
  intro y hy
  by_contra hn
  have op := (hf.universallyClosed.isClosedMap _ hm.isClosed_smallSupport).isOpen_compl
  obtain ⟨A,x,hx,hy',hu⟩ := IsScheme.exists_chart_subset op hn
  rw [← range_ptMap_ofPoint] at hy' hu
  obtain ⟨z,rfl⟩ := hy'
  let j := ofPoint x
  have := hx.ftSep
  have sq := pb.isPullback f j
  have := (hf.base sq).ftSep
  have hw : IsZero ((pull (pb.fst f j)).obj M) := by
    apply (hm.pull _).eq_empty.mp
    rw [smallSupport_pull]
    apply Set.eq_empty_of_forall_notMem
    intro a ha
    exact hu (Set.mem_range_self (ptMap (pb.snd f j) a))
      ⟨_, ha, by rw [← ptMap_comp, ← ptMap_comp, sq.w]⟩
  have := (HigherAPI.les (pb.snd f j)).data.add i
  have hz : IsZero ((pull j).obj ((rpush f i).obj M)) :=
    ((rpush (pb.snd f j) i).map_isZero hw).of_iso
      ((HigherAPI.flat sq hx.flat i).some.app M)
  have he := (IsFinite.zero hz).eq_empty.mpr hz
  rw [smallSupport_pull] at he
  exact Set.notMem_empty z (he ▸ (show z ∈ ptMap j ⁻¹' _ from hy))

variable {L : Line X}

lemma generated_map {K : Type} [Field K] [Algebra k K] (hg : L.sheaf.Generated)
    (M : QC X) (x : X (CommAlgCat.of k K)) :
    ∃ a : M ⟶ M.tensor L.sheaf, Function.Bijective (a.app x) := by
  obtain ⟨s,hs⟩ := hg.generates.exists_nonvanishing (point x ⊥)
  have he : s.away.mem x := fun q => Subsingleton.elim (⊥ : PrimeSpectrum K) q ▸ hs
  obtain ⟨e,h⟩ := (Sec.away_mem_line s x).mp he
  refine ⟨s.right M, ?_⟩
  have w : (s.right M).app x = ⇑(e.untwistL M).symm := by
    funext m
    rw [Line.Frame.untwistL_symm_apply, h]; rfl
  rw [w]; exact (e.untwistL M).symm.bijective

lemma high_generated [AmpleAPI] (hl : Ample L) :
    ∀ᶠ n : ℤ in atTop, (L.pow n).sheaf.Generated := by
  filter_upwards [hl.eventually_generated
    (SerreProof.finite_line (Line.one X))] with n h
  exact h.of_iso (tensorLid _)

lemma Stable.of_high [AmpleAPI] [FTSep X] [GLengthAPI k] [GBasic k]
    {P : QC X → Prop} (hp : Stable s P) (hl : Ample L)
    (high : ∀ M : QC X, M.CohOn s → ∀ᶠ n in atTop, P (M.twist L n))
    (hm : M.CohOn s) : P M := by
  refine hp.of_fiberwise ?_ hm
  intro M hm x hx
  obtain ⟨n,hg,h⟩ := ((high_generated hl).and (high M hm)).exists
  induction x using Pt.inductionField with
  | point K y =>
    obtain ⟨a,ha⟩ := generated_map hg M y
    refine ⟨M.twist L n,a,
      ⟨SerreProof.finite_twist hm.finite _ _, ?_⟩, h, K, _, _, y, rfl, ha⟩
    rw [twist, smallSupport_tensor]
    exact Set.inter_subset_left

end Devissage
end OAI.NumberTheory.Langlands.AG
