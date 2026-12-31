module

public import OAI.NumberTheory.Langlands.AG.SerreAPI
public import OAI.NumberTheory.Langlands.AG.HigherAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.EmbeddingAPI
public import OAI.NumberTheory.Langlands.AG.ExtensionAPI
public import OAI.NumberTheory.Langlands.AG.Grass.API
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.SerreProof.SerreTwists
import OAI.NumberTheory.Langlands.AG.SerreProof.SerreLocal
import OAI.NumberTheory.Langlands.AG.ProjVanish
import OAI.NumberTheory.Langlands.AG.QC.Vanish
import OAI.NumberTheory.Langlands.PushExact
import OAI.NumberTheory.Langlands.AG.FTSepTools
import OAI.NumberTheory.Langlands.AG.PushScheme

/-!
# Projective coherence and vanishing
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace SerreProof

open Space QC Filter

variable {k : Type} [CommRing k] {X Y Z : Space k}
    {M N T : QC X} {f : X ⟶ Y}

variable [HigherAPI]

section
variable [QcSepScheme X] [QcSepScheme Y] [QcSepScheme Z]

lemma high_finite (hf : FiniteMap f) {g : Y ⟶ Z} {L : Line Y} (h : High g L)
    {L' : Line X} (e : (L.pull f).sheaf ≅ L'.sheaf) :
    High (f ≫ g) L' := by
  intro M hm
  filter_upwards [h _ (hm.push hf)] with n hn i
  have ip := hf.affine.isIso_projectionMap M (L.pow n).sheaf
  let comm : ((push f).obj M).twist L n ≅ (push f).obj (M.twist L' n) :=
    asIso (projectionMap f M (L.pow n).sheaf) ≪≫
      (push f).mapIso (tensorIso (Iso.refl M) ((L.pull f).powIso L' e n))
  exact (hn i).of_iso ((HigherAPI.affine_comp hf.affine g (i+1)).some.app _ ≪≫
    (rpush g (i+1)).mapIso comm.symm)

end

open ProjSpace

variable [IsNoetherianRing k] [Grass.API] [ExtensionAPI]
  (A : CommAlgCat.{0} k) [FTSep (Spec A)]

lemma coherent_O (n : ℕ) (d : ℤ) : Coherent (π _ _) (O (Spec A) n d) := by
  induction n generalizing d with
  | zero =>
    exact fun i => IsFinite.zero (vanishing A 0 (Nat.zero_le i) _)
  | succ n ih =>
    let L := O1 (Spec A) (Fin (n+1))
    let P := fun d => Coherent (π _ _) (O (Spec A) (n+1) d)
    have := qcs (Spec A) (Fin n)
    have := qcs (Spec A) (Fin (n+1))
    have base : P 0 := by
      rintro (_|i)
      · let h : (unit (Spec A)).IsFinite := finite_line (Line.one _)
        let e := @asIso _ _ _ _ _ (unitStructure A (Fin (n+1)))
        have hh := h.quotient e.hom
        exact hh
      · exact IsFinite.zero (acyclic_O A _ 0 (by omega) i)
    have step (d) : P d ↔ P (d+1) := by
      have hc := hyper_closed (Spec A) n
      have hr : L.Regular (first _ n) := regular _ 0
      have ses := hr.cut hc (fun _ => hyper_range _ _)
        (L.pow d).isLine.isBundle.isFlat
      let M := (L.pow d).sheaf.tensor L.sheaf
      let e : M ≅ O (Spec A) (n+1) (d+1) := L.powAddIso d 1
      have t : Coherent (π _ _)
          ((push (hyper _ n)).obj ((pull (hyper _ n)).obj M)) := by
        rw [Coherent.push (HigherAPI.acyclicOver_affine hc.affine _), hyper_π]
        exact (ih (d+1)).iso (((pull (hyper _ _)).mapIso e ≪≫ hyperPowIso ..).symm)
      exact ⟨fun h => (Coherent.middle ses h t).iso e,
        fun h => Coherent.left ses (Coherent.iso h e.symm) t⟩
    change P d
    induction d using Int.induction_on with
    | zero => exact base
    | succ d h => exact (step d).mp h
    | pred d h => exact (step _).mpr (by simpa)

variable [AmpleAPI] [EmbeddingAPI] [FTSep X] [FTSep Y]
  {L L' : Line X}

lemma overSpec {g : X ⟶ Spec A} (hg : Proper g) (hl : RelAmple g L) :
    (∀ M : QC X, M.IsFinite → Coherent g M) ∧ High g L := by
  obtain ⟨e,he,hv⟩ := (hl.ample (.spec A)).exists_veryAmple hg.finiteType (.spec A)
  obtain ⟨n,i,hi,rfl,⟨iso⟩⟩ := hv.exists_closedImm hg.universallyClosed
  have := (proper_projSpace (Spec A) (Fin n)).ftSep
  have ha := ample_O1 (IsAffine.spec A) (Fin n)
  constructor
  · intro M hm
    rw [← Coherent.push (HigherAPI.acyclicOver_affine hi.affine _)]
    exact coherence_of_twists ha (coherent_O A n) (hm.push hi.finiteMap)
  · refine High.of_pow he (high_finite hi.finiteMap (high_of_twists ha ?_) iso)
    filter_upwards [eventually_gt_atTop (-(n : ℤ))] with d hd
    exact acyclic_O A n d hd

lemma coherent (hf : ProjMap f) (hm : M.IsFinite) :
    Coherent f M := by
  obtain ⟨L,hl⟩ := hf.exists_relAmple
  intro i
  apply finite_local
  intro A _ U _ j a b sq _
  exact (overSpec _ (hf.proper.base sq) (hl.base sq)).1 _ (hm.pull a) i

lemma combined (hf : Proper f) (hm : M.IsFinite)
    (hl : RelAmple f L) (hl' : RelAmple f L') :
    ∀ᶠ n in atTop, ∀ m, 0 ≤ m → ((M.twist L n).twist L' m).AcyclicOver f := by
  apply acyclic_local
  intro A _ U _ j a b sq _
  have hb := hf.base sq
  obtain ⟨e,he,hv⟩ := ((hl'.base sq).ample (.spec _)).exists_veryAmple hb.finiteType (.spec _)
  exact (overSpec _ hb (hl.base sq)).2.combined he hv.generated (hm.pull a)

lemma vanishing (hf : Proper f) (hm : M.IsFinite) (hl : RelAmple f L) :
    ∀ᶠ n in atTop, (M.twist L n).AcyclicOver f := by
  filter_upwards [combined hf hm hl hl] with n h
  exact (h 0 le_rfl).of_iso ((M.twist L n).twistZeroIso L).symm

end SerreProof

public lemma serreAPI [HigherAPI] [Grass.API] [ExtensionAPI] [AmpleAPI] [EmbeddingAPI] :
    SerreAPI where
  coherence hf hm := SerreProof.coherent hf hm
  vanishing := SerreProof.vanishing
  combined := SerreProof.combined

end OAI.NumberTheory.Langlands.AG
