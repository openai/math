module

public import OAI.NumberTheory.Langlands.AG.QC.CohomologyDefs
public import OAI.NumberTheory.Langlands.AG.QC.Twist
public import OAI.NumberTheory.Langlands.AG.ExtensionAPI
import OAI.NumberTheory.Langlands.AG.QC.TensorExact
import OAI.NumberTheory.Langlands.PushExact
import OAI.NumberTheory.Langlands.AG.QC.PushComp
import OAI.NumberTheory.Langlands.AG.PushScheme
import OAI.NumberTheory.Langlands.AG.Higher.Exists
import OAI.NumberTheory.Langlands.AG.LES.DeltaAPI

/-!
# Nilpotence of sections on higher cohomology

If the nonvanishing locus is affine, every higher cohomology class is killed by
some power of the section. This is the higher-degree version of extension of
sections modulo multiplication by powers.
-/

public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open QC Space

namespace QC.Line

variable {k : Type} [CommRing k] {X : Space k}
  (L : Line X) (s : L.sheaf.Sec)

lemma right_powSec_add (M : QC X) (m n : ℕ) :
    (L.powSec s (m+n)).right M =
      (L.powSec s m).right M ≫ (L.powSec s n).right _ ≫
        (M.twistAddIso' L m n _ (Nat.cast_add ..).symm).hom := by
  rw [L.powSec_add]
  rfl

variable [ExtensionAPI] [QcSepScheme X]
  {U : Space k} {j : U ⟶ X} (hj : OpenImm j)
  (hr : Set.range (ptMap j) = s.nonvanishing) (ha : IsAffine U)

omit [ExtensionAPI] in
private lemma lift_affine {B C : QC X} (g : B ⟶ C) [Epi g] (h : IsAffine X) (c : C.Sec) :
    ∃ b : B.Sec, b.map g = c := by
  have := (h.affine .pt (toPt X)).preservesFiniteColimits_push
  have h' : Epi ((secs X).map g) :=
    inferInstanceAs (Epi ((evalPt k).map ((push (toPt X)).map g)))
  obtain ⟨c,rfl⟩ := (secsEquiv _).surjective c
  obtain ⟨b,rfl⟩ := (ModuleCat.epi_iff_surjective _).mp h' c
  exact ⟨_,(secsEquiv_naturality g b).symm⟩

include hj hr ha

/-- Lift a section through an epimorphism after multiplying. -/
lemma lift_mul {B C : QC X} (g : B ⟶ C) [Epi g] (c : C.Sec) :
    ∃ (n : ℕ) (b : (B.twist L n).Sec),
      b.map (tensorHom g (𝟙 _)) = c.tensor (L.powSec s n) := by
  have : QcqsScheme X :=
    { compact := inferInstance, quasiSeparated := (QcSepScheme.sep X).quasiSeparated }
  have := ha.qcSepScheme
  obtain ⟨a,hb⟩ := lift_affine ((QC.pull j).map g) ha (c.pull j)
  obtain ⟨n,b,he⟩ := (ExtensionAPI.extend s hj hr a).exists
  let v := b.map (tensorHom g (𝟙 _))
  let w := c.tensor (L.powSec s n)
  have hp : v.pull j = w.pull j := by
    unfold v w
    rw [Sec.pull_map, he, Sec.pull_tensor]
    exact congrArg (fun t => t.tensor ((L.powSec s n).pull j)) hb
  have hp' : (v - w).pull j = 0 :=
    (map_sub (Sec.pullL j _) v w).trans (sub_eq_zero.mpr hp)
  obtain ⟨m,hm⟩ := (ExtensionAPI.kill s hj hr hp').exists
  let t := L.powSec s m
  have e : v.tensor t = w.tensor t := by
    change (Sec.mapL (t.right _)) (v - w) = 0 at hm
    rw [map_sub, sub_eq_zero] at hm
    exact hm
  let p := (Nat.cast_add (R := ℤ) n m).symm
  refine ⟨n+m, (b.tensor t).map (B.twistAddIso' L n m _ p).hom, ?_⟩
  rw [← Sec.map_comp, ← twistAddIso'_naturality, Sec.map_comp]
  rw [← Sec.map_right _ c, right_powSec_add, Sec.map_comp, Sec.map_comp]
  exact congrArg (Sec.map (C.twistAddIso' L n m _ p).hom) e

private lemma lift_zero {B C : QC X} (g : B ⟶ C) [Epi g] (c : (secs X).obj C) :
    ∃ (n : ℕ) (b : (secs X).obj (B.twist L n)),
      (secs X).map (tensorHom g (𝟙 _)) b = (secs X).map ((L.powSec s n).right C) c := by
  obtain ⟨n,b,e⟩ := lift_mul L s hj hr ha g (secsEquiv C c)
  obtain ⟨b,rfl⟩ := (secsEquiv _).surjective b
  refine ⟨n,b,(secsEquiv _).injective ?_⟩
  rw [secsEquiv_naturality, secsEquiv_naturality]
  exact e

lemma nilpotence (M : QC X) (i : ℕ) (x : M.H (i+1)) :
    ∃ n : ℕ, (coh X (i+1)).map ((L.powSec s n).right M) x = 0 := by
  have h : LES (coh X) := (Higher.les (toPt X)).postcomp (evalPt _)
  obtain ⟨d⟩ := h
  induction i using Nat.strong_induction_on generalizing M with
  | h i ih =>
    obtain ⟨B, f, _, hv⟩ := Higher.efface (toPt X) M
    let g := cokernel.π f
    have w := SEPair.cokernel f
    have e := (d.exact₁ w i).epi' ((evalPt k).map_isZero (hv i))
    obtain ⟨c,rfl⟩ := (ModuleCat.epi_iff_surjective _).mp e x
    have : ∃ (n : ℕ) (b : (B.twist L n).H i),
        (coh X i).map (tensorHom g (𝟙 _)) b =
          (coh X i).map ((L.powSec s n).right (cokernel f)) c := by
      cases i with
      | zero => exact lift_zero L s hj hr ha g c
      | succ i =>
        obtain ⟨n,en⟩ := ih i (by omega) _ c
        exact ⟨n,0,(map_zero _).trans en.symm⟩
    obtain ⟨n,b,hb⟩ := this
    refine ⟨n, ?_⟩
    have := (L.pow n).isLine.isBundle.isFlat.tensorRight_leftExact
    have w' := w.map (tensorRight (L.pow n).sheaf)
    let t := L.powSec s n
    have e := d.naturality w w' i (t.right M) (t.right B) (t.right (cokernel f))
      (t.right_naturality f).symm (t.right_naturality g).symm
    refine (ConcreteCategory.congr_hom e.symm c).trans ?_
    change d.δ w' i ((coh X i).map (t.right (cokernel f)) c) = 0
    rw [← hb]
    exact ConcreteCategory.congr_hom (d.exact₃ w' i).zero b

/-- Vanishing by injectivity of multiplication by the section.
It suffices to have this throughout some class of modules stable under
positive twisting (e.g. powers of `L` above a threshold). -/
lemma vanish_of_mono (P : QC X → Prop) (stable : ∀ M, P M → P (M.tensor L.sheaf))
    (i : ℕ) (h : ∀ M, P M → Mono ((coh X (i+1)).map (s.right M)))
    (M : QC X) (hm : P M) :
    IsZero (M.H (i+1)) := by
  have mono (n : ℕ) : Mono ((coh X (i+1)).map ((L.powSec s n).right M)) := by
    induction n generalizing M with
    | zero =>
      rw [L.powSec_zero]
      exact (inferInstance : Mono ((coh X (i+1)).map (tensorRid M).inv))
    | succ n ih =>
      rw [add_comm n 1, right_powSec_add, Functor.map_comp, Functor.map_comp]
      have := ih (M.tensor (L.pow (1 : ℕ)).sheaf) (stable M hm)
      have : Mono ((coh X (i+1)).map ((L.powSec s 1).right M)) := by
        rw [L.powSec_one]
        exact h M hm
      infer_instance
  rw [IsZero.iff_id_eq_zero]
  ext x
  obtain ⟨n,e⟩ := nilpotence L s hj hr ha M i x
  exact (ModuleCat.mono_iff_injective _).mp (mono n) (e.trans (map_zero _).symm)

end QC.Line
end OAI.NumberTheory.Langlands.AG
