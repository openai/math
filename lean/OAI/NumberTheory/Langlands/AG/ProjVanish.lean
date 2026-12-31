module

public import OAI.NumberTheory.Langlands.AG.ProjSpace.Hyperplane
public import OAI.NumberTheory.Langlands.AG.HigherAPI
public import OAI.NumberTheory.Langlands.AG.ExtensionAPI
import OAI.NumberTheory.Langlands.AG.QC.Vanish
import OAI.NumberTheory.Langlands.AG.QC.Line.Nilpotence
import OAI.NumberTheory.Langlands.AG.ProjSpace.Frame
import OAI.NumberTheory.Langlands.AG.ProjSpaceOpen
import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.AG.Sections
import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
import OAI.NumberTheory.Langlands.AG.PushScheme

/-!
# Vanishing on projective space

Over an affine, `O(d)` on projective space of rank `r` has no higher
cohomology for `d > -r`. We use induction on `r`, cutting by a
hyperplane: multiplication by the section acts both injectively and
locally nilpotently on higher cohomology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open QC Space

variable {k : Type} [CommRing k]

lemma Grass.qcs [Grass.API] {X : Space k} [QcSepScheme X]
    {E : QC X} (he : E.IsFinite) (r : ℕ) :
    QcSepScheme (Grass E r) :=
  QcSepScheme.of_base (Grass.representable_π E r)
    (Grass.proper_π he r).finiteType.quasiCompact (Grass.separated_π E r)

namespace ProjSpace

variable (A : CommAlgCat.{0} k)

private lemma affine_chart {ι : Type} (i : ι) : IsAffine (Chart (Spec A) i) :=
  ⟨_,⟨asIso (AffSpace.ofSpec A _)⟩⟩

variable [Grass.API]

lemma qcs (X : Space k) [QcSepScheme X] (ι : Type) [Finite ι] :
    QcSepScheme (ProjSpace X ι) :=
  Grass.qcs (fun _ x => (free_hasRank X ι x).finite) _

section
variable [HigherAPI]

lemma vanishing (r : ℕ) {i : ℕ} (hi : r ≤ i)
    (M : QC (ProjSpace (Spec A) (Fin r))) :
    IsZero ((rpush (π _ _) i).obj M) := by
  have := qcs (Spec A) (Fin r)
  exact HigherAPI.cd_cover _ (chart (Spec A)) (affine_chart A)
    (openImm_chart _) (cover_chart _) (by simpa) M

variable [ExtensionAPI]

lemma acyclic_O (r : ℕ) (d : ℤ) (hd : -(r : ℤ) < d) :
    (O (Spec A) r d).AcyclicOver (π _ _) := by
  induction r using Nat.strong_induction_on generalizing d with
  | h r ih =>
    by_cases hr : r ≤ 1
    · exact fun i => vanishing A r (by omega) _
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    let L := O1 (Spec A) (Fin n.succ)
    let P := fun M => ∃ m, -(n.succ : ℤ) < m ∧ Nonempty (M ≅ (L.pow m).sheaf)
    let up {M : QC (ProjSpace (Spec A) (Fin n.succ))} {m} (e : M ≅ (L.pow m).sheaf) :
        M.tensor L.sheaf ≅ (L.pow (m+1)).sheaf :=
      tensorIso e (Iso.refl _) ≪≫ L.powAddIso m 1
    have := qcs (Spec A) (Fin n.succ)
    have := qcs (Spec A) (Fin n)
    rw [acyclicOver_spec]
    intro i
    refine L.vanish_of_mono (first _ n) (openImm_chart _ 0) (range_ptMap_chart _ 0)
      (affine_chart _ 0) P ?_ i ?_ _ ⟨d,hd,⟨Iso.refl _⟩⟩
    · rintro M ⟨m,hm,⟨e⟩⟩
      exact ⟨m+1,by omega,⟨up e⟩⟩
    · rintro M ⟨m,hm,⟨e⟩⟩
      have hb : M.HasRank 1 := fun _ x =>
        ((L.pow m).isLine x).equiv (QC.appEquiv e.symm x)
      have hc := hyper_closed (Spec A) n
      have reg : L.Regular (first _ n) := regular _ 0
      have ses := reg.cut hc (fun _ => hyper_range _ _) hb.isBundle.isFlat
      have ht := (acyclicOver_spec ..).mp (ih n (by omega) (m+1) (by omega))
      exact mono_coh_cut hc.affine ses (up e)
        (sections_lift _ _ (𝟙 (Spec A)) (by omega) _ (by omega))
        (ht.of_iso (hyperPowIso ..)) i

end

lemma push_zero_O (r : ℕ) (d : ℤ) (hd : -(r : ℤ) < d) (hn : d < 0) :
    IsZero ((push (π _ _)).obj (O (Spec A) r d)) := by
  have := qcs (Spec A) (Fin r)
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
  exact pushSpec_zero _ (sec_subsingleton_of_neg hn)

omit [Grass.API]

lemma faithful_pull (X : Space k) (ι : Type) [Nonempty ι] :
    (pull (π X ι)).Faithful where
  map_injective := by
    intro M N a b h
    refine QC.hom_ext fun A x => ?_
    obtain ⟨y,_,rfl,_⟩ := exists_coords x (fun _ : ι => 1)
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨Classical.ofNonempty,rfl⟩)
        isUnit_one)
    intro v
    exact congrArg (fun u => Hom.app u y v) h

open MvPolynomial

lemma unitStructure (ι : Type) [Nonempty ι] [HasPush (π (Spec A) ι)] :
    IsIso ((pullPushAdj (π (Spec A) ι)).unit.app (unit _)) := by
  have := faithful_pull (Spec A) ι
  have := (pullPushAdj (π (Spec A) ι)).unit_mono_of_L_faithful (unit _)
  suffices Epi ((pullPushAdj (π (Spec A) ι)).unit.app (unit _)) from
    isIso_of_mono_of_epi _
  apply epi_unit_spec
  intro s
  obtain ⟨p,hp⟩ := (evalPolyOverLinear_bijective ι (𝟙 (Spec A)) 0).surjective s
  let c := p.val.coeff 0
  have he : p.val = C c := totalDegree_eq_zero_iff_eq_C.mp
    ((totalDegree_zero_iff_isHomogeneous _).mpr p.2)
  refine ⟨specSec c, Eq.trans ?_ hp⟩
  symm
  rw [Line.evalPolyOverLinear_apply]
  apply Line.pow_sec_ext
  intro B x e
  erw [Line.Frame.coeff_evalPolyOver, he, aevalTower_C]
  rfl

end ProjSpace
end OAI.NumberTheory.Langlands.AG
