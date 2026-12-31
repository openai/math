module

public import OAI.NumberTheory.Langlands.AG.WK.Continuity
public import OAI.NumberTheory.Langlands.AG.WK.Tower
import OAI.NumberTheory.Langlands.AG.GD.Geometry
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.Locally

/-!
# Ordinary WK continuity from the discrete groupoid
-/



open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space GD

namespace Net

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι] {X Y : Space k}

def plain (f : X ⟶ Y) : (discrete X).Map (discrete Y) f :=
  (discrete Y).fromDiscrete f

lemma cart (f : X ⟶ Y) : (plain f).Cart :=
  show IsPullback f (𝟙 _) (𝟙 _) f from .id_vert f

lemma good [QcqsScheme X] : (discrete X).GoodNet where
  atlas := GD.hasAtlas X
  src := show Flat (𝟙 _) from (OpenImm.of_isIso _).locally _
  qs := QcqsScheme.quasiSeparated
  qc_src := show QuasiCompact (𝟙 _) from BaseStable.of_iso QuasiCompact _
  qs_src := show QuasiSeparated (𝟙 _) from BaseStable.of_iso QuasiSeparated _

variable {S : InvSystem k ι} {π : ∀ i, X ⟶ S.obj i}

def tower (h : S.IsAffineLimit π) : (discrete X).Tower π where
  stage _ := discrete _
  proj _ := plain _
  map _ := plain _
  comm a := h.comm a
  trans a b := S.map_trans a b

lemma towerLimit (h : S.IsAffineLimit π) : (tower h).IsAffineLimit where
  limit := h.toIsLimit
  transition := h.transition
  proj _ := cart _
  map _ := cart _

lemma pull_plain {s : Set X.Pt} {t : Set Y.Pt} (f : X ⟶ Y) (h : ptMap f ⁻¹' t ⊆ s)
    (x : WK t (discrete Y).steps) :
    WK.pull f h (WK.discrete x) = WK.discrete (WK.pullG (plain f) h x) :=
  (WK.forget_pullG (plain f) h x).symm

set_option backward.isDefEq.respectTransparency.types false in
public lemma toContinuity [WK.TowerAPI k] : WK.ContinuityAPI k where
  continuous {ι} _ _ {X S π} h i s hc hk := by
    have := h.stage i
    have f := WK.TowerAPI.continuous (towerLimit h) (s := s) good hc (by
      intro A x
      have v := (QcqsScheme.quasiSeparated.source_qc (ofPoint x)
        (isQuasiCompact (Spec A))).pt_preimage _ hc.isOpen_compl hk
      have e : point x = ptMap (ofPoint x) ∘ (ptSpec A).symm := by
        funext p; simp [ptSpec_symm_apply]
      rw [e]
      exact (ptSpec A).symm.isCompact_preimage.mpr v)
    constructor
    · intro t e x
      obtain ⟨x, rfl⟩ := WK.discrete.surjective x
      obtain ⟨j, a, y, hy, rfl⟩ := f.lift e x
      exact ⟨j, a, WK.discrete y, hy, pull_plain _ _ y⟩
    · intro t e x
      obtain ⟨x, rfl⟩ := WK.discrete.surjective x
      rw [pull_plain, LinearEquiv.map_eq_zero_iff]
      intro hx
      obtain ⟨j, a, y⟩ := f.kernel e x hx
      exact ⟨j, a, by rw [pull_plain, LinearEquiv.map_eq_zero_iff]; exact y⟩

end Net
end OAI.NumberTheory.Langlands.AG
