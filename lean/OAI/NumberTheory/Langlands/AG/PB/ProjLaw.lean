module

public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.CycleAPI
public import OAI.NumberTheory.Langlands.AG.PB.Twist
public import OAI.NumberTheory.Langlands.AG.SectionCut
import OAI.NumberTheory.Langlands.AG.Grass.Pullback
import OAI.NumberTheory.Langlands.AG.Op.ProjDiagonal
import OAI.NumberTheory.Langlands.AG.Rep

/-!
# Projective bundle law

Apply the diagonal criterion in bivariant theory to the section cut
describing the diagonal in a projective bundle. Its formula as both
a diagonal and a Chern class gives a triangular basis.
Also treat rank zero.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open QC Grass Op

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [ChernAPI k]
variable {X Y Z : Space k} {E : QC X} {n : ℕ}

namespace PB

variable (k) in
/-- Input about dual bundles. -/
def DualTensor : Prop :=
  ∀ ⦃X : Space k⦄ (R : Bund X) (L : Line X),
    Nonempty (homObj R L.sheaf ≅ (QC.dual R).tensor L.sheaf)

lemma hom_formula (split : Split k) (dt : DualTensor k)
    (a : Z ⟶ X) (b : Z ⟶ Y) (R : Bund X) (hr : R.obj.HasRank n) (L : Line Y) :
    chern (homObj ((Bund.pull a).obj R) (L.pull b).sheaf) n =
      ∑ j ∈ Finset.range (n+1),
        A.pull b ((c1 L)^j) * A.pull a (chern (QC.dual R) (n-j)) := by
  have hd : (QC.dual ((Bund.pull a).obj R)).HasRank n :=
    QC.HasRank.dual (hr.pull _)
  rw [chern_iso (IsBundle.homObj _ (L.pull b).isLine.isBundle) (dt _ _).some,
    chern_tensor_top split hd, cpoly_reverse, c1_pull]
  simp only [← pull_dual, chern_pull (dual_isBundle R), map_pow]

lemma relation (he : E.HasRank (n+1)) :
    ∑ i ∈ Finset.range (n+1+1),
      A.pull (Grass.π E 1) (chern E i) * (-hyperplane E)^(n+1-i) = 0 := by
  let L := ProjB.O1 E
  simp only [← chern_pull he.isBundle]
  change cpoly _ (n+1) (-c1 L) = 0
  rw [cpoly_step (n := n) L (Grass.hasRank_K 1 he) (he.pull _).isBundle (short_grass E 1),
    neg_add_cancel, mul_zero]

variable [FlatAPI k] [EulerAPI k] [ProperCancel (Space k)]
open ZeroEuler

lemma overall_zero (he : E.HasRank n) :
    (zeroEuler E).overall = A.pull E.totalProj (chern E n) :=
  (overall_taut he).symm.trans
    ((EulerAPI.top (he.pull _) E.taut).trans (chern_pull he.isBundle _ n))

lemma overall_sq (he : E.HasRank n) {s : E.Sec} {d : Y ⟶ X}
    (sq : IsPullback d d (z E) s.toTotal) :
    ((zeroEuler E).base sq).overall = chern E n := by
  rw [← pull_overall (zeroEuler E) (ZeroEuler.proper he) sq,
    overall_zero he, ← A.pull_comp, QC.Sec.toTotal_proj, A.pull_id]

variable [GrassChowAPI k]

/-- The positive-rank case of the projective bundle law. -/
lemma law (so : SurjOpen k) (ft : FlatTotal k)
    (split : Split k) (dt : DualTensor k)
    (he : E.HasRank (n+1))
    (hneg : ∀ (j : ℤ), j < 0 → ∀ c : A X, c.HasDegree j → c = 0) :
    ProjLaw (flatOp (Grass.π E 1)) (hyperplane E) (n+1) := by
  let π := Grass.π E 1
  let V : Bund (ProjB E) := ⟨_, (he.pull π).isBundle⟩
  have hk : (Grass.K E 1).HasRank n := Grass.hasRank_K 1 he
  let R : Bund (ProjB E) := ⟨_, hk.isBundle⟩
  have hr : R.obj.HasRank n := hk
  let L := ProjB.O1 E
  let β (j : ℕ) := chern (QC.dual R) (n-j)
  have hβ : β n = 1 := by
    unfold β
    rw [Nat.sub_self, chern_zero (dual_isBundle _)]
  have hp := grass_proper he.isBundle 1
  have hf : BFlat π n := by simpa using (grass_smooth he 1).flat
  refine Reproducing.projLaw ?_ hp hf.degree (c1_degree L) hβ (split he) hneg

  let i := Grass.ι E 1
  let q := Grass.q E 1
  let d := sectionMap V L.sheaf L.isLine q (surjective_q E 1)
  let a := Grass.π V.obj 1
  let b := Grass.pullback π E 1
  have hb : d ≫ b = 𝟙 _ :=
    lift_pull (𝟙 (ProjB E))
  have sq : IsPullback b a π π := Grass.isPullback π E 1
  have hB : (cutBundle V R 1).HasRank n := by
    have h : (cutBundle V R 1).HasRank (n*1) :=
      HasRank.homObj (hr.pull _) (hasRank_Q _ _)
    rwa [mul_one] at h
  have sq' : IsPullback d d (z (cutBundle V R 1)) (sigma V R i 1).toTotal :=
    section_pb _ _ _ _ _ _ _ (fun _ x => Grass.exact_ι_q x)
  refine reproducing_of_diagonal (δ := (zeroEuler _).base sq')
    hp sq rfl hb ((ZeroEuler.proper hB).base sq') ?_ ?_
  · rw [flatOp_base hf sq]
    exact section_cut so ft V R L.sheaf (he.pull _) hr L.isLine q (surjective_q _ _) i
      (fun _ x => Grass.injective_ι x) (fun _ x => Grass.exact_ι_q x) (hf.base sq)
  · exact (overall_sq hB sq').trans (hom_formula split dt a b R hr L)

end PB
end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG

open Space QC Grass Op

namespace PB

variable {k : Type} [Field k] {X Y : Space k} {E : QC X}

private lemma empty (he : E.HasRank 0) (g : Y ⟶ ProjB E) (y : Y.Pt) : False := by
  cases y with
  | point B y t =>
    let x := g.app y
    have h₀ := he x.base
    have h₁ := (hasRank_K 1 he x).of_exact (hasRank_Q _ _ x)
      (i := ((Grass.ι E 1).appL x)) (q := ((Grass.q E 1).appL x))
      (Grass.exact_ι_q x) (Grass.injective_ι x) (Grass.surjective_q_app x)
    exact absurd ((h₀.rank t).symm.trans (h₁.rank t)) (by decide)

variable [ChowBM k] [Biv (Space k)] [CycleAPI k]

lemma empty_ch (he : E.HasRank 0) [Good Y] (g : Y ⟶ ProjB E) (x : CH Y) : x = 0 := by
  induction x using ch_induction with
  | zero => rfl
  | add | smul => simp [*]
  | cl y => exact (empty he g y).elim

lemma empty_op (he : E.HasRank 0) (a : A (ProjB E)) : a = 0 := by
  apply A.ext
  intro T _ u x
  rw [empty_ch he u x, map_zero, map_zero]

open CycleAPI in
lemma neg_zero (d : ℤ) (hd : d < 0) (a : A X) (ha : a.HasDegree d) : a = 0 := by
  apply A.ext
  intro T _ u x
  rw [map_zero, LinearMap.zero_apply]
  induction x using ch_induction with
  | zero => rw [map_zero]
  | add | smul => simp [*]
  | cl t =>
    have h := ha.cap (locus.incl _ ≫ u) (germ_grade t)
    rw [locus.grade_eq_bot isClosed_closure] at h
    · rw [cl, A.cap_push (locus.proper isClosed_closure),
        Submodule.mem_bot _ |>.mp h, map_zero]
    · intro y hy
      have := iDim_le (dim_finite T) (pt_le_iff.mpr hy)
      omega

variable [Orientation k] [GrassChowAPI k]

lemma empty_law (he : E.HasRank 0) :
    ProjLaw (flatOp (Grass.π E 1)) (hyperplane E) 0 := by
  refine ⟨grass_proper he.isBundle _, ?_⟩
  intro T U _ _ u v p s
  exact ⟨⟨fun h => by omega⟩, fun x => ⟨0, by rw [empty_ch he v x]; simp⟩⟩

lemma projChowAPI [FlatAPI k] [EulerAPI k] [ChernAPI k]
    (so : SurjOpen k) (ft : FlatTotal k)
    (split : Split k) (dt : DualTensor k) :
    ProjChowAPI k where
  projLaw {X} {E} {r} he := by
    cases r with
    | zero => exact empty_law he
    | succ _ => exact law so ft split dt he neg_zero
  proj_relation {X} {E} {r} he := by
    cases r with
    | zero => exact empty_op he _
    | succ _ => exact relation he

end PB
end OAI.NumberTheory.Langlands.AG
