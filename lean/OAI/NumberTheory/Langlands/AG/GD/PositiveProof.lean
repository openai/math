module

public import OAI.NumberTheory.Langlands.AG.GD.PositiveAmpleAPI.PositiveAPI
public import OAI.NumberTheory.Langlands.AG.BigCriterion.Big
public import OAI.NumberTheory.Langlands.AG.PerfectDescentProof
import OAI.NumberTheory.Langlands.AG.QcqsMap
import OAI.NumberTheory.Langlands.AG.G.Dev.Lens
import OAI.NumberTheory.Langlands.AG.FTSepTools
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.RedCore
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.LinearAlgebra.Langlands.PointedCone.IntegralCone
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Positive implies ample on perfect projectives

For a perfection, descend a power to the model scheme and apply
the bigness criterion there. On perfected reduced closures of
points, bills give the bipolar condition for bigness; adding
an ample class produces actual positive-power cuts by algebraic
separation. We afford the ample error by budgeting twice that
class using positivity on the original perfection. Then descend
the cuts through perfection.
-/

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.GD.PositiveProof

open LinearAlgebra.Langlands

open Space QC Filter

variable {k : Type} [Field k] {X Y Z : Space k}

-- The underlying Picard-group cone (compare TilePositive;
-- this variant doesn't require transporting equivariance data).
def cuts (z : Z.Pt) : AddSubmonoid (Pic Z) where
  carrier := {b | ∃ U, b.Cut U ∧ z ∈ U}
  zero_mem' := (Pic.free_zero z)
  add_mem' := by
    rintro _ _ ⟨_, hu, zu⟩ ⟨_, hv, zv⟩
    exact ⟨_, hu.add hv, zu, zv⟩

def cone (z : Z.Pt) : PointedCone ℝ (RealCoeff (Pic Z)) :=
  PointedCone.hull ℝ (RealCoeff.of '' cuts z)

lemma cone_mem {z : Z.Pt} {b : Pic Z} (h : b ∈ cuts z) : RealCoeff.of b ∈ cone z :=
  (PointedCone.one_tmul_mem_hull (cuts z) b).mpr ⟨1, one_pos, by rwa [one_smul]⟩

lemma ample_interior [AmpleAPI] {A : Line Z} (hA : Ample A) (z : Z.Pt) :
    RealCoeff.of A.cls ∈ (cone z).algInterior := by
  apply PointedCone.mem_algInterior_of_integral
  intro b
  induction b with
  | cls B =>
    obtain ⟨n, hn, hg⟩ := ((eventually_gt_atTop 0).and
      (hA.eventually_generated B.isLine.isBundle.isFinite)).exists
    refine ⟨n, by exact_mod_cast hn, ?_⟩
    change _ + RealCoeff.of B.cls ∈ cone z
    rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_add, add_comm, ← A.cls_pow, ← B.cls_mul]
    exact cone_mem (Pic.free_cls.mpr hg z)

lemma cut [AmpleAPI] {G : GD X} (f : Z ⟶ X)
    (hred : Reduced Z) {z : Z.Pt} (hz : ∀ w, z ≤ w)
    {w : EPic G} (hw : RealCoeff.of w ∈ G.weak)
    {A : Line Z} (hA : Ample A) :
    ∃ U, Pic.PCut (A.cls + Pic.pull f (EPic.forget G w)) U ∧ z ∈ U := by
  have dual : ∀ ℓ : RealCoeff (Pic Z) →ₗ[ℝ] ℝ,
      (∀ y ∈ cone z, 0 ≤ ℓ y) → 0 ≤ ℓ (RealCoeff.of (Pic.pull f (EPic.forget G w))) := by
    intro ℓ hℓ
    let F := fromDiscrete G f
    let b : G.Bill := {
      src := Z
      groupoid := discrete Z
      f := f
      map := F
      reduced := hred
      generic := z
      principal := fun _ hs _ hx ↦ Set.eq_univ_of_forall fun y ↦
        (show Specializes z y from hz y).mem_closed hs hx
      charge := ℓ.comp (RealCoeff.map (EPic.forget _))
      nonneg L s _ hx := by
        change 0 ≤ ℓ (RealCoeff.map _ (RealCoeff.of L.cls))
        rw [RealCoeff.map_of, EPic.forget_cls]
        exact hℓ _ (cone_mem ⟨_, Pic.cut_cls.mpr ⟨s, rfl⟩, hx⟩) }
    have e : linePull F (RealCoeff.of w) = RealCoeff.of (EPic.pull F w) := linePull_tmul ..
    rw [← EPic.forget_pull F, ← RealCoeff.map_of, ← e]
    exact hw b
  have mem := PointedCone.mem_of_mem_algInterior
    (PointedCone.add_dualDual_mem_algInterior (ample_interior hA z) dual)
  rw [← map_add] at mem
  obtain ⟨n, hn, U, hu, hz⟩ := (PointedCone.one_tmul_mem_hull (cuts z) _).mp mem
  exact ⟨U, ⟨n, by exact_mod_cast hn, by rwa [natCast_zsmul]⟩, hz⟩

-- Trivial action as in ../../LatticeModifications/Wall/Shape/AuxWindow.
lemma same {R} {x y : X R} {a} (h : (discrete X).Edge a x y) : x = y :=
  h.1.symm.trans h.2

lemma onto : Function.Surjective (EPic.forget (discrete X)) := by
  intro b
  induction b with
  | cls B =>
    let transport {R} {x y : X R} (e : x = y) :
        B.sheaf.obj x →ₗ[R] B.sheaf.obj y := e ▸ LinearMap.id
    let S : EQC (discrete X) := {
      val := B.sheaf
      act h := transport (same h)
      act_bij h := by cases same h; exact Function.bijective_id
      act_act h g _ _ _ := by cases same h; cases same g; rfl
      map_act _ h g _ _ _ _ := by cases same h; cases same g; rfl }
    exact ⟨EPic.of S B.isLine, rfl⟩

lemma budget {w : EPic (discrete X)} (hw : RealCoeff.of w ∈ (discrete X).positive)
    (b : Pic X) :
    ∃ (n : ℤ) (v : EPic (discrete X)), 0 < n ∧ RealCoeff.of v ∈ (discrete X).weak ∧
      EPic.forget _ v = n • EPic.forget _ w + b := by
  obtain ⟨b, rfl⟩ := onto b
  obtain ⟨r, hr, h⟩ := PointedCone.mem_algInterior.mp hw (RealCoeff.of b)
  obtain ⟨n, hn⟩ := exists_int_gt r
  refine ⟨n, n • w + b, by exact_mod_cast hr.trans hn, ?_, by rw [map_add, map_zsmul]⟩
  rw [map_add, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
  exact PointedCone.absorb_larger (positive_weak hw) h hn.le

section
variable [PerfectAmpleAPI] [AmpleAPI] [AffineLimitLaw] [TargetLocal (k := k) Affine]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

lemma cut_down [FTSep Z] {G : GD X} (f : Z.perfection p ⟶ X)
    {z : Z.Pt} (hz : ∀ y, z ≤ y)
    {w : EPic G} (hw : RealCoeff.of w ∈ G.weak)
    {A : Line Z} (hA : Ample A) (ξ : Pic Z)
    (e : Pic.pull (perfection.proj p Z) ξ = Pic.pull f (EPic.forget G w)) :
    ∃ U, Pic.PCut (A.cls + ξ) U ∧ z ∈ U := by
  have proj := (PerfectEquiv.proj p Z).isHomeomorph
  obtain ⟨z, rfl⟩ := proj.surjective z
  obtain ⟨V, hV, hv⟩ := cut f (PerfectLocal.reduced p) (z := z)
    (fun _ ↦ proj.isInducing.specializes_iff.mp (hz _))
    hw ((PerfectAmpleAPI.ample p _).mpr hA)
  refine ⟨ptMap (perfection.proj p Z) '' V, pCut_of_perfection p _ ?_, ⟨_, hv, rfl⟩⟩
  rwa [map_add, e, Pic.pull_cls, Set.preimage_image_eq _ proj.injective]

lemma big [FTSep Y] (e : X ≅ Y.perfection p)
    {w : EPic (discrete X)} (hw : RealCoeff.of w ∈ (discrete X).positive)
    {N A : Line Y} (hA : Ample A)
    (hN : Pic.pull (e.hom ≫ perfection.proj p Y) N.cls = EPic.forget _ w) :
    BigCriterion.Big N A := by
  obtain ⟨n, v, hn, hv, ev⟩ := budget hw
    (Pic.pull (e.hom ≫ perfection.proj p Y) (-A.cls - A.cls))
  let ξ := n • N.cls + (-A.cls - A.cls)
  have eq : EPic.forget _ v = Pic.pull (e.hom ≫ perfection.proj p Y) ξ := by
    rw [ev, ← hN, ← map_zsmul, ← map_add]
  intro x z ez
  let i := (redPt x).ι
  have hi : ClosedImm i := G.Dev.red_closed x
  have := hi.ftSep
  obtain ⟨z', ez', hz⟩ := G.Dev.red_gen x
  obtain rfl : z' = z := hi.pt.injective (ez'.trans ez.symm)
  obtain ⟨U, ⟨m, hm, hu⟩, hzU⟩ :=
    cut_down p (i.perfection p ≫ e.inv) hz hv (hA.pull_affine hi.affine) (Pic.pull i ξ)
      (by rw [eq, ← Pic.pull_comp, ← Pic.pull_comp, Category.assoc,
        Iso.inv_hom_id_assoc, Space.Hom.perfection_proj])
  refine ⟨m * n, m, mul_pos hm hn, hm, U, ?_, hzU⟩
  have ha : n • N.cls - A.cls = A.cls + ξ := by unfold ξ; abel
  rw [mul_smul, ← smul_sub, ha, map_zsmul, map_add, Pic.pull_cls]
  exact hu

variable [HigherAPI] [SerreAPI] [GLengthAPI k] [GBasic k]

lemma ample [QP Y] (e : X ≅ Y.perfection p)
    (hc : UniversallyClosed (toPt X))
    (L : ELine (discrete X)) (hL : EPicR.cls L ∈ (discrete X).positive) :
    Ample L.val := by
  let f := e.hom ≫ perfection.proj p Y
  have prop : Proper (toPt Y) := by
    refine ⟨FTSep.finiteType _, QcSepScheme.sep _, ?_⟩
    apply UniversallyClosed.of_surjective (f := f)
    · rwa [Subsingleton.elim (f ≫ toPt Y) (toPt X)]
    · intro y
      obtain ⟨z, rfl⟩ := (PerfectEquiv.proj p Y).isHomeomorph.surjective y
      exact ⟨ptMap e.inv z, by rw [← ptMap_comp]; simp [f]⟩
  obtain ⟨A, hA⟩ := QP.exists_ample Y
  obtain ⟨m, N, hN⟩ := PerfectAmpleAPI.power p (L.val.pull e.inv)
  have h : Pic.pull f N.cls = (p ^ m : ℤ) • L.val.cls := by
    rw [Pic.pull_comp, Pic.pull_cls, hN, Line.cls_pow, map_zsmul, ← Pic.pull_cls,
      ← Pic.pull_comp, Iso.hom_inv_id, Pic.pull_id]
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hm : 0 < (p ^ m : ℤ) := pow_pos (by exact_mod_cast hp) _
  have pos : RealCoeff.of ((p ^ m : ℤ) • L.cls) ∈ (discrete X).positive := by
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    exact ConvexCone.smul_mem _ (by exact_mod_cast hm) hL
  have amp := BigCriterion.ample prop hA (big p e pos hA (N := N) (by rw [h, map_zsmul]; rfl))
  rw [← Pic.isAmple_cls, ← Pic.isAmple_pos_iff hm, ← h, Pic.pull_comp,
    Pic.pull_cls, Pic.pull_cls, Pic.isAmple_cls]
  exact ((PerfectAmpleAPI.ample p N).mpr amp).pull_affine (.of_isIso _)

end

public theorem reduce [PerfectAmpleAPI] [AmpleAPI] [AffineLimitLaw]
    [_loc : ∀ (k : Type) [Field k], TargetLocal (k := k) Affine]
    [HigherAPI] [SerreAPI]
    [_len : ∀ (k : Type) [Field k], GLengthAPI k]
    [_basic : ∀ (k : Type) [Field k], GBasic k] :
    PositiveAmpleAPI where
  ample hq hc L hL := by
    obtain ⟨p, hp, cp, pf, Y, qp, ⟨e⟩⟩ := hq
    exact ample p e hc L hL

end OAI.NumberTheory.Langlands.AG.GD.PositiveProof
