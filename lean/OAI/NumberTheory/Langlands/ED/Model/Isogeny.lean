module

public import OAI.NumberTheory.Langlands.ED.Model.Degree
public import OAI.NumberTheory.Langlands.ED.CurveLaw
import OAI.NumberTheory.Langlands.ED.Model.Unramified
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.MorphismsClosedPts
import OAI.NumberTheory.Langlands.AG.Geom

/-! # Nonzero endomorphisms from Gaussian integers -/

namespace OAI.NumberTheory.Langlands.ED.Model

open _root_.CategoryTheory AG Space QC Line

attribute [local instance] curve

variable [Basic] [GroupReady]

noncomputable abbrev m (z : GaussianInt) : C ⟶ C := eMul z

lemma proper_m (z : GaussianInt) : Proper (m z) :=
  Proper.of_comp Basic.proper Basic.proper.separated

variable [SectionCartierAPI K0] {z : GaussianInt} (hz : z ≠ 0)

lemma pullL (z : GaussianInt) : Pic.pull (m z) L.cls = z.norm • L.cls := by
  obtain ⟨r⟩ := exists_root
  let := r.orig
  have := r.squareLaw
  rw [r.cls, map_add, smul_add]
  exact CurveSquare.gaussian z

include hz

lemma finite_ker : Set.Finite {x : C BaseAlg | z • x = 0} := by
  by_contra h
  have e := Basic.proper.separated.ext_dense_rat reduced (dense h)
    (f := m z) (g := nul C) (fun _ hx => hx)
  apply (GaussianInt.norm_pos.mpr hz).ne'
  apply nontorsion
  obtain ⟨r⟩ := exists_root
  let := r.orig
  have := r.squareLaw
  have h₀ : Pic.pull (nul C) r.M.cls = 0 := CurveSquare.zero _ (fun _ => rfl)
  rw [← pullL, e, r.cls, map_add, h₀, add_zero]

lemma infinite_image : (Set.range (fun x : C BaseAlg => z • x)).Infinite := by
  intro h
  apply Set.infinite_univ (α := C BaseAlg)
  apply Set.Finite.of_finite_fibers (fun x => z • x) (by rwa [Set.image_univ])
  rintro _ ⟨x, _, rfl⟩
  apply ((finite_ker hz).image (· + x)).subset
  rintro y ⟨_, e⟩
  exact ⟨y-x, show _ = 0 from by rw [smul_sub, sub_eq_zero]; exact e, sub_add_cancel ..⟩

lemma surj_pts : Function.Surjective (ptMap (m z)) := by
  intro p
  exact (closure_minimal (t := Set.range (ptMap (m z))) (by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨ratPt x, rfl⟩)
    ((proper_m z).universallyClosed.isClosedMap.isClosed_range))
    (dense (infinite_image hz) p)

public lemma surj_mul : Function.Surjective (fun x : C BaseAlg => z • x) := by
  intro x
  let p := (ptSpec BaseAlg).symm ⊥
  obtain ⟨q, hq⟩ := (proper_m z).finiteType.locallyFiniteType.exists_lift_geom
    (ofPoint x) p (surj_pts hz _)
  exact ⟨q.app (𝟙 _), (congrArg (·.app (𝟙 _)) hq).trans (C.map_id x)⟩

omit hz [SectionCartierAPI K0] in
lemma subset_zero (hk : ∀ x : C BaseAlg, z • x = 0 → x = 0) (r : Root) :
    (r.s.pull (m z)).zeroSet ⊆ r.s.zeroSet := by
  have c := r.s.isClosed_zeroSet r.M.bund.property
  have d : IsClosed (r.s.pull (m z)).zeroSet := by
    rw [Sec.zeroSet_pull]
    exact c.preimage (continuous_ptMap _)
  intro x hx
  by_contra hn
  obtain ⟨y, h₁, h₂⟩ := lft.exists_ratPt (d.isLocallyClosed.inter
    c.isOpen_compl.isLocallyClosed) ⟨x, hx, hn⟩
  apply h₂
  rw [ratPt, Sec.zeroSet_field] at h₁ ⊢
  exact (r.zero _).mpr (hk y ((r.zero _).mp h₁))

omit [SectionCartierAPI K0] in
lemma same_zero (hk : ∀ x : C BaseAlg, z • x = 0 → x = 0) (r : Root) :
    r.s.zeros = (r.s.pull (m z)).zeros := by
  apply ZeroTest.iff
  intro A _ x
  constructor
  · intro h
    exact (r.zero (z • x)).mpr (by rw [(r.zero x).mp h]; exact smul_zero z)
  intro h
  let p := IsLocalRing.closedPoint A
  have k : z • x = 0 := (r.zero (z • x)).mp h
  have n := GaussianInt.norm_pos.mpr hz
  apply (r.zero x).mpr
  apply rigid_local (n := z.norm.natAbs) (by omega) _ (toResidue p)
  · apply (r.zero _).mp
    rw [← Sec.zeroSet_field, point_toResidue]
    exact subset_zero hk r ((r.s.pull _).mem_zeroSet h p)
  rw [← Nat.cast_smul_eq_nsmul GaussianInt, GaussianInt.natCast_natAbs_norm,
    Zsqrtd.norm_eq_mul_conj, mul_comm, mul_smul, k, smul_zero]

public lemma torsion_mul (hu : ¬ IsUnit z) :
    ∃ x : C BaseAlg, x ≠ 0 ∧ z • x = 0 := by
  by_contra hf
  obtain ⟨r⟩ := exists_root
  obtain ⟨e, _⟩ := r.M.iso_of_zeros r.s (r.M.pull (m z)) (r.s.pull (m z)) reduced r.dense
    (same_zero hz (fun x h => by_contra fun hx => hf ⟨x, hx, h⟩) r)
  have eq : z.norm = 1 := by
    apply sub_eq_zero.mp
    apply nontorsion
    rw [sub_smul, one_smul, ← pullL, r.cls, map_add, Pic.pull_cls, ← cls_eq e, sub_self]
  apply hu
  suffices IsUnit (z * star z) from (IsUnit.mul_iff.mp this).1
  rw [← Zsqrtd.norm_eq_mul_conj, eq, Int.cast_one]
  exact isUnit_one

public lemma finite_mul [AmpleAPI] : FiniteMap (eMul z) := by
  have ha : Ample (L.pull (m z)) := by
    obtain ⟨e⟩ := (cls_eq_iff (L.pow z.norm) (L.pull (m z))).mp
      (by rw [cls_pow, ← Pic.pull_cls, pullL])
    exact (Basic.ample.pow (GaussianInt.norm_pos.mpr hz)).of_iso e
  have hr : RelAmple (m z) (L.pull (m z)) := ha.relAmple Basic.proper.separated
  have hu : RelAmple (m z) (Line.one C) := by
    obtain ⟨e⟩ := (cls_eq_iff ((L.pull (m z)).mul (L.dual.pull (m z))) (Line.one C)).mp
      (by rw [cls_mul, ← Pic.pull_cls, ← Pic.pull_cls, cls_dual, map_neg, add_neg_cancel];rfl)
    exact (hr.mul_pull _).of_iso e
  let s : (Line.one C).sheaf.Sec := (1 : (unit C).Sec)
  let i := s.away.lift (𝟙 C) (fun x => (s.away_mem_line _).mpr ⟨Frame.one _, rfl⟩)
  have : IsIso i := ⟨s.away.ι, rfl, rfl⟩
  exact (proper_m z).finiteMap ((Affine.of_isIso i).comp
    (hu.affine_away (proper_m z).universallyClosed s))

omit hz in
public lemma Root.curveLaw [AmpleAPI] (r : Root) : @CurveLaw _ r.orig :=
  letI := r.orig
  {
    toCurveSquare := r.squareLaw
    proper := Basic.proper
    ample := Ample.of_pow (n := 2) (Basic.ample.of_iso r.iso.symm) (by decide)
    sq := by
      change Sec.ofHom (r.s.tensor r.s).hom =
        (Sec.ofHom r.s.hom).tensor (Sec.ofHom r.s.hom)
      rw [Sec.ofHom_hom, Sec.ofHom_hom]
    theta_zero A x := by
      change r.s.hom.app x 1 = 0 ↔ _
      rw [Sec.hom_app, one_smul]
      exact r.zero _
    basefree A x e := by
      change IsCoprime (e.coeff ((r.s.tensor r.s).hom.app x 1))
        (e.coeff ((xs.map r.iso.inv).hom.app x 1))
      have h : ts.map r.iso.inv = r.s.tensor r.s := by
        rw [← r.law, ← Sec.map_comp, r.iso.hom_inv_id, Sec.map_id]
      erw [← h, Sec.hom_app, one_smul, Sec.hom_app, one_smul]
      exact (Rep.coprime ⟨e.transport r.iso, rfl, rfl, rfl⟩).symm
    finite := fun n => (r.degree n).1
    dim := fun n => (r.degree n).2
    constants := fun s => by
      obtain ⟨a, rfl⟩ := constants s
      exact ⟨a, (Algebra.smul_def a _ |>.trans (mul_one _)).symm⟩
    reduced := reduced
    dense := fun _ h => Model.dense h
    finite_mul := fun _ h => finite_mul h
    surj_mul := fun _ h => surj_mul h
    torsion_mul := fun _ h => torsion_mul h }

end OAI.NumberTheory.Langlands.ED.Model
