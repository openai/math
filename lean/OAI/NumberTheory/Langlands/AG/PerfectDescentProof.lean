module

public import OAI.NumberTheory.Langlands.AG.PerfectAmpleAPI.PerfectDescent
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.AffineLimitAPI
public import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.AG.QC.Line
import OAI.NumberTheory.Langlands.AG.PerfectionStage
import OAI.NumberTheory.Langlands.AG.Separated
public import OAI.NumberTheory.Langlands.AG.AffineLocus
import OAI.NumberTheory.Langlands.AG.PerfectionPoint

/-!
# Proof of descent of lines and ampleness through perfection

The perfection of a qcqs scheme is an affine limit. We descend the line, resp.
cut by a section of a positive power, to some root stage. Then descend through
the finite root tower, at each step taking p-th power.

* `power_step`: base-change the line along Frobenius. Upon pulling back by
  root projection this is absolute Frobenius pullback, i.e. p-th power.
* `cut_step`: if a pulled-back line admits a section, then so does the p-th
  power downstairs: the pullback is the inverse-Frobenius base-change of
  that p-th power; the section descends along this base-change, preserving
  its nonvanishing locus.
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open QC Space

namespace PerfectAmpleProof

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable {X : Space k}

lemma power_step (L : Line (X.baseChange (rootTwist p))) :
    ∃ M : Line X, (M.pull (X.rootProjHom p)).cls = (L.pow p).cls := by
  let P (σ : k →+* k) (h : ∀ a, rootTwist p a ^ p = σ a) :=
    ∃ M : Line (X.baseChange σ),
      (M.pull (X.twistedFrob p (rootTwist p) σ h)).cls = (L.pow p).cls
  have H : (pfrob k p).comp (rootTwist p) = .id k :=
    RingHom.ext (pfrobEquiv k p).apply_symm_apply
  suffices ∀ h, P ((pfrob k p).comp (rootTwist p)) h by
    rw [H] at this
    exact this (fun a ↦ DFunLike.congr_fun H a)
  intro h
  let M : Line ((X.baseChange (rootTwist p)).baseChange (pfrob k p)) :=
    ⟨(QC.baseChange _).obj L.sheaf, fun A x ↦ L.isLine (A := restrictAlg (pfrob k p) A) x⟩
  exact ⟨M, (Line.cls_eq_iff _ _).mpr ⟨L.frobPowerIso p⟩⟩

lemma power_ind (n : ℕ) (L : Line (X.rootStage p n)) :
    ∃ M : Line X, (M.pull (perfection.proj p X)).cls =
      (p : ℤ)^n • Pic.pull (perfection.π p X n) L.cls := by
  induction n with
  | zero => exact ⟨L, by rw [pow_zero, one_smul]; rfl⟩
  | succ n ih =>
    obtain ⟨N, hN⟩ := power_step (X := X.rootStage p n) p L
    obtain ⟨M, hM⟩ := ih N
    change Pic.pull (X.rootStep p n) N.cls = (L.pow p).cls at hN
    exact ⟨M, by rw [hM, ← perfection.π_step, Pic.pull_comp, hN, Line.cls_pow, map_zsmul,
      pow_succ, mul_smul]⟩

section
variable [AffineLimitLaw] [TargetLocal (k := k) Affine]

lemma power [QcqsScheme X] (L : Line (X.perfection p)) :
    ∃ n : ℕ, ∃ M : Line X, (M.pull (perfection.proj p X)).cls = (L.pow (p^n)).cls := by
  obtain ⟨n, F, hF, e⟩ :=
    (AffineLimitLaw.properties (perfection.isAffineLimit p X)).lift_bundle_rank L.isLine
  let N : Line (X.rootStage p n) := ⟨F, hF⟩
  have e' : Pic.pull (perfection.π p X n) N.cls = L.cls :=
    (Line.cls_eq_iff (N.pull _) L).mpr e
  obtain ⟨M, hM⟩ := power_ind p n N
  exact ⟨n, M, by rw [hM, e', Line.cls_pow]⟩

end

lemma cut_step (ξ : Pic X) {U} (h : (Pic.pull (X.rootProjHom p) ξ).PCut U) :
    ∃ V, ξ.PCut V ∧ ptMap (X.rootProjHom p) ⁻¹' V = U := by
  obtain ⟨n, hn, h⟩ := h
  let L := (n • ξ).rep
  have hL : L.cls = n • ξ := Pic.cls_rep _
  let B := QC.baseChange (X := X) (rootTwist p)
  let M := L.pow p
  let N : Line (X.baseChange (rootTwist p)) :=
    ⟨B.obj M.sheaf, fun A x ↦ M.isLine (A := rootAlg p A) x⟩
  have hN : N.cls = Pic.pull (X.rootProjHom p) L.cls := by
    symm
    apply (Line.cls_eq_iff (L.pull _) N).mpr
    change Nonempty ((pull _).obj _ ≅ _)
    rw [← frobPull_baseChange]
    exact ⟨B.mapIso (L.frobPowerIso p)⟩
  rw [← map_zsmul, ← hL, ← hN] at h
  obtain ⟨s, rfl⟩ := Pic.cut_cls.mp h
  obtain ⟨t, ht⟩ := B.map_surjective (show B.obj (unit X) ⟶ B.obj M.sheaf from s.hom)
  refine ⟨_, ⟨_, mul_pos (Int.natCast_pos.mpr (Fact.out (p := p.Prime)).pos) hn,
    M, Sec.ofHom t, by rw [mul_smul, ← hL, ← Line.cls_pow], rfl⟩, ?_⟩
  rw [← Sec.ofHom_hom s, (show s.hom = B.map t from ht.symm)]
  ext a
  cases a with
  | point A x q =>
    have e : point ((X.rootProjHom p).app x) q =
        point (X := X) (A := rootAlg p A) x q := by
      erw [show (X.rootProjHom p).app x = X.map (rootProj p A) x from rfl,
        point_map, primeMap_rootProj]
    erw [Set.mem_preimage, ptMap_point, e, Sec.point_mem_nonvanishing _ M.isLine.isBundle,
      Sec.point_mem_nonvanishing _ N.isLine.isBundle]
    rfl

lemma cut_ind (ξ : Pic X) (n : ℕ) {U}
    (h : (Pic.pull (X.rootMap p (n.zero_le)) ξ).PCut U) :
    ∃ V, ξ.PCut V ∧ ptMap (X.rootMap p (n.zero_le)) ⁻¹' V = U := by
  induction n with
  | zero =>
    rw [rootMap_refl] at h ⊢
    erw [Pic.pull_id] at h
    exact ⟨U, h, by ext; rw [Set.mem_preimage, ptMap_id]⟩
  | succ n ih =>
    rw [rootMap_step _ _ n.zero_le] at h ⊢
    erw [Pic.pull_comp] at h
    obtain ⟨W, hW, rfl⟩ := cut_step p _ h
    obtain ⟨V, hV, rfl⟩ := ih hW
    exact ⟨V, hV, by ext; erw [Set.mem_preimage, ptMap_comp]; rfl⟩

lemma locus_res {Y Z : Space k} {a : Y ⟶ X} {b : Z ⟶ X}
    (g : Z ⟶ Y) (e : g ≫ a = b) (L : Line X) (s : ((pull a).obj L.sheaf).Sec)
    {V} (h : ptMap a ⁻¹' V = s.nonvanishing) :
    ptMap b ⁻¹' V = (s.res g e).nonvanishing := by
  subst b
  change _ = (s.pull g).nonvanishing
  rw [s.nonvanishing_pull (L.isLine.isBundle.pull a), ← h]
  ext
  rw [Set.mem_preimage, ptMap_comp]
  rfl

variable [TargetLocal (k := k) Affine] [AffineLimitLaw] [QcqsScheme X]

lemma cut (ξ : Pic X) {U} (h : (Pic.pull (perfection.proj p X) ξ).PCut U) :
    ∃ V, ξ.PCut V ∧ ptMap (perfection.proj p X) ⁻¹' V = U := by
  obtain ⟨n, hn, h⟩ := h
  let L := (n • ξ).rep
  have hL : L.cls = n • ξ := Pic.cls_rep _
  rw [← map_zsmul, ← hL] at h
  obtain ⟨s, rfl⟩ := h.exists_of_eq (L := L.pull _) rfl
  obtain ⟨j, a, t, rfl⟩ := (AffineLimitLaw.properties (perfection.isAffineLimit p X)).lift_sec
    (i := 0) (M := L.sheaf) s
  have ht : (Pic.pull (Y := X) (X.rootMap p a) ξ).PCut t.nonvanishing := by
    refine ⟨n, hn, ?_⟩
    rw [← map_zsmul, ← hL]
    exact ⟨L.pull _, t, rfl, rfl⟩
  obtain ⟨V, hV, hv⟩ := cut_ind p ξ j ht
  exact ⟨V, hV, locus_res _ _ L t hv⟩

variable [AmpleAPI]

lemma ample (L : Line X) : Ample (L.pull (perfection.proj p X)) ↔ Ample L := by
  refine ⟨fun ha ↦ ⟨inferInstance, inferInstance, fun x ↦ ?_⟩, fun h ↦
    h.pull_affine ((AffineLimitLaw.properties (perfection.isAffineLimit p X)).affine 0)⟩
  have hg := (PerfectEquiv.proj p X).isHomeomorph
  obtain ⟨y, rfl⟩ := hg.surjective x
  obtain ⟨c, hc⟩ := Chart.cover (ptMap (perfection.proj p X) y)
  obtain ⟨n, s, hn, hy, hs, -⟩ := ha.basis
    ((AffineLocus.chart c).isOpen.preimage hg.continuous) (Set.mem_preimage.mpr hc)
  obtain ⟨V, hV, hv⟩ := cut p L.cls (U := s.nonvanishing) (Pic.pCut_cls.mpr ⟨n, s, hn, rfl⟩)
  rw [← hv] at hs hy
  obtain ⟨m, t, hm, rfl⟩ := Pic.pCut_cls.mp hV
  exact ⟨m, t, hm, hy, (hV.affine_of_subset (AffineLocus.chart c)
    ((Set.preimage_subset_preimage_iff (fun _ _ ↦ hg.surjective _)).mp hs)).affine⟩

lemma qp (hf : FiniteType (toPt X)) (L : Line (X.perfection p)) (ha : Ample L) : QP X := by
  obtain ⟨n, M, e⟩ := power p L
  obtain ⟨i⟩ := (Line.cls_eq_iff _ _).mp e.symm
  have hp := Int.natCast_pos.mpr (Fact.out (p := p.Prime)).pos
  have hM := (ample p M).mp ((ha.pow (pow_pos hp n)).of_iso i)
  exact QuasiProjMap.qp ⟨hf, M, hM.relAmple QcSepScheme.separated⟩

end PerfectAmpleProof

open PerfectAmpleProof

public theorem provePerfectAmpleAPI [AffineLimitLaw] [AmpleAPI]
    [_locality : ∀ (k : Type) [CommRing k], TargetLocal (k := k) Affine] :
    PerfectAmpleAPI where
  power p _ _ _ _ _ L := power p L
  ample p _ _ _ _ _ L := ample p L
  qp p _ _ _ _ _ hf := qp p hf

public theorem pCut_of_perfection {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime]
    [ZeroCast k p] [PerfectRing k p] {X : Space k} [QcqsScheme X]
    [TargetLocal (k := k) Affine] [AffineLimitLaw] (ξ : Pic X) {U}
    (h : (Pic.pull (perfection.proj p X) ξ).PCut (ptMap (perfection.proj p X) ⁻¹' U)) :
    ξ.PCut U := by
  obtain ⟨V, hV, e⟩ := cut p ξ h
  rwa [← (PerfectEquiv.proj p X).isHomeomorph.surjective.preimage_injective e]

end OAI.NumberTheory.Langlands.AG
