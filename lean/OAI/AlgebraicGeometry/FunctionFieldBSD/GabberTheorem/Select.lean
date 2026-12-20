module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafUnit
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleAvoid
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension

/-!
# Choosing frames at finite sets

For a neutral bundle and an ample line, we can frame some twist
over any finite set by global sections. Extend frames one at a time,
using scalar sections separating closed points; the invertibility
locus is open by determinant.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry Scheme TB Matrix
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
variable {X : Scheme.{0}}
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

open CategoryTheory OAI.NumberTheory.Transcendence Filter Topology

lemma unitOpen {T : X.TL} (h : T.curv = 1) {a : X.R0} (ha : T.Reg a) :
    ∃ U : X.Opens, ∀ p : X.GeomPt, p.center ∈ U ↔ IsUnit (p.r0 a) := by
  obtain ⟨L,u,e⟩ := TL.curv_eq_one_iff.mp h
  have r := (reg_prTL u).mul ha
  rw [e,div_mul_cancel] at r
  obtain ⟨v,hv,eq⟩ := reg_tl.mp r
  refine ⟨X.unitOpen v,fun p => ?_⟩
  rw [hv.mem_unitOpen, ← isUnit_map_iff p.ofOs, ← eval_rawR0,
    eq,map_mul]
  exact ⟨fun h => isUnit_of_dvd_unit (dvd_mul_left ..) h, fun h => (u.isUnit.map _).mul h⟩

lemma frameLocus {A : X.TB i} (h : A.Neutral) {F} (f : (1 : X.TB i).Hom A F) :
    ∃ U : X.Opens, ∀ p : X.GeomPt, p.center ∈ U ↔ (F.map p.r0).IsEquiv := by
  have d := f.det
  rw [TB.det_one,div_one] at d
  simp only [isEquiv_square, isUnit_iff_isUnit_det, rmap_det]
  exact unitOpen h.curv_det d

variable [CompactSpace X] [QuasiSeparatedSpace X] {A : X.TB i} {L : X.Line}

lemma local_select (h : A.Neutral) (p : X.GeomPt) :
    ∃ V : X.Opens, p.center ∈ V ∧
      ∀ (L : X.Line) {s}, L.Reg s → p.center ∈ X.unitOpen s → X.unitOpen s ≤ V →
      ∀ᶠ n : ℕ in atTop, ∃ F, (1 : X.TB i).Hom (A.twist (L^n)) F ∧
        (F.map p.r0).IsEquiv := by
  obtain ⟨m,hm,e⟩ := h.bc.exists_regular_basis h.vb p.center
  obtain ⟨V,le,op,hp⟩ := mem_nhds_iff.mp (eventually_all.mpr (fun j => (hm j).eventually))
  refine ⟨⟨V,op⟩,hp,fun L s hs ps sub => ?_⟩
  filter_upwards [eventually_all.mpr (fun j =>
    h.vb.qc.eventually_extend hs (m := m j) (fun _ hy => le (sub hy) j))] with n hn
  choose w hw eq using hn
  refine ⟨A.coords.cols w, hom_from_one_col.mpr (fun j => ?_), ?_⟩
  · rw [← regOn_univ]
    exact (h.rep.twist (L^n)).regOn_iff.mpr (hw j)
  · have v : IsUnit (p.ofOs (s p.center ^ n)) :=
      ((Scheme.isUnit_of_mem_unitOpen ps).pow _).map _
    convert! (e.map p.r0).smul v using 1
    ext a b
    simp [Coord.cols, Coord.eval_raw_apply,eq _ _ ps,LinearMap.map_smulₛₗ]

open IsLocalRing

omit [CompactSpace X] [QuasiSeparatedSpace X] in
lemma selector_sum {ι : Type} [Fintype ι] {f : ι → Matrix i i X.R0} {s : ι → X.R0}
    (p : X.GeomPt) (j : ι) (hf : ((f j).map p.r0).IsEquiv)
    (hs : ∀ k, IsUnit (p.r0 (s k)) ↔ j=k) :
    ((∑ k, s k • f k).map p.r0).IsEquiv := by
  rw [isEquiv_square,isUnit_iff_isUnit_det, ←isUnit_map_iff (IsLocalRing.residue p.O), ← rmap_det]
  change IsUnit (Matrix.det ((IsLocalRing.residue p.O).mapMatrix (p.r0.mapMatrix _)))
  rw [map_sum,map_sum,Finset.sum_eq_single j]
  · change IsUnit (Matrix.det (((s j • f j).map _).map _))
    rw [rmap_smul]
    exact ((hf.smul ((hs j).mpr rfl)).map _).det
  · intro k _ ne
    change (((s k • f k).map _).map _) = _
    rw [rmap_smul,rmap_smul, (residue_eq_zero_iff _).mpr (mt (hs k).mp (Ne.symm ne)),zero_smul]
  · simp

lemma select (h : A.Neutral) (l : L.IsAmple) {S : Set X} (hf : S.Finite) :
    ∃ (m : ℕ) (F : Matrix i i X.R0) (U : X.Opens), S ⊆ U ∧
      (1 : X.TB i).Hom (A.twist (L^m)) F ∧
      ∀ p : X.GeomPt, p.center ∈ U → (F.map p.r0).IsEquiv := by
  choose y sp cl using fun x : X =>
    isClosed_closure.exists_closed_singleton (Set.singleton_nonempty x).closure
  let T := y '' S
  have ft : T.Finite := hf.image _
  have closed {W : Set X} (w : W ⊆ T) : IsClosed W := by
    rw [← Set.biUnion_of_singleton W]
    refine (ft.subset w).isClosed_biUnion fun z hz => ?_
    obtain ⟨x,_,rfl⟩ := w hz
    exact cl x
  let := ft.fintype
  choose p hp using fun x : T => OverPoint.center_surjective (x : X)
  choose V pv base using fun x => local_select h (p x)
  let D (x : T) : X.Opens := ⟨V x \ (T \ {x.val}), (V x).isOpen.sdiff
    (closed Set.sdiff_subset)⟩
  have sub (x : T) : {(p x).center} ⊆ (D x : Set X) :=
    Set.singleton_subset_iff.mpr ⟨pv x,fun g => g.2 (hp x)⟩
  obtain ⟨d,t⟩ := (eventually_all.mpr fun x => l.eventually_avoid
    (Set.finite_singleton _) (sub x)).exists
  choose s rs _ inc le using t
  obtain ⟨n,t'⟩ := (eventually_all.mpr fun x => base x _ (rs x) (inc x rfl)
    (fun _ hz => (le x hz).1)).exists
  choose f hf e using t'
  let F := ∑ x, X.rawR0 (s x) • f x
  have hom : (1 : X.TB i).Hom (A.twist (L^(d*n+d))) F := by
    rw [pow_add,pow_mul,← twist_twist]
    exact Finset.sum_induction _ _ (fun _ _ => Hom.add) (hom_zero ..)
      (fun x _ => (hf x).smul_twist (rs x))
  obtain ⟨U,loc⟩ := frameLocus (h.twist _) hom
  have cov (x : T) : (x : X) ∈ U := by
    rw [← hp x, loc]
    refine selector_sum _ x (e x) fun j => ?_
    rw [eval_rawR0,isUnit_map_iff, ← (rs j).mem_unitOpen]
    refine ⟨fun m => ?_, by rintro rfl; exact inc _ rfl⟩
    rw [hp] at m
    exact Subtype.ext (by_contra fun ne => (le _ m).2 ⟨x.property,ne⟩)
  exact ⟨_,F,U,(fun x hx => (specializes_iff_mem_closure.mpr (sp x)).mem_open
    U.isOpen (cov ⟨_,x,hx,rfl⟩)),hom,fun p => (loc p).mp⟩

omit [CompactSpace X] [QuasiSeparatedSpace X] in
lemma select_affine [X.IsQuasiAffine] (h : A.Neutral) {S : Set X} (hf : S.Finite) :
    ∃ (F : Matrix i i X.R0) (U : X.Opens), S ⊆ U ∧ (1 : X.TB i).Hom A F ∧
      ∀ p : X.GeomPt, p.center ∈ U → (F.map p.r0).IsEquiv := by
  obtain ⟨m,r⟩ := select h LineBundle.isAmple_one hf
  rwa [one_pow,twist_one] at r

def OverEquiv (F : Matrix i i X.R0) (U : Set X) :=
  ∀ {Y : Scheme.{0}} (f : Y ⟶ X), Set.range f ⊆ U → (F.map f.r0).IsEquiv

omit [CompactSpace X] [QuasiSeparatedSpace X] [DecidableEq i] in
lemma overEquiv {F : Matrix i i X.R0} {U : Set X}
    (ok : ∀ p : X.GeomPt, p.center ∈ U → (F.map p.r0).IsEquiv) : OverEquiv F U :=
  fun f e => R0.isEquiv_iff.mpr fun p => by
    rw [rmap_sq (eval_r0 p f)]
    exact (ok (p.push f) (e ⟨p.center,rfl⟩)).map _

lemma select_neg (h : A.Neutral) (l : L.IsAmple) {S : Set X} (hf : S.Finite) :
    ∃ (m : ℕ) (F : Matrix i i X.R0) (U : X.Opens), S ⊆ U ∧
      ((1 : X.TB i).twist (L^m)⁻¹).Hom A F ∧ OverEquiv F U := by
  obtain ⟨m,F,U,inc,hom,t⟩ := select h l hf
  refine ⟨m,F,U,inc,?_,overEquiv t⟩
  simpa only [twist_twist,mul_inv_cancel,twist_one] using hom.twist (L^m)⁻¹

omit [CompactSpace X] [QuasiSeparatedSpace X] in
lemma free_near [X.IsQuasiAffine] (h : A.Neutral) {S : Set X} (hf : S.Finite) :
    ∃ U : X.Opens, S ⊆ U ∧ (A.pull U.ι).Isomorphic (1 : U.toScheme.TB i) := by
  obtain ⟨F,U,inc,hom,t⟩ := select_affine h hf
  refine ⟨U,inc, Isomorphic.symm ⟨F.map U.ι.r0,?_,overEquiv t U.ι ?_⟩⟩
  · simpa using hom.pull U.ι
  rintro _ ⟨x,rfl⟩; exact x.property

end OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
