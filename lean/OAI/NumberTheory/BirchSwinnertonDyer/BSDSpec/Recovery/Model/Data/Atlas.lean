module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Theory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PS.Ratios
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineCharts
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# The atlas

Equivalence of

* Smooth of relative dimension g.
* Existence of the finite explicit atlas in the certificate.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data

open CategoryTheory BSD.Common AlgebraicGeometry

variable {R S F : Type} [CommRing R] [CommRing S] [Field F] {n m N : ℕ}

/-! ## Standard étale charts and relative dimension -/

lemma HasStair.standard [Algebra R S] (h : HasStair n R S) :
    Algebra.IsStandardSmoothOfRelativeDimension n R S := by
  obtain ⟨P,⟨e⟩⟩ := h
  have : Algebra.IsStandardSmoothOfRelativeDimension n R (Floor n R) := by
    apply (RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mp
    have := Sch.AffineSpace.standard_C (ι := Fin n) (R := R)
    rw [Nat.card_fin] at this
    exact this
  let T := Stair P.f P.g
  have : Algebra.IsStandardEtale (Floor n R) T :=
    .of_equiv P.equivAwayAdjoinRoot
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (Floor n R) T :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp inferInstance
  have := Algebra.IsStandardSmoothOfRelativeDimension.trans n 0 R (Floor n R) T
  rw [zero_add] at this
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv n e.symm

private lemma pick {s : Set S} (h : Ideal.span s = ⊤) (P : Ideal S) [p : P.IsPrime] :
    ∃ x ∈ s, x ∉ P := by
  by_contra! hn
  exact p.ne_top (top_unique (h ▸ Ideal.span_le.mpr hn))

private lemma is_open_nonempty {P : Ideal S} [p : P.IsPrime] {x : S} (h : x ∉ P) :
    Nontrivial (Localization.Away x) := by
  rw [← not_subsingleton_iff_nontrivial, IsLocalization.subsingleton_iff (M := .powers x)]
  rintro ⟨k,hk⟩
  change x^k = 0 at hk
  exact h (p.mem_of_pow_mem k (by rw [hk]; exact P.zero_mem))

private lemma unique_dim [Algebra R S] [Nontrivial S]
    (h : HasStair n R S)
    (k : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension m) (algebraMap R S)) :
    n = m := by
  obtain ⟨P,p⟩ := Ideal.exists_maximal S
  obtain ⟨s,hs,k⟩ := k
  obtain ⟨x,hx,hP⟩ := pick hs P
  let T := Localization.Away x
  have : Nontrivial T := is_open_nonempty hP
  specialize k x hx
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at k
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 S T :=
    .localization_away x
  have := h.standard
  have := Algebra.IsStandardSmoothOfRelativeDimension.trans n 0 R S T
  rw [zero_add] at this
  have e := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := R) (S := T) m
  rw [Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n] at e
  exact_mod_cast e

variable {M : Data}

/-! ## The coordinate rings really are affine charts -/

namespace Shape

variable {X : Sch R} (b : M.Shape X) (i : M.Ix)

abbrev patch := PS.slice b.emb i

abbrev ratios := PS.ratios b.emb i

lemma range_ratios (f : R →+* S) (v : M.Tuple S) :
    (∃ x, (b.ratios i).app f x = v) ↔ v i = 1 ∧ M.Lies v := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨PS.ratios_self ..,
      coords.lies (b := b) (PS.ratios_coords _ _ x)⟩
  · rintro ⟨hi,h⟩
    have hs := Ideal.subset_span (Set.mem_range_self (f := v) i)
    rw [hi] at hs
    obtain ⟨x,hx⟩ := (b.image f v).mpr ⟨(Ideal.eq_top_iff_one _).mpr hs,h⟩
    obtain ⟨y,-,hy⟩ := PS.exists_slice b.emb i x v hx hi
    exact ⟨y,hy⟩

lemma exists_taut :
    ∃ x : (b.patch i).obj.pts ((M.face R i).Ring), (b.ratios i).app _ x = (M.face R i).tuple :=
  (b.range_ratios ..).mpr ((M.knot_face i _).mp (M.face R i).knot_tuple)

def taut := (b.exists_taut i).choose

lemma taut_iso : IsIso ((b.patch i).obj.ofPt (b.taut i)) := by
  apply (Sch.isIso_iff_app _).mpr
  intro S _ f
  let := f.toAlgebra
  let u := ((b.patch i).obj.ofPt (b.taut i)).app f
  let w := (b.ratios i).app f
  let ah (z : (Sch.spec (algebraMap R ((M.face R i).Ring))).pt f) :
      (M.face R i).Ring →ₐ[R] S := ⟨z.1,DFunLike.congr_fun z.2⟩
  have e (z) : w (u z) = ah z ∘ (M.face R i).tuple := by
    have hx : (b.ratios i).app _ (b.taut i) = (M.face R i).tuple := (b.exists_taut i).choose_spec
    unfold u w
    rw [Sch.ofPt_app,(b.ratios i).naturality,hx]
    rfl
  change Function.Bijective u
  constructor
  · intro y z h
    have a : ah y = ah z :=
      (M.face R i).ext ((e y).symm.trans (h ▸ e z))
    exact Subtype.ext (congrArg AlgHom.toRingHom a)
  · intro x
    obtain ⟨g,hg⟩ := (M.face R i).exists_lift (x := w x)
      ((M.knot_face ..).mpr ((b.range_ratios ..).mp ⟨x,rfl⟩))
    exact ⟨⟨g.toRingHom, RingHom.ext (g.commutes)⟩,
      PS.ratios_injective _ _ _ ((e _).trans hg)⟩

def chart : X.AffChart where
  S := (M.face R i).Ring
  a := algebraMap ..
  pt := (b.patch i).ι.app _ (b.taut i)
  openImmersion := by
    rw [Sch.probe_app]
    have := (Sch.isIso_scheme_iff _).mpr (b.taut_iso i)
    have : IsOpenImmersion ((b.patch i).obj.probe (b.taut i)) :=
      (Sch.prop_probe_iff (@IsOpenImmersion) _).mpr (by infer_instance)
    infer_instance

/-- The actual page. -/
def panel (z : R) (p : Page) : X.AffChart :=
  (b.chart i).away (M.key i z p.1)

lemma panel_base (z : R) (p : Page) :
    (b.panel i z p).a = algebraMap R (M.FaceRing i z p.1) :=
  (IsScalarTower.algebraMap_eq R (M.face R i).Ring (M.FaceRing i z p.1)).symm

lemma coords_chart : b.coords (b.chart i).pt (M.face R i).tuple := by
  have hx : (b.ratios i).app _ (b.taut i) = (M.face R i).tuple := (b.exists_taut i).choose_spec
  rw [← hx]
  exact PS.ratios_coords _ _ (b.taut i)

variable {b} {f : R →+* F} {x : X.pt f} {v : M.Tuple F}

lemma chart_iff (hv : b.coords x v) : (b.chart i).contains x ↔ v i ≠ 0 := by
  rw [Sch.AffChart.contains_iff_range]
  constructor
  · rintro ⟨z,rfl⟩
    have : PS.Point.InChart (b.emb.app f _) i :=
      PS.in_slice _ _ (((b.patch i).obj.ofPt (b.taut i)).app f z)
    exact isUnit_iff_ne_zero.mp (((PS.Point.Coords.inChart_iff hv) i).mp this)
  · intro hi
    have hx := ((PS.Point.Coords.inChart_iff hv) i).mpr (isUnit_iff_ne_zero.mpr hi)
    obtain ⟨z,hz⟩ := ((Sch.isIso_iff_app _).mp (b.taut_iso i) f).surjective ⟨x,hx⟩
    exact ⟨z,congrArg Subtype.val hz⟩

lemma coords.normalize (hv : b.coords x v) (hi : v i ≠ 0) :
    b.coords x ((v i)⁻¹ • v) ∧ M.Patch i ((v i)⁻¹ • v) := by
  have hw : b.coords x ((v i)⁻¹ • v) := hv.scale (Units.mk0 _ (inv_ne_zero hi))
  exact ⟨hw,by simp [hi],hw.lies⟩

lemma panel_iff (hv : b.coords x v) (z : R) (p : Page) :
    X.support x ∈ (b.panel i z p).opens ↔
    v i ≠ 0 ∧ mark (f z) p.1 ((v i)⁻¹ • v) ≠ 0 := by
  rw [← Sch.AffChart.contains_iff]
  rcases eq_or_ne (v i) 0 with h|h
  · have : ¬ (b.panel i z p).contains x := fun k =>
      ((chart_iff i hv).mp (Sch.AffChart.contains_mono ((b.chart i).away_le _) k)) h
    exact iff_of_false this (fun k => k.1 h)
  have hx := (chart_iff i hv).mpr h
  rw [panel,Sch.AffChart.contains_away_iff _ _ hx,and_iff_right h,isUnit_iff_ne_zero]
  let := f.toAlgebra
  let g : (M.face R i).Ring →ₐ[R] F :=
    ⟨(b.chart i).lift hx,DFunLike.congr_fun ((b.chart i).lift_a hx)⟩
  have hg : b.coords x (g ∘ (M.face R i).tuple) := by
    have := (b.coords_chart i).map _ ((b.chart i).lift_a hx)
    rwa [Sch.AffChart.map_lift] at this
  have hi := (M.knot_face i _).mp ((M.face R i).knot_map_tuple g)
  obtain ⟨hw,hwi⟩ := hv.normalize i h
  have he : g ∘ (M.face R i).tuple = (v i)⁻¹ • v := by
    ext j
    simpa only [hi.1,hwi.1,mul_one] using (hg.align hw).mpr rfl j i
  change g (M.key i z p.1) ≠ 0 ↔ _
  rw [key_eval,he]; rfl

end Shape

/-! ## The pages cover and the scheme is smooth -/

abbrev Leaves (M : Data) (A : Album) := Σ i, {p : Page // p ∈ M.leaf A i}

namespace Shape

variable {X : Sch R} (b : M.Shape X)

/-- Charts indexed by page number over coordinate. -/
def panels (z : R) (A : Album) (l : M.Leaves A) : X.AffChart :=
  b.panel l.1 z l.2.1

variable {A : Album}
variable (h : ∀ i, M.Atlas N i (M.leaf A i)) {z : R} (hz : z*N=1)
include b h hz

lemma cover : Sch.IsAtlas (b.panels z A) := by
  intro y
  obtain ⟨F,_,f,x,rfl⟩ := Sch.exists_support_field y
  obtain ⟨v,hv⟩ := b.local_coords x
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv.ne
  obtain ⟨p,hp,hn⟩ := (h i).2 _ _ (sent hz f) _ (hv.normalize i hi).2
  exact ⟨⟨i,p,hp⟩,(panel_iff i hv z p).mpr ⟨hi,hn⟩⟩

lemma panels_standard [Nontrivial R] (l) :
    (b.panels z A l).a.IsStandardSmoothOfRelativeDimension M.g := by
  rw [panels,panel_base]
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _
    (S := M.FaceRing l.1 z l.2.1.1)).mpr (((h _).1 _ l.2.2 |>.presentation hz).standard)

theorem smooth [Nontrivial R] : SmoothOfRelativeDimension M.g X.scheme.hom :=
  ((b.cover h hz).ringProp_iff (@SmoothOfRelativeDimension M.g)).mpr fun l =>
    RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      (b.panels_standard h hz l)

end Shape

/-! ## Getting the finite atlas -/

namespace Shape

variable {X : Sch (Base N)} (b : M.Shape X)
    [smoothDim : SmoothOfRelativeDimension M.g X.scheme.hom]
include b

/-- At each point: a page containing it. -/
private lemma local_page (i : M.Ix) (P : Ideal (M.face (Base N) i).Ring) [P.IsPrime] :
    ∃ p, M.SoundPage N i p ∧ Nontrivial (M.FaceRing i (slot N) p.1) ∧
      M.key i (slot N) p.1 ∉ P := by
  have := SmoothOfRelativeDimension.smooth M.g X.scheme.hom
  have : Algebra.Smooth (Base N) (M.face (Base N) i).Ring :=
    RingHom.smooth_algebraMap.mp (b.chart i).smooth
  obtain ⟨u,hu,d,alg⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := Base N) (p := P)
  obtain ⟨s,rfl⟩ := M.key_surjective (N := N) i u
  have stair : HasStair d (Base N) (M.FaceRing i (slot N) s) := by
    obtain ⟨_,_,_⟩ := alg
    exact hasStair_of_standard
  have : Nontrivial (M.FaceRing i (slot N) s) := is_open_nonempty hu
  have hd : d = M.g := by
    refine unique_dim stair ?_
    let c := (b.chart i).away (M.key i (slot N) s)
    rw [IsScalarTower.algebraMap_eq _ (M.face (Base N) i).Ring]
    exact c.ringProp (@SmoothOfRelativeDimension M.g) smoothDim
  subst d
  obtain ⟨p,hp,rfl⟩ := page_of_presentation stair
  exact ⟨p,hp,this,hu⟩

lemma exists_leaf (i : M.Ix) :
    ∃ ps, M.Atlas N i ps ∧ ∀ p ∈ ps, Nontrivial (M.FaceRing i (slot N) p.1) := by
  let keys : Set (M.face (Base N) i).Ring :=
    {x | ∃ p, M.SoundPage N i p ∧ Nontrivial (M.FaceRing i (slot N) p.1) ∧
      x = M.key i (slot N) p.1}
  have : Ideal.span keys = ⊤ := by
    by_contra h
    obtain ⟨P,_,hP⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨p,hp,hne,hn⟩ := b.local_page i P
    exact hn (hP (Ideal.subset_span ⟨p,hp,hne,rfl⟩))
  obtain ⟨t,hsub,ht⟩ := (Ideal.span_eq_top_iff_finite keys).mp this
  choose p hp hne he using fun x : t => hsub x.2
  refine ⟨t.attach.toList.map p,⟨?_,?_⟩,?_⟩
  · intro q h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact hp x
  · intro F _ z hz v hv
    obtain ⟨f,rfl⟩ := exists_base_hom hz
    let := f.toAlgebra
    obtain ⟨g,rfl⟩ := (M.face (Base N) i).exists_lift ((M.knot_face ..).mpr hv)
    have := RingHom.ker_isPrime g.toRingHom
    obtain ⟨x,hx,h⟩ := pick ht (RingHom.ker g.toRingHom)
    let y : t := ⟨x,hx⟩
    refine ⟨p y,List.mem_map_of_mem (by simp),?_⟩
    change g y.val ≠ 0 at h
    rw [he y,key_eval] at h
    exact h
  · intro q h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact hne x

theorem exists_album :
    ∃ A, (∀ i, M.Atlas N i (M.leaf A i)) ∧
      (∀ i, ∀ p ∈ M.leaf A i, Nontrivial (M.FaceRing i (slot N) p.1)) := by
  choose ps h hne using b.exists_leaf
  refine ⟨List.ofFn ps,fun i => ?_,fun i => ?_⟩
  · rw [leaf,fetch]
    exact h i
  · rw [leaf,fetch]
    exact hne i

end Shape

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
