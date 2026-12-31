module

public import OAI.NumberTheory.Langlands.AG.WP.Pivot
public import OAI.NumberTheory.Langlands.AG.QC.TensorIso

import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.QC.LocalTest
import OAI.NumberTheory.Langlands.AG.SpaceResidue
import Mathlib.RingTheory.AdjoinRoot

/-!
# Testing functions on WP charts, affine coordinates

In any pivot chart functions are detected on the normalized slice.
In the u-chart of WP the slice even maps isomorphically; we call it aff.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.WP

variable {k : Type} [CommRing k] {X : Space k}
  {I : Type} [Finite I] (w : Weights I) {E : I → QC X} {A B : CommAlgCat.{0} k}

lemma rep_of_local [IsLocalRing A] (p : space w E A) :
    ∃ (B : CommAlgCat.{0} k) (φ : A ⟶ B), Function.Injective φ ∧
      ∃ (x : X B) (z : Vec E x) (hz : z.Regular w),
        z.pt hz = (space w E).map φ p := by
  have hp := p.property _ (𝟙 _)
  rw [Space.map_id] at hp
  obtain ⟨B,φ,h,z,hz⟩ := hp
  let q := (space w E).map φ p
  change Vec E q.val.base at z
  change Rep w q.val z at hz
  exact ⟨B,φ,h,_,z,hz.1,z.pt_of_rep q hz⟩

open Polynomial in
lemma extend_root [Nontrivial A] (a : A) (n : ℕ) (hn : 0 < n) :
    ∃ (B : CommAlgCat.{0} k) (φ : A ⟶ B), Function.Injective φ ∧ ∃ c, c ^ n = φ a := by
  let f : Polynomial A := Polynomial.X ^ n - C a
  refine ⟨CommAlgCat.of k (AdjoinRoot f),
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (AdjoinRoot f)), ?_, AdjoinRoot.root f, ?_⟩
  · change Function.Injective (AdjoinRoot.of f)
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra h
    rw [← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_zero] at hx
    refine (monic_X_pow_sub_C a hn.ne').not_dvd_of_degree_lt (by simpa using h) ?_ hx
    rw [degree_C h, degree_X_pow_sub_C hn]
    exact_mod_cast hn
  · have : AdjoinRoot.mk f (Polynomial.X ^ n - C a) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr (dvd_refl f)
    rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_eq_zero] at this
    exact this

namespace Pivot

variable (d : Pivot E)

/-- Slice coordinates after extension. -/
lemma cover_of_local [IsLocalRing A] (p : (d.chart w).space A) :
    ∃ (B : CommAlgCat.{0} k) (φ : A ⟶ B), Function.Injective φ ∧
      ∃ q, (d.cover w).app q = (d.chart w).space.map φ p := by
  obtain ⟨B,φ,hφ,x,z,hz,e⟩ := rep_of_local w p.val
  have : Nontrivial B := hφ.nontrivial
  have hu := (d.chart_mem w z hz).mp (e.symm ▸ (d.chart w).map φ p.property)
  obtain ⟨C,ψ,hψ,c,hc⟩ := extend_root hu.unit⁻¹.val _ (d.pos w)
  have hv : IsUnit c := (isUnit_pow_iff (d.pos w).ne').mp (hc.symm ▸ (Units.isUnit _).map ψ.hom)
  let v := (z.map ψ rfl).scale w c
  have he : d.coord v = 1 := by
    rw [coord_scale,hc,coord_map, ← map_mul]
    simp
  refine ⟨C, φ ≫ ψ, hψ.comp hφ, ⟨⟨_,v⟩,he⟩, Subtype.ext ?_⟩
  refine (Vec.pt_scale (hz.map ψ rfl) hv).trans ?_
  change _ = (space w E).map (φ ≫ ψ) p.val
  rw [← Vec.map_pt _ _ hz,e,Space.map_comp]

lemma test_eq (p : (d.chart w).space A) (a b : A)
    (h : ∀ (B : CommAlgCat.{0} k) (φ : A ⟶ B) q,
      (d.chart w).space.map φ p = (d.cover w).app q → φ a = φ b) :
    a = b := by
  refine QC.eq_of_map_local (M := QC.unit _) (x := p) a b fun B _ φ => ?_
  obtain ⟨C,ψ,hψ,q,e⟩ := d.cover_of_local w ((d.chart w).space.map φ p)
  exact hψ (h C (φ ≫ ψ) q ((Space.map_comp _ _ _ _).trans e.symm))

lemma isFrame (p : (d.chart w).space A) :
    (line w E).IsFrame ((d.sec w).eval p.val) :=
  (QC.Sec.away_mem_line _ _).mp p.property

def frame (p : (d.chart w).space A) : (line w E).Frame p.val :=
  (d.isFrame w p).frame

lemma vec_frame (p : (d.chart w).space A) :
    (d.frame w p).vec = (d.sec w).eval p.val :=
  QC.Line.IsFrame.vec_frame _

lemma frame_cover (p : d.slice.space A) :
    d.frame w ((d.cover w).app p) = p.val.2.frame (d.slice_le w p.property) := by
  refine QC.Line.Frame.ext _ _ ?_
  rw [vec_frame]
  apply QC.Line.Frame.coeff_injective (p.val.2.frame (d.slice_le w p.property))
  refine Eq.trans ?_ (p.val.2.frame (d.slice_le w p.property)).coeff_vec.symm
  exact (d.frame_sec w p.val.2 _).trans (by rw [show d.coord p.val.2 = 1 from p.property,one_pow])

def value (p : (d.chart w).space A) :
    (forms w E).obj p.val.val.base →ₗ[A] A :=
  (d.frame w p).coeffL.toLinearMap.comp ((q w E).appL p.val)

lemma value_cover (p : d.slice.space A) (a) :
    d.value w ((d.cover w).app p) a = p.val.2.eval w a := by
  unfold value
  rw [frame_cover]
  rfl

lemma value_map {p : (d.chart w).space A} {p' : (d.chart w).space B} (φ : A ⟶ B)
    (h : (d.chart w).space.map φ p = p') (a) :
    d.value w p' ((forms w E).map φ (by cases h; rfl) a) = φ (d.value w p a) := by
  have h' : (space w E).map φ p.val = p'.val := by cases h; rfl
  have hf : d.frame w p' = (d.frame w p).map φ h' := by
    ext
    rw [vec_frame, QC.Line.Frame.vec_map, vec_frame, QC.Sec.naturality]
  change (d.frame w p').coeff ((q w E).app _ _) = φ ((d.frame w p).coeff ((q w E).app p.val a))
  erw [hf,← QC.Line.Frame.coeff_map _ φ h',← QC.Hom.naturality]
  rfl

lemma kernel_value (p : (d.chart w).space A) :
    LinearMap.ker (d.value w p) = p.val.val.pt.kernel := by
  ext a
  rw [LinearMap.mem_ker]
  exact (map_eq_zero_iff (d.frame w p).coeffL (d.frame w p).coeffL.injective).trans
    (Submodule.Quotient.mk_eq_zero _)

end Pivot

/-- Affine cone-coordinate space: U=1. -/
abbrev aff (E : I → QC X) := (Pivot.u : Pivot E).slice.space

def affπ (E : I → QC X) : aff E ⟶ X :=
  Pivot.u.slice.ι ≫ coneProj E

def affι (E : I → QC X) : aff E ⟶ space w E :=
  Pivot.u.cover w ≫ (Pivot.u.chart w).ι

@[reassoc] lemma affι_π (E : I → QC X) :
    affι w E ≫ π w E = affπ E := rfl

def linear (i : I) : E i ⟶ forms w E :=
  QC.inr _ (E i) ≫ (QC.tensorRid (block (E i))).inv ≫
    part w E ⟨[i], by simpa [Weights.wt] using w.le i⟩

lemma eval_linear {x : X A} (z : Vec E x) (hu : z.u = 1) (i a) :
    z.eval w ((linear w i).app x a) = z.v i a := by
  erw [linear,QC.comp_app,QC.comp_app,Vec.eval_part,hu,one_pow,one_mul]
  change (z.u ^ _ * 0 + z.v i a) * 1 = _
  rw [mul_zero,zero_add,mul_one]

abbrev openAff (E : I → QC X) := (Pivot.u : Pivot E).chart w

private def restore (p : (openAff w E).space A) : Vec E p.val.val.base :=
  ⟨1,fun i => (Pivot.u.value w p).comp ((linear w i).appL _)⟩

private lemma restore_map {p : (openAff w E).space A} {p' : (openAff w E).space B}
    (φ : A ⟶ B) (h : (openAff w E).space.map φ p = p') :
    (restore w p).map φ (by cases h; rfl) = restore w p' := by
  refine (Vec.map_eq_iff ..).mpr ⟨(map_one φ.hom).symm,fun i a => ?_⟩
  change Pivot.u.value w p' ((linear w i).app _ _) =
    φ (Pivot.u.value w p ((linear w i).app _ _))
  rw [QC.Hom.naturality]
  exact Pivot.u.value_map w φ h _

private lemma restore_cover (p : aff E A) :
    restore w ((Pivot.u.cover w).app p) = p.val.2 := by
  refine Vec.ext (Eq.symm p.property) ?_
  funext i
  refine LinearMap.ext fun a => ?_
  exact (Pivot.u.value_cover w p ((linear w i).app _ a)).trans (eval_linear w _ p.property i a)

private lemma eval_restore (p : (openAff w E).space A) :
    (restore w p).eval w = Pivot.u.value w p := by
  refine LinearMap.ext fun a => Pivot.u.test_eq w p _ _ fun B φ q h => ?_
  rw [← Pivot.value_map w _ φ h a, Pivot.value_cover,
      ← Vec.eval_map w φ (y := ((Pivot.u.cover w).app q).val.val.base) (by rw [← h]; rfl),
      restore_map w φ h, restore_cover]
  rfl

instance : IsIso ((Pivot.u : Pivot E).cover w) := by
  refine (Space.isIso_iff_bijective _).mpr fun A => ?_
  let g (p : (openAff w E).space A) : aff E A := ⟨⟨_,restore w p⟩,rfl⟩
  have left (q : aff E A) : g ((Pivot.u.cover w).app q) = q :=
    Subtype.ext (congrArg (Sigma.mk _) (restore_cover w q))
  refine ⟨Function.LeftInverse.injective left, fun p => ⟨g p, Subtype.ext ?_⟩⟩
  have hz : Rep w p.val.val (restore w p) :=
    ⟨Vec.regular_of_u isUnit_one, by rw [eval_restore, Pivot.kernel_value]⟩
  exact Vec.pt_of_rep _ _ hz

open Space

lemma Pivot.openImm_chart (d : Pivot E) : OpenImm (d.chart w).ι :=
  openImm_onSet ((d.sec w).isOpen_nonvanishing (line w E).isLine.isBundle)

lemma openImm_affι (E : I → QC X) : OpenImm (affι w E) :=
  (OpenImm.of_isIso _).comp (Pivot.u.openImm_chart w)

instance (E : I → QC X) : Mono (affι w E) := (openImm_affι w E).mono

lemma mem_affι (p : space w E A) :
    (boundary w E).away.mem p ↔ ∃ q, (affι w E).app q = p := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := ((isIso_iff_bijective ((Pivot.u : Pivot E).cover w)).mp inferInstance A).2 ⟨p,h⟩
    exact ⟨q, congrArg Subtype.val hq⟩
  · rintro ⟨q,rfl⟩
    exact ((Pivot.u.cover w).app q).property

omit [Finite I] in section

/-- Point of aff by coordinates. -/
def affMk (x : X A) (v : ∀ i, (E i).obj x →ₗ[A] A) : aff E A :=
  ⟨⟨x,⟨1,v⟩⟩,rfl⟩

lemma affMk_eta (p : aff E A) : affMk _ p.val.2.v = p :=
  Subtype.ext (congrArg (Sigma.mk _) (Vec.ext (Eq.symm p.property) rfl))

lemma aff_map_eq_iff (p : aff E A) (p' : aff E B) (φ : A ⟶ B) :
    (aff E).map φ p = p' ↔ ∃ h : X.map φ p.val.1 = p'.val.1, ∀ i a,
      p'.val.2.v i ((E i).map φ h a) = φ (p.val.2.v i a) := by
  refine Subtype.ext_iff.trans ((cone_map_eq_iff ..).trans (exists_congr fun h => ?_))
  rw [Vec.map_eq_iff,show p.val.2.u = 1 from p.property, show p'.val.2.u = 1 from p'.property]
  exact and_iff_right (map_one φ.hom).symm

lemma aff_map_v {p : aff E A} {p' : aff E B} (φ : A ⟶ B)
    (h : (aff E).map φ p = p') (i a) :
    p'.val.2.v i ((E i).map φ (by cases h; rfl) a) = φ (p.val.2.v i a) :=
  ((aff_map_eq_iff p p' φ).mp h).choose_spec i a

def affV (E : I → QC X) (i : I) : (QC.pull (affπ E)).obj (E i) ⟶ QC.unit (aff E) :=
  QC.Hom.mk' (fun p => p.val.2.v i) fun φ h => aff_map_v φ h i

def affLift {Y : Space k} (f : Y ⟶ X)
    (v : ∀ i, (QC.pull f).obj (E i) ⟶ QC.unit Y) : Y ⟶ aff E where
  app y := affMk (f.app y) fun i => (v i).appL y
  naturality φ y := by
    symm
    exact (aff_map_eq_iff ..).mpr ⟨(f.naturality φ y).symm,
      fun i a => (v i).naturality φ rfl a⟩

end


variable {w}

/-- Points of weighted projective always have representatives over fields. -/
@[elab_as_elim]
lemma inductionVec {motive : (space w E).Pt → Prop} (p : (space w E).Pt)
    (pt : ∀ (K : Type) [Field K] [Algebra k K] (x : X (CommAlgCat.of k K))
      (z : Vec E x) (hz : z.Regular w), motive (point (z.pt hz) ⊥)) :
    motive p := by
  induction p using Pt.inductionField with | point K p =>
  have : IsLocalRing (CommAlgCat.of k K) := inferInstanceAs (IsLocalRing K)
  obtain ⟨B,φ,h,x,z,hz,e⟩ := rep_of_local w p
  have : Nontrivial B := h.nontrivial
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum B) := inferInstance
  have hq := pt (residueAlg q) _ (z.map (toResidue q) rfl) (hz.map _ _)
  rwa [← Vec.map_pt _ _ hz, point_toResidue, e, point_map,
    Subsingleton.elim (primeMap φ q) ⊥] at hq

lemma surj_quotient :
    Function.Surjective (ptMap (quotient w E)) := by
  intro p
  induction p using inductionVec with | pt K x z hz =>
  exact ⟨point (X := (punctured w E).space) ⟨⟨x,z⟩,hz⟩ ⊥,rfl⟩

end OAI.NumberTheory.Langlands.AG.WP
