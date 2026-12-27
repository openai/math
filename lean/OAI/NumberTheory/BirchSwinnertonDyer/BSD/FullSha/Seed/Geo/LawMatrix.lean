module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Geo.Coefficients
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Presents

/-!
# Polynomials giving the addition law
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter


open AlgebraicGeometry CategoryTheory

namespace Seed
namespace Geo

open MvPolynomial


variable {ι S : Type} [CommRing S]

lemma projective_rows (x : PS.Point ι S) :
    ∃ v : ι → ι → S, ∀ f : S →+* Qbar,
      (∀ j, f ∘ v j ≠ 0 → (x.map f).Coords (f ∘ v j)) ∧
      ∃ j, f ∘ v j ≠ 0 := by
  obtain ⟨g,e⟩ := Module.projective_lifting_property x.proj (.id) x.proj_surjective
  refine ⟨fun j i => g (x.coord i) j,fun f => ⟨?_,?_⟩⟩
  · intro j h
    let q := f.toSemilinearMap.comp ((Finsupp.lapply j).comp g)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hs : Ideal.span (Set.range q) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self (x.coord i)))
        (isUnit_iff_ne_zero.mpr hi)
    exact (x.maps_map f).rep (N := 1) ⟨q,hs⟩
  · obtain ⟨i,hi⟩ := (x.map f).exists_inChart
    by_contra! h
    have h0 (j) : f (g (x.coord i) j) = 0 := congrFun (h j) i
    obtain ⟨u,hu⟩ := x.maps_map f
    have a : x.proj (g (x.coord i)) = x.coord i := LinearMap.congr_fun e _
    replace a := congrArg u a
    rw [hu,x.proj_eq_sum] at a
    simp only [Finsupp.sum,map_sum,u.map_smulₛₗ,h0,zero_smul, Finset.sum_const_zero] at a
    have t : hi.frame.coord ((x.map f).coord i) = 1 := hi.self
    rw [← a,map_zero] at t; exact zero_ne_one t


variable (X : Surface) {J : Type}

private lemma lift_family (a : X.K →+* S) (f : J → S →+* Qbar)
    (hf : ∀ j, (f j).comp a = algebraMap X.K Qbar)
    (inj : ∀ x, (∀ j, f j x = 0) → x = 0)
    (x : J → X.Pt) (v : X.I → S)
    (hv : ∃ b, v b = 1) (h : ∀ j, X.Coords (x j) (f j ∘ v)) :
    ∃ y : X.A.pt a, ∀ j, X.A.map (f j) (hf j) y = x j := by
  have : IsClosedImmersion X.emb.scheme.left := X.closed
  have c := PS.Point.coords_mkPts v ((Ideal.eq_top_iff_one _).mpr (Ideal.subset_span hv))
  obtain ⟨y,e⟩ := X.emb.range_app_joint (PS.Point.mkPts v _) f hf inj
    (fun j => ⟨x j,(h j).unique (c.map _)⟩)
  refine ⟨y,fun j => X.image_injective ?_⟩
  change X.emb.app _ (X.A.space.map _ (hf j) y) = _
  rw [X.emb.naturality,e]
  exact (c.map _).unique (h j)


def Describes (x : X.Pt) (w : X.I → Qbar) : Prop := w ≠ 0 → X.Coords x w

structure Lines (x : X.Pt) (w : J → X.I → Qbar) : Prop where
  ok (j) : Describes X x (w j)
  ne : ∃ j, w j ≠ 0

abbrev Rect := MvPolynomial (X.I × X.I) X.K

abbrev pair (v w : X.I → Qbar) (ij : X.I × X.I) := v ij.1 * w ij.2

lemma row_formula (x y : J → X.Pt) (v w : J → X.I → Qbar)
    (hv : ∀ j, X.Coords (x j) (v j)) (hw : ∀ j, X.Coords (y j) (w j))
    {b c : X.I} (hb : ∀ j, v j b = 1) (hc : ∀ j, w j c = 1) :
    ∃ P : X.I → X.I → Rect X, ∀ j,
      Lines X (x j + y j) (fun k i => ev (pair X (v j) (w j)) (P k i)) := by
  let e : Rect X →+* (J → Qbar) := RingHom.pi (fun j => ev (pair X (v j) (w j)))
  let S := e.range
  let q : Rect X →+* S := e.rangeRestrict
  let a := q.comp C
  let f (j) := (Pi.evalRingHom (fun _ : J => Qbar) j).comp S.subtype
  have inj (x) (h : ∀ j, f j x = 0) : x = 0 := Subtype.ext (funext h)
  have hf (j) : (f j).comp a = algebraMap X.K Qbar := eval₂Hom_comp_C _ (pair X (v j) (w j))

  let z (k i : X.I) := q (MvPolynomial.X (k,i))
  have ez (j k i) : f j (z k i) = v j k * w j i :=
    eval₂Hom_X' (algebraMap X.K Qbar) (pair X (v j) (w j)) (k,i)
  have one : z b c = 1 := Subtype.ext (funext fun j => by change f j (z b c) = 1; simpa only [hb,hc,one_mul] using ez j b c)
  obtain ⟨s,hs⟩ := lift_family X a f hf inj x (fun i => z i c) ⟨_,one⟩
    (fun j => by simpa only [Function.comp_def,ez,hc,mul_one] using hv j)
  obtain ⟨t,ht⟩ := lift_family X a f hf inj y (z b) ⟨_,one⟩
    (fun j => by simpa only [Function.comp_def,ez,hb,one_mul] using hw j)
  obtain ⟨r,hr⟩ := projective_rows (X.emb.app a (s+t))
  choose P hP using fun k i => e.rangeRestrict_surjective (r k i)
  refine ⟨P, fun j => ?_⟩
  have eq : PS.Point.map (X.emb.app a (s+t)) (f j) = X.image (x j + y j) := by
    rw [← hs, ← ht, ← map_add]
    exact (X.emb.naturality _ (hf j) _).symm
  specialize hr (f j)
  rw [eq] at hr
  change Lines X _ (fun k i => f j (e.rangeRestrict (P k i)))
  simp only [hP]
  exact ⟨hr.1,hr.2⟩


private structure Normal (b : X.I) where
  x : X.Pt
  v : X.I → Qbar
  c : X.Coords x v
  hb : v b = 1

variable {X}

lemma Describes.smul {x : X.Pt} {v} (h : Describes X x v) (a : Qbar) : Describes X x (a • v) := by
  intro ne
  obtain ⟨ha,hv⟩ := smul_ne_zero_iff.mp ne
  exact (h hv).smul ha

lemma Lines.smul {x : X.Pt} {v : J → X.I → Qbar} (h : Lines X x v)
    {a : Qbar} (ha : a ≠ 0) : Lines X x (fun j => a • v j) :=
  ⟨fun j => (h.ok j).smul _, let ⟨j,hj⟩ := h.ne; ⟨j,smul_ne_zero ha hj⟩⟩

variable (X)

private structure Chart (idx : X.I × X.I) (d : ℕ) where
  P : X.I → X.I → Rect X
  hom (k i) : (P k i).IsHomogeneous d
  inside {x v y w} : X.Coords x v → X.Coords y w → pair X v w idx ≠ 0 →
    Lines X (x+y) (fun k i => ev (pair X v w) (P k i))
  outside {v w} : pair X v w idx = 0 → ∀ k i, ev (pair X v w) (P k i) = 0


private lemma chart (idx : X.I × X.I) : ∀ᶠ d in atTop, Nonempty (Chart X idx d) := by
  let J := Normal X idx.1 × Normal X idx.2
  obtain ⟨P,h⟩ := row_formula X (fun j : J => j.1.x) (fun j => j.2.x)
    (fun j => j.1.v) (fun j => j.2.v) (fun j => j.1.c) (fun j => j.2.c)
    (fun j => j.1.hb) (fun j => j.2.hb)
  filter_upwards [eventually_gt_atTop 0,
    eventually_all.mpr fun k => eventually_all.mpr fun i => homogen idx (P k i)]
      with d hd hd'
  choose Q hQ e using hd'
  refine ⟨⟨Q,hQ,?_,?_⟩⟩
  · intro x v y w cv cw ne
    obtain ⟨hv,hw⟩ := mul_ne_zero_iff.mp ne
    let V := (v idx.1)⁻¹ • v
    let W := (w idx.2)⁻¹ • w
    have r : (pair X v w idx)⁻¹ • pair X v w = pair X V W := by
      funext i
      simp only [Pi.smul_apply,smul_eq_mul,pair,mul_inv,V,W]
      ring
    simp_rw [e,r]
    exact (h (⟨x,V,cv.smul (inv_ne_zero hv), inv_mul_cancel₀ hv⟩,
      ⟨y,W,cw.smul (inv_ne_zero hw), inv_mul_cancel₀ hw⟩)).smul (pow_ne_zero d ne)
  · intro _ _ he k i
    rw [e,he,zero_pow hd.ne',zero_mul]


lemma rows : ∃ (d n : ℕ) (P : Fin n → X.I → Rect X), 0 < d ∧
    (∀ k i, (P k i).IsHomogeneous d) ∧
    ∀ ⦃x v y w⦄, X.Coords x v → X.Coords y w →
      Lines X (x+y) (fun k i => ev (pair X v w) (P k i)) := by
  obtain ⟨d,hd,h⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr (chart X))).exists
  let C i := (h i).some
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ((X.I × X.I) × X.I)
  refine ⟨d,n, fun k => (C (e.symm k).1).P (e.symm k).2, hd, fun _ _ => (C _).hom ..,
    fun {x v y w} cv cw => ⟨?_,?_⟩⟩
  · intro k
    by_cases ne : pair X v w (e.symm k).1 = 0
    · exact fun hn => (hn (funext ((C _).outside ne _))).elim
    · exact ((C _).inside cv cw ne).ok _
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp cv.ne_zero
    obtain ⟨j,hj⟩ := Function.ne_iff.mp cw.ne_zero
    obtain ⟨k,ne⟩ := ((C (i,j)).inside cv cw (mul_ne_zero hi hj)).ne
    let val (t : (X.I × X.I) × X.I) (l : X.I) := ev (pair X v w) ((C t.1).P t.2 l)
    refine ⟨e ((i,j),k),show val (e.symm (e ((i,j),k))) ≠ 0 from ?_⟩
    rw [e.symm_apply_apply]; exact ne

end Geo
end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
