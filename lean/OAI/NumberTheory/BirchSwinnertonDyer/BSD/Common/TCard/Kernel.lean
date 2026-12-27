module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.CubicChart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NilPullback

/-!
# Purely inseparable multiplication on a Weierstrass curve
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard

variable {R S : Type} [CommRing R] [CommRing S]
variable {k : Type} [Field k]

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic

private lemma nil_fin (k : Type) [Field k] [Algebra k R] [Module.Finite k R]
    (z : R) (h : IsNilpotent z) : z ^ Module.finrank k R = 0 := by
  let f := Algebra.lmul k R
  obtain ⟨m,hm⟩ := h
  have h1 : (1 : R) ∈ (f z ^ m).ker := by rw [← map_pow,hm,map_zero]; rfl
  have h2 := LinearMap.mem_ker.mp
    (Module.End.ker_pow_le_ker_pow_finrank (f z) m h1)
  rw [← map_pow] at h2
  simpa [f] using h2

private def Jet {V : WeierstrassCurve R} (p : Point V) (D : ℕ) (x : R) : Prop :=
  ∃ z h, p = Point.near x z h ∧ x^D = 0 ∧ z^D = 0

private lemma Jet.map {V : WeierstrassCurve R} {p : Point V} {D} {x} (hp : Jet p D x)
    (i : R →+* S) {W} (h : V.map i = W) :
    Jet (p.map i h) D (i x) := by
  obtain ⟨z,g,rfl,hx,hz⟩ := hp
  exact ⟨_,_,Point.map_near ..,by rw [← map_pow,hx,map_zero],by rw [← map_pow,hz,map_zero]⟩

private lemma Jet.ext {V : WeierstrassCurve R} {p p' : Point V} {D} {x}
    (h : Jet p D x) (h' : Jet p' D x) : p = p' := by
  obtain ⟨z,k,rfl,hx,hz⟩ := h
  obtain ⟨w,l,rfl,-,hw⟩ := h'
  refine Point.near_eq_near.mpr ⟨rfl,?_⟩
  let c := Point.factor V x z + w * (V.a₃ - V.a₄*x - V.a₆*(z+w))
  have hc : IsUnit c := by
    have hv : c-1 ∈ nilradical R := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have q (t : R) (ht : t^D = 0) :
          Ideal.Quotient.mk (nilradical R) t = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ⟨D,ht⟩)
      simp [c,Point.factor,q x hx,q z hz,q w hw]
    simpa using (mem_nilradical.mp hv).isUnit_add_one
  apply hc.mul_left_inj.mp
  unfold c Point.factor
  unfold Point.factor at k l
  linear_combination k - l

private lemma nil_aug [IsAlgClosed k] (G : GS k) [G.FiniteFree]
    [Subsingleton (G.pt (.id k))] :
    NilSurj (G.eval (0 : G.pt (.id k))) := by
  constructor
  · exact fun a => ⟨_, DFunLike.congr_fun (GS.eval_over _) a⟩
  intro x hx
  rw [← mem_nilradical,nilradical_eq_sInf,Ideal.mem_sInf]
  intro I hI
  change I.IsPrime at hI
  have : IsArtinianRing G.Func := IsArtinianRing.of_finite k _
  have : I.IsMaximal := inferInstance
  let := Ideal.Quotient.field I
  let j : G.Func ⧸ I →ₐ[k] k := IsAlgClosed.lift
  let f := j.comp (Ideal.Quotient.mkₐ k I)
  obtain ⟨p,hp⟩ := GS.eval_surj (G := G) (u := f.toRingHom)
    (f := .id k) (by ext; simp)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  suffices j (Ideal.Quotient.mk I x) = j 0 by exact j.injective this
  change f.toRingHom x = _
  rw [← hp, show p = 0 from Subsingleton.elim _ _,hx,map_zero]

variable (V : WeierstrassCurve k) [V.IsElliptic] {n : ℕ}

private lemma generic [IsAlgClosed k] (hn : 0 < n)
    [Subsingleton (((grp V).tors n).pt (.id k))]
    [((grp V).tors n).FiniteFree] :
    ∃ x, Jet (((grp V).tors n).gpt.val : Point _) (n^2) x := by
  let G := (grp V).tors n
  let q := G.eval (0 : G.pt (.id k))
  have m : G.map q (GS.eval_over _) G.gpt = 0 := GS.map_eval_gpt _
  have mq : (space V).map q (GS.eval_over _) G.gpt.val = Point.origin _ :=
    (congrArg Subtype.val m).trans Point.zero_eq_origin
  obtain ⟨x,z,h,e⟩ := (xz_contains V G.gpt.val).mp
    (Sch.AffChart.contains_of_nilSurj _ (nil_aug G) (GS.eval_over _) _ <| by
      rw [mq]
      exact Plane.xz_contains_origin ..)
  rw [e] at mq
  change (Point.near x z h).map q (map_triangle V (GS.eval_over _)) = _ at mq
  rw [Point.map_near, ← Point.near_zero, Point.near_eq_near] at mq
  have d : n^2 = Module.finrank k G.Func :=
    (show G.finOrder = _ from ((grp V).finOrder_tors hn).trans (by simp)).symm
  rw [d]
  exact ⟨x,z,h,e,
    nil_fin k _ ((nil_aug G).nil mq.1),
    nil_fin k _ ((nil_aug G).nil mq.2)⟩

open Polynomial CategoryTheory in
private lemma realize {A : Type} [CommRing A] [Algebra k A] [Module.Finite k A]
    {d : ℕ} (hd : Module.finrank k A = d) {x : A} (hx : x^d = 0)
    (ext : ∀ {B : Type} [CommRing B] (f g : A →+* B),
      f.comp (algebraMap k A) = g.comp (algebraMap k A) → f x = g x → f = g)
    (b : k →+* S) {y : S} (hy : y^d = 0) :
    ∃ h : A →+* S, h.comp (algebraMap k A) = b ∧ h x = y := by
  let p := (X : k[X])^d
  let i : AdjoinRoot p →ₐ[k] A :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) x (by simp [p,hx])
  have hi : i (AdjoinRoot.root p) = x := by simp [i]
  have surj : Function.Surjective i := by
    apply (RingHom.surjective_iff_epi_and_finite (f := CommRingCat.ofHom i.toRingHom)).mpr
    constructor
    · constructor
      intro B f g h
      apply CommRingCat.hom_ext
      apply ext
      · ext a
        rw [RingHom.comp_apply,RingHom.comp_apply,← i.commutes]
        exact ConcreteCategory.congr_hom h _
      · rw [← hi]
        exact ConcreteCategory.congr_hom h _
    · change i.toRingHom.Finite
      apply RingHom.Finite.of_comp_finite (f := algebraMap k (AdjoinRoot p))
      rw [show i.toRingHom.comp _ = _ from i.comp_algebraMap]
      exact (RingHom.finite_algebraMap).mpr inferInstance
  have pne : p ≠ 0 := pow_ne_zero _ X_ne_zero
  let e := AlgEquiv.ofBijective i (by
    have := (AdjoinRoot.powerBasis pne).finite
    exact OrzechProperty.bijective_of_surjective_of_finrank_le i.toLinearMap surj (by
      rw [hd,(AdjoinRoot.powerBasis pne).finrank, AdjoinRoot.powerBasis_dim,natDegree_X_pow]))
  have ix : e.symm x = AdjoinRoot.root p := e.symm_apply_eq.mpr hi.symm
  refine ⟨(AdjoinRoot.lift (f := p) b y (by simp [p,hy])).comp e.symm.toAlgHom.toRingHom, ?_, ?_⟩
  · ext; simp [AdjoinRoot.algebraMap_eq]
  · simp [ix]

private lemma jet_tors [IsAlgClosed k] (hn : 0 < n)
    [Subsingleton (((grp V).tors n).pt (.id k))]
    {a : k →+* R} (p : (grp V).pt a) :
    n • p = 0 ↔ ∃ x, Jet p (n^2) x := by
  let G := (grp V).tors n
  have : G.FiniteFree := (GS.IsAV.finiteHeight (grp V)).finiteFree hn
  obtain ⟨x,hx⟩ := generic V hn
  have map {A : Type} [CommRing A] (f : G.Func →+* A) {a}
      (e : f.comp (algebraMap k G.Func) = a) :
      Jet (G.map f e G.gpt).val (n^2) (f x) :=
    hx.map f (map_triangle V e)
  constructor
  · intro hp
    exact ⟨_,by simpa only [GS.map_eval_gpt] using map (G.eval ⟨p,hp⟩) (GS.eval_over _)⟩
  · rintro ⟨y,hy⟩
    have hd : Module.finrank k G.Func = n^2 :=
      ((grp V).finOrder_tors hn).trans (by simp)
    have hX : x ^ (n^2) = 0 := by obtain ⟨_,_,_,h,_⟩ := hx; exact h
    have hY : y ^ (n^2) = 0 := by obtain ⟨_,_,_,h,_⟩ := hy; exact h
    obtain ⟨f,e,rfl⟩ := realize hd hX (by
      intro T _ f g e he
      have eq : G.map f e G.gpt = G.map g rfl G.gpt :=
        Subtype.ext ((map f e).ext (he.symm ▸ (map g rfl)))
      simpa only [GS.eval_map, GS.eval_gpt,RingHom.comp_id] using congrArg G.eval eq
    ) a hY
    have eq : p = (G.map f e G.gpt).val := hy.ext (map f e)
    rw [eq]; exact (G.map f e G.gpt).property

/-- When a multiplication kernel is connected, it is exactly the
infinitesimal neighborhood of the identity of the appropriate order.
Test also by raising coordinates to powers. -/
lemma tors_iff_frob [IsAlgClosed k] (hn : 0 < n)
    [Subsingleton (((grp V).tors n).pt (.id k))]
    {a : k →+* R} (p : (grp V).pt a)
    (i : R →+* R) (hi : ∀ x, i x = x ^ (n^2)) :
    n • p = 0 ↔ (grp V).map i rfl p = 0 := by
  rw [jet_tors V hn]
  change _ ↔ Point.map p i (map_triangle V rfl) = 0
  rw [Point.zero_eq_origin]
  constructor
  · rintro ⟨x,z,h,e,hx,hz⟩
    rw [e,Point.map_near, ← Point.near_zero, Point.near_eq_near]
    exact ⟨(hi _).trans hx,(hi _).trans hz⟩
  · intro he
    obtain ⟨x,z,h,e⟩ := (xz_contains V p).mp (by
      have hin : (Plane.xz.chart V).contains ((space V).map i rfl p) := by
        have : (space V).map i rfl p = Point.origin _ := he
        rw [this]; exact Plane.xz_contains_origin ..
      rw [Sch.AffChart.contains, Sch.probe_map] at hin
      rintro _ ⟨w,rfl⟩
      refine hin ⟨w,?_⟩
      have e : spMap i w = w := by
        change PrimeSpectrum.comap i w = w
        change PrimeSpectrum R at w
        ext t
        change i t ∈ w.asIdeal ↔ _
        rw [hi]
        exact w.isPrime.pow_mem_iff_mem _ (by positivity)
      rw [AlgebraicGeometry.Scheme.Hom.comp_apply,e])
    rw [e, Point.map_near, ← Point.near_zero, Point.near_eq_near,hi,hi] at he
    exact ⟨x,z,h,e,he⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard
