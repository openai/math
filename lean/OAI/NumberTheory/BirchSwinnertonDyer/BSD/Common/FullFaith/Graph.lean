module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Exponential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FullFaith.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpAnalytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# Hom fullness: graph and descent
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Function

namespace BSD.Common.FullFaith

variable {K L : Type} [Field K] [Field L]

variable [IsAlgClosed K]

private lemma hom_ext {G H : GS K} [G.IsAV] [H.IsAV] {u v : G ⟶ H}
    (h : ∀ n : ℕ, (n : K) ≠ 0 → ∀ x, n • x = 0 → u.app (.id K) x = v.app (.id K) x) : u = v := by
  obtain ⟨p, hp, hp'⟩ : ∃ p : ℕ, p.Prime ∧ (p : K) ≠ 0 := by
    by_cases ht : (2 : K) = 0
    · exact ⟨3, by decide, by simp [show (3 : K) = 2 + 1 by ring, ht]⟩
    · exact ⟨2, by decide, by simpa⟩
  let w := (u-v).space
  apply sub_eq_zero.mp
  refine GS.hom_ext_ac (a := RingHom.id K) (fun x => ?_)
  have : LocallyOfFiniteType H.space.scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType H.scheme.hom)
  let pt := H.space.support (0 : H.pt (.id K))
  have hc : IsClosed {pt} := by
    rw [← show pt ∈ closedPoints _ ↔ IsClosed {pt} from Iff.rfl, ← Sch.range_support]
    exact Set.mem_range_self _
  apply Sch.support_injective (X := H.space)
  change H.space.support (w.app _ x) = pt
  rw [Sch.support_app]
  refine closure_minimal ?_ (hc.preimage w.scheme.left.continuous) (G.dense_torsion p hp hp' _)
  rintro _ ⟨y,⟨n,hn⟩,rfl⟩
  rw [Set.mem_preimage, ← Sch.support_app]
  exact congrArg H.space.support (sub_eq_zero (G := H.pt (.id K)) |>.mpr (h _ (by simp [hp']) y hn))

private lemma desc_pt (G : GS K) [G.IsAV] (i : K →+* L)
    (n : ℕ) (hn : (n : L) ≠ 0) (x : G.pt i) (hx : n • x = 0) :
    ∃ x₀ : G.pt (.id K), G.map i rfl x₀ = x := by
  have : NeZero (n : K) := ⟨fun h => hn (by rw [← map_natCast i, h, map_zero])⟩
  obtain ⟨y,hy⟩ := (GS.TorsionImpl.bijective_ntors_map G
    (f := .id K) (g := i) i rfl n).2 ⟨x, ntors.mem_iff.mpr hx⟩
  exact ⟨y.val, congrArg Subtype.val hy⟩

omit [IsAlgClosed K] in
private lemma map_map (G : GS K) {R T : Type} [CommRing R] [CommRing T]
    {a : K →+* R} {i : K →+* T} (j : R →+* T) (h : j.comp a = i) (x : G.pt (.id K)) :
    G.map j h (G.map a rfl x) = G.map i rfl x :=
  (G.map_map _ _ _ _ _).trans (G.map_congr h x)

private lemma of_spread [IsAlgClosed L]
    {G H : GS K} [G.IsAV] [H.IsAV] {R : Type} [CommRing R]
    {a : K →+* R} {i : K →+* L}
    (w : G.bc a ⟶ H.bc a) (j : R →+* L) (hj : j.comp a = i) (inj : Injective j)
    (e : R →+* K) (he : e.comp a = .id K) :
    ∃ v : G ⟶ H, v.bc i = w.bcMap j hj := by
  let v : G ⟶ H := w.bcMap e he
  refine ⟨v, hom_ext ?_⟩
  intro n hn x hx
  let y := (w.bcMap j hj).onBase x
  obtain ⟨x₀,hx₀⟩ := desc_pt G i n hn x hx
  obtain ⟨y₀,hy₀⟩ := desc_pt H i n hn y (by unfold y; rw [← map_nsmul, hx, map_zero])
  have eq : w.onBase (G.map a rfl x₀) = H.map a rfl y₀ := by
    apply H.map_injective_sep inj hj
    rw [← w.bcMap_naturality, map_map, map_map, hx₀, hy₀]
  have eq' : v.app (.id K) x₀ = y₀ := by
    have eq' := w.bcMap_naturality e he (G.map a rfl x₀)
    erw [eq, map_map, map_map, G.map_id, H.map_id] at eq'
    exact eq'
  change v.app i x = y
  erw [← hx₀, v.naturality, eq', hy₀]

open scoped RingTheory in
private lemma nonempty_algHom (R : Type) [CommRing R] [Nontrivial R]
    [Algebra K R] [Algebra.FiniteType K R] :
    Nonempty (R →ₐ[K] K) := by
  obtain ⟨m, _⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ K m)⟩

private lemma closed [IsAlgClosed L]
    (G H : GS K) [G.IsAV] [H.IsAV] (i : K →+* L)
    (u : G.bc i ⟶ H.bc i) :
    ∃ v : G ⟶ H, v.bc i = u := by
  let := i.toAlgebra
  rcases G.space_fp_of_finiteType with ⟨⟩
  rcases H.space_fp_of_finiteType with ⟨⟩
  obtain ⟨s,w,rfl⟩ := (RingNet.finStageBase K L).exists_group_hom (G := G) (H := H) u
  have := (Subalgebra.fg_iff_finiteType _).mp s.fg
  obtain ⟨e⟩ := nonempty_algHom (K := K) s.subalg
  exact of_spread w _ _ Subtype.val_injective e.toRingHom e.comp_algebraMap

public theorem desc (A B : AV K) (i : K →+* L) (u : (A.bc i).Hom (B.bc i)) :
    ∃ v : A.Hom B, v.bc i = u := by
  let j := algebraMap L (AlgebraicClosure L)
  obtain ⟨v,hv⟩ := closed A B (j.comp i) (u.bc j)
  exact ⟨v, GS.baseChange_injective (L := AlgebraicClosure L) hv⟩

end BSD.Common.FullFaith

namespace BSD.Common.FullFaith

open GS

private lemma integral (G : GS ℂ) [G.IsAV] : AlgebraicGeometry.IsIntegral G.scheme.left :=
  GeometricallyIntegral.isIntegral_of_isLocallyNoetherian G.scheme.hom

variable {G H : GS ℂ} [G.IsAV] [H.IsAV]

private lemma surj (u : G ⟶ H) (s : H.pts ℂ →+ G.pts ℂ)
    (hs : ∀ x, u.app (algebraMap ℂ ℂ) (s x) = x) :
    AlgebraicGeometry.Surjective u.scheme.left := by
  have : IsProper (u.scheme.left ≫ H.scheme.hom) := by rw [Over.w]; infer_instance
  have := IsProper.of_comp u.scheme.left H.scheme.hom
  have : LocallyOfFiniteType H.space.scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType H.scheme.hom)
  have := LocallyOfFiniteType.jacobsonSpace H.scheme.hom
  constructor
  intro y
  have all : y ∈ closure (closedPoints H.scheme.left) := by rw [closure_closedPoints]; trivial
  refine closure_minimal ?_ u.scheme.left.isClosedMap.isClosed_range all
  change closedPoints H.space.scheme.left ⊆ _
  rw [← Sch.range_support]
  rintro _ ⟨x,rfl⟩
  exact ⟨_, (Sch.support_app u.space (s x)).symm.trans (congrArg _ (hs x))⟩

private lemma divisible (n : ℕ) (hn : 0 < n) (x : G.pts ℂ) : ∃ y, n • y = x := by
  have : NeZero (n : ℂ) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  exact TorsionImpl.surjective_nsmul G (algebraMap ℂ ℂ) n x

private lemma iso (u : G ⟶ H) (s : H.pts ℂ →+ G.pts ℂ)
    (hs : ∀ x, u.app (algebraMap ℂ ℂ) (s x) = x) (dim : G.dim ≤ H.dim) : IsIso u := by
  have fin := u.finiteIsogeny_iff_surj.mpr ⟨surj u s hs,dim⟩
  let a := algebraMap ℂ ℂ
  have inj : Injective (u.app a) := by
    obtain ⟨n,hn,v,eq,-⟩ := fin.isIsogeny
    have e (x) : v.app a (u.app a x) = n • x := by
      rw [← GS.comp_app, eq, nsmul_app, id_app]
    apply LeftInverse.injective (g := s)
    intro x
    obtain ⟨y,rfl⟩ := divisible n hn x
    rw [map_nsmul,map_nsmul,← e (s _),hs,e]
  have := integral G
  have := integral H
  have : Subsingleton ((ker u).pt a) := ⟨fun x y => Subtype.ext (inj (by
    exact (show u.app a x.val = 0 from x.prop).trans (Eq.symm y.prop)))⟩
  obtain ⟨m,e⟩ := fin.card_ker_mul a 1
  rw [fin.isIso_iff, ← e, Nat.card_unique]
  simp

private lemma image_lift (f : G.pts ℂ →+ H.pts ℂ) :
    ∃ (X : GS ℂ) (j : X ⟶ H) (s : G.pts ℂ →+ X.pts ℂ), X.IsAV ∧
      IsClosedImmersion j.scheme.left ∧ (∀ t, j.app (algebraMap ℂ ℂ) (s t) = f t) ∧
      Dense (X.space.support '' Set.range s) := by
  obtain ⟨X,j,_,_,_,_,sub,-,n,hn,h⟩ := exists_connected_closure f.range
  let a := algebraMap ℂ ℂ
  have inj := (mono_iff_app j).mp ((mono_scheme_iff j).mp inferInstance) a
  have ex t : ∃ x, j.app a x = f t := by
    obtain ⟨y,rfl⟩ := divisible n hn t
    rw [map_nsmul]
    exact h _ ⟨y,rfl⟩
  choose g eq using ex
  let s : G.pts ℂ →+ X.pts ℂ :=
    { toFun := g
      map_zero' := inj (by simp [eq])
      map_add' := fun t t' => inj (by simp [eq]) }
  refine ⟨X,j,s,IsAV.of_proper j inferInstance,inferInstance,eq,fun p => ?_⟩
  rw [j.scheme.left.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image]
  refine closure_mono ?_ (sub (Set.mem_range_self p))
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  exact ⟨_, ⟨_,Set.mem_range_self t,rfl⟩, (Sch.support_app j.space (s t)).symm.trans
    (congrArg _ (eq t))⟩

open scoped Analytic
open Metric

private lemma bound (s : G.pt (.id ℂ) → H.pt (.id ℂ))
    (an : ∀ t, H.AnalyticPtAt (fun x => s (G.exp x)) t)
    (dense : Dense (H.space.support '' Set.range s)) :
    H.dim ≤ G.dim := by
  obtain ⟨L,hL⟩ : ∃ L : LineBundle H.space, L.IsVeryAmpleClosed :=
    AV.exists_veryAmple ⟨H,inferInstance⟩
  obtain ⟨n,v,sep⟩ := hL.exists_separates
  have gen : LineBundle.Generated v := sep.generated
  have := gen.separates_iff_mono.mp sep
  have : AlgebraicGeometry.IsIntegral H.space.scheme.left := integral H
  have : LocallyOfFiniteType H.space.scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType H.scheme.hom)

  obtain ⟨r,hr⟩ := isCompact_univ.elim_directed_cover (fun r => G.exp '' ball 0 r)
    (fun r => G.isOpenMap_exp _ isOpen_ball) (by
      intro y _
      obtain ⟨x,rfl⟩ := G.surjective_exp_complex y
      exact Set.mem_iUnion.mpr ⟨_, x, mem_ball.mpr (lt_add_one _), rfl⟩)
    (fun i j => ⟨max i j, Set.image_mono (ball_subset_ball (le_max_left ..)),
      Set.image_mono (ball_subset_ball (le_max_right ..))⟩)
  have : ProperSpace G.Lie := FiniteDimensional.proper ℂ G.Lie
  rw [← G.finrank_lie]
  refine dimension gen.toPS (s ∘ G.exp) an ?_ (isCompact_closedBall 0 r) ?_
  · rw [G.surjective_exp_complex.range_comp]
    exact dense
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,he⟩ := hr (Set.mem_univ (G.exp x))
    exact ⟨y, ball_subset_closedBall hy, congrArg s he⟩

private lemma hom (f : G.pt (.id ℂ) →+ H.pt (.id ℂ))
    (an : ∀ t, H.AnalyticPtAt (fun x => f (G.exp x)) t) :
    ∃ u : G ⟶ H, ∀ y, u.app (.id ℂ) y = f y := by
  let a := RingHom.id ℂ
  obtain ⟨X,j,s,_,_,eq,dense⟩ := image_lift (G := G) (H := G.prod H)
    ((AddMonoidHom.id _).prod f)
  change ∀ y, j.app a (s y) = (y,f y) at eq
  have lt : X.dim ≤ G.dim := by
    refine bound s (fun t => j.analyticPtAt_iff.mpr ?_) dense
    rw [show (fun x => j.app a (s (G.exp x))) = fun x => (G.exp x,f (G.exp x)) from
      funext (fun _ => eq _)]
    exact analyticPtAt_prod.mpr ⟨G.analyticPtAt_exp _, an t⟩
  let p := j ≫ prodFst _ _
  have sec y : p.app a (s y) = y := congrArg Prod.fst (eq y)
  have := iso p s sec lt
  refine ⟨inv p ≫ j ≫ prodSnd _ _, fun y => ?_⟩
  have : (inv p).app a y = s y :=
    calc
      _ = (p ≫ inv p).app a (s y) := by rw [GS.comp_app,sec]
      _ = _ := by rw [IsIso.hom_inv_id,id_app]
  rw [GS.comp_app, this]
  exact congrArg Prod.snd (eq y)

public theorem exists_hom (E F : AV ℂ) (l : E.Lie →ₗ[ℂ] F.Lie)
    (h : ∀ x ∈ E.lattice, l x ∈ F.lattice) :
    ∃ v : E.Hom F, v.lie = l := by
  obtain ⟨f,eq⟩ := (E.exp.liftOfSurjective E.surjective_exp_complex).symm.surjective
    ⟨F.exp.comp l.toAddMonoidHom, fun x hx => h x hx⟩
  have log x : f (E.exp x) = F.exp (l x) :=
    DFunLike.congr_fun (congrArg Subtype.val eq) x
  obtain ⟨u,hu⟩ := hom f (fun t => by
    simp_rw [log]
    exact (F.analyticPtAt_exp (l t)).comp (g := l) (l.toContinuousLinearMap.analyticAt _))
  refine ⟨u,LinearMap.ext (fun x => ?_)⟩
  refine ((E.isExp_exp x).app u).unique ?_
  simp_rw [hu,log,l.map_smul_of_tower]
  exact F.isExp_exp (l x)

end BSD.Common.FullFaith

end OAI.NumberTheory.BirchSwinnertonDyer
