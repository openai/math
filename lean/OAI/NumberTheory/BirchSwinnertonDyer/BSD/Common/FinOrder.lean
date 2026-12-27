module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GenericFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFree
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bichar
public import Mathlib.RingTheory.Norm.Basic

/-!
# Order of finite free group schemes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


variable {K L : Type} [Field K] [Field L]

namespace GS

variable (G : GS R) [G.FiniteFree]

/-- Translation of a character scales the function by a unit; take norm. -/
lemma character_order_base (χ : G ⟶ Gm R) (x : G.pts R) :
    χ.onPts R (G.finOrder • x) = 0 := by
  let a : Rˣ := (χ.onPts R x).toMul
  let u : G.Funcˣ := (χ.onPts G.Func G.gpt).toMul
  let e := Sch.funcEquiv (G.translateIso x)
  have he : e u = u * algebraMap R G.Func a := by
    let y : G.pts G.Func := G.gpt + G.map (algebraMap R G.Func) (g := algebraMap R G.Func) rfl x
    have ev : e u = G.eval y u := by
      have he := Sch.eval_pullFun (G.translate x) G.gpt (u:G.Func)
      rw [Sch.eval_gpt] at he
      unfold e
      rw [Sch.funcEquiv_apply]
      exact he
    have h := χ.naturality (G.eval y) (eval_over y) G.gpt
    rw [map_eval_gpt] at h
    dsimp only [y] at h
    rw [map_add, χ.naturality] at h
    exact ev.trans (congrArg (fun z => z.toMul.val) h.symm)
  have hn := Algebra.norm_eq_of_algEquiv e u
  rw [he, map_mul, Algebra.norm_algebraMap] at hn
  rw [map_nsmul]
  apply Additive.toMul.injective
  apply Units.ext
  change (a:R) ^ G.finOrder = 1
  exact (u.isUnit.map (Algebra.norm R)).mul_left_cancel (by rw [mul_one]; exact hn)


lemma point_order (f : R →+* S) (x : G.pt f) : G.finOrder • x = 0 := by
  obtain ⟨H,P,_, -, hp⟩ := Bichar.exists_perfect G (Module.Free.chooseBasis _ _)
  apply (hp.flip.represents f).injective
  rw [map_zero]
  apply hom_ext
  intro T _ g y
  let a := g.comp f
  change P.app a y (G.map g rfl (G.finOrder • x)) = 0
  rw [map_nsmul]
  cases subsingleton_or_nontrivial T
  · apply Additive.toMul.injective; apply Units.ext; exact Subsingleton.elim ..
  rw [← finOrder_bc G a, ← P.char_onBase]
  exact character_order_base (G.bc a) _ _

lemma nsmul_finOrder : G.finOrder • 𝟙 G = 0 :=
  hom_ext fun _ _ ↦ G.point_order _ _

end GS


namespace Sch

lemma pt_finite (X : Sch R) [X.FiniteFree] (f : R →+* K) : Finite (X.pt f) :=
  letI := f.toAlgebra
  Finite.of_equiv _ (X.ptsEquiv K).symm


section

variable [IsAlgClosed K] (X : Sch K) [LocallyOfFiniteType X.scheme.hom]

lemma support_bijective_of_finite (h : Finite (X.pts K)) :
    Function.Bijective (X.support (f := RingHom.id K)) := by
  have hc : IsClosed (Set.range (X.support (f := RingHom.id K))) := by
    rw [Set.range_eq_iUnion]
    apply isClosed_iUnion_of_finite
    intro x
    exact range_support.le (Set.mem_range_self x)
  exact ⟨support_injective, Set.range_eq_univ.mp (hc.closure_eq.symm.trans dense_support.closure_eq)⟩

lemma finiteFree_of_finite_ac (h : Finite (X.pts K)) : X.FiniteFree := by
  have hs := (X.support_bijective_of_finite h).2
  have := Finite.of_surjective _ hs
  have : T1Space X.scheme.left :=
    ⟨fun x ↦ range_support.le (hs x)⟩
  have : LocallyQuasiFinite X.scheme.hom :=
    locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr
      (fun _ => isDiscrete_iff_discreteTopology.mpr inferInstance)
  exact (X.finiteFree_iff_finite).mpr (IsFinite.of_locallyQuasiFinite _)


lemma map_bijective_finite_ac (h : Finite (X.pts K)) (i : K →+* L) :
    Function.Bijective (X.map i (f := RingHom.id K) (g := i) rfl) := by
  refine ⟨X.map_injective_ff (ff_field i) _, fun y ↦ ?_⟩
  obtain ⟨x,hx⟩ := (X.support_bijective_of_finite h).2 (X.support y)
  have : IsClosedImmersion (X.probe x) := isClosedImmersion_of_comp_eq_id X.scheme.hom _
    (by rw [probe_over, spMap_id])
  obtain ⟨g,hg⟩ := lift_closed_scheme (X.probe x) (X.probe y) (by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint L)]
    exact ⟨_,hx⟩)
  have e := congrArg (· ≫ X.scheme.hom) hg
  rw [Category.assoc, probe_over, probe_over, spMap_id, Category.comp_id] at e
  exact ⟨x,X.probe_injective (by rw [probe_map, ← e, hg])⟩

end


lemma finiteFree_iff_pt_finite (X : Sch K) [LocallyOfFiniteType X.scheme.hom]
    [IsAlgClosed L] (a : K →+* L) :
    X.FiniteFree ↔ Finite (X.pt a) := by
  have : LocallyOfFiniteType (X.bc a).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc a) inferInstance
  exact ⟨fun _ ↦ X.pt_finite _, fun h ↦
    (X.finiteFree_iff_finite).mpr (descend_hom _ (ff_field a) <| ((X.bc a).finiteFree_iff_finite).mp
      ((X.bc a).finiteFree_of_finite_ac h))⟩

lemma map_bijective_ac [IsAlgClosed K] (X : Sch R) [X.FiniteFree]
    {a : R →+* K} {b : R →+* L} (i : K →+* L) (h : i.comp a = b) :
    Function.Bijective (X.map i h) := by
  subst b
  have := FiniteFree.isFinite (X.bc a)
  exact (X.bc a).map_bijective_finite_ac ((X.bc a).pt_finite _) i


lemma finrank_order (X : Sch R) [X.FiniteFree] (x : Spec (.of R)) :
    X.scheme.hom.finrank x = X.finOrder := by
  have := FiniteFree.isFinite X
  have := FiniteFree.flat X
  rw [← Scheme.Hom.finrank_comp_left_of_isIso (inv X.funcProbe),
    ← X.funcProbe_over, IsIso.inv_hom_id_assoc]
  refine (Scheme.Hom.finrank_SpecMap_algebraMap R X.Func x).trans ?_
  change PrimeSpectrum R at x
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id]
  rfl

end Sch

namespace GS

lemma pt_finite (G : GS R) [G.FiniteFree] (f : R →+* K) : Finite (G.pt f) :=
  G.space.pt_finite _

lemma finiteFree_iff_pt_finite (G : GS K) [G.LocallyFiniteType]
    [IsAlgClosed L] (a : K →+* L) :
    G.FiniteFree ↔ Finite (G.pt a) :=
  G.space.finiteFree_iff_pt_finite a

lemma map_bijective_ac [IsAlgClosed K] (G : GS R) [G.FiniteFree]
    {a : R →+* K} {b : R →+* L} (i : K →+* L) (h : i.comp a = b) :
    Function.Bijective (G.map i h) :=
  G.space.map_bijective_ac i h


namespace FpqcExact

variable {A G H : GS R} {i : A ⟶ G} {p : G ⟶ H}
    (h : FpqcExact i p) [A.FiniteFree]
include h

lemma finite_flat : IsFinite p.scheme.left ∧ Flat p.scheme.left :=
  ⟨h.prop (@IsFinite) (Sch.FiniteFree.isFinite _),
    h.prop (@Flat) (Sch.FiniteFree.flat _)⟩

lemma finrank (y : H.scheme.left) : p.scheme.left.finrank y = A.finOrder := by
  obtain ⟨x,rfl⟩ := h.surjective.1 y
  obtain ⟨_,_⟩ := h.finite_flat
  have := Sch.FiniteFree.isFinite A.space
  have := Sch.FiniteFree.flat A.space
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ h.torsor.scheme x).symm.trans
    ((Scheme.Hom.finrank_of_isPullback _ _ _ _ (Sch.isPullback_prod A.space G.space) x).trans
      (Sch.finrank_order _ _))


lemma quasi_inverse :
    ∃ q : H ⟶ G, p ≫ q = A.finOrder • 𝟙 G ∧ q ≫ p = A.finOrder • 𝟙 H := by
  obtain ⟨q,hq⟩ := h.desc (A.finOrder • 𝟙 G) (by
    rw [Preadditive.comp_nsmul, Category.comp_id,
      ← Category.id_comp i, ← Preadditive.nsmul_comp, nsmul_finOrder, zero_comp])
  have := h.epi
  exact ⟨q,hq, (cancel_epi p).mp (by
    rw [← Category.assoc, hq, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      Category.id_comp, Category.comp_id])⟩

lemma isIsogeny [Nontrivial R] : p.IsIsogeny :=
  ⟨_, A.finOrder_pos, h.quasi_inverse⟩

end FpqcExact


lemma card_pt_ac (G : GS K) [G.FiniteFree] [IsAlgClosed L] (a : K →+* L) :
    Nat.card (G.pt a) = Nat.card (G.pts (AlgebraicClosure K)) := by
  let := a.toAlgebra
  let i : AlgebraicClosure K →ₐ[K] L := IsAlgClosed.lift
  exact (Nat.card_congr (Equiv.ofBijective _ (G.map_bijective_ac _ i.comp_algebraMap))).symm

namespace FpqcExact

variable {A G H : GS K} {i : A ⟶ G} {p : G ⟶ H}
    (h : FpqcExact i p) [A.FiniteFree]
include h

lemma card_fiber [IsAlgClosed L] {a : K →+* L} (y : H.pt a) :
    Nat.card {x // p.space.app a x = y} = Nat.card (A.pt a) := by
  obtain ⟨hf,-⟩ := h.finite_flat
  have := h.surjective
  obtain ⟨x,hx⟩ := Sch.surjective_app_ac p.space _ y
  change G.pt a at x
  change p.app a x = y at hx
  change Nat.card {z // p.app a z = y} = _
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun w ↦ ⟨i.app a w + x, ?_⟩) ⟨?_,?_⟩)
  · rw [map_add, (h.exact a _).mpr ⟨w,rfl⟩, zero_add, hx]
  · exact fun _ _ e ↦ h.injective _ (add_right_cancel (Subtype.mk.inj e))
  · rintro ⟨z,hz⟩
    obtain ⟨w,hw⟩ := (h.exact a (z-x)).mp (by rw [map_sub, hz, hx, sub_self])
    exact ⟨w, Subtype.ext (eq_sub_iff_add_eq.mp hw)⟩


variable [AlgebraicGeometry.IsIntegral G.scheme.left] [AlgebraicGeometry.IsIntegral H.scheme.left]

lemma genericDegree [IsDominant p.scheme.left] : p.space.genericDegree = A.finOrder := by
  obtain ⟨_,_⟩ := h.finite_flat
  exact p.space.finrank_generic.symm.trans (h.finrank _)

lemma card_pt_mul [IsAlgClosed L] (a : K →+* L) (q : ℕ) [ExpChar K q] :
    ∃ n : ℕ, Nat.card (A.pt a) * q ^ n = A.finOrder := by
  obtain ⟨_, -⟩ := h.finite_flat
  have := h.surjective
  let j := algebraMap H.space.ff (AlgebraicClosure H.space.ff)
  have := expChar_of_injective_ringHom (j.comp (algebraMap K _)).injective q
  obtain ⟨n,e⟩ := p.space.card_fiber_generic_mul (H.space.generic_eta.map j rfl) q
  rw [h.genericDegree, h.card_fiber, A.card_pt_ac] at e
  exact ⟨n, by rwa [A.card_pt_ac]⟩

lemma card_pt_eq [IsAlgClosed L] [FormallyUnramified p.scheme.left] (a : K →+* L) :
    Nat.card (A.pt a) = A.finOrder := by
  obtain ⟨_, -⟩ := h.finite_flat
  have := h.surjective
  let j := algebraMap H.space.ff (AlgebraicClosure H.space.ff)
  have e := p.space.card_fiber_generic_eq (H.space.generic_eta.map j rfl)
  rw [h.genericDegree, h.card_fiber, A.card_pt_ac] at e
  rwa [A.card_pt_ac]

end FpqcExact


/-- A finite flat surjective homomorphism (stronger than `IsIsogeny` over fields). -/
structure NatHom.IsFiniteIsogeny {G H : GS R} (u : G ⟶ H) : Prop where
  finite : IsFinite u.scheme.left
  flat : Flat u.scheme.left
  surjective : Surjective u.scheme.left

namespace NatHom.IsFiniteIsogeny

section

variable {G H J : GS R} {u : G ⟶ H} (h : u.IsFiniteIsogeny)

lemma of_iso (u : G ⟶ H) [IsIso u] : u.IsFiniteIsogeny :=
  have := (isIso_scheme_iff u).mpr inferInstance
  ⟨inferInstance, inferInstance, inferInstance⟩

include h

lemma dominant : IsDominant u.scheme.left :=
  have := h.surjective
  inferInstance

lemma exact : FpqcExact (kerι u) u := by
  obtain ⟨_,_,_⟩ := h
  exact FpqcExact.ker (Sch.fpqcEpi_flat u.space (.inl inferInstance))

lemma comp {v : H ⟶ J} (k : v.IsFiniteIsogeny) : (u ≫ v).IsFiniteIsogeny := by
  obtain ⟨_,_,_⟩ := h
  obtain ⟨_,_,_⟩ := k
  constructor <;> rw [scheme_comp, Over.comp_left] <;> infer_instance

lemma bc (a : R →+* S) : (u.bc a).IsFiniteIsogeny :=
  ⟨prop_bc _ _ h.finite _, prop_bc _ _ h.flat _, prop_bc _ _ h.surjective _⟩


lemma surjective_app [IsAlgClosed K] (f : R →+* K) : Function.Surjective (u.app f) := by
  obtain ⟨_,_,_⟩ := h
  exact Sch.surjective_app_ac u.space f

lemma finiteFree [IsLocalRing R] : (ker u).FiniteFree :=
  finiteFree_ker_of_finite_flat _ h.finite h.flat

lemma isIsogeny [IsLocalRing R] : u.IsIsogeny :=
  have := h.finiteFree
  h.exact.isIsogeny

omit h in
lemma of_bc_ff {a : R →+* S} (ha : a.FaithfullyFlat) (h : (u.bc a).IsFiniteIsogeny) :
    u.IsFiniteIsogeny :=
  ⟨descend_left _ ha _ h.finite, descend_left _ ha _ h.flat, descend_left _ ha _ h.surjective⟩

end

variable {G H J : GS K} {u : G ⟶ H} (h : u.IsFiniteIsogeny)

lemma of_bc {a : K →+* L} (h : (u.bc a).IsFiniteIsogeny) : u.IsFiniteIsogeny :=
  of_bc_ff (ff_field a) h

lemma of_dom [H.IsSmooth] (hf : IsFinite u.scheme.left) (hd : IsDominant u.scheme.left) :
    u.IsFiniteIsogeny := by
  have : LocallyOfFiniteType G.scheme.hom := by rw [← Over.w u.scheme]; infer_instance
  have : G.LocallyFiniteType := ⟨G.model, this⟩
  exact ⟨hf,(flat_surj_dom_qc u).1,(flat_surj_dom_qc u).2⟩


section

variable [AlgebraicGeometry.IsIntegral G.scheme.left] [AlgebraicGeometry.IsIntegral H.scheme.left]
include h

lemma genericDegree [IsDominant u.scheme.left] :
    u.space.genericDegree = (ker u).finOrder :=
  have := h.finiteFree
  h.exact.genericDegree

lemma finOrder_comp [AlgebraicGeometry.IsIntegral J.scheme.left] {v : H ⟶ J}
    (k : v.IsFiniteIsogeny) :
    (ker (u ≫ v)).finOrder = (ker u).finOrder * (ker v).finOrder := by
  have := h.dominant
  have := k.dominant
  have := (h.comp k).dominant
  rw [← h.genericDegree, ← k.genericDegree, ← (h.comp k).genericDegree]
  exact Sch.genericDegree_comp u.space v.space

lemma dim_eq [H.LocallyFiniteType] : G.dim = H.dim := by
  have := h.finite
  have : LocallyOfFiniteType G.scheme.hom := by rw [← Over.w u.scheme]; infer_instance
  exact u.space.dim_eq_iff_dom.mpr h.dominant

lemma card_ker_mul [IsAlgClosed L] (a : K →+* L) (q : ℕ) [ExpChar K q] :
    ∃ n : ℕ, Nat.card ((ker u).pt a) * q ^ n = (ker u).finOrder :=
  have := h.finiteFree
  h.exact.card_pt_mul a q

lemma card_ker_eq [FormallyUnramified u.scheme.left] [IsAlgClosed L] (a : K →+* L) :
    Nat.card ((ker u).pt a) = (ker u).finOrder :=
  have := h.finiteFree
  h.exact.card_pt_eq a

end


include h in
lemma isIso_iff : IsIso u ↔ (ker u).finOrder = 1 := by
  have := h.finiteFree
  have := h.flat
  have := h.finite
  rw [← isIso_scheme_iff, Scheme.Hom.isIso_iff_finrank_eq]
  exact ⟨fun e ↦ (h.exact.finrank (Classical.choice H.field_nonempty)).symm.trans
    (congrFun e _), fun e ↦ funext fun _ ↦ (h.exact.finrank _).trans e⟩

end NatHom.IsFiniteIsogeny

lemma FiniteType.of_closed {G H : GS R} (i : G ⟶ H)
    [H.FiniteType] [IsClosedImmersion i.scheme.left] : G.FiniteType :=
  have : LocallyOfFiniteType G.scheme.hom := by rw [← Over.w i.scheme]; infer_instance
  have : QuasiCompact G.scheme.hom := by rw [← Over.w i.scheme]; infer_instance
  ⟨G.model, inferInstanceAs (LocallyOfFiniteType G.scheme.hom), this⟩

lemma ker_ft {G H : GS K} [G.FiniteType] (u : G ⟶ H) : (ker u).FiniteType :=
  have := H.separated_field
  have := isClosedImmersion_kerι u
  FiniteType.of_closed (kerι u)

namespace NatHom.IsFiniteIsogeny

variable {G H : GS K} [G.IsSmooth] [G.GeomConnected] [G.FiniteType]
    [H.IsSmooth] [H.GeomConnected] {u : G ⟶ H}

omit [G.FiniteType] in
lemma of_finite (hf : IsFinite u.scheme.left) (hd : H.dim ≤ G.dim) :
    u.IsFiniteIsogeny :=
  have := G.integral_of_smooth_conn
  have := H.integral_of_smooth_conn
  of_dom hf (u.space.dominant_of_dim hd)


lemma of_ker (hf : (ker u).FiniteFree) (hd : H.dim ≤ G.dim) :
    u.IsFiniteIsogeny :=
  of_finite (finite_of_ker u ((finiteFree_iff_finite _).mp hf)) hd

lemma of_ker_pt [IsAlgClosed L] (a : K →+* L) (hf : Finite ((ker u).pt a))
    (hd : H.dim ≤ G.dim) : u.IsFiniteIsogeny :=
  have := ker_ft u
  of_ker (((ker u).finiteFree_iff_pt_finite a).mpr hf) hd

lemma iff_ker_pt [IsAlgClosed L] (a : K →+* L) (hd : H.dim ≤ G.dim) :
    u.IsFiniteIsogeny ↔ Finite ((ker u).pt a) :=
  ⟨fun h ↦ have := h.finiteFree; (ker u).pt_finite _, fun h ↦ of_ker_pt a h hd⟩

end NatHom.IsFiniteIsogeny

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
