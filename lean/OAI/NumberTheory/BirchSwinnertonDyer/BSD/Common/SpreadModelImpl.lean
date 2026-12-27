module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Stable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UniformComponents
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TranslateFlat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SchematicImage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl

/-!
# Spreading out smooth group schemes with geometrically connected fibers
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

open Filter

namespace GS

variable {K L : Type} [Field K] [Field L]

variable {G : GS K} {N : ℕ}

lemma factorial_support (h : ComponentBound.Bound G.scheme.left N)
    (x : G.pts K) :
    G.space.support (N.factorial • x) ∈ connectedComponent (G.space.support (0 : G.pts K)) := by
  simpa only [zero_smul] using ComponentBound.orbit h
    (G.translate x).scheme.left.continuous (G.translate x).scheme.left.surjective
    (fun n => G.space.support (n • x)) (fun n => by rw [translate_scheme, succ_nsmul])

set_option backward.isDefEq.respectTransparency false in
lemma factorial_support_field (h : G.space.FiberDensity N)
    {a : K →+* L} (x : G.pt a) :
    G.space.support (N.factorial • x) ∈ connectedComponent (G.space.support (0 : G.pts K)) := by
  set y : (G.bc a).pts L := x
  have e : G.space.support (0 : G.pt a) = G.space.support (0 : G.pts K) := by
    rw [← map_zero (G.map (f := .id K) (g := a) a rfl)]
    exact Sch.support_map a rfl _
  rw [← e, ← Sch.support_bc (X := G.space) a (.id L) (N.factorial • y), ← Sch.support_bc (X := G.space) a (.id L)
    (0 : (G.bc a).pts L)]
  exact (G.space.bcProj a).continuous.mapsTo_connectedComponent _ (factorial_support (h.bound a) y)

lemma connected_factorial (h : G.space.FiberDensity N)
    (hs : Surjective ((N.factorial • 𝟙 G : G ⟶ G)).scheme.left) :
    ConnectedSpace G.scheme.left := by
  have e : connectedComponent (G.space.support (0 : G.pts K)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨q,rfl⟩ := hs.surj p
    obtain ⟨L,_,a,x,rfl⟩ := Sch.exists_support_field q
    rw [← Sch.support_app]
    exact factorial_support_field h x
  exact connectedSpace_iff_univ.mpr (e ▸ isConnected_connectedComponent)

/-- If there is a uniform fiber-density bound `N` then surjectivity of `[N!]`
implies geometric connectedness of every fiber. -/
lemma geomConnected_factorial {G : GS R}
    (h : G.space.FiberDensity N)
    (hs : Surjective ((N.factorial • 𝟙 G : G ⟶ G)).scheme.left) :
    G.GeomConnected := by
  refine ⟨G.model, ⟨?_⟩⟩
  intro L _ f Z p q sq
  obtain ⟨a,rfl⟩ : ∃ a : R →+* L, spMap a = f := ⟨_,spMap_spPreimage f⟩
  have : ConnectedSpace (G.space.bc a).scheme.left :=
    connected_factorial (h.bc a) (prop_bc (@Surjective) _ hs a)
  let e := ((G.space.isPullback_bc a).isoIsPullback _ _ sq).hom
  exact e.surjective.connectedSpace e.continuous

end GS

namespace RingNet

variable {K : Type} [Field K] {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]

/-- Spreading geometric connectedness assuming divisibility. -/
lemma Base.geomConnected {D : RingNet I S} {a : R →+* S} (b : D.Base a)
    {G : GS R} (h : G.space.FP) [(G.bc a).IsSmooth]
    (hs : ∀ n : ℕ, 0 < n → Surjective (n • 𝟙 (G.bc a) : G.bc a ⟶ _).scheme.left) :
    ∀ᶠ i in atTop, (G.bc (b.of i)).GeomConnected := by
  obtain ⟨i,hi⟩ := (spreadable_smooth.obj b h
    (inferInstanceAs (Smooth (G.bc a).scheme.hom))).exists
  have := (h.bc (b.of i)).qc
  obtain ⟨N,hN⟩ := Sch.exists_fiberDensity (G.space.bc (b.of i))
  filter_upwards [eventually_ge_atTop i,
    spreadable_surjective.holds b h h (N.factorial • 𝟙 G : G ⟶ G).space
      (hs _ N.factorial_pos)] with j hij hj
  exact GS.geomConnected_factorial (N := N) (by rw [← b.map_of hij]; exact hN.bc _) hj

variable [CharZero K]

lemma Base.smooth_model {D : RingNet I K} {a : R →+* K} (b : D.Base a)
    {G : GS R} (h : G.space.FP) [(G.bc a).IsSmooth] [(G.bc a).GeomConnected] :
    ∀ᶠ i in atTop,
      (G.bc (b.of i)).IsSmooth ∧ (G.bc (b.of i)).GeomConnected ∧
      (G.bc (b.of i)).Separated ∧
      (IsProper (G.bc a).scheme.hom → IsProper (G.bc (b.of i)).scheme.hom) := by
  have := (G.bc a).finiteType_of_space_fp (h.bc a)
  have hc := b.geomConnected h (fun n hn => by
    have := (G.bc a).nsmul_etale n (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne'))
    exact GS.surjective_flat _)
  have := (G.bc a).separated_field
  have hp : ∀ᶠ i in atTop, IsProper (G.bc a).scheme.hom → IsProper (G.bc (b.of i)).scheme.hom := by
    by_cases hp : IsProper (G.bc a).scheme.hom
    · exact (spreadable_isProper.obj b h hp).mono fun _ hi _ => hi
    · exact Eventually.of_forall fun _ hi => (hp hi).elim
  filter_upwards [spreadable_smooth.obj b h (inferInstanceAs (Smooth (G.bc a).scheme.hom)),
    hc, spreadable_isSeparated.obj b h (inferInstanceAs (IsSeparated (G.bc a).scheme.hom)), hp]
    with i hs hc' hsep hp'
  exact ⟨⟨_,hs⟩,hc',⟨_,hsep⟩,hp'⟩

lemma descend_smooth (D : RingNet I K)
    (G : GS K) [G.FiniteType] [G.IsSmooth] [G.GeomConnected] :
    ∃ i, ∃ H : GS (D.obj i), H.FiniteType ∧ H.IsSmooth ∧ H.GeomConnected ∧ H.Separated ∧
      (IsProper G.scheme.hom → IsProper H.scheme.hom) ∧ Nonempty (H.bc (D.ι i) ≅ G) := by
  obtain ⟨i,X,h,⟨e⟩⟩ := D.descend_group G G.space_fp_of_finiteType
  have := GS.IsSmooth.of_iso e
  have := GS.GeomConnected.of_iso e
  let b := D.tailBase i
  obtain ⟨j,hs,hc,hsep,hp⟩ := (b.smooth_model h).exists
  refine ⟨j.val, X.bc (D.map j.le), GS.finiteType_of_space_fp _ (h.bc _),
    hs,hc,hsep,fun _ => hp ?_,?_⟩
  · rw [← Over.w e.hom.scheme]
    have := (GS.isIso_scheme_iff e.hom).mpr inferInstance
    infer_instance
  · change Nonempty (X.bc ((D.ι _).comp (D.map j.le)) ≅ G)
    rw [D.ι_map]
    exact ⟨e⟩

end RingNet

open scoped nonZeroDivisors

/-- After shrinking the base one can find a smooth separated finite type
model with geometrically connected fibers; proper if the generic fiber is. -/
lemma GS.exists_model_away_impl (R K : Type) [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] [CharZero K]
    (G : GS K) [G.FiniteType] [G.IsSmooth] [G.GeomConnected] :
    ∃ a : R, ∃ ha : a ∈ R⁰, ∃ H : GS (Localization.Away a),
      H.FiniteType ∧ H.IsSmooth ∧ H.GeomConnected ∧ H.Separated ∧
      (IsProper G.scheme.hom → IsProper H.scheme.hom) ∧
      Nonempty (H.bc (RingNet.locι K R⁰ a ha) ≅ G) := by
  obtain ⟨i,h⟩ := (RingNet.locNet K R⁰).descend_smooth G
  exact ⟨i.val,i.mem,h⟩

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
