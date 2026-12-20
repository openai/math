module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Present
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Fpqc

/-!
# Field descent of the universal property

The neutral functor satisfies descent under algebraic extension.
For a based candidate universal family to represent it, this may likewise
be checked after extension.
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open Limits

variable {k K : Type} [Field k] [Field K] {X Y : SchFT k} {X' : SchFT K}
  {T U V : Over (Sp k)} {Z : Scheme.{0}}
  {x : star k ⟶ X}
  {Y' : SchFT K} {T' U' : Over (Sp K)} {i : Sp K ⟶ Sp k}

attribute [local implicit_reducible] SFT.prod SFT.baseChange

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
variable {A D : AGp (Sp k)} {D' : AGp (Sp K)} {P : Lines X (over D.alg)}

private lemma desc_morphism (f : U ⟶ T) [EffectiveEpi f.left]
    (g : U ⟶ V) (h : pullback.fst f f ≫ g = pullback.snd f f ≫ g) :
    ∃ d, f ≫ d = g := by
  have hp : IsPullback (pullback.fst f f).left (pullback.snd f f).left f.left f.left :=
    (IsPullback.of_hasPullback f f).map (Over.forget _)
  have comp : (pullback.fst f f).left ≫ g.left = (pullback.snd f f).left ≫ g.left :=
    congrArg Over.Hom.left h
  have matchings {Z : Scheme.{0}} (a b : Z ⟶ U.left) (h : a ≫ f.left = b ≫ f.left) :
      a ≫ g.left = b ≫ g.left := by
    simpa only [hp.lift_fst_assoc, hp.lift_snd_assoc] using (hp.lift a b h) ≫= comp
  let d := EffectiveEpi.desc f.left g.left matchings
  have fd : f.left ≫ d = g.left := EffectiveEpi.fac ..
  refine ⟨Over.homMk d ?_, ?_⟩
  · rw [← cancel_epi f.left, ← Category.assoc, fd, Over.w, Over.w]
  · ext : 1
    exact fd

lemma prod_pb (T U : Over (Sp k)) :
    IsPullback (prod.fst : T ⨯ U ⟶ T).left (prod.snd : T ⨯ U ⟶ U).left T.hom U.hom :=
  Over.isPullback_of_binaryFan_isLimit _ (limit.isLimit _)

private local instance (T : Over (Sp k)) (i : Sp K ⟶ Sp k) :
    Flat (prod.fst : T ⨯ Over.mk i ⟶ T).left :=
  MorphismProperty.of_isPullback (prod_pb T (Over.mk i)).flip
    (inferInstanceAs (Flat i))

private local instance (T : Over (Sp k)) (i : Sp K ⟶ Sp k) :
    Surjective (prod.fst : T ⨯ Over.mk i ⟶ T).left :=
  MorphismProperty.of_isPullback (prod_pb T (Over.mk i)).flip
    (inferInstanceAs (Surjective i))

private local instance (T : Over (Sp k)) (i : Sp K ⟶ Sp k) :
    QuasiCompact (prod.fst : T ⨯ Over.mk i ⟶ T).left :=
  MorphismProperty.of_isPullback (prod_pb T (Over.mk i)).flip
    (inferInstanceAs (QuasiCompact i))

private lemma lifts_geo {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (i : Sp K ⟶ Sp k) [IsIntegralHom i] (j : Sp Ω ⟶ Sp k) :
    Nonempty (Over.mk j ⟶ Over.mk i) := by
  let := (Sp.pre i).toAlgebra
  let := (Sp.pre j).toAlgebra
  have hi : IsIntegralHom (Sp.map (Sp.pre i)) := by rw [Sp.map_pre]; infer_instance
  have : Algebra.IsIntegral k K := ⟨IsIntegralHom.SpecMap_iff.mp hi⟩
  let φ : K →ₐ[k] Ω := IsAlgClosed.lift
  have comp : φ.toRingHom.comp (Sp.pre i) = Sp.pre j :=
    RingHom.ext φ.commutes
  refine ⟨Over.homMk (Sp.map φ.toRingHom) ?_⟩
  change _ = j
  exact (congrArg (_ ≫ ·) (Sp.map_pre i).symm).trans (by rw [← Sp.map_comp, comp, Sp.map_pre])

lemma neutral_desc (i : Sp K ⟶ Sp k) [IsIntegralHom i] (L : Lines X T)
    (h : Neutral X (specializeLine X (prod.fst : T ⨯ Over.mk i ⟶ T) L)) :
    Neutral X L := by
  intro Ω _ _ j t
  obtain ⟨s⟩ := lifts_geo i j
  simpa only [specializeLine_specializeLine, prod.lift_fst] using h j (prod.lift t s)

section
variable [IsProjective X.π] [Smooth X.π] [ConnectedSpace X.X]

lemma injective_zero (i : Sp K ⟶ Sp k) :
    Function.Injective (specializeZero X x (prod.fst : T ⨯ Over.mk i ⟶ T)) := by
  intro L M h
  exact Subtype.ext (based_inj (prod.fst : T ⨯ Over.mk i ⟶ T)
    L.prop.2 M.prop.2 (congrArg Subtype.val h))

lemma descends_zero [FPQC] (i : Sp K ⟶ Sp k) [IsIntegralHom i]
    {p q : V ⟶ T ⨯ Over.mk i} (hp : IsPullback p q prod.fst prod.fst)
    (L : picZero X x (T ⨯ Over.mk i)) (h : specializeZero X x p L = specializeZero X x q L) :
    ∃ M, specializeZero X x prod.fst M = L := by
  obtain ⟨M,b,e⟩ := based_descends prod.fst hp L.prop.2 (congrArg Subtype.val h)
  exact ⟨⟨M, neutral_desc i M (by rw [e]; exact L.prop.1), b⟩, Subtype.ext e⟩

end

private lemma exists_down (s : T ⟶ Over.mk i) : ∃ T', T = down i T' :=
  ⟨Over.mk s.left, congrArg Over.mk (Over.w s).symm⟩

private lemma hom_surj (d : SFT.Cart i Y' Y) :
    Function.Surjective (fun g : T' ⟶ over Y' => downMap i g ≫ cartParam d) := by
  intro f
  let l := d.pb.lift f.left T'.hom (Over.w f)
  refine ⟨Over.homMk l (d.pb.lift_snd ..), ?_⟩
  ext : 1
  exact d.pb.lift_fst ..

variable {P₀ : Lines X (over Y)} {x' : star K ⟶ X'}

private lemma local_neutral (c : SFT.Cart i X' X) (d : SFT.Cart i Y' Y)
    (r : Presents X' x' Y' (baseLine c d P₀)) (s : T ⟶ Over.mk i)
    (f : T ⟶ over Y) : Neutral X (specializeLine X f P₀) := by
  obtain ⟨T',rfl⟩ := exists_down s
  obtain ⟨g,rfl⟩ := hom_surj d f
  apply (neutral_promote c _).mp
  rw [← specialize_baseLine]
  exact Neutral.specialize r.mem.1 _

private lemma local_lift (c : SFT.Cart i X' X) (d : SFT.Cart i Y' Y)
    (hx : x'.hom ≫ c.hom = i ≫ x.hom)
    (r : Presents X' x' Y' (baseLine c d P₀)) (s : T ⟶ Over.mk i)
    (L : Lines X T) (h : L ∈ picZero X x T) :
    ∃! f, specializeLine X f P₀ = L := by
  obtain ⟨T',rfl⟩ := exists_down s
  obtain ⟨g,e,u⟩ := r.lift (promote c T' L) (promoteZero c hx T' ⟨L,h⟩).prop
  simp only [specialize_baseLine, EmbeddingLike.apply_eq_iff_eq] at e u
  refine ⟨_,e,fun f hf => ?_⟩
  obtain ⟨g',rfl⟩ := hom_surj d f
  rw [u g' hf]

lemma presents_of_base [IsProjective X.π] [Smooth X.π] [ConnectedSpace X.X]
    [IsIntegralHom i] (c : SFT.Cart i X' X) (d : SFT.Cart i Y' Y)
    (hx : x'.hom ≫ c.hom = i ≫ x.hom) (b : Based X x P₀)
    (r : Presents X' x' Y' (baseLine c d P₀)) :
    Presents X x Y P₀ := by
  refine ⟨⟨neutral_desc i P₀ (local_neutral c d r prod.snd _), b⟩, ?_⟩
  intro T L h
  have lift (U : Over (Sp k)) (s : U ⟶ Over.mk i) (a : U ⟶ T) :=
    local_lift c d hx r s (specializeLine X a L) (specializeZero X x a ⟨L,h⟩).prop
  let a : T ⨯ Over.mk i ⟶ T := prod.fst
  obtain ⟨f,hf,u⟩ := lift _ prod.snd a
  have eq : pullback.fst a a ≫ f = pullback.snd a a ≫ f := by
    apply (lift _ (pullback.fst a a ≫ prod.snd) (pullback.fst a a ≫ a)).unique
    · rw [← specializeLine_specializeLine, hf, specializeLine_specializeLine]
    · rw [← specializeLine_specializeLine, hf, specializeLine_specializeLine, pullback.condition]
  obtain ⟨g,rfl⟩ := desc_morphism a f eq
  refine ⟨g,based_inj a (b.specialize _) h.2 (by rwa [specializeLine_specializeLine]), ?_⟩
  intro g' e
  have ee : a ≫ g' = a ≫ g :=
    u _ (by beta_reduce; rw [← specializeLine_specializeLine, e])
  ext : 1
  exact (cancel_epi a.left).mp (congrArg Over.Hom.left ee)

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
