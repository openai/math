module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Function

/-! # Optimal frames -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

open IsLocalRing

variable {R K A B Q : Type} [CommRing R] [Field K] [Algebra R K]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Field Q] [Algebra R Q]
    {G : GS K}

lemma factor_range {i : A →ₐ[R] Q} {j : B →ₐ[R] Q}
    (hj : Function.Injective j) (h : i.range ≤ j.range) :
    ∃ u : A →ₐ[R] B, j.comp u = i :=
  let e := AlgEquiv.ofInjective j hj
  let f := i.codRestrict j.range (fun x => h ⟨x,rfl⟩)
  ⟨e.symm.toAlgHom.comp f, AlgHom.ext
    (fun x => congrArg Subtype.val (e.apply_symm_apply (f x)))⟩

variable [IsDomain R] [IsDiscreteValuationRing R] {n : ℕ}

namespace Frame

variable (F : Frame R G n)

abbrev p : Ideal F.U := Ideal.span {varpi R F.U}

lemma isp : IsCenter R F.p := .of_prime F.prime

instance : F.p.IsPrime := F.isp.prime

abbrev D := Localization.AtPrime F.p

instance : IsDomain F.D := domain_at R F.p

instance : IsDiscreteValuationRing F.D := F.isp.dvr_at

instance : Module.IsTorsionFree R F.D := tf_at F.p

lemma maximal : maximalIdeal F.D = Ideal.span {varpi R F.D} := F.isp.maximal_at

lemma nonunit : ¬ IsUnit (varpi R F.D) := F.isp.prime_at.not_isUnit

abbrev toD : F.U →ₐ[R] F.D := alg R _ _

lemma toD_fe : FE F.toD := fe_loc F.p.primeCompl

lemma liftD [IsLocalRing A] {f : F.U →ₐ[R] A} (h : Centered f) :
    ∃ g : F.D →ₐ[R] A, g.comp F.toD = f := by
  have e : center f = F.p := le_antisymm (h.2 F.isp.1 h.1.2) h.1.2
  exact ⟨_,atLift_comp F.p f e⟩

variable [IsFractionRing R K] (L : FunctionField R G)

def j : F.D →ₐ[R] L.Q :=
  (L.birational (J.map F.toD F.x) (F.opens.localize F.p.primeCompl)).choose

def i : F.U →ₐ[R] L.Q := (F.j L).comp F.toD

private lemma j_spec :
    J.map (F.i L) F.x = L.eta ∧ Function.Injective (F.j L) ∧ DenseFrac (F.j L) :=
  (L.birational (J.map F.toD F.x) (F.opens.localize F.p.primeCompl)).choose_spec

lemma i_map : J.map (F.i L) F.x = L.eta := (F.j_spec L).1

lemma j_inj : Function.Injective (F.j L) := (F.j_spec L).2.1

lemma i_spec : Function.Injective (F.i L) ∧ DenseFrac (F.i L) :=
  let ⟨_,he,h⟩ := L.birational F.x F.opens
  F.opens.mono L.unit (he.trans (F.i_map L).symm) ▸ h

lemma i_fg : (F.i L).range.FG := by
  have := (Algebra.FiniteType.out (R := R) (A := F.U)).map (F.i L)
  simpa using this

/-- The valuation (component) of the frame. -/
abbrev place : Subalgebra R L.Q := (F.j L).range

lemma val : Val (F.place L) := Val.of_range _ (F.j_inj L) (F.j_spec L).2.2 L.unit.ne_zero F.maximal

end Frame

open scoped TensorProduct

lemma Twin.centered [Algebra.Smooth R A] [Algebra.Smooth R B]
    {C : Type} [CommRing C] [Algebra R C] [Module.Flat R C] [Algebra.EssFiniteType R C]
    [IsLocalRing C] {a : A →ₐ[R] C} {b : B →ₐ[R] C} (h : Twin a b)
    (hc : IsCenter R (maximalIdeal C)) : Centered (pair a b) := by
  have : Algebra.EssFiniteType R (A ⊗[R] B) := .comp R A _
  exact hc.comap _ (FS.flat h)

variable [IsFractionRing R K]

namespace Frame

variable (L : FunctionField R G) (O : Ref R G n)

lemma place_compare [G.Separated] (F V : Frame R G n)
    (ho : F.order O ≤ V.order O) (h : (V.i L).range ≤ F.place L) :
    F.order O = V.order O ∧ V.place L = F.place L := by
  obtain ⟨g,hg⟩ := factor_range (F.j_inj L) h
  have he : J.map g V.x = J.map F.toD F.x :=
    J.map_inj _ (F.j_inj L) (by rw [← J.map_comp,hg,V.i_map]; exact (F.i_map L).symm)
  obtain ⟨ho,ht⟩ := F.compare O V F.nonunit ho _ (twin_scalar _ F.toD_fe.fs)
    g 0 (by rw [map_zero,zero_add,he])
  obtain ⟨u,hu⟩ := V.liftD (ht.centered (F.maximal.symm ▸ IsCenter.of_prime F.isp.prime_at)).snd
  have : V.j L = (F.j L).comp u := by
    apply IsLocalization.algHom_ext V.p.primeCompl
    change V.i L = ((F.j L).comp u).comp V.toD
    rw [AlgHom.comp_assoc,hu,hg]
  refine ⟨ho,(V.val L).maximal_val (F.val L) ?_⟩
  rw [place,this]
  rintro _ ⟨x,rfl⟩
  exact ⟨u x,rfl⟩

/-- Optimal frames: those of minimal order. -/
def Optimal (F : Frame R G n) : Prop := ∀ V : Frame R G n, F.order O ≤ V.order O

variable [AlgebraicGeometry.UniversallyClosed G.space.scheme.hom]
    [AlgebraicGeometry.Smooth G.space.scheme.hom] [PerfectField (ResidueField R)]

include O in
lemma cover (S : Subalgebra R L.Q) (h : Val S) :
    ∃ F : Frame R G n, (F.i L).range ≤ S := by
  have := h.valuation
  obtain ⟨x,hx⟩ := valuation_lift S.val Subtype.val_injective h.dense L.unit L.eta
  obtain ⟨F,f,hf⟩ := O.smoothen h.maximal x
  have : F.i L = S.val.comp f := F.opens.mono L.unit (by rw [F.i_map,J.map_comp,hf,hx])
  refine ⟨F,?_⟩
  rw [this]
  rintro _ ⟨_,rfl⟩
  exact Subtype.property _

/-- There are optimal frames and a finite list of them realizes all
optimal valuations. -/
lemma finite_optimal [G.Separated] :
    ∃ s : Finset (Frame R G n), s.Nonempty ∧ (∀ V ∈ s, Optimal O V) ∧
      ∀ F, Optimal O F → ∃ V ∈ s, V.place L = F.place L := by
  classical
  obtain ⟨t,ht⟩ := Val.finite_cover _ (fun F => i_fg F L) (cover L O)
  obtain ⟨F,hF,hmin⟩ := t.exists_min_image (fun F => F.order O)
    (let ⟨V,hV,_⟩ := ht _ (O.frame.val L); ⟨V,hV⟩)
  have ho : Optimal O F := by
    intro V
    obtain ⟨W,hW,h⟩ := ht _ (V.val L)
    refine (hmin W hW).trans ?_
    rcases le_total (W.order O) (V.order O) with e|e
    · exact e
    · exact (place_compare L O _ _ e h).1.ge
  refine ⟨t.filter (Optimal O), ⟨F,Finset.mem_filter.mpr ⟨hF,ho⟩⟩,
    fun _ h => (Finset.mem_filter.mp h).2,fun V hv => ?_⟩
  obtain ⟨W,hW,h⟩ := ht _ (V.val L)
  obtain ⟨he,hp⟩ := place_compare L O _ _ (hv W) h
  exact ⟨W,Finset.mem_filter.mpr ⟨hW,fun U => he.ge.trans (hv U)⟩,hp⟩

end Frame

namespace Frame

variable (O : Ref R G n)

/-- Comparison with W at one component: a formally étale map to
the frame trait agreeing on generic fibres. -/
structure Bridge (F : Frame R G n) (w : J R G A) where
  g : A →ₐ[R] F.D
  fe : FE g
  eq : J.map g w = J.map F.toD F.x

variable {F : Frame R G n} {w : J R G A} {C : Type} [CommRing C] [Algebra R C]

omit [IsFractionRing R K] in
lemma Bridge.twin (e : Bridge F w) (a : B →ₐ[R] C) (b : F.D →ₐ[R] C) :
    Twin a (b.comp e.g) ↔ Twin a (b.comp F.toD) := by
  rw [twin_transfer _ _ e.fe,twin_transfer _ _ F.toD_fe]

omit [IsFractionRing R K] in
lemma Bridge.ident (e : Bridge F w) (b : F.D →ₐ[R] C) :
    J.map (b.comp e.g) w = J.map (b.comp F.toD) F.x := by
  rw [J.map_comp,J.map_comp,e.eq]

structure Combined (w : J R G A) : Prop where
  bridge : ∀ F, Optimal O F → Nonempty (Bridge F w)
  cover : ∀ {C} [CommRing C] [Algebra R C] [IsLocalRing C]
    (f : A →ₐ[R] C), Centered f →
      ∃ (F : Frame R G n) (e : Bridge F w) (b : F.D →ₐ[R] C),
        Optimal O F ∧ b.comp e.g = f

variable {O}
variable [AlgebraicGeometry.Smooth G.space.scheme.hom]
    [PerfectField (ResidueField R)] [Algebra.Smooth R A]

lemma Combined.test [Algebra.Smooth R B] (h : Combined O w)
    [IsDomain C] [ValuationRing C] [Module.Flat R C]
    [Algebra.EssFiniteType R C] [Algebra B C] [IsScalarTower R B C] [Algebra.FormallySmooth B C]
    (hc : maximalIdeal C = Ideal.span {varpi R C}) (y : J R G B)
    (f : A →ₐ[R] C) (hf : Twin (alg R B C) f) :
    ∃ f', J.map f' w = J.map (alg R B C) y + J.map f w ∧
      Centered (pair (alg R B C) f') := by
  have hm : IsCenter R (maximalIdeal C) := ⟨⟨inferInstance,hc.ge⟩,
    fun _ hq _ => hc.le.trans hq.2⟩
  obtain ⟨F,e,b,ho,rfl⟩ := h.cover f (hf.centered hm).snd
  rw [e.twin] at hf
  rw [e.ident]
  obtain ⟨V,g,hg⟩ := O.smoothen hc (J.map (alg R B C) y + J.map (b.comp F.toD) F.x)
  have hn : ¬ IsUnit (varpi R C) := hm.contains
  obtain ⟨he,ht⟩ := F.compare O V hn (ho V) _ hf g y hg
  obtain ⟨e'⟩ := h.bridge V (fun U => he.ge.trans (ho U))
  obtain ⟨b',rfl⟩ := V.liftD (ht.centered hm).snd
  exact ⟨b'.comp e'.g,(e'.ident b').trans hg,((e'.twin _ _).mpr ht).centered hm⟩

lemma Combined.translates (h : Combined O w) : w.Translates := by
  intro B _ _ _ y C _ _ _ _ i t ht
  let P := B ⊗[R] A
  let p := center (pair i t)
  let D := Localization.AtPrime p
  have : Algebra.Smooth R P := .comp R B P
  have hp : IsCenter R p := ht
  have := domain_at R p
  have := tf_at (R := R) p
  have := hp.dvr_at
  let f := (alg R P D).comp (snd R B A)
  have hf : Twin (alg R B D) f := twin_loc p.primeCompl
  let a := atLift p (pair i t) rfl
  have hi : a.comp (alg R B D) = i := by
    change a.comp ((alg R P D).comp (fst R B A)) = _
    rw [← AlgHom.comp_assoc, atLift_comp, pair_fst]
  have ht' : a.comp f = t := by
    unfold f; rw [← AlgHom.comp_assoc, atLift_comp, pair_snd]
  obtain ⟨g,hg,hg'⟩ := h.test hp.maximal_at y f hf
  refine ⟨a.comp g,?_,?_⟩
  · rw [J.map_comp,hg,map_add,← J.map_comp,hi,← J.map_comp,ht']
  · have hh := (Centered.comp_iff _ a).mpr hg'
    rwa [comp_pair,hi] at hh

end Frame

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron
