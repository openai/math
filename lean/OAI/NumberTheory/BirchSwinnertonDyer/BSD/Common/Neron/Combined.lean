module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Subalg

/-!
# The dense affine chart

We shrink the subalgebra of the previous file around its optimal centers,
achieving smoothness and the combined-chart translation criterion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

open IsLocalRing

section

variable {R A B D Q : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing D] [Field Q]
    [Algebra R A] [Algebra R B] [Algebra R D] [Algebra R Q]

lemma fe_bij {f : A →ₐ[R] B} (hf : Function.Bijective f) : FE f := by
  let := f.toRingHom.toAlgebra
  have : Algebra.Etale A B := RingHom.Etale.of_bijective (f := f.toRingHom) hf
  exact inferInstanceAs (Algebra.FormallyEtale A B)

lemma fe_second {f : A →ₐ[R] B} {g : B →ₐ[R] D}
    (hf : FE f) (h : FE (g.comp f)) : FE g := by
  let := f.toRingHom.toAlgebra
  have : Algebra.FormallyEtale A B := hf
  exact RingHom.FormallyEtale.of_comp (f := f.toRingHom)
    (inferInstanceAs (Algebra.FormallyUnramified A B)) h

section Germ

variable [IsLocalRing D]

/-- The target is the local ring at a prime. -/
def IsGerm (g : A →ₐ[R] D) : Prop :=
  Function.Bijective (atLift (center g) g rfl)

namespace IsGerm

lemma of_controls (g : A →ₐ[R] D) (j : D →ₐ[R] Q) (hj : Function.Injective j)
    (inj : Function.Injective (j.comp g)) (hc : Controls (j.comp g).range j.range) :
    IsGerm g := by
  let i := atLift (center g) g rfl
  let a := alg R A (Localization.AtPrime (center g))
  have he : (j.comp i).comp a = j.comp g := by rw [AlgHom.comp_assoc,atLift_comp]
  have : j.range ≤ (j.comp i).range := hc _ (by
    rw [← he]
    rintro _ ⟨x,rfl⟩
    exact ⟨a x,rfl⟩) (inverts_of_local i j hj)
  exact ⟨Function.Injective.of_comp (f := j)
    (lift_inj (center g).primeCompl (j.comp i) (by rwa [he])),
    fun x => let ⟨y,hy⟩ := this ⟨x,rfl⟩; ⟨y,hj hy⟩⟩

variable {g : A →ₐ[R] D}

def equiv (h : IsGerm g) : Localization.AtPrime (center g) ≃ₐ[R] D :=
  .ofBijective _ h

lemma smooth [Algebra.FormallySmooth R D] (h : IsGerm g) :
    Algebra.IsSmoothAt R (center g) :=
  Algebra.FormallySmooth.of_equiv h.equiv.symm

lemma factor [IsLocalRing B] (h : IsGerm g) (f : A →ₐ[R] B) (he : center f = center g) :
    ∃ u : D →ₐ[R] B, u.comp g = f := by
  have : h.equiv.symm.toAlgHom.comp g = alg R A (Localization.AtPrime (center g)) :=
    AlgHom.ext (fun x => h.equiv.symm_apply_eq.mpr
      (DFunLike.congr_fun (atLift_comp _ _ rfl) x).symm)
  exact ⟨(atLift _ _ he).comp h.equiv.symm.toAlgHom,by rw [AlgHom.comp_assoc,this,atLift_comp]⟩

lemma fe (h : IsGerm g) : FE g := by
  have : FE ((atLift (center g) g rfl).comp (alg R A _)) :=
    RingHom.FormallyEtale.comp
      (fe_loc (R := R) (center g).primeCompl) (fe_bij h)
  rwa [atLift_comp] at this

end IsGerm

end Germ

variable [IsDomain R] [IsDiscreteValuationRing R]

open PrimeSpectrum

/-- Shrink around a family of centers, deleting all the others. -/
lemma shrink_centers [Algebra.FiniteType R A]
    {ι : Type*} (p : ι → Ideal A) [∀ j, (p j).IsPrime]
    (hp : ∀ j, IsCenter R (p j)) (hs : ∀ j, Algebra.IsSmoothAt R (p j)) :
    ∃ a : A, Algebra.Smooth R (Localization.Away a) ∧ (∀ j, a ∉ p j) ∧
      ∀ q, IsCenter R q → a ∉ q → q ∈ Set.range p := by
  have : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have := Algebra.FiniteType.isNoetherianRing R A
  let X := {q : Ideal A | IsCenter R q}
  let T := Set.range p
  have hX : X.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing A _
  have sub : T ⊆ X := by rintro _ ⟨j,rfl⟩; exact hp j
  let Z := (Algebra.smoothLocus R A)ᶜ ∪ ⋃ q ∈ X \ T, zeroLocus (q : Set A)
  have : IsClosed Z := Algebra.isOpen_smoothLocus.isClosed_compl.union
    ((hX.sdiff).isClosed_biUnion (fun _ _ => isClosed_zeroLocus _))
  obtain ⟨s,he⟩ := (isClosed_iff_zeroLocus Z).mp this
  let I := Ideal.span s
  have mem (x : PrimeSpectrum A) : x ∈ Z ↔ I ≤ x.asIdeal := by
    rw [he,mem_zeroLocus,← Ideal.span_le]
  have : ¬ (I : Set A) ⊆ ⋃ q ∈ T, (q : Set A) := by
    rw [Ideal.subset_union_prime_finite (hX.subset sub) (f := fun q => q) ⊥ ⊥
      (fun _ ht _ _ => IsCenter.prime (sub ht))]
    rintro ⟨_,⟨j,rfl⟩,hle⟩
    rcases (mem ⟨p j,inferInstance⟩).mpr hle with h|h
    · exact h (hs j)
    · obtain ⟨q,⟨hq,hn⟩,hz⟩ := Set.mem_iUnion₂.mp h
      have hl : q ≤ p j := hz
      exact hn ⟨j,le_antisymm ((hp j).2 hq.1 hl) hl⟩
  obtain ⟨a,ha,hn⟩ := Set.not_subset.mp this
  refine ⟨a,Algebra.basicOpen_subset_smoothLocus_iff_smooth.mp ?_,
    fun j e => hn (Set.mem_iUnion₂.mpr ⟨p j,⟨j,rfl⟩,e⟩),?_⟩
  · intro x hx
    by_contra h
    exact hx ((mem x).mp (.inl h) ha)
  · intro q hq hx
    by_contra h
    exact hx ((mem ⟨q,hq.prime⟩).mp (.inr (Set.mem_iUnion₂.mpr ⟨q,⟨hq,h⟩,fun _ e => e⟩)) ha)

end

variable {R K A : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {G : GS K} {n : ℕ} [CommRing A] [Algebra R A]

namespace Frame

omit [IsFractionRing R K] in
lemma Bridge.centered [Algebra.FiniteType R A] {F : Frame R G n}
    {w : J R G A} (e : Bridge F w) : Centered e.g :=
  IsCenter.comap (Q := maximalIdeal F.D)
    (F.maximal.symm ▸ IsCenter.of_prime F.isp.prime_at) e.g e.fe.fs.flat

omit [IsFractionRing R K] in
lemma Bridge.shrink {F : Frame R G n} {w : J R G A} (e : Bridge F w)
    (a : A) (ha : a ∉ center e.g) :
    ∃ b : Bridge F (w.extend (Localization.Away a)), b.g.comp (alg _ _ _) = e.g := by
  obtain ⟨g,hg⟩ := extend_away e.g a (by_contra fun hn => ha hn)
  refine ⟨⟨g,fe_second (fe_loc (Submonoid.powers a)) (by rw [hg]; exact e.fe),?_⟩,hg⟩
  change J.map (g.comp (alg R A _)) w = _
  rw [hg,e.eq]

variable (O : Ref R G n)

abbrev Opt := {F // Optimal O F}

omit [IsFractionRing R K] in
/-- Shrink to ensure the combined-chart criterion. -/
lemma shrink [Algebra.FiniteType R A]
    (w : J R G A) (e : ∀ j : Opt O, Bridge j.val w)
    (he : ∀ j, IsGerm (e j).g) :
    ∃ a : A, Algebra.Smooth R (Localization.Away a) ∧ Combined O (w.extend (Localization.Away a)) := by
  obtain ⟨a,hs,ha,h⟩ := shrink_centers (fun j => center (e j).g)
    (fun j => (e j).centered) (fun j => (he j).smooth)
  choose b hb using fun j => (e j).shrink a (ha j)
  refine ⟨a,hs,fun F hF => ⟨b ⟨F,hF⟩⟩,?_⟩
  intro C _ _ _ f hf
  obtain ⟨j,hj⟩ := h _ (hf.comp (alg R A _) (alg_flat ..))
    (fun hn => hn ((IsLocalization.Away.algebraMap_isUnit a).map f))
  obtain ⟨u,hu⟩ := (he j).factor _ hj.symm
  refine ⟨_,b j,u,j.prop,IsLocalization.algHom_ext (Submonoid.powers a) ?_⟩
  rw [← hb] at hu
  exact hu

variable [G.Separated]

lemma bridge_controlled (L : FunctionField R G) (F : Frame R G n)
    (W : Subalgebra R L.Q) (w : J R G W) (hw : J.map W.val w = L.eta)
    (hle : W ≤ F.place L) (hc : Controls W (F.place L)) :
    ∃ e : Bridge F w, IsGerm e.g := by
  obtain ⟨g,hg⟩ := factor_range (i := W.val) (F.j_inj L) (by rintro _ ⟨x,rfl⟩; exact hle x.prop)
  have h : IsGerm g := .of_controls g _ (F.j_inj L) (by rw [hg]; exact Subtype.val_injective)
    (by rw [hg]; exact fun T ht => hc T (fun x hx => ht ⟨⟨x,hx⟩,rfl⟩))
  refine ⟨⟨g,h.fe,J.map_inj _ (F.j_inj L) ?_⟩,h⟩
  rw [← J.map_comp,hg,hw]
  exact (F.i_map L).symm

end Frame

variable (R G) [PerfectField (ResidueField R)] [G.Separated]
    [AlgebraicGeometry.Smooth G.space.scheme.hom]
    [AlgebraicGeometry.UniversallyClosed G.space.scheme.hom]
    [AlgebraicGeometry.IsIntegral G.space.scheme.left]

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Frame

/-- An affine chart stable at generic points under translation. -/
theorem exists_dense :
    ∃ W : Patch R G, ¬ IsUnit (varpi R W.A) ∧ W.pt.Translates := by
  obtain ⟨L⟩ := FunctionField.nonempty R G
  obtain ⟨n,⟨O⟩⟩ := exists_reference R G
  obtain ⟨s,⟨F,hF⟩,ho,h⟩ := finite_optimal L O
  have : Nonempty ↥s := ⟨F,hF⟩
  obtain ⟨U,w,hfg,hle,hc,hw,hmap⟩ := affine L (fun j : ↥s => j.val)
  have := U.fg_iff_finiteType.mp hfg
  have aux (j : Opt O) : ∃ e : Bridge j.val w, IsGerm e.g := by
    obtain ⟨V,hV,he⟩ := h j.val j.prop
    exact bridge_controlled L _ U w hmap (he ▸ hle ⟨V,hV⟩) (he ▸ hc ⟨V,hV⟩)
  choose e he using aux
  obtain ⟨a,hs,ha⟩ := shrink O w e he
  have hw' : (w.extend (Localization.Away a)).Open := hw.localize (Submonoid.powers a)
  obtain ⟨b⟩ := ha.bridge F (ho F hF)
  have hd := J.Translates.diagonal ha.translates hw'.thin hw'.generic
  exact ⟨⟨_,hs,_,hw'.thin,hd.sticky⟩,fun hu => F.nonunit (unit_of_map b.g hu),ha.translates⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron
