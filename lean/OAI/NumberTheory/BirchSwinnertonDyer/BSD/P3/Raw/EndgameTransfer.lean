module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Partition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.EndgameDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Compatibility
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Negative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact

/-!
# Formal comparison via comparison to actual

During work on enlarged active axes:

1. Wire-bounded → wire-actual iso on cohomology by finiteness.
   Hence actual comparison yields bounded comparison:
   - For compact, use b→a quasi-iso.
   - For local, use b→a mono on H⁰,H¹ (degree one as input).
     Thus get H⁰,H¹ iso and H² mono.
2. Infinitesimal vanishing ⇒ b→f iso in this test.

Also used at the end (after descent): Meromorphic via localization LES.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Common _root_.HomologicalComplex HomologicalComplex Formal

section

variable {C : Type*} [Category* C] [Abelian C]
  {D : Type*} [Category* D] [Abelian D] {n : ℤ}

lemma Attains.of_comp_mono {X Y Z : ℤ → C} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
    (h : ∀ i < n, Mono (g i))
    (w : Attains n (fun i => f i ≫ g i)) :
    Attains n f :=
  Attains.of_comp (fun i hi =>
    have := h i hi
    have := w.iso i hi
    have := epi_of_epi (f i) (g i)
    isIso_of_mono_of_epi _) w

omit [Abelian C] in
lemma Attains.of_iso_comp {X Y Z : ℤ → C} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
    (h : ∀ i, IsIso (f i))
    (w : Attains n (fun i => f i ≫ g i)) :
    Attains n g where
  iso _ hi := (isIso_comp_left_iff ..).mp (w.iso _ hi)
  mono _ hi := (mono_comp_iff_of_isIso ..).mp (w.mono _ hi)

omit [Abelian C] [Abelian D] in
lemma Attains.post {X Y : ℤ → C} {f : ∀ i, X i ⟶ Y i} (h : Attains n f)
    (E : C ⥤ D) [PreservesFiniteLimits E] :
    Attains n (fun i => E.map (f i)) where
  iso _ hi := by have := h.iso _ hi; infer_instance
  mono _ hi := by have := h.mono _ hi; infer_instance

abbrev attained (n : ℤ) {X Y : CochainComplex C ℤ} (f : X ⟶ Y) :=
  Attains n (fun i => homologyMap f i)

variable (E : C ⥤ D) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  {X Y : CochainComplex C ℤ} (f : X ⟶ Y)

private lemma attained_map (h : attained n f) :
    attained n ((E.mapHomologicalComplex _).map f) := by
  apply Attains.of_comp (g := fun i => (Y.mapHomologyIso E i).hom) (fun _ _ => inferInstance)
  simp only [mapHomologyIso_hom_naturality]
  exact .comp (.of_isIso (fun _ _ => inferInstance)) (h.post E)

private lemma attained_transfer (s : CTags E X) (t : CTags E Y)
    (d : ∀ c, s.child c ⟶ t.child c)
    (r : s.Relates t ((E.mapHomologicalComplex _).map f) d)
    (h : attained n f) (ba : ∀ i, IsIso (homologyMap s.ba i))
    (inject : ∀ i < n, Mono (homologyMap t.ba i))
    (bf : IsIso s.bf)
    (tiny : ∀ i ≤ n+1, IsZero (t.k.homology i)) :
    attained n (d .f) := by
  have hb : attained n (d .b) := by
    apply Attains.of_comp_mono inject
    simp only [← homologyMap_comp, r.ba]
    simp only [homologyMap_comp]
    exact .comp (.of_isIso (fun i _ => ba i)) (attained_map E f h)
  apply Attains.of_iso_comp (f := fun i => homologyMap s.bf i) (fun _ => inferInstance)
  simp only [← homologyMap_comp, r.bf]
  simp only [homologyMap_comp]
  refine hb.comp (.of_isIso (fun i hi => ?_))
  exact t.ses.les.isIso_g i (tiny _ (by omega)) (tiny _ (by omega))

end

lemma finite_of_quasiIso {X Y : CochainComplex (ModuleCat ℤ) ℤ} (f : X ⟶ Y)
    [QuasiIso f] (i : ℤ) (h : Finite (Y.homology i)) :
    Finite (X.homology i) :=
  Finite.of_equiv _ (asIso (homologyMap f i)).symm.toLinearEquiv.toEquiv

variable {C : P4.Context}

lemma Sheet.pass (D : Sheet C)
    (T : CochainComplex (ModuleCat ℤ) ℤ) {Y : CochainComplex (Book C) ℤ}
    (f : D.CW.obj T ⟶ Y) (t : CTags (castOut C) Y)
    {d : ∀ c, (D.cwTag T).child c ⟶ t.child c}
    (r : (D.cwTag T).Relates t (((castOut C).mapHomologicalComplex _).map f) d)
    {n : ℤ} (h : attained n f)
    (fin : ∀ i, Finite (T.homology i))
    (inject : ∀ i < n, Mono (homologyMap t.ba i))
    (tiny : ∀ i ≤ n+1, IsZero (t.k.homology i)) :
    attained n (d .f) :=
  attained_transfer (castOut C) f (D.cwTag T) t d r h (fun i => D.cwTag_ba T i)
    inject inferInstance tiny

private lemma mono_bottom {D : Type*} [Category* D] [Abelian D]
    {X Y : CochainComplex D ℤ} (f : X ⟶ Y) [Mono f]
    (i : ℤ) (hy : IsZero (Y.X (i-1))) :
    Mono (homologyMap f i) := by
  -- Cycles = cohomology; incoming differentials zero.
  have hx : IsZero (X.X (i-1)) := IsZero.of_mono (f.f (i-1)) hy
  have px := X.isIso_homologyπ (i-1) i (by simp) (hx.eq_of_src _ _)
  have py := Y.isIso_homologyπ (i-1) i (by simp) (hy.eq_of_src _ _)
  rw [← mono_comp_iff_of_isIso (X.homologyπ i), homologyπ_naturality]
  infer_instance

private lemma Station.low (D : Sheet C) (J : Finset ℝ)
    {v : Place ℚ} (X : Station (.laur v))
    (one : Mono (homologyMap (X.complexTag D J).ba 1)) (i : ℤ) (hi : i < 2) :
    Mono (homologyMap (X.complexTag D J).ba i) := by
  rcases (show i ≤ 1 by omega).eq_or_lt with rfl | hi
  · exact one
  exact @mono_bottom _ _ _ _ _ _ (X.complexTag D J).mono i
    ((castOut C).map_isZero (X.isZero_neg D J (by omega)))

namespace Atlas
open SharedCat

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    {A : Atlas K S} {D : Sheet C} {J : Finset ℝ}

lemma k_mero (A : Atlas K S) (D : Sheet C) (J : Finset ℝ)
    (N : FRep (GalS K S)) (i : ℤ) :
    IsZero ((A.meroC .k D J N).homology i) :=
  (homologyFunctor _ _ i).map_isZero ((A.M N).isZero_complexTag_k D J)

lemma KVanishing.laurent (hv : A.KVanishing D)
    (live : ↑J ⊆ C.model.axes) (ne : J.Nonempty) (N : FRep (GalS K S)) (w : Place K)
    (i : ℤ) (hi : i < (J.card : ℤ)-1) :
    IsZero ((A.laurentC .k D J N w).homology i) :=
  IsZero.of_mono (homologyMap (A.toAnyC .k D J N w).hom i) (hv J live ne _ _ i hi)

lemma KVanishing.places (hv : A.KVanishing D)
    (live : ↑J ⊆ C.model.axes) (ne : J.Nonempty) (N : FRep (GalS K S))
    (i : ℤ) (hi : i < (J.card : ℤ)-1) :
    IsZero ((A.placesC .k D J N).homology i) :=
  ((A.placesPartsC .k D J N).homology i).isZero_iff.mpr
    (fun w => hv.laurent live ne N w.val i hi)

lemma KVanishing.compact (hv : A.KVanishing D)
    (live : ↑J ⊆ C.model.axes) (ne : J.Nonempty) (N : FRep (GalS K S))
    (i : ℤ) (hi : i < (J.card : ℤ)) :
    IsZero ((A.compactC .k D J N).homology i) := by
  rw [← sub_add_cancel i 1]
  exact (A.loc_exact₁C .k D J N _).isZero
    (hv.places live ne N _ (by omega)) (A.k_mero D J N _)

section
attribute [local instance] CRep.quasiIso_ambientCompactRes loc_quasiIso

lemma pass_laurent (hv : A.KVanishing D)
    (live : ↑J ⊆ C.model.axes) (ne : J.Nonempty) (big : 10 ≤ J.card)
    (w : Place K) (N : FRep (GalS K S))
    (one : Mono (homologyMap ((A.L N w).complexTag D J).ba 1))
    (h : Attains 2 (A.laurentAlpha D J N w)) :
    Attains 2 (A.laurentAlphaC .f D J N w) :=
  have b : attained 2 (A.laurentEvalC .f D J N w) :=
    D.pass _ _ _ (A.laurentEval_relates D J N w)
      ⟨fun i hi => (A.isIso_laurentAlpha_iff ..).mp (h.iso i hi),
        fun i hi => (A.mono_laurentAlpha_iff ..).mp (h.mono i hi)⟩
      (fun i => finite_of_quasiIso ((N.obj.loc A.ref w).ambientRes (A.ref.loc w))
        _ (CRep.finite_H_place w (N.obj.loc A.ref w) i))
      (Station.low D J (A.L N w) one)
      (fun i hi => hv.laurent live ne N w i (by omega))
  ⟨fun i hi => (A.isIso_laurentAlpha_iffC ..).mpr (b.iso i hi),
    fun i hi => (A.mono_laurentAlpha_iffC ..).mpr (b.mono i hi)⟩

lemma pass_compact (p : A.Partitions)
    (hv : A.KVanishing D) (live : ↑J ⊆ C.model.axes) (ne : J.Nonempty)
    (n : ℤ) (big : n+2 ≤ J.card)
    (N : FRep (GalS K S)) (hn : Admissible S N.obj)
    (h : Attains n (A.alpha D J N)) :
    Attains n (A.alphaC .f D J N) :=
  have b : attained n (A.evalC .f D J N) :=
    have := p.compactTag_ba D J N
    D.pass _ _ _ (A.eval_relates D J N)
      ⟨fun i hi => (A.isIso_alpha_iff ..).mp (h.iso i hi),
        fun i hi => (A.mono_alpha_iff ..).mp (h.mono i hi)⟩
      (fun i => finite_of_quasiIso (N.obj.ambientCompactRes A.ref)
        _ (N.obj.finite_Hc A.ref hn i))
      (fun _ _ => inferInstance)
      (fun i hi => hv.compact live ne N i (by omega))
  ⟨fun i hi => (A.isIso_alpha_iffC ..).mpr (b.iso i hi),
    fun i hi => (A.mono_alpha_iffC ..).mpr (b.mono i hi)⟩

end

lemma of_compact_any
    (hc : ∀ (N : FRep (GalS K S)), Admissible S N.obj →
      Attains J.card (A.alphaC .f D J N))
    (ha : ∀ w M, Attains (shortRange J) (A.anyAlphaC .f D J w M)) :
    A.FComparison D J := by
  refine ⟨hc, fun N n => ?_, ha⟩
  have b : shortRange J ≤ ↑J.card - 1 := min_le_right ..
  have c := hc N n
  have g (w) : Attains (shortRange J) (A.laurentAlphaC .f D J N w) :=
    (A.attains_laurent_iffF ..).mpr (ha ..)
  have p : Attains (shortRange J) (A.placesAlphaC .f D J N) :=
    ⟨fun i l => (A.isIso_placesAlpha_iff_laurentC .f ..).mpr (fun w => (g w.val).iso i l),
      fun i l => (A.mono_placesAlpha_iff_laurentC .f ..).mpr (fun w => (g w.val).mono i l)⟩
  constructor
  · intro i l
    obtain ⟨j, rfl⟩ := show ∃ j, j + 1 = i from ⟨_, sub_add_cancel ..⟩
    have := p.iso j (by omega)
    exact ((N.obj.loc_exact₁ A.ref j).map (D.PWC .f)).five
      ((N.obj.loc_exact₂ ..).map (D.PWC .f)) ((N.obj.loc_exact₃ ..).map (D.PWC .f))
      (A.loc_exact₁C .f D J N j) (A.loc_exact₂C ..) (A.loc_exact₃C ..)
      _ _ _ _ _ (A.placesAlpha_toCompactC ..) (A.alpha_fromCompactC ..)
      (A.meroAlpha_locC ..) (A.placesAlpha_toCompactC ..)
      inferInstance (c.iso _ (by omega)) (p.iso _ l) (c.mono _ (by omega))
  · intro i l
    obtain ⟨j, rfl⟩ := show ∃ j, j + 1 = i from ⟨_, sub_add_cancel ..⟩
    have := p.iso j (by omega)
    exact ((N.obj.loc_exact₁ A.ref j).map (D.PWC .f)).four_mono
      ((N.obj.loc_exact₂ ..).map (D.PWC .f))
      (A.loc_exact₁C .f D J N j) (A.loc_exact₂C ..)
      _ _ _ _ (A.placesAlpha_toCompactC ..) (A.alpha_fromCompactC ..) (A.meroAlpha_locC ..)
      inferInstance (c.mono _ (by omega)) (p.mono _ l)

end Atlas

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
