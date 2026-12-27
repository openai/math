module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Layer
import Mathlib.Data.Int.Interval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Comparison

/-!
# Replay on a scene

* `model`: formula taking H⁰ (*of section complexes*)
  at auxiliary finite coefficients.
* `Recovers`: realization and recovery criterion for
  a section model, as a strict bicomplex. Realizes the wired
  localization diagram up to vertical quasi-isomorphisms;
  and determines the original up to vertical quasi-isomorphisms
  by matching with a finite-term bicomplex.
* `recover`: model satisfies this criterion for all sufficiently
  deep levels, given finiteness, high-degree vanishing,
  comparison for H⁰, and rigidity of wire on bicomplexes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay

open BSD.Common Filter

variable {J : Type*} [Category* J]
  {F : Scene J} {R : Type} [CommRing R] {S : Finset Nat.Primes}
  {D : Type*} [Category* D] [Abelian D]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Section recipe model, taking `H` as input
(the H⁰ of sections and its functoriality). -/
def model (H : Short F R S ⥤ J ⥤ D) [H.Additive] (k : Key F) (s t : Tuner F)
    (X : CochainComplex (Short F R S) ℤ) : Grid J D :=
  recipe H (k.period R S) (s.layer R S) (t.layer R S) X

def FiniteTerms (Y : Grid J (Modules R)) : Prop :=
  ∀ (j : J) (i n : ℤ), Finite (((Y.X i).X n).obj j)


section

variable (W : Modules R ⥤ D) [W.Additive]

/-- Matching criterion used for recovery. -/
structure Match (Z : Grid J D) (Y : Grid J (Modules R)) : Prop where
  fin : FiniteTerms Y
  iso : Nonempty ((postGrid J W).obj Y ≅ Z)

/-- Recovery for localization: realizes the wired diagram;
matching is possible; and any match works. -/
structure Recovers (a : J → ℤ)
    (X : CochainComplex (Short F R S) ℤ) (Z : Grid J D) : Prop where
  wired : VMatch a ((postGrid J W).obj (Loc X)) Z
  exists_match : ∃ Y, Match W Z Y
  any_match (Y) (h : Match W Z Y) : VMatch a (Loc X) Y

/-- Wire rigidity on finite-term bicomplexes. -/
def Rigid (J : Type*) [Category* J] : Prop :=
  ∀ {Y Y' : Grid J (Modules R)}, FiniteTerms Y → FiniteTerms Y' →
    ((postGrid J W).obj Y ≅ (postGrid J W).obj Y') → Nonempty (Y ≅ Y')

end

/-- Adequacy of the periodic replacement; includes cohomological finiteness. -/
structure Adequate (R : Type) [CommRing R] (S : Finset Nat.Primes) (k : Key F) : Prop where
  fin (j : J) (M : CRep R (F.grp j)) (h : Good S M) (i : ℤ) : Finite (M.H i)
  high (j : J) (M : CRep R (F.grp j)) (h : Good S M) (i : ℤ) (hi : 2 < i) :
    Subsingleton ((M.table (k.χ j)).H i)


namespace Adequate
variable {k : Key F} (g : Adequate R S k)

lemma reindex {I : Type*} [Category* I] (g : Adequate R S k) (p : I ⥤ J) :
    Adequate R S (k.reindex p) :=
  ⟨fun i ↦ g.fin (p.obj i), fun i ↦ g.high (p.obj i)⟩


private lemma hom_finite (M : Modules R) :
    Finite (ModuleCat.of R R ⟶ M) ↔ Finite M :=
  (ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf R R M).toEquiv).finite_iff

private lemma finiteTerms_recipe {E : Type*} [Category* E] [Preadditive E]
    (H : E ⥤ J ⥤ Modules R) [H.Additive] (P : Engine E E) (S T : Layer E)
    (h : ∀ M j, Finite ((H.obj M).obj j)) (X : CochainComplex E ℤ) :
    FiniteTerms (recipe H P S T X) :=
  fun j i n ↦ (hom_finite _).mp (finite_recipe (ModuleCat.of R R) (ev (Modules R) j)
    H P S T (fun M ↦ (hom_finite _).mpr (h M j)) X i n)

include g

private lemma finite_model (s t : Tuner F) (X : CochainComplex (Short F R S) ℤ) :
    FiniteTerms (model (F.C R (some S)).H k s t X) :=
  finiteTerms_recipe _ _ _ _
    (fun M j ↦ (F.Hiso R (some S) M 0 j).toLinearEquiv.toEquiv.finite_iff.mpr
      (g.fin _ _ (M.good j) 0)) X

private lemma le (M : Short F R S) :
    ((F.C R (some S)).F.obj (k.dial.b M)).IsLE 2 :=
  (isLE_iff _ _).mpr <| fun i hi ↦
    (exactAt_iff_isZero_homology _ _).mpr <| vanishes i <| fun j ↦
      ModuleCat.isZero_iff_subsingleton.mpr (g.high _ _ (M.good j) i hi)


variable [FinitePast J] {a b : J → ℤ}

private lemma effaces (M : ℤ → Short F R S)
    (h : ∀ j i, i < a j ∨ b j < i → Quiet j (M i)) (n : ℤ) (hn : 0 < n) :
    ∀ᶠ t : Tuner F in atBot, ∀ i, (F.C R (some S)).Effaces (t.layer R S) n (M i) := by
  let P := fun (j : J) (i : ℤ) (N : OpenNormalSubgroup (F.grp j)) ↦
    (((M i).obj j).tableUnit (OpenNormalSubgroup.quotient N)).H n = 0
  have ht : ∀ᶠ t : Tuner F in atBot, ∀ j i, P j i (t.N j) := by
    apply Tuner.eventually_all_levels (P := fun j N ↦ ∀ i, P j i N)
    intro j
    have : ∀ᶠ N in atBot, ∀ i ∈ Set.Icc (a j) (b j), P j i N := by
      apply (eventually_all_finite (Set.finite_Icc _ _)).mpr
      intro i _
      have := g.fin _ _ ((M i).good j) n
      exact CRep.eventually_H_tableUnit_eq_zero _ hn
    filter_upwards [this] with N hN
    intro i
    by_cases hi : i ∈ Set.Icc (a j) (b j)
    · exact hN i hi
    simp only [Set.mem_Icc] at hi
    exact ((CRep.HFunctor _ _ n).map_isZero
      ((quiet_iff ..).mp (h j i (by omega)))).eq_of_src ..
  filter_upwards [ht] with t ht
  intro i
  exact zero_of_app n _ (fun j ↦ ht j i)


end Adequate

section
variable {E A : Type*} [Category* E] [Preadditive E] [Category* A] [Abelian A]
variable (C : Engine E A) (L T : Layer E)

private lemma zero_effaces {M : E} (h : IsZero M) (i : ℤ) : C.Effaces L i M :=
  ((homologyFunctor _ _ i).map_isZero (C.F.map_isZero h)).eq_of_src ..

private lemma zero_fits {M : E} (h : IsZero M) : C.Fits L T M :=
  ⟨(isLE_iff _ _).mpr (fun i _ ↦ (exactAt_iff_isZero_homology _ _).mpr
    ((homologyFunctor _ _ i).map_isZero (C.F.map_isZero h))),
   zero_effaces _ _ h _,
   zero_effaces _ _ (L.B.map_isZero h) _,
   zero_effaces _ _ (L.Q.map_isZero h) _⟩

end

variable {a b : J → ℤ} {k : Key F} {X : CochainComplex (Short F R S) ℤ}

namespace Adequate
variable [FinitePast J] (g : Adequate R S k)
include g

lemma ready (h : Band a b X) :
    ∀ᶠ s : Tuner F in atBot, ∀ᶠ t : Tuner F in atBot,
      (F.C R (some S)).Ready (k.aug R S) (s.layer R S) (t.layer R S) X := by
  let M := fun i ↦ k.dial.b (X.X i)
  have hm : ∀ j i, i < a j ∨ b j < i → Quiet j (M i) :=
    fun j i v ↦ (k.dial.quiet R S j _ (h j i v)).1
  filter_upwards [g.effaces M hm 2 (by decide)] with s hs

  let L := s.layer R S
  filter_upwards [
    g.effaces (a := a) (b := b) (fun i ↦ L.B.obj (M i))
      (fun j i v ↦ (s.quiet R S j _ (hm j i v)).1) 1 (by decide),
    g.effaces (a := a) (b := b) (fun i ↦ L.Q.obj (M i))
      (fun j i v ↦ (s.quiet R S j _ (hm j i v)).2) 1 (by decide)] with t hB hQ
  refine ⟨s.good R S,t.good R S,fun _ ↦ k.resolved R S _, fun i n ↦ ?_⟩
  rcases k.period_cases R S (X.X i) n with z|p
  · exact zero_fits _ _ _ z
  · rw [p]
    exact ⟨g.le _, hs i, hB i, hQ i⟩

end Adequate


section
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

private lemma replay_with_gates {E : Type*} [Category* E] [Preadditive E]
    (C : Engine E (J ⥤ D)) {P : Engine E E} (e : Aug P) (S T : Layer E)
    (X : CochainComplex E ℤ) (r : C.Ready e S T X)
    (q : J → E → Prop)
    (gate : ∀ W : Engine E (J ⥤ D),
      (∀ j, W.Holds (q j) (nullAt (ev D j))) → Gate a (W.bi.obj X))
    (hC : ∀ j, C.Holds (q j) (nullAt (ev D j)))
    (hH : ∀ j, (center C.H).Holds (q j) (nullAt (ev D j)))
    (hP : ∀ j, P.Holds (q j) (q j))
    (hS : ∀ j, S.Holds (q j)) (hT : ∀ j, T.Holds (q j)) :
    VMatch a (C.bi.obj X) (recipe C.H P S T X) := by
  obtain ⟨f, g, hf, hg⟩ := C.replay e S T X r
  refine ⟨gate C hC, ?_, _, f, g, ?_, hf, hg⟩
  · exact gate ((core C.H S T).per P)
      (fun j ↦ (((hH j).save (hT j)).save (hS j)).per (hP j))
  · exact gate (((C.save T).save S).per P)
      (fun j ↦ (((hC j).save (hT j)).save (hS j)).per (hP j))

end

lemma ordinary (h : Band a b X) (s t : Tuner F)
    (r : (F.C R (some S)).Ready (k.aug R S) (s.layer R S) (t.layer R S) X) :
    VMatch a (Loc X) (model (F.C R (some S)).H k s t X) :=
  replay_with_gates _ _ _ _ _ r Quiet h.gate (F.quiet R (some S)) (F.quietH R (some S))
    (k.quiet R S) (s.quiet R S) (t.quiet R S)

section
variable {E A B : Type*} [Category* E] [Preadditive E]
  [Category* A] [Preadditive A] [Category* B] [Preadditive B]

private def Wired (F : A ⥤ B) [F.Additive] (Y : Bichain A) (Z : Bichain B) : Prop :=
  Nonempty ((Bichain.mapBi F).obj Y ≅ Z)

private lemma wiring [HasFiniteBiproducts A] [HasFiniteBiproducts B]
    (F : A ⥤ B) [F.Additive]
    (G : E ⥤ A) [G.Additive] (H : E ⥤ B) [H.Additive] (e : G ⋙ F ≅ H)
    (P : Engine E E) (L T : Layer E) (M : CochainComplex E ℤ) :
    Wired F (recipe G P L T M) (recipe H P L T M) :=
  recipe_wire F G H e P L T M

end


variable (W : Modules R ⥤ D) [W.Additive]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W]


private lemma of_rigid (r : Rigid W J)
    (Y : Grid J (Modules R)) (Z : Grid J D)
    (fin : FiniteTerms Y) (w : Wired (post J W) Y Z)
    (m : VMatch a (Loc X) Y) : Recovers W a X Z := by
  obtain ⟨w⟩ := w
  refine ⟨(m.post W).transIso w, ⟨Y, fin, ⟨w⟩⟩, ?_⟩
  rintro Y' ⟨fin',⟨w'⟩⟩
  obtain ⟨v⟩ := r fin fin' (w ≪≫ w'.symm)
  exact m.transIso v

/-- The replay theorem. A functorial H⁰ comparison on banners suffices
for realization and recovery of the diagram, via explicit model,
at all sufficiently deep auxiliary levels. -/
theorem recover [FinitePast J] (g : Adequate R S k) (rigid : Rigid W J)
    (H : Short F R S ⥤ J ⥤ D) [H.Additive]
    (e : Nonempty ((F.C R (some S)).H ⋙ post J W ≅ H))
    (h : Band a b X) :
    ∀ᶠ s : Tuner F in atBot, ∀ᶠ t : Tuner F in atBot,
      Recovers W a X (model H k s t X) := by
  obtain ⟨e⟩ := e
  filter_upwards [g.ready h] with s hs
  filter_upwards [hs] with t ht
  exact of_rigid W rigid _ _ (g.finite_model s t X)
    (wiring (post J W) (F.C R (some S)).H H e (k.period R S) (s.layer R S) (t.layer R S) X)
    (ordinary (k := k) h s t ht)

end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
