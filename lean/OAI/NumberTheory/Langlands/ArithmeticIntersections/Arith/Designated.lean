module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnSmall
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.ExtensionSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpecVisible
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnFilter.ReturnPlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure

/-!
# EC with designations in the many-places case
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


open Filter Cardinal

variable {R S : Arith} {I : Type} {Λ : Cardinal.{0}}

/-- Designated places with good specializations. -/
structure Designation (R : Arith) (I : Type) where
  v : I → Place R
  s : ∀ i, Specialization (v i)
  good : ∀ i, (s i).Good

attribute [instance] Designation.good

def Map.CarriesDesignation (m : Map R S) (D : Designation R I)
    (E : Designation S I) : Prop :=
  ∀ i, m.place (D.v i) = E.v i ∧ m.CarriesSpec (D.s i) (E.s i)

/-- Return property in the sense of `amb:ec` for the category
equipped with its designated places. -/
def ReturnsD (Λ : Cardinal) (D : Designation R I) : Prop :=
  ∀ {S : Arith} [Full S] [Trimmed S] [Ambient S], S.SizeLE Λ →
    ∀ (E : Designation S I) (m : Map R S), m.Strong → m.CarriesDesignation D E →
    ∀ d : Set (Request R), #d < Λ.ord.cof → ∃ r : Return m,
      (∀ q ∈ d, r.Fixes q) ∧ r.toMap.CarriesDesignation E D

theorem EC.returnsD (e : EC R Λ) (D : Designation R I) (hi : #I < Λ.ord.cof) :
    ReturnsD Λ D := by
  intro S _ _ _ size E m hm hd d h
  have := e.full
  obtain ⟨f⟩ := e.returns m hm inferInstance size
  refine Filter.Eventually.exists (f := f.l) (Filter.Eventually.and ?_ ?_)

  · exact (eventually_cardinal_ball h).mpr fun q _ => f.fixes q
  · refine (eventually_cardinal_forall hi).mpr fun i => ?_
    filter_upwards [f.place_eq (hd i).1 e.large.cof_gt] with r hr
    exact ⟨hr,r.toMap.carriesSpec_of_dense hr _ _⟩

theorem ec_of_returnsD [Full R] [Trimmed R] (size : R.SizeLE Λ) (large : LargeCard Λ)
    (v : ℕ → Place R) (many : Pairwise fun i j => (v i).Coprime (v j))
    (D : Designation R I) (h : ReturnsD Λ D) : EC R Λ := by
  refine ⟨inferInstance,inferInstance,size,large,?_⟩
  intro S _ m hm _ hs
  have := HaveTiltTrick.proved
  have := HaveCanSpec.proved
  have := HaveTiltTrick.ambient (fun i => m.place (v i))
    (fun _ _ e => (m.coprime_iff rfl rfl).mpr (many e))
  let E : Designation S I := ⟨fun i => m.place (D.v i), fun _ => Place.canSpec _,
    fun _ => HaveCanSpec.good _⟩
  have carries : m.CarriesDesignation D E :=
    fun i => ⟨rfl,m.carriesSpec_of_dense rfl (D.s i) (E.s i)⟩
  refine (returns_iff large.returnRegular).mp fun d hd => ?_
  obtain ⟨r,hr,_⟩ := h hs E m hm carries d hd
  exact ⟨r,hr⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
