module

public import OAI.NumberTheory.Langlands.AG.SheafBasic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

variable {A : CommAlgCat.{0} k}

def Subsp.FSaturated (U : Subsp X) : Prop :=
  ∀ ⦃A⦄ ⦃x : X A⦄, (FLocal A fun φ => U.mem (X.map φ x)) → U.mem x

lemma Subsp.FSaturated.sheaf [FpqcSheaf X] {U : Subsp X} (h : U.FSaturated) :
    FpqcSheaf U.space :=
  .of_mono U.ι fun x hx =>
    ⟨⟨x, h (hx.mono (by rintro _ _ ⟨y, e⟩; rw [← e]; exact y.property))⟩, rfl⟩

/-- Subspace generated for the fpqc topology by affine points over reduced
algebras landing in S. For schemes and S closed this is the reduced closed
subscheme. -/
def Space.red (X : Space k) (S : Set X.Pt) : Subsp X where
  mem {A} x := FLocal A fun φ =>
    ∃ (B : CommAlgCat.{0} k) (_ : IsReduced B) (y : X B),
      (∀ p, point y p ∈ S) ∧ ∃ ψ, X.map ψ y = X.map φ x
  map φ _ h := (h.base φ).mono (by intros; rwa [← map_comp])

variable {S : Set X.Pt} {T : Set Y.Pt}

lemma mem_red (x : X A) :
    (X.red S).mem x ↔ FLocal A fun φ =>
      ∃ (B : CommAlgCat.{0} k) (_ : IsReduced B) (y : X B),
        (∀ p, point y p ∈ S) ∧ ∃ ψ, X.map ψ y = X.map φ x :=
  Iff.rfl

lemma red_saturated : (X.red S).FSaturated :=
  fun _ _ h => (mem_red _).mpr <| h.bind fun _ h =>
    ((mem_red _).mp h).mono (by intros; rwa [map_comp])

lemma red_subset : X.red S ≤ X.onSet S := by
  intro _ x h p
  obtain ⟨_, φ, q, rfl, _, _, _, y, hy, ψ, e⟩ := FLocal.exists_flat ((mem_red _).mp h) p
  rw [← point_map, ← e, point_map]
  exact hy _

lemma mem_red_iff [IsReduced A] (x : X A) :
    (X.red S).mem x ↔ ∀ p, point x p ∈ S :=
  ⟨fun h => red_subset h,
    fun h => (mem_red _).mpr <| FLocal.of_forall fun φ => ⟨_, inferInstance, x, h, φ, rfl⟩⟩

lemma map_mem_red (f : X ⟶ Y) (h : Set.MapsTo (ptMap f) S T) {x : X A}
    (hx : (X.red S).mem x) : (Y.red T).mem (f.app x) := by
  rw [mem_red] at hx ⊢
  apply FLocal.mono hx
  rintro _ φ ⟨B, hB, y, hy, ψ, e⟩
  exact ⟨B, hB, f.app y, fun p => h (hy p), ψ, by rw [← f.naturality, e, f.naturality]⟩

lemma range_red (S : Set X.Pt) : Set.range (ptMap (X.red S).ι) = S := by
  ext t
  constructor
  · rintro ⟨z, rfl⟩
    cases z with | point _ y p => exact red_subset y.property p
  · induction t using Pt.inductionField with | point _ x =>
    intro h
    have hx := (mem_red_iff (S := S) x).mpr fun p => by rwa [Subsingleton.elim p ⊥]
    exact ⟨point ⟨x, hx⟩ ⊥, rfl⟩

instance [FpqcSheaf X] : FpqcSheaf (X.red S).space :=
  red_saturated.sheaf

/-- Locally generated from reduced algebras. For schemes this just means reduced. -/
def Reduced (X : Space k) : Prop :=
  ∀ ⦃A⦄ (x : X A), (X.red Set.univ).mem x


lemma reduced_red (S : Set X.Pt) : Reduced (X.red S).space := by
  intro A x
  rw [mem_red]
  refine ((mem_red _).mp x.property).mono ?_
  rintro _ φ ⟨B, hB, y, hy, ψ, e⟩
  exact ⟨B, hB, ⟨y, (mem_red_iff _).mpr hy⟩, fun _ => trivial, ψ, Subtype.ext e⟩

lemma Reduced.exists_red_lift (h : Reduced X) (f : X ⟶ Y)
    (ht : Set.range (ptMap f) ⊆ T) :
    ∃ g, g ≫ (Y.red T).ι = f :=
  ⟨(Y.red T).lift f fun x => map_mem_red f (fun t _ => ht ⟨t, rfl⟩) (h x), rfl⟩

end OAI.NumberTheory.Langlands.AG
