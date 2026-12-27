module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!

# Testing subspaces by columns and rows

The criterion for an arrow between coordinates to preserve given subspaces is
that they do not pair any subspace column on the source to any vanishing row
on the target. Thus we can work without flag-adapted bases.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
open CategoryTheory Module

variable {K V W U : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
  {C : Type*} [Category* C] [Preadditive C] [Linear K C]
variable {X Y Z S T A A' : C} (b : Columns K V S X) (d : Columns K W T Y)

/-- Arrow ending in a subspace. -/
def Lands (L : Submodule K V) (f : A ⟶ X) : Prop :=
  ∀ u : Dual K V, (∀ v ∈ L, u v = 0) → f ≫ b.row u = 0

/-- Arrow preserving subspaces. -/
def Carries (L : Submodule K V) (M : Submodule K W) (f : X ⟶ Y) : Prop :=
  ∀ v ∈ L, d.Lands M (b.col v ≫ f)

/-- Conditions for an endomorphism to project onto the subspace. -/
structure Crop (L : Submodule K V) (f : X ⟶ X) : Prop where
  left : ∀ v ∈ L, b.col v ≫ f = b.col v
  lands : b.Lands L f

namespace Lands
variable {b d} {L L' : Submodule K V} {M : Submodule K W}
variable {f f' : A ⟶ X} (h : b.Lands L f)

theorem col {v} (hv : v ∈ L) : b.Lands L (b.col v) :=
  fun u hz => by rw [col_row, hz v hv, zero_smul]

lemma zero : b.Lands L (0 : A ⟶ X) := fun _ _ => Limits.zero_comp

lemma full (e : L = ⊤) : b.Lands L f := fun u hz => by
  have ez : u = 0 := LinearMap.ext fun v => hz v (e.symm ▸ trivial)
  rw [ez,row_zero,Limits.comp_zero]

include h

theorem pre (g : A' ⟶ A) : b.Lands L (g ≫ f) :=
  fun _ hu => by rw [Category.assoc,h _ hu,Limits.comp_zero]

theorem mono (l : L ≤ L') : b.Lands L' f :=
  fun u hz => h u (fun _ hv => hz _ (l hv))

theorem add (h' : b.Lands L f') : b.Lands L (f + f') :=
  fun u hz => by rw [Preadditive.add_comp,h u hz,h' u hz,add_zero]

theorem sub (h' : b.Lands L f') : b.Lands L (f - f') :=
  fun u hz => by rw [Preadditive.sub_comp,h u hz,h' u hz,sub_zero]

theorem retrace (P : V →ₗ[K] V) (l : ∀ v ∈ L, P v = v) :
    f ≫ b.map b P = f := by
  refine b.row_ext (fun u => ?_)
  rw [Category.assoc,map_row,← sub_eq_zero, ← Preadditive.comp_sub,
    show b.row _ - b.row _ = b.row (P.dualMap u - u) from (map_sub b.rowLinear _ _).symm]
  exact h _ (fun v hv => sub_eq_zero.mpr (congrArg u (l v hv)))

theorem app_eq {g g' : X ⟶ A'} (t : ∀ v ∈ L, b.col v ≫ g = b.col v ≫ g') :
    f ≫ g = f ≫ g' := by
  obtain ⟨r,e⟩ := L.subtype.exists_leftInverse_of_injective L.ker_subtype
  have l : ∀ v ∈ L, (L.subtype ∘ₗ r) v = v := fun v hv =>
    congrArg Subtype.val (LinearMap.congr_fun e ⟨v,hv⟩)
  rw [← h.retrace _ l, Category.assoc, Category.assoc]
  exact f ≫= (b.col_ext fun v => by
    rw [col_map_assoc, col_map_assoc]; exact t _ (r v).2)

theorem app_zero {g : X ⟶ A'} (t : ∀ v ∈ L, b.col v ≫ g = 0) :
    f ≫ g = 0 := by
  simpa using h.app_eq (g' := 0) (fun v hv => (t v hv).trans (Limits.comp_zero).symm)

theorem app_self {g : X ⟶ X} (t : ∀ v ∈ L, b.col v ≫ g = b.col v) :
    f ≫ g = f := by
  simpa using h.app_eq (g' := 𝟙 _) (fun v hv => (t v hv).trans (Category.comp_id _).symm)

theorem thenLands {g : X ⟶ Y} (t : b.Carries d L M g) :
    d.Lands M (f ≫ g) := fun _ hu => by
  rw [Category.assoc]
  exact h.app_zero (fun v hv => (Category.assoc ..).symm.trans (t v hv _ hu))

end Lands

variable {b d} {L : Submodule K V} {M : Submodule K W}

theorem lands_of_map {d : Columns K W S Y} {f : A ⟶ X} {i : X ⟶ Y} (j : V →ₗ[K] W)
    (map : ∀ v, b.col v ≫ i = d.col (j v)) (r : ∀ v, j v ∈ M → v ∈ L)
    (h : d.Lands M (f ≫ i)) : b.Lands L f := by
  intro u hu
  have m : u ∈ LinearMap.range (M.mkQ ∘ₗ j).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun v hv => hu v (r v ((Submodule.Quotient.mk_eq_zero _).mp hv))
  obtain ⟨w,rfl⟩ := m
  rw [show b.row _ = i ≫ d.row (M.mkQ.dualMap w) from
      b.col_ext (fun v => by rw [col_row, ← Category.assoc,map,col_row]; rfl),
    ← Category.assoc]
  exact h _ (fun v hv => (congrArg w ((Submodule.Quotient.mk_eq_zero _).mpr hv)).trans w.map_zero)

theorem Carries.comp {t : Columns K U A Z} {N : Submodule K U}
    {i : X ⟶ Y} {j : Y ⟶ Z}
    (h : b.Carries d L M i) (k : d.Carries t M N j) :
    b.Carries t L N (i ≫ j) := fun v hv => by
  rw [← Category.assoc]
  exact (h v hv).thenLands k

namespace Crop
variable {p : X ⟶ X} {q : Y ⟶ Y}

lemma idem (h : b.Crop L p) : p ≫ p = p := h.lands.app_self h.left

lemma zero (e : L = ⊥) : b.Crop L 0 := by
  subst L
  refine ⟨?_, Lands.zero⟩
  intro v hv
  simp [show v = 0 from hv]

lemma full (e : L = ⊤) : b.Crop L (𝟙 _) :=
  ⟨fun _ _ => Category.comp_id _, .full e⟩

lemma eq_id (h : b.Crop L p) (e : L = ⊤) : p = 𝟙 _ :=
  b.col_ext fun v => (h.left v (e.symm ▸ trivial)).trans (Category.comp_id _).symm

lemma fix (h : b.Crop L p) {i : Y ⟶ X} (hi : d.Carries b M L i)
    (v) (hv : v ∈ M) :
    d.col v ≫ i ≫ p = d.col v ≫ i := by
  rw [← Category.assoc, (hi v hv).app_self h.left]

lemma retract (h : b.Crop L p) {i : Y ⟶ X} {r : X ⟶ Y}
    (hi : d.Carries b M L i) (hr : b.Carries d L M r)
    (e : i ≫ r = 𝟙 _) : d.Crop M (i ≫ p ≫ r) := by
  refine ⟨?_, (h.lands.thenLands hr).pre _⟩
  intro v hv
  rw [← Category.assoc i, ← Category.assoc, h.fix hi v hv, Category.assoc, e, Category.comp_id]

lemma pair {t : Columns K U A Z} {N : Submodule K U}
    (h : b.Crop L p) (k : d.Crop M q)
    {i : Z ⟶ X} {r : X ⟶ Z} {j : Z ⟶ Y} {s : Y ⟶ Z}
    (hi : t.Carries b N L i) (hr : b.Carries t L N r)
    (hj : t.Carries d N M j) (hs : d.Carries t M N s)
    (e : i ≫ r + j ≫ s = 𝟙 _) :
    t.Crop N (i ≫ p ≫ r + j ≫ q ≫ s) := by
  refine ⟨?_, ((h.lands.thenLands hr).pre _).add ((k.lands.thenLands hs).pre _)⟩
  intro v hv
  rw [Preadditive.comp_add, ← Category.assoc i, ← Category.assoc, h.fix hi v hv, Category.assoc,
    ← Category.assoc j, ← Category.assoc _ _ s, k.fix hj v hv, Category.assoc,
    ← Preadditive.comp_add,e,Category.comp_id]

/-- Replace a higher projector so it commutes with a lower one. -/
lemma adjust {L' : Submodule K V} {g : X ⟶ X}
    (h : b.Crop L p) (j : b.Crop L' g) (le : L ≤ L') :
    b.Crop L' (g + (p - g ≫ p)) := by
  refine ⟨?_, j.lands.add ((h.lands.sub (h.lands.pre g)).mono le)⟩
  intro v hv
  rw [Preadditive.comp_add,Preadditive.comp_sub, ← Category.assoc,j.left v hv,sub_self,add_zero]

end Crop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
