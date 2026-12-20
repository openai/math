module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Kummer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.LimExact

/-!
# Tate modules of Brauer group and exactness
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open Deep

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y Z : Scheme.{0}}

abbrev brZ (X : Scheme.{0}) := Tate.T (br X) ℓ

abbrev brQ (X : Scheme.{0}) := Tate.V (br X) ℓ

def brPullZ (f : X ⟶ Y) : brZ ℓ Y →ₗ[ℤ_[ℓ]] brZ ℓ X :=
  (Tate.towerMap ℓ (brPull f)).lim

def brPullQ (f : X ⟶ Y) : brQ ℓ Y →ₗ[ℚ_[ℓ]] brQ ℓ X :=
  Tate.map ℓ (brPull f)

@[simp] lemma brPullZ_id : brPullZ ℓ (𝟙 X) = .id := by
  unfold brPullZ brPull; rw [pullU_id, Tate.towerMap_id, ATower.Hom.id_lim]

@[simp] lemma brPullQ_id : brPullQ ℓ (𝟙 X) = .id := by
  unfold brPullQ brPull; rw [pullU_id, Tate.map_id]

lemma brPullZ_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    brPullZ ℓ (f ≫ g) = brPullZ ℓ f ∘ₗ brPullZ ℓ g := by
  unfold brPullZ brPull; rw [pullU_comp, Tate.towerMap_comp, ATower.Hom.comp_lim]

lemma brPullQ_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    brPullQ ℓ (f ≫ g) = brPullQ ℓ f ∘ₗ brPullQ ℓ g := by
  unfold brPullQ brPull; rw [pullU_comp, Tate.map_comp]

def toBrZ (X : Scheme.{0}) : HZ ℓ X 2 →ₗ[ℤ_[ℓ]] brZ ℓ X := (toUTower ℓ X 2).lim
def toBrQ (X : Scheme.{0}) : HQ ℓ X 2 →ₗ[ℚ_[ℓ]] brQ ℓ X := (toUTower ℓ X 2).rat

abbrev brToQ (X : Scheme.{0}) := (Tate.tower (br X) ℓ).toRat

variable {ℓ}

lemma brPullZ_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : brZ ℓ Z) :
    brPullZ ℓ (f ≫ g) x = brPullZ ℓ f (brPullZ ℓ g x) := by rw [brPullZ_comp]; rfl

lemma brPullQ_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : brQ ℓ Z) :
    brPullQ ℓ (f ≫ g) x = brPullQ ℓ f (brPullQ ℓ g x) := by rw [brPullQ_comp]; rfl

lemma brPullZ_val (f : X ⟶ Y) (x : brZ ℓ Y) (n : ℕ) :
    (brPullZ ℓ f x n).val = brPull f (x n).val := rfl

lemma brPullQ_toQ (f : X ⟶ Y) (x : brZ ℓ Y) :
    brPullQ ℓ f (brToQ ℓ Y x) = brToQ ℓ X (brPullZ ℓ f x) :=
  Tate.map_toRat ..

lemma toBrZ_val (x : HZ ℓ X 2) (n) :
    (toBrZ ℓ X x n).val = toBr (ℓ^n) X (x n) := rfl

lemma toBrZ_pull (f : X ⟶ Y) (x : HZ ℓ Y 2) :
    toBrZ ℓ X (pullZ ℓ 2 f x) = brPullZ ℓ f (toBrZ ℓ Y x) :=
  ATower.Lim.ext fun _ => Subtype.ext (toBr_pull ..)

lemma toBrQ_toQ (x : HZ ℓ X 2) :
    toBrQ ℓ X (toQ ℓ X 2 x) = brToQ ℓ X (toBrZ ℓ X x) :=
  (toUTower ℓ X 2).rat_toRat x

lemma toBrQ_pull (f : X ⟶ Y) (x : HQ ℓ Y 2) :
    toBrQ ℓ X (pullQ ℓ 2 f x) = brPullQ ℓ f (toBrQ ℓ Y x) := by
  obtain ⟨q,x,rfl⟩ := exists_smul_toQ x
  simp only [map_smul, pullQ_toQ, toBrQ_toQ, brPullQ_toQ, toBrZ_pull]

lemma toBrZ_surjective (h : Good ℓ X) : Surjective (toBrZ ℓ X) :=
  toUTower_lim_surjective h 2

lemma toBrQ_surjective (h : Good ℓ X) : Surjective (toBrQ ℓ X) := by
  intro x
  obtain ⟨q,x,rfl⟩ := (Tate.tower (br X) ℓ).exists_smul_toRat x
  obtain ⟨y,rfl⟩ := toBrZ_surjective h x
  exact ⟨q • toQ ℓ X 2 y, by rw [map_smul, toBrQ_toQ]⟩

lemma toBrZ_c1 (h : Good ℓ X) (c : X.Pic) : toBrZ ℓ X (c1Z h c) = 0 :=
  ATower.Lim.ext fun _ => Subtype.ext (toBr_c1 _ _)

lemma toBrQ_c1 (h : Good ℓ X) (c : X.Pic) : toBrQ ℓ X (c1Q h c) = 0 := by
  rw [← toQ_c1Z, toBrQ_toQ, toBrZ_c1, map_zero]

lemma toBrQ_toQ_zero (x : HZ ℓ X 2) :
    toBrQ ℓ X (toQ ℓ X 2 x) = 0 ↔ toBrZ ℓ X x = 0 := by
  rw [toBrQ_toQ, map_eq_zero_iff _ (Tate.toRat_injective ..)]

lemma toBrZ_zero_iff_level (h : Good ℓ X) (x : HZ ℓ X 2) :
    toBrZ ℓ X x = 0 ↔ ∀ n, ∃ c, c1 (h.pow n) c = x n := by
  refine ⟨fun e n => (toBr_zero_iff _ _).mp ?_, fun k =>
    ATower.Lim.ext fun n => Subtype.ext ((toBr_zero_iff _ _).mpr (k n))⟩
  rw [← toBrZ_val, e]
  rfl

/-- Span of divisor classes. -/
def spanZ (h : Good ℓ X) := Submodule.span ℤ_[ℓ] (Set.range (c1Z h))
def spanQ (h : Good ℓ X) := Submodule.span ℚ_[ℓ] (Set.range (c1Q h))

lemma c1_mem_spanZ (h : Good ℓ X) (c : X.Pic) : c1Z h c ∈ spanZ h :=
  Submodule.subset_span ⟨_,rfl⟩

lemma spanZ_le (h : Good ℓ X) {S : Submodule ℤ_[ℓ] (HZ ℓ X 2)}
    (k : ∀ c, c1Z h c ∈ S) : spanZ h ≤ S :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr k)

lemma pull_spanZ (f : X ⟶ Y) (h : Good ℓ Y) {x} (hx : x ∈ spanZ h) :
    pullZ ℓ 2 f x ∈ spanZ (h.pull f) := by
  rw [← Submodule.mem_comap]
  refine spanZ_le h ?_ hx
  intro c
  rw [Submodule.mem_comap, pullZ_c1Z]
  exact c1_mem_spanZ _ _

lemma toBrZ_zero_of_span (h : Good ℓ X) {x} (hx : x ∈ spanZ h) :
    toBrZ ℓ X x = 0 :=
  spanZ_le h (S := LinearMap.ker _) (toBrZ_c1 h) hx

lemma c1_mem_spanQ (h : Good ℓ X) (c : X.Pic) : c1Q h c ∈ spanQ h :=
  Submodule.subset_span ⟨_,rfl⟩

lemma spanQ_le (h : Good ℓ X) {S : Submodule ℚ_[ℓ] (HQ ℓ X 2)}
    (k : ∀ c, c1Q h c ∈ S) : spanQ h ≤ S :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr k)

lemma pull_spanQ (f : X ⟶ Y) (h : Good ℓ Y) {x} (hx : x ∈ spanQ h) :
    pullQ ℓ 2 f x ∈ spanQ (h.pull f) := by
  rw [← Submodule.mem_comap]
  refine spanQ_le h ?_ hx
  intro c
  rw [Submodule.mem_comap, pullQ_c1Q]
  exact c1_mem_spanQ _ _

lemma toBrQ_zero_of_span (h : Good ℓ X) {x} (hx : x ∈ spanQ h) :
    toBrQ ℓ X x = 0 :=
  spanQ_le h (S := LinearMap.ker _) (toBrQ_c1 h) hx

lemma toQ_span (h : Good ℓ X) {x} (hx : x ∈ spanZ h) : toQ ℓ X 2 x ∈ spanQ h :=
  spanZ_le h (S := ((spanQ h).restrictScalars ℤ_[ℓ]).comap (toQ ℓ X 2))
    (c1_mem_spanQ h) hx

variable [Module.Finite ℤ_[ℓ] (HZ ℓ X 2)]

lemma mem_spanZ (h : Good ℓ X) (x : HZ ℓ X 2) :
    x ∈ spanZ h ↔ toBrZ ℓ X x = 0 := by
  refine ⟨toBrZ_zero_of_span h, fun hx =>
    (strict h 2).mem_of_dense _ x (fun n => ?_)⟩
  obtain ⟨c,hc⟩ := (toBrZ_zero_iff_level h x).mp hx n
  exact ⟨_, c1_mem_spanZ h c, hc⟩

lemma mem_spanQ (h : Good ℓ X) (x : HQ ℓ X 2) :
    x ∈ spanQ h ↔ toBrQ ℓ X x = 0 := by
  refine ⟨toBrQ_zero_of_span h, fun hx => ?_⟩
  obtain ⟨q,y,rfl⟩ := exists_smul_toQ x
  rw [map_smul, smul_eq_zero, toBrQ_toQ_zero, ← mem_spanZ h] at hx
  rcases hx with rfl | hy
  · rw [zero_smul]; exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ q (toQ_span h hy)

lemma saturated (h : Good ℓ X) (x : HZ ℓ X 2) :
    toQ ℓ X 2 x ∈ spanQ h ↔ x ∈ spanZ h := by
  rw [mem_spanQ, toBrQ_toQ_zero, mem_spanZ]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
