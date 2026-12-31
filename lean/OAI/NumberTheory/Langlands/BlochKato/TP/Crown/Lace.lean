module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.View
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Lens
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Braid

/-!
# Weaving actual solutions

Changing coefficients on solutions by **real matrices whose entries
move via τ** (a ring of operators on the fabric). Use such maps to
insert many mode solution spaces as summands, keeping track of all
the readings.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio CX REC Scale Function

section Act

variable {R : Type} [Ring R] {J L T : Type} [Fintype L]
  {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D}
  (τ : ℝ →+* F.Op F ∅ 0)
  {d : D}

/-- Real matrix action as an operator on a fee slot. -/
abbrev act (C : Matrix J L ℝ) := cxMap (C.map τ) d

namespace act

theorem zero : act (d := d) τ (0 : Matrix J L ℝ) = 0 := by
  rw [act, Matrix.map_zero _ (map_zero τ), cxMap_zero]

theorem one [DecidableEq L] : act (d := d) τ (1 : Matrix L L ℝ) = LinearMap.id := by
  rw [act, Matrix.map_one _ (map_zero τ) (map_one τ), cxMap_one]

theorem mul [Fintype J] (C : Matrix T J ℝ) (B : Matrix J L ℝ) :
    act (d := d) τ (C * B) = (act τ C).comp (act τ B) := by
  rw [act, Matrix.map_mul, cxMap_mul]

open Fabric Fabric.Op in
theorem add (C B : Matrix J L ℝ) :
    act (d := d) τ (C + B) = act τ C + act τ B := by
  refine LinearMap.ext fun x ↦ funext fun j ↦ ?_
  simp [act, cxMap, mh_apply, Finset.sum_add_distrib]

def plus := AddMonoidHom.mk' (act (d := d) (J := J) (L := L) τ) (add τ)

variable {P : Type} [Fintype P]

theorem parts [Fintype J] [DecidableEq L] [DecidableEq P]
    (c : P → Matrix J L ℝ) (t : P → Matrix L J ℝ)
    (split : ∀ i j, t i * c j = if i = j then 1 else 0)
    (x : P → L → (F.slot ∅ d).H 1) :
    (∑ i, act τ (c i) (x i)) = 0 ↔ ∀ i, x i = 0 := by
  constructor
  · intro h i
    apply_fun act τ (t i) at h
    rw [map_sum, map_zero, Finset.sum_eq_single i] at h
    · rwa [← LinearMap.comp_apply, ← mul, split, ite_eq_left rfl, one] at h
    · intro j _ ne
      rw [← LinearMap.comp_apply, ← mul, split, ite_eq_right ne.symm, zero]
      rfl
    · exact fun nh ↦ (nh (Finset.mem_univ i)).elim
  · exact fun h ↦ Finset.sum_eq_zero fun i _ ↦ by rw [h, map_zero]

theorem covers [Fintype J] [DecidableEq J]
    (c : P → Matrix J L ℝ) (t : P → Matrix L J ℝ)
    (cover : ∑ i, c i * t i = 1)
    (x : J → (F.slot ∅ d).H 1) :
    (∑ i, act τ (c i) (act τ (t i) x)) = x := by
  simp_rw [← LinearMap.comp_apply, ← mul]
  change (∑ i, plus τ (c i * t i) x) = x
  rw [← LinearMap.sum_apply, ← map_sum, cover]
  change act τ 1 x = x
  rw [one]
  rfl

end act
end Act

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {E : Point} {F : Fabric E.R (HD I K)}
  {J L P : Type} [Fintype J] [Fintype L] [Fintype P]
  (τ : ℝ →+* F.Op F ∅ 0)
  (S : Finset (Place ℚ)) (s : F.Spin)

/-- Real matrix moves solution spaces. -/
def Moves (M : Roll F J) (N : Roll F L) (C : Matrix J L ℝ) : Prop :=
  ∀ η A d, ∃ f : Volume S η A N s d →ₗ[E.R] Volume S η A M s d,
    (∀ z x n, (f z).val x n = act τ C (z.val x n)) ∧
    ∀ z x δ, view x δ (f z) = act τ C (view x δ z)

theorem moves {M : Roll F J} {N : Roll F L} {C : Matrix J L ℝ}
    (card : CardWise S F)
    (br : M.Braid N (Envoy S) (C.map τ))
    (st : ∀ z, (τ z).Stirs s s I.e) :
    Moves τ S s M N C := fun _ _ _ ↦
  ⟨braid card br (fun _ _ ↦ st _), fun _ _ _ ↦ braid_apply ..,
    fun _ _ _ ↦ view_braid ..⟩

variable {S s}
  {M : Roll F J} {N : P → Roll F L}
  {η : ℝ} {A : Set ℕ} {d : Shift (HD I K)}

local notation "V" => Volume S η A M s d
local notation "W" => fun i ↦ Volume S η A (N i) s d

/-- Solution stitching by the specified real coefficient matrices. -/
structure Lace (c : P → Matrix J L ℝ) (f : (∀ i, W i) →ₗ[E.R] V) : Prop where
  pages : ∀ z x n, (f z).val x n = ∑ i, act τ (c i) ((z i).val x n)
  views : ∀ z x δ, view x δ (f z) = ∑ i, act τ (c i) (view x δ (z i))
  injective : Injective f
  sees : ∀ z x δ, view x δ (f z) = 0 ↔ ∀ i, view x δ (z i) = 0

variable {τ}
  {c : P → Matrix J L ℝ} {t : P → Matrix L J ℝ}
  {f : (∀ i, Volume S η A (N i) s d) →ₗ[E.R] Volume S η A M s d}

theorem Lace.surjective [DecidableEq J] (hf : Lace τ c f)
    (test : ∀ i, Moves τ S s (N i) M (t i))
    (cover : ∑ i, c i * t i = 1) :
    Surjective f := by
  choose g hg using fun i ↦ test i η A d
  intro z
  refine ⟨fun i ↦ g i z, Subtype.ext (funext fun x ↦ funext fun n ↦ ?_)⟩
  rw [hf.pages]
  simp_rw [fun i ↦ (hg i).1]
  exact act.covers _ _ _ cover _

theorem Lace.insertion (hf : Lace τ c f) (x y : ℕ) :
    Gaze.Insertion (X := V) (Z := W) ((gaze x).duo (gaze y))
      (fun _ ↦ (gaze x).duo (gaze y)) := by
  refine ⟨f, fun δ z ↦ ?_⟩
  change (view x δ (f z) = 0 ∧ view y δ (f z) = 0) ↔ _
  rw [hf.sees, hf.sees, ← forall_and]
  exact Iff.rfl

theorem lace [DecidableEq P] [DecidableEq L]
    (ins : ∀ i, Moves τ S s M (N i) (c i))
    (split : ∀ i j, t i * c j = if i = j then 1 else 0) :
    ∃ f : (∀ i, W i) →ₗ[E.R] V, Lace τ c f := by
  choose g hg using fun i ↦ ins i η A d
  let f : (∀ i, W i) →ₗ[E.R] V := ∑ i, g i ∘ₗ LinearMap.proj i
  have eval z : f z = ∑ i, g i (z i) := LinearMap.sum_apply ..
  have pages z x n : (f z).val x n = ∑ i, act τ (c i) ((z i).val x n) := by
    simp only [eval, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, fun i ↦ (hg i).1]
  have views z x δ : view x δ (f z) = ∑ i, act τ (c i) (view x δ (z i)) := by
    rw [eval, map_sum]
    simp_rw [fun i ↦ (hg i).2]
  refine ⟨f, pages, views, ?_, fun z x δ ↦ ?_⟩
  · refine (injective_iff_map_eq_zero f).mpr fun z hz ↦ funext fun i ↦
      Subtype.ext (funext fun x ↦ funext fun n ↦ ?_)
    refine (act.parts τ c t split (fun i ↦ (z i).val x n)).mp ?_ i
    rw [← pages, hz]
    rfl
  · rw [views]
    exact act.parts τ c t split _

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
