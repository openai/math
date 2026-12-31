module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Roll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Dot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envoy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay

/-!
# Deep presentations of transported inputs

Vectors for every active index, with a deep presentation. Along an edge,
one may take that presentation at the source vertex and *launch* it: apply
a discounting relay then movement. One must get the restriction of the
target vector (at ordinary depth). Movements toward x pay toll on x.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

open Scale Studio Twist

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R] {J : Type}

section
variable {I : ℕ → Type} (S : Finset (Place ℚ)) (x : ℕ)

local notation "N₀" => HB.natScale (I := I)

abbrev pike (h : HB I) : HD I K := mark x (HP.stamp S h)
abbrev bay : HD I K := -pike S x (N₀^7)
abbrev toll : HD I K := pike S x (N₀^4)
abbrev basin : HD I K := -pike S x (N₀^15)
abbrev fare : HD I K := pike S x (N₀^15 - N₀^14)
abbrev haul : HD I K := pike S x (N₀^14)
abbrev socket (y : ℕ) : HD I K := -haul S x - haul S y

theorem pike_nonneg {a : HB I} (ha : 0 ≤ a) : 0 ≤ (pike S x a : HD I K) :=
  mark_nonneg.mpr (HP.stamp_nonneg S ha)

theorem pike_mono : Monotone (pike S x : HB I → HD I K) :=
  fun _ _ h => mark_le_mark.mpr (HP.stamp_mono S h)

theorem pike_add (a b : HB I) :
    pike S x (a+b) = pike S x a + (pike S x b : HD I K) := by
  simp [pike, HP.stamp_add]

theorem basin_le : basin S x ≤ (bay S x : HD I K) :=
  neg_le_neg (pike_mono S x (pow_le_pow_right₀ HB.natScale_ge_one (by decide)))

theorem basin_fare :
    basin S x + fare S x = -(haul S x : HD I K) := by
  rw [← add_eq_zero_iff_eq_neg, add_assoc]
  unfold fare haul basin
  rw [← pike_add, sub_add_cancel, neg_add_cancel]

theorem relay_due (y : ℕ) :
    basin S y + (fare S y - haul S x) ≤ (socket S x y : HD I K) := by
  rw [← add_sub_assoc, basin_fare, socket, sub_eq_add_neg, sub_eq_add_neg, add_comm]

open scoped Studio.Slices in
private theorem bound : N₀^7 + N₀^4 ≤ N₀^14 := by
  ultra
  have h : ∀ᶠ (n : ℕ) in uf.f, (n : ℝ)^7 + (n : ℝ)^4 ≤ (n : ℝ)^14 := by growth [huge_N]
  exact h.mono fun _ h _ => h

theorem haul_nonneg : 0 ≤ (haul S x : HD I K) :=
  pike_nonneg S x (pow_nonneg HB.natScale_nonneg _)

theorem toll_due (y : ℕ) :
    socket S x y + toll S x ≤ (bay S x : HD I K) := by
  apply le_trans (add_le_add_left (sub_le_self _ (haul_nonneg S y)) _)
  unfold toll bay
  rw [neg_add_le_iff_le_add, ← sub_eq_add_neg, le_sub_iff_add_le', ← pike_add]
  exact pike_mono S x bound

abbrev edge (y : ℕ) (e : Seam K) : Set (HD I K) :=
  {seam x y (HS.const I e)}

end

variable {I : Batch}
variable {F : Fabric R (HD I K)}

abbrev Head (F : Fabric R (HD I K)) (J : Type) (S : Finset (Place ℚ)) :=
  ∀ x, J → (F.slot ∅ (basin S x)).H 1

abbrev Surf (F : Fabric R (HD I K)) (J : Type) (S : Finset (Place ℚ)) :=
  ∀ x, J → (F.slot ∅ (bay S x)).H 1

def spray (S : Finset (Place ℚ)) (α : Head F J S) : Surf F J S :=
  fun x j => (F.up ∅ (basin_le S x)).H 1 (α x j)

variable [Fintype J]
structure Jolt (S : Finset (Place ℚ)) (active : ℕ → Prop) (M : Roll F J) (spin : F.Spin)
    (α : Head F J S) : Prop where
  single (x : ℕ) (hx : active x) (j : J) : α x j ∈ spin.dot ∅ (basin S x) 1
  rides (x y : ℕ) (e : Seam K) (hx : active x) (hy : active y) (ne : x ≠ y)
    (he : Postcard e) (f : F.Op F (edge x y e) (fare S y - haul S x))
    (hf : f.Relay (fare S y)) (j : J) :
      (F.res (Set.empty_subset (edge x y e)) _).H 1 (spray S α x j) =
        ∑ k, ((M.move x y (HS.const I e) (toll S x) j k).map (toll_due S x y)).H 1
          ((f.map (relay_due S x y)).H 1 ((F.res (Set.empty_subset _) _).H 1 (α y k)))

def Surface (S : Finset (Place ℚ)) (active : ℕ → Prop) (M : Roll F J) (spin : F.Spin)
    (ζ : Surf F J S) : Prop :=
  ∃ α, spray S α = ζ ∧ Jolt S active M spin α

variable {S : Finset (Place ℚ)} {active : ℕ → Prop} {spin : F.Spin} {M : Roll F J}
variable {L : Type} [Fintype L] [DecidableEq L]

theorem Jolt.pile (α : L → Head F J S)
    (h : ∀ l, Jolt S active M spin (α l)) :
    Jolt S active (M.right L) spin (fun x j => α j.2 x j.1) where
  single x hx j := (h j.2).single x hx j.1
  rides x y e hx hy ne he f hf j := by
    refine Eq.trans ((h j.2).rides x y e hx hy ne he f hf j.1) ?_
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Roll.right, Fabric.Op.mr_apply]
    rw [Fintype.sum_eq_single j.2, ite_eq_left rfl]
    intro l hl
    rw [ite_eq_right (Ne.symm hl)]
    simp

theorem Surface.pile (ζ : Surf F (J × L) S)
    (h : ∀ l, Surface S active M spin (fun x j => ζ x (j,l))) :
    Surface S active (M.right L) spin ζ := by
  choose α eq good using h
  refine ⟨_, ?_, Jolt.pile α good⟩
  funext x j
  exact congrFun (congrFun (eq j.2) x) j.1

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream
