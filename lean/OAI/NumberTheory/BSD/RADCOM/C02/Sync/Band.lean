module
public import OAI.NumberTheory.HeckeWeil.G.Copies

/-!
# Finite uniform product webs
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology


open scoped BigOperators

variable {F : Frame} {J : Type} [Fintype J] [Nonempty J] {W : J → Web F} {A B : F}

/-- Product points before web bundling. -/
def PiPt (W : J → Web F) (A : F) : Type 1 := ∀ j, W j A


namespace PiPt

def atIdx (x : PiPt W A) : ∀ j, W j A := x

local postfix:max "↓" => atIdx

instance : Zero (PiPt W A) := ⟨fun _ => 0⟩

open Real Finset

set_option linter.unusedSectionVars false in
lemma l2 {a b c : J → ℝ} (ha : ∀ j, 0 ≤ a j) (h : ∀ j, a j ≤ b j + c j) :
    √(𝔼 j, a j ^ 2) ≤ √(𝔼 j, b j ^ 2) + √(𝔼 j, c j ^ 2) := by
  apply sqrt_le_iff.mpr
  constructor
  · positivity
  refine (expect_le_expect (fun j _ => pow_le_pow_left₀ (ha j) (h j) 2)).trans ?_
  have hb : 0 ≤ 𝔼 j, b j ^ 2 := expect_nonneg (fun _ _ => sq_nonneg _)
  have hc : 0 ≤ 𝔼 j, c j ^ 2 := expect_nonneg (fun _ _ => sq_nonneg _)
  simp_rw [add_sq, mul_assoc, expect_add_distrib, ← mul_expect, sq_sqrt hb, sq_sqrt hc]

  gcongr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt hb, sq_sqrt hc]
  simp_rw [expect_eq_sum_div_card, div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq ..) (sq_nonneg _)

instance : MetricSpace (PiPt W A) where
  dist x y := √(𝔼 j, dist (x↓ j) (y↓ j) ^ 2)
  dist_self x := by simp
  dist_comm x y := by simp_rw [dist_comm (x↓ _)]
  dist_triangle x y z := l2 (fun _ => dist_nonneg) (fun _ => dist_triangle ..)
  eq_of_dist_eq_zero := by
    intro x y h
    have h := (sqrt_eq_zero (expect_nonneg (fun _ _ => sq_nonneg _))).mp h
    have h := (expect_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h
    exact funext (fun j => dist_eq_zero.mp (sq_eq_zero_iff.mp (h j (mem_univ _))))

lemma dist_congr {x y : PiPt W A} {z w : PiPt W B}
    (h : ∀ j, dist (x↓ j) (y↓ j) = dist (z↓ j) (w↓ j)) :
    dist x y = dist z w := congrArg sqrt (expect_congr rfl (fun j _ => congrArg (· ^ 2) (h j)))

end PiPt

/-- Uniform product web. -/
@[instance_reducible] def band (W : J → Web F) : Web F where
  Pt := PiPt W
  act g x j := g ▷ᵍ x.atIdx j
  ten x y j := x.atIdx j ⊗ᵍ y.atIdx j
  act_id _ := funext fun j => (W j).act_id _
  act_seq _ _ _ := funext fun j => (W j).act_seq ..
  act_par _ _ _ _ := funext fun j => (W j).act_par ..
  act_swap _ _ := funext fun j => (W j).act_swap ..
  act_assoc _ _ _ := funext fun j => (W j).act_assoc ..
  act_unitor _ := funext fun j => (W j).act_unitor ..
  act_zero _ := funext fun j => (W j).act_zero ..
  dist_act _ _ _ := PiPt.dist_congr fun j => (W j).dist_act ..
  ten_zero _ _ := funext fun j => (W j).ten_zero ..
  dist_ten_r _ _ _ := PiPt.dist_congr fun j => (W j).dist_ten_r ..

def coord (j : J) (x : band W A) : W j A := PiPt.atIdx x j

def assemble (x : ∀ j, W j A) : band W A := x

@[simp] lemma coord_assemble (j : J) (x : ∀ j, W j A) : coord j (assemble x) = x j := rfl

lemma ext {x y : band W A} (h : ∀ j, coord j x = coord j y) : x = y := funext h

@[simp] lemma coord_zero (j : J) : coord j (0 : band W A) = 0 := rfl

@[simp] lemma coord_act (j : J) (g : A ⟶ᵍ B) (x : band W A) :
    coord j (g ▷ᵍ x) = g ▷ᵍ coord j x := rfl

@[simp] lemma coord_ten (j : J) (x : band W A) (y : band W B) :
    coord j (x ⊗ᵍ y) = coord j x ⊗ᵍ coord j y := rfl

open Finset

lemma band_dist_sq (x y : band W A) :
    dist x y ^ 2 = 𝔼 j, dist (coord j x) (coord j y) ^ 2 :=
  Real.sq_sqrt (expect_nonneg (fun _ _ => sq_nonneg _))

lemma band_size_sq (x : band W A) : size x ^ 2 = 𝔼 j, size (coord j x) ^ 2 :=
  band_dist_sq x 0

lemma dist_coord (j : J) (x y : band W A) :
    dist (coord j x) (coord j y) ≤ √(Fintype.card J) * dist x y := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), band_dist_sq, expect_eq_sum_div_card, card_univ,
    mul_div_cancel₀ _ (show (Fintype.card J : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)]
  exact single_le_sum (f := fun j => dist (coord j x) (coord j y) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j)

lemma coord_lipschitz (j : J) :
    LipschitzWith ⟨√(Fintype.card J), by positivity⟩ (coord (W := W) (A := A) j) :=
  LipschitzWith.of_dist_le_mul (dist_coord j)

lemma band_dist_le {x y : band W A} {r : ℝ} (h : ∀ j, dist (coord j x) (coord j y) ≤ r) :
    dist x y ≤ r := by
  apply le_of_sq_le_sq _ (dist_nonneg.trans (h (Classical.ofNonempty)))
  rw [band_dist_sq]
  exact (expect_le_expect (fun j _ => pow_le_pow_left₀ dist_nonneg (h j) 2)).trans_eq
    (expect_const univ_nonempty _)

lemma band_tendsto {σ : Type*} {l : Filter σ} {f : σ → band W A} {x : band W A}
    (h : ∀ j, Tendsto (fun i => coord j (f i)) l (𝓝 (coord j x))) : Tendsto f l (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_all.mpr (fun j => Metric.tendsto_nhds.mp (h j) _ (half_pos hε))]
    with i hi
  exact (band_dist_le (fun j => (hi j).le)).trans_lt (half_lt_self hε)

section
variable [∀ j, CompleteCat (W j)]


open OAI.NumberTheory.Transcendence.Schanuel.CAT

instance : CompleteCat (band W) where
  comparison A := ⟨fun a b t => ⟨assemble (fun j => chord (coord j a) (coord j b) t), by
    intro z
    simp only [band_dist_sq, coord_assemble, mul_expect, ← expect_add_distrib, ← expect_sub_distrib]
    exact expect_le_expect (fun j _ => cn ..)⟩⟩
  complete A := ⟨by
    intro l h
    choose x hx using fun j => CompleteSpace.complete (h.map (coord_lipschitz j).uniformContinuous)
    exact ⟨assemble x, tendsto_id'.mp (band_tendsto hx)⟩⟩

@[simp] lemma coord_chord (j : J) (x y : band W A) (t : unitInterval) :
    coord j (chord x y t) = chord (coord j x) (coord j y) t := by
  have e : assemble (fun j => chord (coord j x) (coord j y) t) = chord x y t := by
    have h := t.property.1
    have h' := sub_nonneg.mpr t.property.2
    apply eq_chord <;> apply le_of_sq_le_sq _ (by positivity) <;>
      simp [mul_pow, band_dist_sq, mul_expect]
  rw [← e, coord_assemble]

end

variable [∀ j, Lat (W j)]

section
local instance bandLattice : Lattice (band W A) :=
  inferInstanceAs (Lattice (∀ j, W j A))

local instance bandLen : Len (band W A) := ⟨fun x => 𝔼 j, len (coord j x)⟩
local instance bandShift : Shift (band W A) where
  rate := 1
  shift x s := assemble (fun j => shift (coord j x) s)


lemma blen (x : band W A) : len x = 𝔼 j, len (coord j x) := rfl
lemma bshift (x : band W A) (j : J) (s : ℝ) : coord j (shift x s) = shift (coord j x) s := rfl

local instance bandWBT : WBT (band W A) where
  rate_nonneg := zero_le_one
  shift_zero x := ext fun j => Axial.shift_zero (coord j x)
  shift_shift x s t := ext fun j => Axial.shift_shift (coord j x) s t
  len_zero := by simp [blen, Axial.len_zero]
  len_shift x s := by
    simp only [blen, bshift, Axial.len_shift, Lat.rate_one, expect_add_distrib,
      expect_const univ_nonempty]
    rfl
  dist_sq_shift x y s := by
    simp only [band_dist_sq, bshift, Axial.dist_sq_shift, Lat.rate_one, expect_add_distrib,
      expect_const univ_nonempty, blen, ← expect_sub_distrib, ← mul_expect]
    rfl
  len_mono x y h := by
    rw [blen, blen]
    exact expect_le_expect fun j _ => WBT.len_mono (show coord j x ≤ coord j y from h j)
  len_val x y := by
    simp only [blen, ← expect_add_distrib]
    exact expect_congr rfl (fun j _ => WBT.len_val (coord j x) (coord j y))
  shift_mono s x y h j := by
    change shift (coord j x) s ≤ shift (coord j y) s
    exact WBT.shift_mono s (show coord j x ≤ coord j y from h j)
  monotone_shift x _ _ h j := WBT.monotone_shift (coord j x) h
  dist_sq_sort x y z w := by
    simp only [band_dist_sq, ← expect_add_distrib]
    exact expect_le_expect (fun j _ => WBT.dist_sq_sort (coord j x) (coord j y) (coord j z) (coord j w))


instance : Lat (band W) where
  kit A := LatKit.of (band W A)
  rate_one _ := rfl
  act_inf g x y := ext fun j => Lat.act_inf g (coord j x) (coord j y)
  act_shift g x s := ext fun j => Lat.act_shift g (coord j x) s
  inf_ten x y z := ext fun j => Lat.inf_ten (coord j x) (coord j y) (coord j z)
  sup_ten x y z := ext fun j => Lat.sup_ten (coord j x) (coord j y) (coord j z)
  shift_ten x s y := ext fun j => Lat.shift_ten (coord j x) s (coord j y)

end

lemma band_len (x : band W A) : len x = 𝔼 j, len (coord j x) := rfl
lemma band_le (x y : band W A) : x ≤ y ↔ ∀ j, coord j x ≤ coord j y := .rfl
@[simp] lemma coord_shift (j : J) (x : band W A) (s : ℝ) :
    coord j (shift x s) = shift (coord j x) s := rfl
@[simp] lemma coord_inf (j : J) (x y : band W A) :
    coord j (x ⊓ y) = coord j x ⊓ coord j y := rfl
@[simp] lemma coord_sup (j : J) (x y : band W A) :
    coord j (x ⊔ y) = coord j x ⊔ coord j y := rfl

@[simp] lemma coord_anchor (j : J) (s : ℝ) :
    coord j (anchor s : band W A) = anchor s := rfl

section
variable [∀ j, Conic (W j)]

section
local instance bandDil : Dil (band W A) := ⟨fun t x => assemble fun j => dil t (coord j x)⟩
lemma bdil (j : J) (t : ℝ) (x : band W A) : coord j (dil t x) = dil t (coord j x) := rfl
local instance bandCone : WBTCone (band W A) where
  dil_nonpos h x := ext fun j => WBTCone.dil_nonpos h (coord j x)
  dil_one x := ext fun j => WBTCone.dil_one (coord j x)
  dil_mul ht hs x := ext fun j => WBTCone.dil_mul ht hs (coord j x)
  dil_mono t x y h := by
    rw [band_le] at h ⊢
    intro j
    rw [bdil, bdil]
    exact WBTCone.dil_mono t (h j)
  dist_dil ht x y := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    simp only [mul_pow, band_dist_sq, bdil, WBTCone.dist_dil ht, mul_expect]
  dist_dil_self ht hs x := by
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
    simp only [mul_pow, band_dist_sq, bdil, WBTCone.dist_dil_self ht hs, mul_expect]
    rfl

instance : Conic (band W) where
  cone A := ConeKit.of (band W A)
end

@[simp] lemma coord_dil (j : J) (t : ℝ) (x : band W A) : coord j (dil t x) = dil t (coord j x) := rfl
end

variable [Copies F] [∀ j, Blocks (W j)]

section
local instance bandBlocks : BlockData (band W) where
  stack I _ x := assemble fun j => stack I (fun i => coord j (x i))
  mix I _ g x := assemble fun j => mix I g (coord j x)

lemma bstack (j : J) (I : Slots) (x : I → band W A) :
    coord j (stack I x) = stack I (fun i => coord j (x i)) := rfl

lemma bmix (j : J) (I : Slots) (g : I.GLQ) (x : band W (F.copy I ▣ A)) :
    coord j (mix I g x) = mix I g (coord j x) := rfl

lemma bpair (j : J) (x y : band W A) :
    coord j (x ⊕ᵍ y) = coord j x ⊕ᵍ coord j y := by
  unfold pairStack
  rw [bstack]
  exact congrArg (stack .two) (funext (fun | true => rfl | false => rfl))

lemma bonly (j : J) (I : Slots) (i : I) (x u : band W A) :
    coord j (stack I (I.only i x u)) = stack I (I.only i (coord j x) (coord j u)) := by
  rw [bstack]
  congr 1
  funext k
  unfold Slots.only
  split <;> rfl


instance : Blocks (band W) where
  stack_inf I _ x y := ext fun j =>
    Blocks.stack_inf I (fun i => coord j (x i)) (fun i => coord j (y i))
  stack_sup I _ x y := ext fun j =>
    Blocks.stack_sup I (fun i => coord j (x i)) (fun i => coord j (y i))
  stack_shift I _ x s := ext fun j => Blocks.stack_shift I (fun i => coord j (x i)) s
  stack_const I _ X := ext fun j => Blocks.stack_const I (coord j X)
  stack_ten I _ _ x Y := ext fun j => Blocks.stack_ten I (fun i => coord j (x i)) (coord j Y)
  ctrl_stack I _ _ g x := ext fun j => Blocks.ctrl_stack I g (fun i => coord j (x i))
  perm_stack I K _ e x := ext fun j => Blocks.perm_stack I K e (fun i => coord j (x i))
  fuse_stack I K _ z := ext fun j => Blocks.fuse_stack I K (fun i k => coord j (z i k))
  mix_id I _ X := ext fun j => Blocks.mix_id I (coord j X)
  mix_trans I _ g h X := ext fun j => Blocks.mix_trans I g h (coord j X)
  mix_inf I _ g X Y := ext fun j => Blocks.mix_inf I g (coord j X) (coord j Y)
  mix_shift I _ g X s := ext fun j => Blocks.mix_shift I g (coord j X) s
  mix_act I _ _ g e X := ext fun j => Blocks.mix_act I g e (coord j X)
  mix_ten I _ _ g X Y := ext fun j => Blocks.mix_ten I g (coord j X) (coord j Y)
  mix_const I _ g X := ext fun j => Blocks.mix_const I g (coord j X)
  dist_mix I _ g x y := PiPt.dist_congr fun j => Blocks.dist_mix I g (coord j x) (coord j y)
  dist_stack I _ x y := by
    simp only [band_dist_sq, bstack, Blocks.dist_stack, expect_eq_sum_div_card, ← sum_div]
    rw [sum_comm, div_right_comm]
  mix_only I _ g i k hg x u h := by
    rw [band_le] at h
    refine ext fun j => ?_
    rw [bmix, bonly, bonly, Blocks.mix_only I g i k hg _ _ (h j)]
  shear_elim x y u v h₁ h₂ h₃ h₄ := by
    rw [band_le] at h₁ h₂ h₃ h₄
    have h j := Blocks.shear_elim _ _ _ _ (h₁ j) (h₂ j) (h₃ j) (h₄ j)
    constructor <;> refine ext fun j => ?_ <;>
      simp only [shear, coord_inf, coord_sup, bpair, bmix]
    · exact (h j).1
    · exact (h j).2

end

@[simp] lemma coord_stack (j : J) (I : Slots) (x : I → band W A) :
    coord j (stack I x) = stack I (fun i => coord j (x i)) := rfl

@[simp] lemma coord_mix (j : J) (I : Slots) (g : I.GLQ) (x : band W (F.copy I ▣ A)) :
    coord j (mix I g x) = mix I g (coord j x) := rfl

@[simp] lemma coord_pairStack (j : J) (x y : band W A) :
    coord j (x ⊕ᵍ y) = coord j x ⊕ᵍ coord j y := bpair j x y

end OAI.NumberTheory.BSD.RADCOM.C02.Sync
