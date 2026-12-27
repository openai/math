module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Cyclo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Survey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Shade

/-!
Cyclotomic divisibility at every branch; the two specializations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split

open Nat (Primes)
open Common Brand Patch Function
open scoped PowerSeries.WithPiTopology

namespace Bend

variable {p : Primes}

theorem ready (p : Primes) (d : Bool) : Ready (S p d) (rep p d) where
  continuous := by
    refine continuous_matrix (fun i j => (κ_continuous p).mul ?_)
    cases d
    · change Continuous (fun _ : Γ => ((1:ℤ) : ℤ_[p]))
      exact continuous_const
    exact (gaussChar_isLocallyConstant.comp (fun x => (x.val : ℤ_[p]))).continuous
  quiet q hq g hg := by
    have n : q ∉ ({p} : Finset _) := by
      rintro h
      rw [Finset.mem_singleton] at h
      subst q
      exact hq (mem_S _ _)
    ext i j
    rw [rep_entry, χ_quiet p d q hq g hg, κ_quiet p q n g hg, Int.cast_one, one_mul]
    rfl

theorem rep_false (p : Primes) : rep p false = tate p := by
  ext g i j
  rw [rep_entry, tate_entry, χ_false, Int.cast_one, mul_one]

section

variable (hp : p.val ≠ 2)
include hp

theorem ge_three : 3 ≤ p.val := by
  have := p.prop.two_le
  omega

theorem two_ne : two ≠ p := by
  rintro rfl
  exact hp rfl

theorem shade : Shade (rep p true) two := by
  obtain ⟨g,hg,e⟩ := gauss_inertia_two
  refine ⟨g,hg,?_⟩
  ext i j
  rw [rep_entry, κ_quiet p two (by simpa using two_ne hp) g hg, χ_true, e]
  simp

omit hp in
theorem spread {R : Type} [CommRing R] {i : ℤ_[p] →+* R} (h : Spread (tate p) 1 i) :
    Spread (rep p true) (-1) i where
  span := by
    apply top_unique
    intro x _
    have : x = x () () • pushM i (rep p true) 1 := by ext; simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  arch := by
    convert h.arch using 1
    ext
    simp [pushM_apply, tate_entry, rep_entry, κ_conj, χ_conj]

theorem frame : Frame (S p true) (rep p true) (fun _ => 1) (-1) where
  pos := by simp
  le := by simp
  mem := mem_S ..
  ready := ready ..
  spread := spread (tate_frame p).spread
  bright q h ne := by
    rcases show q = two ∨ q = p by simpa [S] using h with rfl|e
    · exact (shade hp).bright ne
    · contradiction

theorem credit (d : Bool) (i : Branch p) (e : tint i = d) {x : Γ → Unit → Λ p}
    (eu : Euler (S p d) (rep p d) i x)
    {D : Screen (Λ p) (Γ × Unit)} (m : Model (S p d) (lead (rep p d) i) D) :
    ∃ h, D.Credit ![uncurry x] h := by
  have s := sign_tint i
  rw [e] at s
  cases d
  · rw [rep_false] at eu m
    exact tate_divisibility (ge_three hp) s eu m
  · change sign i = -1 at s
    refine one_divisibility ?_ ?_ ((shade hp).latch (two_ne hp)) eu m
    · simpa only [s, Int.cast_neg, Int.cast_one] using frame hp
    · rw [s, Int.cast_neg, Int.cast_one]
      exact spread (tate_vertical (ge_three hp))

end

variable (p : Primes)

/-- Weight and augmentation. -/
def dressed (i : Branch p) (w : Λ p →+* ℤ_[p]) : RepMat Γ Unit ℤ_[p] :=
  pushM w (lead (rep p (tint i)) i)

abbrev cloth (i : Branch p) := dressed p i PowerSeries.constantCoeff

theorem cloth_entry (i : Branch p) (g) (j k : Unit) :
    cloth p i g j k = (cyc ℚ p g).val * θ i g := by
  simp [cloth, dressed, pushM_apply, lead_apply, rep_entry, wind_apply, gal_apply,
    θ_apply, PowerSeries.algebraMap_eq]
  change _ = κ p g * _
  ring

theorem weight_entry (t : ℕ) (d : Bool) (hd : tint (-(t : Branch p)) = d) (g) (j k : Unit) :
    dressed p (-t) (weight p (-t)) g j k =
      (cyc ℚ p g ^ (1 - (t : ℤ))).val * χ d g := by
  have h := weight_gal p (-(t : ℤ)) g
  rw [Int.cast_neg, Int.cast_natCast] at h
  rw [sub_eq_add_neg, zpow_add, zpow_one, Units.val_mul]
  simp only [dressed, pushM_apply, Matrix.map_apply, lead_apply, Matrix.smul_apply, rep_entry,
    smul_eq_mul, hd, PowerSeries.algebraMap_eq, map_mul, weight_C, wind_apply, h]
  change _ = κ p g * _ * _
  ring

/-- Write a single scalar cochain in the shape of a column family. -/
def strip (y : Γ → ℤ_[p]) (_ : Fin 1) (g : Γ) (_ : Unit) : ℤ_[p] := y g

variable {p}

/-- A ratio depositing at both points. -/
theorem specializes (hp : p.val ≠ 2) (i : Branch p) {x : Γ → Unit → Λ p}
    (eu : Euler (S p (tint i)) (rep p (tint i)) i x) :
    ∃ h, ∀ w : Λ p →+* ℤ_[p], Continuous w →
      Deposited (S p (tint i)) (dressed p i w) (strip p (fun g => w (x g ()))) (w h) := by
  have hm := mem_S p (tint i)
  obtain ⟨D,m⟩ := exists_model hm ((ready ..).lead i hm)
  obtain ⟨h,c⟩ := credit hp _ i rfl eu m
  have dep : Deposited (S p (tint i)) (lead (rep p (tint i)) i) (fun _ : Fin 1 => x) h := by
    refine ⟨fun _ => eu.relative, D, m, ?_⟩
    convert c using 1
    funext j
    fin_cases j
    rfl
  exact ⟨h,fun _ hw => dep.push hw⟩

/-! ## Count interpretation at augmentation -/

def shot (i : Branch p) (n : ℕ) :
    Shot (S p (tint i)) (cloth p i) n ≃ {f // Beats i n f} where
  toFun z := ⟨fun g => z.val g (), {
    law := fun g h => by
      simpa [act_eq, Matrix.mulVec, dotProduct, pushM_apply, cloth_entry]
        using congrFun (z.property.law g h) ()
    continuous := (continuous_apply ()).comp z.property.continuous
    quiet := fun q hn g hg => congrFun (z.property.quiet q hn g hg) ()
    arch := congrFun z.property.arch ()
  }⟩
  invFun z := ⟨fun g _ => z.val g, {
    law := fun g h => funext fun _ => by
      simp [z.property.law, act_eq, Matrix.mulVec, dotProduct, pushM_apply, cloth_entry]
    continuous := continuous_pi fun _ => z.property.continuous
    quiet := fun q hn g hg => funext fun _ => z.property.quiet q hn g hg
    arch := funext fun _ => z.property.arch
  }⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem knot_strip (y : Γ → ℤ_[p]) (n : ℕ) :
    Nat.card (knot (strip p y) n) * addOrderOf (PadicInt.toZModPow n ∘ y) = p.val ^ n := by
  let x := PadicInt.toZModPow n ∘ y
  let f : (Fin 1 → ZMod (p.val ^ n)) →+ (Γ → ZMod (p.val ^ n)) :=
    { toFun := fun a => a 0 • x
      map_zero' := zero_smul _ _
      map_add' := fun _ _ => add_smul .. }
  have ran : f.range = AddSubgroup.zmultiples x := by
    ext t
    rw [AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨k,hk⟩ := ZMod.intCast_surjective (a 0)
      exact ⟨k,show k • x = a 0 • x by rw [← hk, Int.cast_smul_eq_zsmul]⟩
    · rintro ⟨k,rfl⟩
      exact ⟨fun _ => k, Int.cast_smul_eq_zsmul ..⟩
  have ker : f.ker = (knot (strip p y) n).toAddSubgroup := by
    ext a
    change a 0 • x = 0 ↔ a ∈ knot _ _
    simp [mem_knot, strip, funext_iff, x]
  have h := f.ker.card_mul_index
  rw [AddSubgroup.index_ker, ker, ran, Nat.card_zmultiples] at h
  exact h.trans (by simp [Nat.card_eq_fintype_card])

theorem census {y : Branch p → Γ → ℤ_[p]} (h : Primed y) :
    Census (fun i => S p (tint i)) (cloth p) (fun i => strip p (y i)) := by
  obtain ⟨a,n,lt,orders,counts⟩ := h
  have k : (∏ i, Nat.card (knot (strip p (y i)) n)) ≤ p.val ^ a := by
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (pow_pos p.prop.pos n) (period p))
    refine (Nat.mul_le_mul_left _ orders).trans ?_
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    simp [knot_strip, Branch, ZMod.card]
  refine ⟨n,k.trans_lt (Nat.pow_lt_pow_right p.prop.one_lt lt),fun hfin => ?_⟩
  rw [Finset.prod_mul_distrib, Fintype.card_unit, pow_one, Finset.prod_const,
    Finset.card_univ, show Fintype.card (Branch p) = period p from ZMod.card _]
  simp_rw [Nat.card_congr (shot _ _)]
  have := hfin
  exact (Nat.mul_le_mul_left _ k).trans (counts (fun i => Finite.of_equiv _ (shot i n)))

end Bend

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
