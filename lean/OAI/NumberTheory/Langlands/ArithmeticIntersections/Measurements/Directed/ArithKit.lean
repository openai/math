module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Kit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TwistShow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BoundedSlopes
import OAI.NumberTheory.Langlands.AbelRat

/-!
# Kits for directed pricing in an arithmetic

* `genKit W` on `R.boundCat W` (bounded generic arrows).
* `localKit v` on `v.L` (bounded local arrows).

Both use the same objects (bundles), rank, and slope bounds.
Free arrows are exactly images of integral arrows, in both cases.
Generic caps provide for specialization to each designated place.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open Arith

variable {R : Arith}

/-- Fits both ways (also track nonnegative bound). -/
def FitsBand (A : R.Bundle) (s : ℝ) : Prop :=
  0 ≤ s ∧ A.SlopesIn (-s) s

class BandAPI (R : Arith) : Prop where
  fits_mono {A : R.Bundle} {s t} : FitsBand A s → s ≤ t → FitsBand A t
  fits_zero : FitsBand (R := R) 0 0
  fits_bip {A B : R.Bundle} {t} : FitsBand A t → FitsBand B t → FitsBand (A.bip B) t
  fits_unit : FitsBand R.unit 0
  fits_tensor {A B : R.Bundle} {s t} :
    FitsBand A s → FitsBand B t → FitsBand (A.tensor B) (s + t)
  bounded (A : R.Bundle) : (∃ t, FitsBand A t) ↔ A.BoundedSlopes

private theorem zero_of_rank {X : R.Bundle} (h : X.rank = 0) : aid X.obj = 0 := by
  apply X.map_injective X
  rw [Bundle.map_aid, Bundle.map_zero]
  exact R.rank_eq_zero.mp h

private theorem div_preimage {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module ℚ X] [Module ℚ Y] (f : X → Y)
    (hf : ∀ a b, f (a + b) = f a + f b) (z : ℤ) (hz : z ≠ 0)
    (y : Y) : (∃ x, f x = z • y) → ∃ x, f x = y := by
  rintro ⟨x, hx⟩
  refine ⟨(z : ℚ)⁻¹ • x, (map_rat_smul (AddMonoidHom.mk' f hf) _ _).trans ?_⟩
  change _ • f x = _
  rw [hx, ← Int.cast_smul_eq_zsmul ℚ]
  exact inv_smul_smul₀ (by exact_mod_cast hz) _

namespace GenCap

variable {W : Set R.Place}

/-- A nonnegative twist with nonnegative coefficient (if place specified). -/
def part (i : Option W) : AddSubmonoid (R.Twist × ℝ≥0) where
  carrier := {p | 0 ≤ p.1 ∧ ∀ v : W, i = some v → p.1.Split v p.2}
  zero_mem' := ⟨le_rfl, fun _ _ => Twist.split_zero⟩
  add_mem' h k := ⟨add_nonneg h.1 k.1, fun v a => (h.2 v a).add (k.2 v a)⟩

variable (W) in
abbrev Cap := (i : Option W) → part i

def twist (i : Option W) : Cap W →+ R.Twist where
  toFun p := (p i).val.1
  map_zero' := rfl
  map_add' _ _ := rfl

def bound (v : W) : Cap W →+ ℝ≥0 where
  toFun p := (p (some v)).val.2
  map_zero' := rfl
  map_add' _ _ := rfl

theorem nonneg (i : Option W) (p : Cap W) :
    0 ≤ twist i p :=
  (p i).property.1

theorem split (v : W) (p : Cap W) :
    (twist (some v) p).Split v (bound v p) :=
  (p (some v)).property.2 v rfl

def Pays (p : Cap W) (A B : R.Bundle) (f : Mor A.gen B.gen) : Prop :=
  ∀ i, A.Budget B f (twist i p)

theorem exists_pays {A B : R.Bundle} {f : Mor A.gen B.gen}
    (h : Bundle.InBounds W A B f) : ∃ p : Cap W, Pays p A B f := by
  have t (i : Option W) : ∃ p : part i, A.Budget B f p.val.1 := by
    cases i with
    | none =>
      obtain ⟨D, d, hf⟩ := h.effective
      exact ⟨⟨(D, 0), d, nofun⟩, hf⟩
    | some v =>
      obtain ⟨D, a, -, hf, d⟩ := h.split v v.property
      obtain ⟨E, e, le⟩ := d.cover
      let b := max a 0
      have bp : 0 ≤ b := le_max_right _ _
      refine ⟨⟨(v.val.twist b + E, ⟨b, bp⟩),
        add_nonneg (v.val.twist_nonneg bp) e.nonneg, ?_⟩, hf.mono (le.trans ?_)⟩
      swap
      · exact add_le_add_left (v.val.twist_mono (le_max_left ..)) E
      · rintro w eq; cases eq
        have hs := (Twist.split_path b).add e.split
        rw [add_zero] at hs
        exact hs
  choose p hp using t
  exact ⟨p, hp⟩

end GenCap

variable [BandAPI R]

@[instance_reducible]
def genKit (W : Set R.Place) : Kit (R.boundCat W) where
  rank := Bundle.rank
  rank_nonneg _ := R.rank_nonneg _
  rank_zero := R.rank_zero
  rank_bip _ _ := R.rank_bip _ _
  rank_unit := R.rank_unit
  rank_tensor _ _ := R.rank_tensor _ _

  fits := FitsBand
  fits_mono := BandAPI.fits_mono
  fits_zero := BandAPI.fits_zero
  fits_unit := BandAPI.fits_unit
  fits_bip := BandAPI.fits_bip
  fits_tensor := BandAPI.fits_tensor
  zero_of_rank h := Subtype.ext (R.rank_eq_zero.mp h)

  Free {A B} f := Bundle.Integral A B f.1
  free_zero _ _ := Bundle.integral_zero ..
  free_add := by
    rintro (A B : R.Bundle) f g ⟨x, p⟩ ⟨y, q⟩
    exact ⟨x + y, (A.map_add B x y).trans (congrArg₂ _ p q)⟩
  free_div := by
    rintro (A B : R.Bundle) z hz f
    exact div_preimage _ (A.map_add B) z hz f.1
  free_id _ := Bundle.integral_aid _
  free_seq h k := Bundle.Integral.seq h k
  free_tensor h k := Bundle.Integral.tensor h k
  free_fst A B := ⟨_, Bundle.map_fst A B⟩
  free_snd A B := ⟨_, Bundle.map_snd A B⟩
  free_inl A B := ⟨_, Bundle.map_inl A B⟩
  free_inr A B := ⟨_, Bundle.map_inr A B⟩
  free_assoc A B C := ⟨⟨_, Bundle.map_tAssoc_hom A B C⟩, ⟨_, Bundle.map_tAssoc_inv A B C⟩⟩
  free_braid A B := ⟨⟨_, Bundle.map_tBraid_hom A B⟩, ⟨_, Bundle.map_tBraid_inv A B⟩⟩
  free_lunit A := ⟨⟨_, Bundle.map_tLUnit_hom A⟩, ⟨_, Bundle.map_tLUnit_inv A⟩⟩
  free_runit A := ⟨⟨_, Bundle.map_tRUnit_hom A⟩, ⟨_, Bundle.map_tRUnit_inv A⟩⟩

  Cap := GenCap.Cap W
  cost := 0
  cost_nonneg _ := le_rfl
  Pays p {A B} f := GenCap.Pays p A B f.1
  pays_free p {_ _ _} h i := (Bundle.Integral.budget h).mono (GenCap.nonneg i p)
  pays_add h k i := (h i).add (k i)
  pays_seq h k i := (h i).seq (k i)
  pays_tensor h k i := (h i).tensor (k i)
  exists_pays f := GenCap.exists_pays f.2

variable [SlopeTensor R] (v : R.Place) [v.Central]

@[instance_reducible]
def localKit : Kit v.L where
  rank := Bundle.rank
  rank_nonneg _ := R.rank_nonneg _
  rank_zero := R.rank_zero
  rank_bip _ _ := R.rank_bip _ _
  rank_unit := R.rank_unit
  rank_tensor _ _ := R.rank_tensor _ _

  fits := FitsBand
  fits_mono := BandAPI.fits_mono
  fits_zero := BandAPI.fits_zero
  fits_unit := BandAPI.fits_unit
  fits_bip := BandAPI.fits_bip
  fits_tensor := BandAPI.fits_tensor
  zero_of_rank {X} h := by
    change aid (v.atL (v.ofL X)) = 0
    rw [← v.atL.map_aid (v.ofL X),
      show aid (v.ofL X) = 0 from zero_of_rank h, AF.map_zero]

  Free {A B} f := ∃ x : Mor (v.ofL A) (v.ofL B), v.atL.map x = f
  free_zero _ _ := ⟨_, v.atL.map_zero _ _⟩
  free_add := by rintro _ _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; exact ⟨_, v.atL.map_add _ _⟩
  free_div {A B} := by exact div_preimage _ (@AF.map_add _ _ v.atL (v.ofL A) (v.ofL B))
  free_id _ := ⟨_, v.atL.map_aid _⟩
  free_seq := by rintro _ _ _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; exact ⟨_, v.atL.map_seq _ _⟩
  free_tensor := by rintro _ _ _ _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; exact ⟨_, v.atL_tensor_map ..⟩
  free_fst _ _ := ⟨bip.fst, rfl⟩
  free_snd _ _ := ⟨bip.snd, rfl⟩
  free_inl _ _ := ⟨bip.inl, rfl⟩
  free_inr _ _ := ⟨bip.inr, rfl⟩
  free_assoc A B C := by
    let e := tAssoc (v.ofL A) (v.ofL B) (v.ofL C)
    exact ⟨⟨e.hom, rfl⟩, ⟨e.inv, rfl⟩⟩
  free_braid A B := by
    let e := tBraid (v.ofL A) (v.ofL B)
    exact ⟨⟨e.hom, rfl⟩, ⟨e.inv, rfl⟩⟩
  free_lunit A := by
    let e := tLUnit (v.ofL A)
    exact ⟨⟨e.hom, rfl⟩, ⟨e.inv, rfl⟩⟩
  free_runit A := by
    let e := tRUnit (v.ofL A)
    exact ⟨⟨e.hom, rfl⟩, ⟨e.inv, rfl⟩⟩

  Cap := ℝ≥0
  cost := { toFun := NNReal.toReal, map_zero' := rfl, map_add' := fun _ _ => rfl }
  cost_nonneg x := x.2
  Pays t {_ _} f := v.HasBound f t
  pays_free := by rintro t _ _ _ ⟨_, rfl⟩; exact (v.hasBound_atL _).mono t.2
  pays_add h k := h.add k
  pays_seq h k := h.seq k
  pays_tensor h k := h.tensor k
  exists_pays f := by
    obtain ⟨t, h⟩ := v.exists_hasBound f
    exact ⟨⟨max t 0, le_max_right _ _⟩, h.mono (le_max_left ..)⟩

variable {W : Set R.Place} {A B : R.boundCat W}

theorem showT_free (hv : v ∈ W) (f : Mor A B) (hf : (genKit W).Free f) :
    (localKit v).Free ((v.showT hv).map f) := by
  obtain ⟨x, e⟩ := hf
  refine ⟨x, ?_⟩
  change _ = v.showing A B f.1
  rw [← e]
  exact (v.showing_map ..).symm

theorem showT_pays (hv : v ∈ W) {p} {f : Mor A B} (hf : (genKit W).Pays p f) :
    (localKit v).Pays (GenCap.bound ⟨v, hv⟩ p) ((v.showT hv).map f) :=
  v.hasBound_showing (hf (some ⟨v, hv⟩)) (GenCap.split ..)

omit [SlopeTensor R] in
theorem genKit_good (A : R.boundCat W) :
    (genKit W).good A ↔ Bundle.BoundedSlopes A :=
  BandAPI.bounded A

theorem localKit_good (A : v.L) :
    (localKit v).good A ↔ Bundle.BoundedSlopes A :=
  BandAPI.bounded A

omit [SlopeTensor R] in
theorem genKit_free {f : Mor A B} :
    (genKit W).Free f ↔ ∃ x : Mor (C := R.B) A B, (R.bound W).incl.map x = f := by
  constructor
  · rintro ⟨x, e⟩
    exact ⟨x, Subtype.ext e⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
