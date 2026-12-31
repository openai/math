module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Sap

/-!
# Probing the two coordinates by fibres

Use a blank turn of multiplicity parameter r. Take the branch phases
with modulus n*r. Subtract responses at the fibre over zero (mod n)
from those at a fibre over either basis vector; their actors cancel,
so this will have a small price when r controls the modulus in play.
Modulo n the resulting operators together are literally the two
coordinate insertions. Also these operations are compatible under
going to a multiple of r with compatible blank marker.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

section

variable {n : ℕ} [NeZero n] (r : ℕ) [NeZero r]

def budIndex (η : J n) : J r ≃
    ((bellPair (dvd_mul_right n r)) ⁻¹' {η}) := by
  classical
  apply Fintype.equivOfCardEq
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  let f := bellPair (dvd_mul_right n r)
  have onto : Function.Surjective f := by
    rintro ⟨a,b⟩
    obtain ⟨x,rfl⟩ := ZMod.castHom_surjective (dvd_mul_right n r) a
    obtain ⟨y,rfl⟩ := ZMod.castHom_surjective (dvd_mul_right n r) b
    exact ⟨(x,y),rfl⟩
  obtain ⟨x,rfl⟩ := onto η
  change Nat.card _ = Nat.card (f ⁻¹' {f x})
  rw [Nat.card_congr (f.fiberEquivKer x)]
  have eq := f.ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr onto,
    AddSubgroup.card_top, J.nat_card, J.nat_card, mul_pow,
    mul_comm (n^2)] at eq
  rw [J.nat_card]
  exact mul_right_cancel₀ (pow_ne_zero 2 (NeZero.ne n)) eq.symm

def budFiber (η : J n) : Fiber r (n*r) :=
  ⟨Subtype.val ∘ budIndex r η, Subtype.val_injective.comp (budIndex r η).injective⟩

theorem budFiber_val (η : J n) i :
    bellPair (dvd_mul_right n r) ((budFiber r η).point i) = η :=
  (budIndex r η i).property

theorem budFiber_ref {s} [NeZero s] (η : J n) (k : n*r ∣ n*s) i :
    ∃ j, (budFiber r η).point j = bellPair k ((budFiber s η).point i) := by
  have mem : bellPair (dvd_mul_right n r) (bellPair k ((budFiber s η).point i)) = η := by
    rw [bellPair_apply, budFiber_val]
  obtain ⟨j,e⟩ := (budIndex r η).surjective ⟨_,mem⟩
  exact ⟨j, congrArg Subtype.val e⟩

end

open Pad ED Slot Filter
open scoped NNReal

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V]
variable [Division] [TorsionData] [Code.Phases]
variable {h : V → ℝ} {w : Widths} {W : World (Chart.little K) w h}
variable {S : Type} [SMul ℝ≥0 S] {c : Catalog S (Pole K)} {μ : Mix S V}

variable {n r s m l : ℕ} [NeZero n] [NeZero r]

variable (W) (D : Costs K) (z : ℕ) (q : V)

def chip (d : m ∣ n*r) (η : J n) : sapling W D m :=
  shoot W D z q (budFiber r η) d - shoot W D z q (budFiber r 0) d

abbrev twins (m) := twig W D m × twig W D m

def graft (d : m ∣ n*r) : twins W D m →ₗ[W.E.R] leaf W D m :=
  (chip W D z q d (1,0)).coprod (chip W D z q d (0,1))

variable {W D z q} [RadAPI]

namespace Yard

variable (yard : Yard W c μ) (fresh : Dew w D z) (hit : Paint h r q)
include yard fresh hit

theorem chip_n (η : J n) (x) :
    (chip W D z q (dvd_mul_right n r) η x).val = offer W.B W.E η x.val := by
  rw [chip, LinearMap.sub_apply, Submodule.coe_sub,
    yard.shoot_flat fresh hit _ _ (budFiber_val r η),
    yard.shoot_flat fresh hit _ _ (budFiber_val r 0),
    map_zero, LinearMap.zero_apply, sub_zero]

theorem graft_n (x : twins W D n) :
    (graft W D z q (dvd_mul_right n r) x).val =
      offer W.B W.E (1,0) x.1.val + offer W.B W.E (0,1) x.2.val := by
  rw [graft, LinearMap.coprod_apply, Submodule.coe_add,
    yard.chip_n fresh hit, yard.chip_n fresh hit]

variable [NeZero m]

theorem graft_widen {D' : Costs K} (fresh' : Dew w D' z) (le : D ≤ D') (d : m ∣ n*r)
    {x x'} (same : x.1.val = x'.1.val) (also : x.2.val = x'.2.val) :
    (graft W D z q d x).val = (graft W D' z q d x').val := by
  simp only [graft, LinearMap.coprod_apply, Submodule.coe_add,
    chip, LinearMap.sub_apply, Submodule.coe_sub]
  exact congrArg₂ (·+·)
    (congrArg₂ (·-·) (yard.shoot_widen fresh hit fresh' le _ d same)
      (yard.shoot_widen fresh hit fresh' le _ d same))
    (congrArg₂ (·-·) (yard.shoot_widen fresh hit fresh' le _ d also)
      (yard.shoot_widen fresh hit fresh' le _ d also))

theorem graft_red [NeZero s] [NeZero l]
    (over : Overtone W) {q'} (hit' : Paint h s q')
    (eq : q = (s/r) • q')
    (k : r ∣ s) (d : m ∣ n*r) (d' : l ∣ n*s)
    (e : m ∣ l) {x x'} (same : drip W e x'.1.val = x.1.val)
    (also : drip W e x'.2.val = x.2.val) :
    spill W e (graft W D z q' d' x').val = (graft W D z q d x).val := by
  have k' : n*r ∣ n*s := mul_dvd_mul_left _ k
  have eq' : q = (n*s/(n*r)) • q' := by
    rw [Nat.mul_div_mul_left _ _ (NeZero.pos n), ← eq]
  have half (η : J n) {x₁ x₂} (hx : drip W e x₂.val = x₁.val) :
      spill W e (chip W D z q' d' η x₂).val = (chip W D z q d η x₁).val := by
    simp only [chip, LinearMap.sub_apply, Submodule.coe_sub, map_sub]
    exact congrArg₂ (·-·)
      (yard.shoot_red fresh hit over hit' eq' _ d _ d' k' (budFiber_ref r η k') e hx)
      (yard.shoot_red fresh hit over hit' eq' _ d _ d' k' (budFiber_ref r 0 k') e hx)
  simp only [graft, LinearMap.coprod_apply, Submodule.coe_add, map_add]
  exact congrArg₂ (·+·) (half _ same) (half _ also)

omit [Division] [TorsionData] [Code.Phases] [RadAPI] yard fresh hit in
private theorem splitColors {R : Type} [CommRing R] (Q : Subring R) (n : ℕ)
    (x y : Color Q (ZMod n)) :
    let z := Color.map Q (post (1,0)) x + Color.map Q (post (0,1)) y
    Color.map Q (AddMonoidHom.fst ..) z = x ∧ Color.map Q (AddMonoidHom.snd ..) z = y := by
  obtain ⟨x,rfl⟩ := Color.of_surjective Q x
  obtain ⟨y,rfl⟩ := Color.of_surjective Q y
  dsimp only
  simp only [Color.map_of, ← map_add]
  constructor
  · apply congrArg; ext t
    change x t * 1 + y t * 0 = x t
    simp
  · apply congrArg; ext t
    change x t * 0 + y t * 1 = y t
    simp

theorem graft_bijective :
    Function.Bijective (graft W D z q (dvd_mul_right n r)) := by
  have both (x : twins W D n) :
      let y := (graft W D z q (dvd_mul_right n r) x).val
      Color.map _ (AddMonoidHom.fst ..) y = x.1.val ∧
        Color.map _ (AddMonoidHom.snd ..) y = x.2.val := by
    rw [yard.graft_n fresh hit]
    exact splitColors _ n x.1.val x.2.val
  constructor
  · intro x x' e
    exact Prod.ext
      (Subtype.ext (by rw [← (both x).1, e, (both x').1]))
      (Subtype.ext (by rw [← (both x).2, e, (both x').2]))
  · intro y
    let asTwig (f : J n →+ ZMod n) : twig W D n :=
      ⟨Color.map _ f y.val, Shape.map_mem_slot _ y.property⟩
    let x := (asTwig (AddMonoidHom.fst ..), asTwig (AddMonoidHom.snd ..))
    exact ⟨x, Subtype.ext (Color.prod_ext (both x).1 (both x).2)⟩

end Yard

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
