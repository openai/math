module
public import OAI.NumberTheory.BSD.RADCOM.EC.Defs
public import OAI.NumberTheory.BSD.RADCOM.KB
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Algebraic

/-!
# Torsion grids over KB

* `E.grid n`: all n-torsion, `E.dyadic`: union over powers of two.
* `E.tors`: full torsion.
* `E.gal`: Galois action.

Finiteness and counts via uniformization.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

variable (E : Curve) {F : Type*} [Field F]

@[expose] public section

theorem range_map {L : Type*} [Field L] [E.Smooth F] (f : F →+* L) (P : E.Point L) :
    P ∈ (E.map f).range ↔
      (∃ x, f x = P.x) ∧ (∃ y, f y = P.y) :=
  map_range_iff ..

/-- n-torsion over F. -/
def gridOf (F : Type*) [Field F] (n : ℕ) : AddSubgroup (E.Point F) :=
  (nsmulAddMonoidHom n).ker

/-- n-torsion over KB. -/
def grid (n : ℕ) : AddSubgroup (E.Point KB) :=
  E.gridOf KB n

/-- All torsion points. -/
def tors : AddSubgroup (E.Point KB) where
  carrier := {P | IsOfFinAddOrder P}
  zero_mem' := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, one_smul ..⟩
  add_mem' := IsOfFinAddOrder.add
  neg_mem' := IsOfFinAddOrder.neg

variable {m n : ℕ}

theorem mem_gridOf {P : E.Point F} : P ∈ E.gridOf F n ↔ n • P = 0 := .rfl

theorem mem_grid {P} : P ∈ E.grid n ↔ n • P = 0 := .rfl

theorem grid_mono (h : n ∣ m) : E.grid n ≤ E.grid m := by
  obtain ⟨k, rfl⟩ := h
  intro P hp
  rw [mem_grid, Nat.mul_comm, mul_smul, E.mem_grid.mp hp, smul_zero]

theorem mem_tors {P} : P ∈ E.tors ↔ IsOfFinAddOrder P := .rfl

theorem mem_tors_grid {P} : P ∈ E.tors ↔ ∃ n, 0 < n ∧ P ∈ E.grid n :=
  isOfFinAddOrder_iff_nsmul_eq_zero

theorem grid_le_tors (hn : 0 < n) : E.grid n ≤ E.tors :=
  fun _ h => E.mem_tors_grid.mpr ⟨n, hn, h⟩

/-- 2-primary torsion. -/
def dyadic : AddSubgroup (E.Point KB) where
  carrier := {P | ∃ k : ℕ, P ∈ E.grid (2 ^ k)}
  zero_mem' := ⟨0, (E.grid _).zero_mem⟩
  add_mem' := by
    rintro P Q ⟨j, hp⟩ ⟨k, hq⟩
    exact ⟨max j k, (E.grid _).add_mem
      (E.grid_mono (pow_dvd_pow _ (le_max_left j k)) hp)
      (E.grid_mono (pow_dvd_pow _ (le_max_right j k)) hq)⟩
  neg_mem' := by
    rintro P ⟨j, hp⟩
    exact ⟨j, (E.grid _).neg_mem hp⟩

theorem mem_dyadic {P} : P ∈ E.dyadic ↔ ∃ k : ℕ, P ∈ E.grid (2 ^ k) := .rfl

theorem grid_le_dyadic (k : ℕ) : E.grid (2 ^ k) ≤ E.dyadic :=
  fun _ h => ⟨k, h⟩

theorem dyadic_le_tors : E.dyadic ≤ E.tors := by
  rintro P ⟨j, hp⟩
  exact E.grid_le_tors (pow_pos (by decide) j) hp

/-- Galois action on algebraic points. -/
def gal (g : Gal(KB/ℚ)) : E.Point KB ≃+ E.Point KB where
  toFun := E.map g.toAlgHom.toRingHom
  invFun := E.map g.symm.toAlgHom.toRingHom
  left_inv P := by exact Point.ext (by simp) (by simp) (by simp)
  right_inv P := by exact Point.ext (by simp) (by simp) (by simp)
  map_add' := map_add _

variable (g : Gal(KB/ℚ)) (P : E.Point KB)

@[simp] theorem gal_one : E.gal 1 P = P := E.map_id P

theorem gal_mul (h : Gal(KB/ℚ)) (Q : E.Point KB) :
    E.gal (g*h) Q = E.gal g (E.gal h Q) :=
  (E.map_map h.toAlgHom.toRingHom g.toAlgHom.toRingHom Q).symm

theorem gal_def : E.gal g P = E.map g.toAlgHom.toRingHom P := rfl

@[simp] theorem x_gal : (E.gal g P).x = g P.x := Point.x_map ..
@[simp] theorem y_gal : (E.gal g P).y = g P.y := Point.y_map ..

@[simp] theorem gal_grid : E.gal g P ∈ E.grid n ↔ P ∈ E.grid n := by
  simp [mem_grid, ← map_nsmul]

@[simp] theorem gal_dyadic : E.gal g P ∈ E.dyadic ↔ P ∈ E.dyadic := by
  simp [mem_dyadic]

@[simp] theorem gal_tors : E.gal g P ∈ E.tors ↔ P ∈ E.tors := by
  simp [mem_tors_grid]

end

public section

theorem nsmul_surjective_complex {n : ℕ} (hn : 0 < n) (P : E.Point ℂ) :
    ∃ Q, n • Q = P := by
  refine ⟨E.uniform.symm (DivisibleBy.div (E.uniform P) n), ?_⟩
  rw [← map_nsmul, DivisibleBy.div_cancel _ hn.ne', AddEquiv.symm_apply_apply]

theorem nsmul_surjective {n : ℕ} (hn : 0 < n) (P : E.Point KB) :
    ∃ Q, n • Q = P := by
  obtain ⟨Q, hq⟩ := E.nsmul_surjective_complex hn (E.uc P)
  have h : n • Q ∈ E.uc.range := hq ▸ ⟨P, rfl⟩
  obtain ⟨Q', rfl⟩ := (E.uc_range_saturated Q hn.ne').mp h
  exact ⟨Q', E.uc_injective (by rw [map_nsmul, hq])⟩

variable (n : ℕ) [NeZero n]

/-- All torsion points descend from ℂ to KB. -/
theorem grid_uc_surj (P : E.Point ℂ) (hp : P ∈ E.gridOf ℂ n) :
    ∃ Q ∈ E.grid n, E.map (algebraMap KB ℂ) Q = P := by
  have h : n • P ∈ E.uc.range := by
    rw [E.mem_gridOf.mp hp]
    exact E.uc.range.zero_mem
  obtain ⟨Q, rfl⟩ := (E.uc_range_saturated P (NeZero.ne n)).mp h
  exact ⟨Q, E.mem_grid.mpr ((E.uc_eq_zero _).mp (by rw [map_nsmul]; exact hp)), rfl⟩

/-- Pair coordinates on the n-torsion over ℂ. -/
def gridPairC : E.gridOf ℂ n ≃+ (ZMod n × ZMod n) := by
  let f : E.gridOf ℂ n →+ OAI.NumberTheory.RankCircuits.EC.Grid n :=
    (E.uniform.toAddMonoidHom.domRestrict (E.gridOf ℂ n)).codRestrict _ (fun P => by
      change n • E.uniform ↑P = 0
      rw [← map_nsmul, E.mem_gridOf.mp P.property, map_zero])
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h =>
      Subtype.ext (E.uniform.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨P,hp⟩
    change n • P = 0 at hp
    exact ⟨⟨E.uniform.symm P, E.mem_gridOf.mpr
        (by rw [← map_nsmul, hp, map_zero])⟩,
      Subtype.ext (E.uniform.apply_symm_apply P)⟩
  exact (AddEquiv.ofBijective _ hf).trans OAI.NumberTheory.RankCircuits.EC.Grid.ofPair.symm

/-- Pair coordinates on the n-torsion. -/
def gridPair : E.grid n ≃+ (ZMod n × ZMod n) := by
  let f : E.grid n →+ E.gridOf ℂ n :=
    (E.uc.domRestrict (E.grid n)).codRestrict _ (fun P => by
      change n • E.uc ↑P = 0
      rw [← map_nsmul, E.mem_grid.mp P.property, map_zero])
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h =>
      Subtype.ext (E.uc_injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨P,hp⟩
    obtain ⟨Q,hq,rfl⟩ := E.grid_uc_surj n P hp
    exact ⟨⟨Q,hq⟩, rfl⟩
  exact (AddEquiv.ofBijective _ hf).trans (E.gridPairC n)

@[no_expose] instance : Fintype (E.grid n) :=
  Fintype.ofEquiv _ (E.gridPair n).symm.toEquiv

theorem card_grid : Fintype.card (E.grid n) = n ^ 2 := by
  simp [Fintype.card_congr (E.gridPair n).toEquiv, ZMod.card, pow_two]

theorem nat_card_grid : Nat.card (E.grid n) = n ^ 2 := by
  rw [Nat.card_eq_fintype_card, card_grid]

@[no_expose] instance : Fintype (E.gridOf ℂ n) :=
  Fintype.ofEquiv _ (E.gridPairC n).symm.toEquiv

theorem card_gridOf_complex : Fintype.card (E.gridOf ℂ n) = n ^ 2 := by
  simp [Fintype.card_congr (E.gridPairC n).toEquiv, ZMod.card, pow_two]

instance : Infinite E.dyadic := by
  by_contra! h
  let k := Nat.card E.dyadic
  have le := Nat.card_le_card_of_injective
    (fun P : E.grid (2 ^ k) => (⟨P.val, E.grid_le_dyadic k P.property⟩ : E.dyadic))
    (fun _ _ e => Subtype.ext (congrArg (fun x : E.dyadic => x.val) e))
  rw [nat_card_grid] at le
  exact (Nat.lt_two_pow_self (n := k)).not_ge
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans le)

instance : Infinite E.tors :=
  Infinite.of_injective _ (AddSubgroup.inclusion_injective E.dyadic_le_tors)

instance : Infinite (E.Point KB) :=
  Infinite.of_injective _ (Subtype.val_injective (p := (· ∈ E.tors)))

instance : Infinite (E.Point ℂ) :=
  Infinite.of_injective _ E.uc_injective

end
end OAI.NumberTheory.BSD.RADCOM.Curve
