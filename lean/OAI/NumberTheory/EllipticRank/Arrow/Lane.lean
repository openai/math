module
public import OAI.NumberTheory.EllipticRank.Gate.Stage
public import OAI.NumberTheory.EllipticRank.Housing.Ops

/- Tip: use `simp -proj only` with `slotMul_coord`, `laneMul_coord`,
   to avoid projection-reducing `Shape.coord`. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate.Stage
open Gems Housing
open scoped Classical

/-- A slotwise linear operation. -/
def taps {g : Grid} (S : Shape g) {I : Type} [Finite I]
    (read : S.slot → I → S.slot) (m : S.slot → I → ℤ)
    (h : ∀ z i, m z i ≠ 0 → S.cell z = S.cell (read z i)) : S.Hom S where
  toFun x := S.coord.symm fun z => ∑ᶠ i, m z i • S.coord x (read z i)
  map_add' x y := by
    let := Fintype.ofFinite I
    apply S.coord.injective; funext z
    simp only [map_add, AddEquiv.apply_symm_apply, Pi.add_apply, smul_add,
      finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  map_smul' a x := by
    let := Fintype.ofFinite I
    apply S.coord.injective; funext z
    simp only [AddEquiv.apply_symm_apply, S.coord_smul, RingHom.id_apply, finsum_eq_sum_of_fintype,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hh : m z i = 0
    · simp [hh]
    · rw [h z i hh, smul_comm]

variable (t : Stage) (r : Shard)

def trim (s : t.stock.Scalar) : t.stock.Scalar :=
  fun z x => if t.stock.color z = t.stock.color x then s z x else 0

/-- Slot action, ignoring slots of different colors. -/
def slotMul (s : t.stock.Scalar) : (t.S r).Hom (t.S r) :=
  taps _ (fun z i => (i,z.2)) (fun z => t.trim s z.1) fun z i h => by
    exact (show t.stock.color z.1 = t.stock.color i by by_contra h'; simp [trim,h'] at h)

/-- Lane action. -/
def laneMul (a : t.D → t.D → ℤ) : (t.S r).Hom (t.S r) :=
  taps _ (fun z j => (z.1,j)) (fun z => a z.2) fun _ _ _ => rfl

theorem slotMul_trim (s : t.stock.Scalar) (x : (t.S r).Sig) (z j) :
    (t.S r).coord (t.slotMul r s x) (z,j) =
      ∑ᶠ i, t.trim s z i • (t.S r).coord x (i,j) := by
  simp [slotMul,taps]

theorem trim_eq {s : t.stock.Scalar} (h : Scalar t.stock s) : t.trim s = s := by
  funext z i
  by_cases e : s z i = 0
  · simp [trim,e]
  simp [trim,h.color e]

theorem slotMul_coord {s : t.stock.Scalar} (h : Scalar t.stock s) (x : (t.S r).Sig) (z j) :
    (t.S r).coord (t.slotMul r s x) (z,j) =
      ∑ᶠ i, s z i • (t.S r).coord x (i,j) := by
  rw [slotMul_trim,trim_eq t h]

theorem laneMul_coord (a) (x : (t.S r).Sig) (z j) :
    (t.S r).coord (t.laneMul r a x) (z,j) =
      ∑ᶠ k, a j k • (t.S r).coord x (z,k) := by
  simp [laneMul,taps]

theorem slot_lane_comm (s a) :
    (t.slotMul r s).comp (t.laneMul r a) = (t.laneMul r a).comp (t.slotMul r s) := by
  let := Fintype.ofFinite t.stock.slot
  let := Fintype.ofFinite t.D
  apply LinearMap.ext
  intro x; apply (t.S r).coord.injective
  funext b; obtain ⟨z,j⟩ := b
  simp -proj only [LinearMap.comp_apply, slotMul_trim, laneMul_coord, finsum_eq_sum_of_fintype,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

theorem slotMul_identity :
    t.slotMul r t.stock.identity = LinearMap.id := by
  let := Fintype.ofFinite t.stock.slot
  have h z i : t.trim t.stock.identity z i = if z=i then 1 else 0 := by
    by_cases e : z=i <;> simp [trim,Stock.identity,e]
  apply LinearMap.ext
  intro x; apply (t.S r).coord.injective
  funext b; obtain ⟨z,j⟩ := b
  rw [slotMul_trim,finsum_eq_sum_of_fintype]
  simp [h,ite_smul]

theorem slotMul_add (s q) :
    t.slotMul r (s+q) = t.slotMul r s + t.slotMul r q := by
  let := Fintype.ofFinite t.stock.slot
  have h z i : t.trim (s+q) z i = t.trim s z i + t.trim q z i := by
    unfold trim; split <;> simp
  apply LinearMap.ext
  intro x; apply (t.S r).coord.injective
  funext b; obtain ⟨z,j⟩ := b
  simp -proj only [LinearMap.add_apply, map_add, Pi.add_apply, slotMul_trim, h, add_smul,
    finsum_eq_sum_of_fintype, Finset.sum_add_distrib]

theorem slotMul_mul {s q} (hs : Scalar t.stock s) (hq : Scalar t.stock q)
    (hm : Scalar t.stock (t.stock.mul s q)) :
    t.slotMul r (t.stock.mul s q) = (t.slotMul r s).comp (t.slotMul r q) := by
  let := Fintype.ofFinite t.stock.slot
  apply LinearMap.ext
  intro x; apply (t.S r).coord.injective
  funext b; obtain ⟨z,j⟩ := b
  rw [slotMul_coord _ _ hm, LinearMap.comp_apply, slotMul_coord _ _ hs]
  simp only [slotMul_coord _ _ hq, Stock.mul, finsum_eq_sum_of_fintype, Finset.smul_sum,
    Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

end OAI.NumberTheory.EllipticRank.Gate.Stage
