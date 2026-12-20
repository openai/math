module

public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid

/-! The torsion subgroup of the auxiliary elliptic curve. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

instance (E : Curve) {F : Type*} [Field F] [Countable F] : Countable (E.Point F) := by
  let f (P : E.Point F) : Prop × F × F := (P = 0, P.x, P.y)
  exact Function.Injective.countable (f := f) (fun _ _ h => by
    simp only [f, Prod.mk.injEq, eq_iff_iff] at h
    exact Curve.Point.ext h.1 h.2.1 h.2.2)

namespace C11EC

open Curve

/-- All torsion points on the auxiliary curve over KB. -/
abbrev Γ : Type := aux.tors

namespace Γ

variable {n m : ℕ}

/-- Subgroup killed by n. -/
def grid (n : ℕ) : AddSubgroup Γ := (nsmulAddMonoidHom n).ker

lemma mem_grid {x : Γ} : x ∈ grid n ↔ n • x = 0 := Iff.rfl

lemma grid_mono (h : n ∣ m) : grid n ≤ grid m := by
  obtain ⟨k,rfl⟩ := h
  intro x hx
  rw [mem_grid, mul_comm, mul_smul, mem_grid.mp hx, smul_zero]

lemma exists_grid (x : Γ) : ∃ n : ℕ, 0 < n ∧ x ∈ grid n := by
  obtain ⟨n,h,hx⟩ := aux.mem_tors_grid.mp x.property
  exact ⟨n,h,mem_grid.mpr (Subtype.ext (aux.mem_grid.mp hx))⟩

lemma exists_grid_finset (s : Finset Γ) : ∃ n : ℕ, 0 < n ∧ ∀ x ∈ s, x ∈ grid n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨n,hn,H⟩ := ih
    obtain ⟨m,hm,ha⟩ := exists_grid a
    refine ⟨n*m,mul_pos hn hm,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact grid_mono (dvd_mul_left m n) ha
    · exact grid_mono (dvd_mul_right n m) (H _ hx)

def gridEquiv (n : ℕ) [NeZero n] : grid n ≃+ aux.grid n where
  toFun x := ⟨x.val.val, aux.mem_grid.mpr (congrArg Subtype.val (mem_grid.mp x.property))⟩
  invFun x := ⟨⟨x.val, aux.grid_le_tors (NeZero.pos n) x.property⟩,
    mem_grid.mpr (Subtype.ext (aux.mem_grid.mp x.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[no_expose] instance (n : ℕ) [NeZero n] : Fintype (grid n) :=
  Fintype.ofEquiv _ (gridEquiv n).symm.toEquiv

lemma card_grid (n : ℕ) [NeZero n] : Fintype.card (grid n) = n^2 :=
  (Fintype.card_congr (gridEquiv n).toEquiv).trans (aux.card_grid n)

lemma nat_card_grid (n : ℕ) [NeZero n] : Nat.card (grid n) = n^2 := by
  rw [Nat.card_eq_fintype_card, card_grid]

lemma nsmul_surjective (hn : n ≠ 0) (x : Γ) : ∃ y : Γ, n • y = x := by
  obtain ⟨y,hy⟩ := aux.nsmul_surjective (Nat.pos_of_ne_zero hn) x.val
  obtain ⟨m,hm,hx⟩ := aux.mem_tors_grid.mp x.property
  have : y ∈ aux.grid (m*n) := by
    rw [aux.mem_grid, mul_smul, hy, aux.mem_grid.mp hx]
  exact ⟨⟨y,aux.grid_le_tors (mul_pos hm (Nat.pos_of_ne_zero hn)) this⟩, Subtype.ext hy⟩

variable {z : ℤ}

lemma zsmul_surjective (hz : z ≠ 0) (x : Γ) : ∃ y : Γ, z • y = x := by
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast]
    simp_rw [natCast_zsmul]
    exact nsmul_surjective (by rintro rfl; exact hz rfl) x
  | negSucc n =>
    obtain ⟨y,hy⟩ := nsmul_surjective n.succ_ne_zero x
    exact ⟨-y, by
      rw [show Int.negSucc n = -(n.succ : ℤ) by omega,
        neg_smul, natCast_zsmul, smul_neg, neg_neg, hy]⟩

lemma mem_grid_abs {x : Γ} : x ∈ grid z.natAbs ↔ z • x = 0 := by
  cases z with
  | ofNat n => simp [mem_grid]
  | negSucc n =>
    change _ ∈ grid (n+1) ↔ _
    rw [mem_grid, show Int.negSucc n = -(n.succ : ℤ) by omega,
      neg_smul, neg_eq_zero, natCast_zsmul]

lemma exists_zfiber (hz : z ≠ 0) (x : Γ) :
    ∃ s : Finset Γ, (∀ y, y ∈ s ↔ z • y = x) ∧ s.card = z.natAbs ^ 2 := by
  have : NeZero z.natAbs := ⟨Int.natAbs_ne_zero.mpr hz⟩
  obtain ⟨w,hw⟩ := zsmul_surjective hz x
  let f : grid z.natAbs ↪ Γ := ⟨fun t => t.val+w, fun _ _ h => Subtype.ext (add_right_cancel h)⟩
  refine ⟨Finset.univ.map f, ?_, by simp [card_grid]⟩
  intro y
  rw [Finset.mem_map]
  constructor
  · rintro ⟨t,-,rfl⟩
    change z • (t.val+w) = _
    rw [smul_add, mem_grid_abs.mp t.property, zero_add, hw]
  · intro h
    have : y-w ∈ grid z.natAbs := mem_grid_abs.mpr (by rw [smul_sub,h,hw,sub_self])
    exact ⟨⟨_,this⟩,Finset.mem_univ _,sub_add_cancel y w⟩

/-- One fiber of multiplication by z. -/
def zfiber (z : ℤ) (x : Γ) : Finset Γ :=
  if hz : z ≠ 0 then (exists_zfiber hz x).choose else ∅

lemma mem_zfiber (hz : z ≠ 0) {x y : Γ} : y ∈ zfiber z x ↔ z • y = x := by
  rw [zfiber, dite_eq_left hz]
  exact (exists_zfiber hz x).choose_spec.1 y

lemma card_zfiber (hz : z ≠ 0) (x : Γ) : (zfiber z x).card = z.natAbs ^ 2 := by
  rw [zfiber, dite_eq_left hz]
  exact (exists_zfiber hz x).choose_spec.2

lemma disjoint_zfiber (hz : z ≠ 0) {x y : Γ} (h : x ≠ y) : Disjoint (zfiber z x) (zfiber z y) :=
  Finset.disjoint_left.mpr (fun _ hx hy =>
    h (((mem_zfiber hz).mp hx).symm.trans ((mem_zfiber hz).mp hy)))

/-- Pullback of a finite set under multiplication by z. -/
def zpull (z : ℤ) (s : Finset Γ) : Finset Γ := by
  classical
  exact s.biUnion (zfiber z)

lemma mem_zpull (hz : z ≠ 0) {s : Finset Γ} {x : Γ} : x ∈ zpull z s ↔ z • x ∈ s := by
  simp [zpull, mem_zfiber hz]

lemma card_zpull (hz : z ≠ 0) (s : Finset Γ) :
    (zpull z s).card = z.natAbs ^ 2 * s.card := by
  classical
  rw [zpull, Finset.card_biUnion, mul_comm]
  · simp [card_zfiber hz]
  · exact fun _ _ _ _ => disjoint_zfiber hz

end Γ

end C11EC
end OAI.NumberTheory.BSD.RADCOM
