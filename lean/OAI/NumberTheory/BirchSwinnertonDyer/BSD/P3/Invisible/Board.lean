module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Desk
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Tactic.Linarith


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible

abbrev GridBox (d n : ℕ) := Fin d → Fin n
theorem card_box {d n} : Fintype.card (GridBox d n) = n ^ d := by simp [GridBox]

abbrev Board (d j : ℕ) := GridBox d (2^j)

variable {d j : ℕ}

variable {R : Type*} [Ring R]

def tile : {d : ℕ} → (D : Desk R d) → Board d j → Board d j → R
  | 0, _, _, _ => 1
  | d+1, D, a, b => (D.col 0).e j (a 0) (b 0) *
    tile (D.slice (Fin.succEmb d)) (Fin.tail a) (Fin.tail b)

variable (D : Desk R d)

theorem tile_commute {r : R} (h : ∀ i, ∀ x ∈ (D.col i).lane, Commute r x)
    (a b : Board d j) : Commute r (tile D a b) := by
  induction d with
  | zero => rw [tile]; exact Commute.one_right _
  | succ d ih =>
    rw [tile]
    exact (h 0 _ (Axis.mem ..)).mul_right (ih _ (fun i => h i.succ) _ _)

theorem tile_mul (a b c d' : Board d j) :
    tile D a b * tile D c d' = if b = c then tile D a d' else 0 := by
  induction d with
  | zero => rw [_root_.ite_eq_left (Subsingleton.elim ..)]; simp [tile]
  | succ d ih =>
    have h : Commute ((D.col 0).e j (c 0) (d' 0))
        (tile (D.slice (Fin.succEmb d)) (Fin.tail a) (Fin.tail b)) :=
      tile_commute _ (fun i _ => D.apart i.succ_ne_zero.symm (Axis.mem ..)) _ _
    have eq : b = c ↔ b 0 = c 0 ∧ Fin.tail b = Fin.tail c := by
      refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ => ?_⟩
      rw [← Fin.cons_self_tail b, h₁, h₂, Fin.cons_self_tail]
    simp only [tile]
    rw [mul_assoc, h.symm.left_comm, ih, ← mul_assoc, Axis.mul]
    simp only [eq, ite_and]
    split_ifs <;> simp

theorem tile_sum (j : ℕ) : ∑ a : Board d j, tile D a a = 1 := by
  induction d with
  | zero => simp [tile]
  | succ d ih =>
    let e : Fin (2^j) × Board d j ≃ Board (d+1) j := Fin.consEquiv (fun _ : Fin (d+1) => Fin (2^j))
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    change (∑ i, ∑ a, tile D (Fin.cons i a) (Fin.cons i a)) = _
    simp_rw [tile, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, ih, mul_one,
      Axis.diag]

theorem tile_step (i : Fin d) (a b : Board d j)
    (hs : (b i).val = (a i).val + 1) (hk : ∀ k ≠ i, b k = a k) :
    (D.col i).u.val * tile D a a = tile D b a := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      have h : Fin.tail b = Fin.tail a := funext (fun k => hk k.succ k.succ_ne_zero)
      rw [tile, tile, h, ← mul_assoc, Axis.step _ _ _ _ hs]
    | succ i =>
      have h := D.apart i.succ_ne_zero (D.col i.succ).pos ((D.col 0).mem j (a 0) (a 0))
      rw [tile, tile, hk 0 i.succ_ne_zero.symm, h.left_comm]
      exact congrArg (_ * ·)
        (ih (D.slice (Fin.succEmb d)) i (Fin.tail a) (Fin.tail b) hs
          (fun k ne => hk k.succ (ne ∘ Fin.succ_inj.mp)))

abbrev Deep (h : ℕ) (a : Board d j) : Prop :=
  ∀ i, h ≤ (a i).val ∧ (a i).val + h < 2 ^ j

abbrev Core (d j h : ℕ) := {a : Board d j // Deep h a}
abbrev Rim (d j h : ℕ) := {a : Board d j // ¬ Deep h a}

theorem card_core (d j h : ℕ) :
    Fintype.card (Core d j h) = (2 ^ j - 2*h) ^ d := by
  rw [← card_box (d := d)]
  refine Fintype.card_congr
    { toFun := fun a i => ⟨(a.val i).val - h, by have := a.property i; omega⟩
      invFun := fun a =>
        ⟨fun i => ⟨(a i).val + h, by omega⟩, fun i => by dsimp; omega⟩
      left_inv := fun a => Subtype.ext (funext (fun i => Fin.ext (Nat.sub_add_cancel (a.property i).1)))
      right_inv := fun _ => funext (fun _ => Fin.ext (Nat.add_sub_cancel ..)) }

theorem card_rim (d j h : ℕ) :
    Fintype.card (Rim d j h) * 2 ^ j ≤ (d * (2*h)) * (2 ^ j) ^ d := by
  have bern (n m e k : ℕ) (hm : m ≤ n) (he : n ≤ m + e) :
      n ^ k * n ≤ m ^ k * n + (k*e) * n ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      nlinarith only [Nat.mul_le_mul_right n ih, Nat.mul_le_mul_right (e*n) (Nat.pow_le_pow_left hm k),
        Nat.mul_le_mul_left (m^k*n) he]
  have l := bern (2^j) (2^j-2*h) (2*h) d (Nat.sub_le ..) (by omega)
  unfold Rim
  rw [Fintype.card_subtype_compl, card_core, card_box,
    Nat.sub_mul, Nat.sub_le_iff_le_add, add_comm]
  exact l

def spot (a : Board d j) : Fin d → ℤ := fun i => (a i).val

theorem spot_injective : Function.Injective (spot (d := d) (j := j)) :=
  fun _ _ h => funext fun i => Fin.ext (Int.ofNat_inj.mp (congrFun h i))

open AddMonoidAlgebra

variable {k : Type*} [CommRing k]

abbrev LPBase (k : Type*) [CommRing k] (d : ℕ) :=
  AddMonoidAlgebra k (Fin d → ℤ)

def Narrow (h : ℕ) (p : LPBase k d) : Prop :=
  ∀ m, p.coeff m ≠ 0 → ∀ i, (m i).natAbs ≤ h

theorem exists_narrow (p : LPBase k d) : ∃ h, Narrow h p := by
  refine ⟨p.coeff.support.sup (fun m => Finset.univ.sup (fun i => (m i).natAbs)),
    fun m hm i => ?_⟩
  exact (Finset.le_sup (f := fun i => (m i).natAbs) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun m => Finset.univ.sup (fun i => (m i).natAbs))
      (Finsupp.mem_support_iff.mpr hm))

/-- The whole translated Laurent product fits. -/
theorem translated {h} {p : LPBase k d} (hp : Narrow h p) {b : Board d j} (hb : Deep h b) :
    p * single (spot b) (1 : k) =
      ∑ a : Board d j, single (spot a) (p.coeff (spot a - spot b)) := by
  ext m
  simp
  by_cases ex : ∃ c : Board d j, spot c = m
  · obtain ⟨c, rfl⟩ := ex
    simp [Finsupp.single_apply, spot_injective.eq_iff, sub_eq_add_neg]
  · push Not at ex
    simp [ex]
    by_contra ne
    have lim (i) : 0 ≤ m i ∧ (m i).toNat < 2 ^ j := by
      have := hp _ ne i
      have := hb i
      simp only [Pi.add_apply, Pi.neg_apply, spot] at *
      omega
    apply ex (fun i => ⟨_, (lim i).2⟩)
    exact funext (fun i => Int.toNat_of_nonneg (lim i).1)

/-- Shift action at stage j. -/
def Follows (D : Desk R d) (j : ℕ) (f : LPBase k d →+* R) : Prop :=
  ∀ (i : Fin d) (a b : Board d j), (b i).val = (a i).val + 1 →
    (∀ l ≠ i, b l = a l) →
    f (single (Pi.single i 1) 1) * tile D a a = tile D b a

theorem Desk.follows : Follows D j D.eval := by
  intro i a b hs hk
  rw [← LP.val_X, D.eval_X, tile_step _ i a b hs hk]

variable {D} {f : LPBase k d →+* R}

theorem Follows.move (hf : Follows D j f) (a b : Board d j) :
    f (single (spot a) 1) * tile D 0 b = tile D a b := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
  obtain rfl|ha := eq_or_ne a 0
  · rw [show spot (0 : Board d j) = 0 by ext; simp [spot], ← one_def, map_one, one_mul]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  have hi' : (a i).val ≠ 0 := fun h => hi (Fin.ext h)
  let c := Function.update a i ⟨(a i).val - 1, by omega⟩
  have ci : (a i).val = (c i).val + 1 := by simp [c]; omega
  have ck (l) (ne : l ≠ i) : a l = c l := by simp [c, ne]
  have lt : c < a := by
    have h : c i < a i := show (c i).val < (a i).val by omega
    exact Pi.lt_def.mpr ⟨fun l => if e : l = i then e ▸ h.le else (ck l e).ge, i, h⟩
  have eq : single (spot a) (1:k) =
      single (Pi.single i 1) 1 * single (spot c) 1 := by
    rw [single_mul_single, one_mul]
    congr 1
    funext l
    obtain rfl|ne := eq_or_ne l i
    · simp only [spot, ci, Pi.add_apply, Pi.single_eq_same]; omega
    · simp [spot, ck l ne, ne]
  rw [eq, map_mul, mul_assoc, ih _ lt]
  simpa [mul_assoc, tile_mul] using congrArg (· * tile D c b) (hf _ _ _ ci ck)

def baseScalar (f : LPBase k d →+* R) : k →+* R := f.comp singleZeroRingHom

theorem Follows.column {h} (hf : Follows D j f) {p : LPBase k d} (hp : Narrow h p)
    {b : Board d j} (hb : Deep h b) :
    f p * tile D b b =
      ∑ a, baseScalar f (p.coeff (spot a - spot b)) * tile D a b := by
  rw [← hf.move b b, ← mul_assoc, ← map_mul, translated hp hb, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hf.move a b, ← mul_assoc]
  change _ = f (single 0 _) * f _ * _
  rw [← map_mul, single_mul_single, zero_add, mul_one]

/-- Any two evaluations, on the same summands and agreeing on scalars,
agree on the interior. -/
theorem Follows.agree {g : LPBase k d →+* R} (hf : Follows D j f) (hg : Follows D j g)
    (base : baseScalar f = baseScalar g) {h} {p : LPBase k d} (hp : Narrow h p)
    {b : Board d j} (hb : Deep h b) :
    (f p - g p) * tile D b b = 0 := by
  rw [sub_mul, hf.column hp hb, hg.column hp hb, base, sub_self]

/-- Primitive: nonzero modulo every maximal ideal. -/
def Prim (p : LPBase k d) : Prop :=
  ∀ M : Ideal k, M.IsMaximal → mapRingHom _ (Ideal.Quotient.mk M) p ≠ 0

private theorem onto {ι : Type} [Fintype ι] {σ : Type} [Fintype σ]
    (mat : σ → ι → k)
    (h : ∀ M : Ideal k, M.IsMaximal → ∀ v : ι → k ⧸ M,
      (∀ a, ∑ b, Ideal.Quotient.mk M (mat a b) * v b = 0) → ∀ b, v b = 0)
    (x : ι → k) : ∃ c : σ → k, ∀ b, ∑ a, c a * mat a b = x b := by
  classical
  let f : (σ → k) →ₗ[k] (ι → k) :=
    { toFun c b := ∑ a, c a * mat a b
      map_add' y z := funext fun _ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' t y := funext fun _ => by simp [mul_assoc, Finset.mul_sum] }
  let N := LinearMap.range f
  suffices N = ⊤ by obtain ⟨c,hc⟩ := LinearMap.range_eq_top.mp this x; exact ⟨_, congrFun hc⟩
  by_contra ne
  have : Nontrivial ((ι → k) ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr ne
  obtain ⟨I,g,hI,hg⟩ := Module.exists_surjective_quotient_of_finite k ((ι → k) ⧸ N)
  obtain ⟨M,hM,le⟩ := I.exists_le_maximal hI
  let w := (Submodule.factor le).comp (g.comp N.mkQ)
  have hw : Function.Surjective w := (Submodule.factor_surjective le).comp (hg.comp N.mkQ_surjective)
  let v b := w (Pi.single b 1)
  have dot (y) : (∑ b, Ideal.Quotient.mk M (y b) * v b) = w y := by
    change (∑ b, y b • w (Pi.single b 1)) = _
    rw [show (∑ b, y b • w (Pi.single b 1)) = w (∑ b, y b • Pi.single b 1) by simp]
    congr
    funext b
    simp [Finset.sum_apply, Pi.single_apply]
  have z : ∀ b, v b = 0 := by
    refine h M hM v (fun a => ?_)
    rw [dot]
    have : mat a ∈ N := ⟨Pi.single a 1, funext fun b => by simp [f, Pi.single_apply]⟩
    have : N.mkQ (mat a) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr this
    simp only [w, LinearMap.comp_apply, this, map_zero]
  obtain ⟨y,hy⟩ := hw 1
  simp [← dot, z] at hy

/-- Rows of a left inverse over the base ring. -/
theorem decode {p : LPBase k d} {h} (hp : Narrow h p) (prim : Prim p)
    (x : Core d j h → k) :
    ∃ c : Board d j → k, ∀ b : Core d j h,
      ∑ a, c a * p.coeff (spot a - spot b.val) = x b := by
  refine onto (fun a b => p.coeff (spot a - spot b.val)) (fun M hM v hv => ?_) x
  let g := mapRingHom (Fin d → ℤ) (Ideal.Quotient.mk M)
  have col (b : Core d j h) :
      g p * single (spot b.val) (v b) =
      ∑ a : Board d j, single (spot a) (Ideal.Quotient.mk M
        (p.coeff (spot a - spot b.val)) * v b) := by
    have lt := congrArg (fun t => g t * single 0 (v b)) (translated hp b.property)
    simpa [map_sum, Finset.sum_mul, g, mul_assoc, single_mul_single] using lt
  have z : ∑ b, single (spot b.val) (v b) = 0 := by
    refine (mul_eq_zero.mp (show g p * _ = 0 from ?_)).resolve_left (prim M hM)
    simp_rw [Finset.mul_sum, col]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    change ∑ b, singleAddHom _ (Ideal.Quotient.mk M _ * v b) = 0
    rw [← map_sum, hv, map_zero]
  intro b
  simpa [Finsupp.single_apply, spot_injective.eq_iff, Subtype.val_inj] using
    congrArg (fun q => q.coeff (spot b.val)) z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible
