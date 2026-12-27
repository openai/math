module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Syntax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Satin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCoeff


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4

open scoped Kronecker _root_.Matrix
open P2
variable {I J : Type} (x : Wrd I) (i : I) (q r : ℝ) (n : ℕ)

namespace Leg

@[instance_reducible] def wafer (n : ℕ) : Shape :=
  Nat.rec .one (fun _ t => t.prod (.prod .one .one)) n

instance : Unique (wafer n) := by
  induction n with
  | zero => exact inferInstanceAs (Unique Unit)
  | succ n ih =>
    change Unique ((wafer n) × Unit × Unit)
    refine ⟨⟨(ih.default, (), ())⟩, ?_⟩
    rintro ⟨i,_,_⟩
    exact Prod.ext (ih.uniq i) rfl

/-- Negative Tate twist by `n` copies of `[q,r)`. -/
@[instance_reducible]
def plate : Wrd I :=
  ⟨wafer n, Nat.rec (motive := fun k => WTree (I × ℝ) (wafer k))
    (.base .one)
    (fun _ t => .prod t (tpair i r q).tree)
    n⟩

theorem plate_zero : plate i q r 0 = 1 := rfl
theorem plate_succ : plate i q r (n+1) = plate i q r n * tpair i r q := rfl

@[simp] theorem plate_reaxis (f : I → J) :
    (plate i q r n).reaxis f = plate (f i) q r n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [plate_succ, plate_succ, WW.reaxis_mul, ih]; rfl

instance : Unique (plate i q r n).ι :=
  inferInstanceAs (Unique (wafer n))

end Leg

namespace WW

/-- Negative leg twist. -/
@[instance_reducible]
def minus : Wrd I := x * Leg.plate i q r n

@[simp] theorem minus_reaxis (f : I → J) :
    (x.minus i q r n).reaxis f = (x.reaxis f).minus (f i) q r n := by simp [minus]

@[simp] theorem minus_margin (k j) :
    (x.minus i q r n).margin k j = x.margin k j + (Leg.plate i q r n).margin k j := rfl

/-- Erase a singleton shape on the right. -/
def eraseMat (α : Type) [DecidableEq α] : Matrix α (α × (Leg.wafer n)) ℤ :=
  (1 : Matrix α α ℤ).submatrix id Prod.fst

@[simp] theorem eraseMat_apply {α : Type} [DecidableEq α] (a : α) (b) :
    eraseMat n α a b = if a = b.1 then 1 else 0 :=
  Matrix.one_apply

def muMat : Matrix x.ι (x.minus i q r n).ι ℤ := eraseMat n _

@[simp] theorem muMat_apply (a b) :
    x.muMat i q r n a b = if a = b.1 then 1 else 0 :=
  eraseMat_apply ..

theorem eraseMat_comm {R : Type*} [Ring R] {α β : Type} [DecidableEq α]
    [DecidableEq β] [Fintype α] [Fintype β] (M : Matrix α β R) :
    M * (eraseMat n β).castInt R =
      (eraseMat n α).castInt R * (M ⊗ₖ (1 : Matrix (Leg.wafer n) (Leg.wafer n) R)) := by
  ext a ⟨b,b'⟩
  obtain rfl := Unique.eq_default b'
  simp [Matrix.one_apply, Matrix.mul_apply, Fintype.sum_prod_type]

theorem eraseMat_comm_int {α β : Type} [DecidableEq α]
    [DecidableEq β] [Fintype α] [Fintype β] (M : Matrix α β ℤ) :
    M * eraseMat n β = eraseMat n α * (M ⊗ₖ (1 : Matrix (Leg.wafer n) (Leg.wafer n) ℤ)) := by
  ext a ⟨b,b'⟩
  obtain rfl := Unique.eq_default b'
  simp [Matrix.one_apply, Matrix.mul_apply, Fintype.sum_prod_type]

theorem act_tpair (p : Nat.Primes) (g : GalAbs ℚ) :
    (Leg.tpair i q r).coeff.act p g = 1 := by
  change Coeff.tate.dual.act p g ⊗ₖ Coeff.tate.act p g = (1 : Matrix (Unit × Unit) _ _)
  rw [Coeff.dual_act]
  ext ⟨_,_⟩ ⟨_,_⟩
  simp [Coeff.tate_act, Matrix.one_apply]
  simp [← ite_and, and_comm]

theorem act_plate (p : Nat.Primes) (g : GalAbs ℚ) :
    (Leg.plate i q r n).coeff.act p g = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Leg.plate i q r n).coeff.act p g ⊗ₖ (Leg.tpair i r q).coeff.act p g = _
    rw [ih, act_tpair]
    exact Matrix.one_kronecker_one

theorem muMat_equivariant :
    (x.minus i q r n).coeff.IsEquivariant x.coeff (x.muMat i q r n) := by
  intro p g
  change _ = (x.muMat i q r n).castInt ℤ_[p] *
    (x.coeff.act p g ⊗ₖ (Leg.plate i q r n).coeff.act p g)
  rw [act_plate]
  exact eraseMat_comm n _

end WW

end BSD.P4

namespace BSD.P4
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

theorem WrdCtrl.plate {α I : Type} {u : α → ℝ} (i : α → I)
    {q r : α → ℝ} (l : Lin u q) (r' : Lin u r) (n : ℕ) :
    WrdCtrl u (fun a ↦ Leg.plate (i a) (q a) (r a) n) := by
  induction n with
  | zero => exact .const u 1
  | succ n ih =>
    exact ih.mul (.mul (.ins (.minus Primary.tate) i r') (.ins (.plus Primary.tate) i l))

theorem WrdCtrl.minus {α I : Type} {u : α → ℝ} {x : α → Wrd I}
    (h : WrdCtrl u x) (i : α → I) {q r : α → ℝ} (l : Lin u q) (r' : Lin u r) (n : ℕ) :
    WrdCtrl u (fun a ↦ (x a).minus (i a) (q a) (r a) n) :=
  h.mul (.plate i l r' n)

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
