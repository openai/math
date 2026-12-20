module

public import OAI.NumberTheory.BSD.MRP.Parity.Naturality
import OAI.NumberTheory.BSD.Cat.Mat.Reindex
import Mathlib.Data.Matrix.Composition
import Mathlib.Algebra.Group.Pi.Units

/-!
# Pencil parity: separated entries give cheap involutions

Here costs are displacements of the flag consisting of copies of F indexed
by all settings of the bit register. Costs are **not** normalized.

Single-register remote-local matrices are cheap by transporting the bits.

Now consider a Kronecker product of sitewise involutions with separated
entries. To see it's cheap, add a second bit register. Reduce to paying
for upper shears in the second register with coefficient given by the
involutions on the first. Split the coefficient, by additivity and local
conjugations, until we're paying just for remote scalars. But then
the old register is passive; we have reduced to the single-register case.

The result here is `move_kron_le`. The application (sign costs) comes later.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.MRP.Parity
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

local notation "B" => ZMod 2

variable {C : Stage} {V : C.Obj} {D S U k ι : Type} [CommRing k]

/-! ## Kronecker cost -/

variable [Fintype ι]

section
variable (ρ : (U → k) →+* V.End)
variable [Fintype D] [DecidableEq D]

/-- Kronecker action. -/
def action : (U → ι → Matrix D D k) →* (C.copies (ι → D) V).End where
  toFun t := rack ρ (fun u => kron (t u))
  map_one' := by
    classical
    exact (congrArg (rack ρ) (funext fun _ => kron_one)).trans (rack_one ρ)
  map_mul' s t := by
    classical
    rw [← rack_mul]
    exact congrArg (rack ρ) (funext fun u => kron_mul (s u) (t u))

variable [C.Full] (F : V.Flt) {x y : U → ι → Matrix D D k}

def fee (t : U → ι → Matrix D D k) : ℝ :=
  move (Flt.copies (ι → D) F) (action ρ t)

lemma fee_one : fee ρ F (1 : U → ι → Matrix D D k) = 0 := by
  rw [fee, map_one, move_one]

lemma fee_mul (hx : IsUnit x) (hy : IsUnit y) :
    fee ρ F (x * y) ≤ fee ρ F x + fee ρ F y := by
  rw [fee, map_mul]
  exact move_mul_le _ (hx.map _) (hy.map _)

lemma fee_local (hx : IsUnit x)
    (hl : ∀ i a b, (fun u => x u i a b) ∈ free ρ F) :
    fee ρ F x = 0 :=
  move_eq_zero (hx.map (action ρ)) (cheap_kron ρ x hl)

lemma fee_eq (hx : IsUnit x) (hy : IsUnit y)
    {z : U → ι → Matrix D D k} (hz : IsUnit z)
    (hl : ∀ i a b, (fun u => z u i a b) ∈ free ρ F)
    (he : z * x = y * z) :
    fee ρ F x = fee ρ F y := by
  apply move_intertwine (hx.map _) (hy.map _) (hz.map (action ρ)) (cheap_kron ρ z hl)
  rw [← map_mul, ← map_mul, he]

end

/-! ## Paying for a remote matrix -/

section
variable [C.Full] [Finite S] {X : S → C.Obj} {ρ : (U → k) →+* (C.pi X).End}
variable {q : U → S} (π : S → Equiv.Perm ι)
variable (F : (C.pi X).Flt)

/-- Raw bit permutation displacement. -/
def payment : ℝ := move (Flt.copies (Bits ι) F) (bitPerm X π).hom

lemma fee_remote (h : Standard ρ q)
    {x y : U → ι → Matrix B B k} (hx : IsUnit x) (hy : IsUnit y)
    (hl : ∀ i a b, (fun u => y u i a b) ∈ free ρ F)
    (he : ∀ u i, x u i = y u (π (q u) i)) :
    fee ρ F x ≤ 2 * payment π F := by
  classical
  let w := bitPerm X π
  have hw : IsUnit w.hom :=
    ⟨⟨_, w.symm.hom, Hom.ext w.apply_symm_apply, Hom.ext w.symm_apply_apply⟩, rfl⟩
  have eq : (bitPerm X π).hom * action ρ x = action ρ y * (bitPerm X π).hom := by
    rw [← h.rack_shuffle]
    change _ * rack ρ (fun u => kron (x u)) = rack ρ (fun u => kron (y u)) * _
    rw [← rack_mul, ← rack_mul]
    congr 1
    funext u
    rw [Pi.mul_apply, Pi.mul_apply, shuffle, Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
    ext a b
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, kron_apply, kron_apply]
    apply Fintype.prod_equiv (π (q u))
    intro i
    simp [he, Bits.symm_reindex_apply, Bits.reindex_apply]
  have : fee ρ F x ≤ fee ρ F y + 2 * payment π F :=
    move_transport_le (hx.map _) (hy.map _) hw eq _
  rwa [fee_local _ _ hy hl, zero_add] at this

end

/-! ## Adding a passive register -/

section
variable {P E : Type} [Fintype D] [Fintype P] [Fintype E]

def flat (e : P × D ≃ E) (V : C.Obj) :
    C.copies P (C.copies D V) ≅ₒ C.copies E V :=
  (piProd (fun _ => V)).symm.trans (copiesEquiv e V)

lemma flat_apply (e : P × D ≃ E) (x : C.copies P (C.copies D V)) (p : P) (a : D) :
    flat e V x (e (p, a)) = x p a := by
  rw [flat, Iso.trans_apply, copiesEquiv_apply, Equiv.symm_apply_apply,
    piProd_symm_apply]

lemma flat_copies [C.Full] (e : P × D ≃ E) (F : V.Flt) :
    (flat e V).mapF (Flt.copies P (Flt.copies D F)) = Flt.copies E F := by
  refine cut_ext fun t => ?_
  rw [Iso.cut_mapF, Flt.cut_copies, Flt.cut_copies, Flt.cut_copies]
  refine le_antisymm (Hom.map_le.mpr ?_) ?_
  · intro x hx c
    obtain ⟨⟨p, a⟩, rfl⟩ := e.surjective c
    rw [Iso.hom_apply, eval_apply, flat_apply]
    exact hx p a
  · intro y hy
    obtain ⟨x, rfl⟩ := (flat e V).surjective y
    refine Hom.mem_map.mpr ⟨x, (fun p a => ?_), rfl⟩
    simpa only [eval_apply, flat_apply] using hy (e (p, a))

variable (ρ : (U → k) →+* V.End) [DecidableEq P]

lemma rack_flat (e : P × D ≃ E)
    {x : U → Matrix D D k} {y : U → Matrix E E k}
    (he : ∀ u p a r b, y u (e (p, a)) (e (r, b)) = if p = r then x u a b else 0) :
    (rack ρ y).comp (flat e V).hom =
      (flat e V).hom.comp (rep P (rack ρ x)) := by
  refine Hom.ext fun z => ?_
  funext c
  obtain ⟨⟨p, a⟩, rfl⟩ := e.surjective c
  change rack ρ y (flat e V z) _ = flat e V (rep P _ z) _
  rw [flat_apply, rep_apply, rack_apply, rack_apply, ← e.sum_comp, Fintype.sum_prod_type]
  simp only [flat_apply, he]
  rw [Fintype.sum_eq_single p]
  · simp only [↓reduceIte]
  · intro r hr
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [ite_eq_right (Ne.symm hr)]
    change ρ 0 _ = _
    rw [map_zero]; rfl

lemma fee_passive [C.Full] [DecidableEq D] [DecidableEq E]
    (F : V.Flt) (e : P × D ≃ E)
    {x : U → ι → Matrix D D k} {y : U → ι → Matrix E E k}
    (hx : IsUnit x) (hy : IsUnit y)
    (he : ∀ u i p a r b, y u i (e (p, a)) (e (r, b)) = if p = r then x u i a b else 0) :
    fee ρ F y = Real.sqrt (Nat.card (ι → P)) * fee ρ F x := by
  classical
  let g : ((ι → P) × (ι → D)) ≃ (ι → E) :=
    { toFun := fun z i => e (z.1 i, z.2 i)
      invFun := fun f => (fun i => (e.symm (f i)).1, fun i => (e.symm (f i)).2)
      left_inv := by intro z; simp
      right_inv := by intro f; simp }
  have hk (u p a r b) : kron (y u) (g (p, a)) (g (r, b)) =
      if p = r then kron (x u) a b else 0 := by
    simp only [kron_apply, g, Equiv.coe_fn_mk, he]
    split
    · subst r
      simp
    · rename_i hne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  rw [fee, fee, ← flat_copies g, ← move_rep _ (hx.map _)]
  apply move_iso _ ((hx.map _).map _) (hy.map _)
  exact rack_flat ρ g (x := fun u => kron (x u)) (y := fun u => kron (y u)) hk

end

/-! ## Two-by-two algebra -/

local notation "M" => Matrix B B k
local notation "N" => Matrix (B × B) (B × B) k

section

lemma casesB (i : B) : i = 0 ∨ i = 1 := by
  revert i
  decide

public lemma sumB {R : Type} [AddCommMonoid R] (f : B → R) :
    ∑ i, f i = f 0 + f 1 := by
  rw [show Finset.univ = ({0, 1} : Finset B) by decide]
  simp

variable {R : Type}

def tiny (a b c d : R) : Matrix B B R :=
  Matrix.of fun i j =>
    if i = 0 then if j = 0 then a else b
    else if j = 0 then c else d

variable [Ring R]

lemma tiny_one : tiny 1 0 0 (1 : R) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  rcases casesB i with rfl | rfl <;> rcases casesB j with rfl | rfl <;> rfl

lemma tiny_mul (a b c d e f g h : R) :
    tiny a b c d * tiny e f g h =
      tiny (a*e + b*g) (a*f + b*h) (c*e + d*g) (c*f + d*h) := by
  ext i j
  rw [Matrix.mul_apply, sumB]
  rcases casesB i with rfl | rfl <;> rcases casesB j with rfl | rfl <;> rfl

lemma tiny_unit (a : R) : IsUnit (tiny 1 a 0 1) := by
  refine ⟨⟨tiny 1 a 0 1, tiny 1 (-a) 0 1, ?_, ?_⟩, rfl⟩ <;> simp [tiny_mul, tiny_one]

end

def blk (a b c d : M) : N :=
  Matrix.compRingEquiv B B k (tiny a b c d)

lemma blk_one : blk 1 0 0 (1 : M) = 1 := by rw [blk, tiny_one, map_one]

lemma blk_mul (a b c d e f g h : M) :
    blk a b c d * blk e f g h =
      blk (a*e + b*g) (a*f + b*h) (c*e + d*g) (c*f + d*h) := by
  unfold blk
  rw [← map_mul, tiny_mul]

lemma blk_diag_unit {a : M} (ha : IsUnit a) : IsUnit (blk a 0 0 1) := by
  obtain ⟨a, rfl⟩ := ha
  refine ⟨⟨blk ↑a 0 0 1, blk ↑a⁻¹ 0 0 1, ?_, ?_⟩, rfl⟩ <;>
    simp [blk_mul, blk_one, -Matrix.coe_units_inv]

lemma blk_rot_unit : IsUnit (blk 0 1 (-1) (0 : M)) := by
  refine ⟨⟨blk 0 1 (-1) 0, blk 0 (-1) 1 0, ?_, ?_⟩, rfl⟩ <;>
    simp [blk_mul, blk_one]

lemma blk_apply (a b c d : M) (x y) :
    blk a b c d x y = tiny a b c d x.1 y.1 x.2 y.2 := rfl

/-- Involution trick with a fresh bit. -/
lemma blk_cube (t : M) (h : t * t = 1) :
    let g := blk 1 t 0 1 * blk 0 1 (-1) 0
    g * g * g = blk t 0 0 t := by
  dsimp only
  simp [blk_mul, h]

/-- A single-entry matrix is a difference of units,
using a fixed permutation matrix. -/
lemma pad (a b : B) :
    ∃ P : M, IsUnit P ∧
      (∀ z, IsUnit (Matrix.single a b z + P)) ∧
      ∀ r s, P r s = 0 ∨ P r s = 1 := by
  obtain ⟨c, hc⟩ := exists_ne a
  let e := Equiv.swap c b
  let P := (1 : M).submatrix e (Equiv.refl _)
  have sq : P * P = 1 := by
    unfold P
    rw [Matrix.one_submatrix_mul]
    ext i j
    change (1 : M) (e (e i)) j = _
    rw [show e (e i) = i from Equiv.swap_apply_self ..]
  have hu : IsUnit P := ⟨⟨P, P, sq, sq⟩, rfl⟩
  refine ⟨P, hu, ?_, ?_⟩
  · intro z
    let t := Matrix.single a c z
    have eq : t * P = Matrix.single a b z := by
      ext r s
      dsimp only [t]
      rcases eq_or_ne a r with rfl | h
      · rw [Matrix.single_mul_apply_same]
        simp [P, e, Matrix.one_apply, Matrix.single]
      · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm h)]
        simp [Matrix.single, h]
    have nil : t * t = 0 := by
      unfold t
      apply Matrix.single_mul_single_of_ne
      exact hc
    have un : IsUnit (t + 1) := by
      refine ⟨⟨t + 1, 1 - t, ?_, ?_⟩, rfl⟩
      · simp [add_mul, mul_sub, nil]
      · simp [sub_mul, mul_add, nil]
    simpa only [add_mul, eq, one_mul] using un.mul hu
  · intro r s
    unfold P
    rw [Matrix.submatrix_apply, Matrix.one_apply]
    split <;> simp

/-! ## Paying for shears -/

section

def shear (t : U → ι → M) : U → ι → N :=
  fun u i => blk 1 (t u i) 0 1

omit [Fintype ι] in
lemma shear_unit (t : U → ι → M) : IsUnit (shear t) :=
  Pi.isUnit_iff.mpr fun u => Pi.isUnit_iff.mpr fun i =>
    (tiny_unit (t u i)).map (Matrix.compRingEquiv B B k)

omit [Fintype ι] in
lemma shear_zero : shear (0 : U → ι → M) = 1 :=
  funext fun _ => funext fun _ => blk_one

omit [Fintype ι] in
lemma shear_add (x y : U → ι → M) : shear (x + y) = shear x * shear y := by
  funext u i
  simp [shear, blk_mul, add_comm]

variable [C.Full]
variable (ρ : (U → k) →+* V.End) (F : V.Flt)

def charge (t : U → ι → M) : ℝ :=
  fee ρ F (shear t)

lemma charge_zero : charge ρ F (0 : U → ι → M) = 0 := by
  rw [charge, shear_zero, fee_one]

lemma charge_add (x y : U → ι → M) :
    charge ρ F (x + y) ≤ charge ρ F x + charge ρ F y := by
  rw [charge, shear_add]
  exact fee_mul _ _ (shear_unit _) (shear_unit _)

lemma charge_neg (x : U → ι → M) : charge ρ F (-x) = charge ρ F x := by
  apply move_inverse _ ((shear_unit _).map _) ((shear_unit _).map _)
  rw [← map_mul, ← shear_add, add_neg_cancel, shear_zero, map_one]

lemma charge_sum {I : Type} (s : Finset I) (f : I → U → ι → M) :
    charge ρ F (∑ i ∈ s, f i) ≤ ∑ i ∈ s, charge ρ F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [charge_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (charge_add ..).trans (add_le_add le_rfl ih)

/-- Left multiplication of shear coefficient by a local unit. -/
lemma charge_left {z : U → ι → M} (hz : ∀ u i, IsUnit (z u i))
    (hl : ∀ i a b, (fun u => z u i a b) ∈ free ρ F)
    (t : U → ι → M) :
    charge ρ F (z * t) = charge ρ F t := by
  let d := fun u i => blk (z u i) 0 0 1
  have hd : IsUnit d :=
    Pi.isUnit_iff.mpr fun u => Pi.isUnit_iff.mpr fun i => blk_diag_unit (hz u i)
  symm
  apply fee_eq _ _ (shear_unit _) (shear_unit _) hd
  · rintro i ⟨p, a⟩ ⟨r, b⟩
    simp only [d, blk_apply, tiny, Matrix.of_apply]
    split_ifs
    · exact hl i a b
    · exact (free ρ F).zero_mem
    · exact (free ρ F).zero_mem
    · simp only [Matrix.one_apply]
      split
      · exact (free ρ F).one_mem
      · exact (free ρ F).zero_mem
  · funext u i
    simp [d, shear, blk_mul]

lemma free_add {x y : U → k} (hx : x ∈ free ρ F) (hy : y ∈ free ρ F) :
    (fun u => x u + y u) ∈ free ρ F := (free ρ F).add_mem hx hy

lemma charge_single_mul (a b : B)
    (L : ι → U → k) (hl : ∀ i, L i ∈ free ρ F)
    (t : U → ι → M) :
    charge ρ F ((fun u i => Matrix.single a b (L i u)) * t) ≤
      2 * charge ρ F t := by
  let z : U → ι → M := fun u i => Matrix.single a b (L i u)
  obtain ⟨P, hu, hu', he⟩ := pad (k := k) a b
  let p : U → ι → M := fun _ _ => P
  have hp (r s) : (fun _ => P r s) ∈ free ρ F := by
    rcases he r s with h | h
    · rw [h]; exact (free ρ F).zero_mem
    · rw [h]; exact (free ρ F).one_mem
  have c₀ : charge ρ F (p * t) = charge ρ F t :=
    charge_left _ _ (fun _ _ => hu) (fun _ => hp) _
  have c₁ : charge ρ F ((z + p) * t) = charge ρ F t := by
    apply charge_left
    · intro u i
      rw [Pi.add_apply, Pi.add_apply]
      exact hu' (L i u)
    · intro i r s
      simp only [Pi.add_apply, Matrix.add_apply, p]
      refine free_add _ _ (x := fun u => z u i r s) ?_ (hp r s)
      simp only [z, Matrix.single, Matrix.of_apply]
      split
      · exact hl i
      · exact (free ρ F).zero_mem
  have := charge_add ρ F ((z + p) * t) (-(p * t))
  rw [c₁, charge_neg, c₀, add_mul, add_neg_cancel_right] at this
  exact this.trans_eq (two_mul _).symm

/-- Involution reduces to shear after amplification by a passive register. -/
lemma fee_involution (t : U → ι → M) (ht : ∀ u i, t u i * t u i = 1) :
    Real.sqrt (Nat.card (Bits ι)) * fee ρ F t ≤ 3 * charge ρ F t := by
  let w : U → ι → N := fun _ _ => blk 0 1 (-1) 0
  have hw : IsUnit w := Pi.isUnit_iff.mpr fun _ => Pi.isUnit_iff.mpr fun _ => blk_rot_unit
  have zero : fee ρ F w = 0 := by
    refine fee_local _ _ hw ?_
    rintro i ⟨p, a⟩ ⟨r, b⟩
    have he : (fun _ => (1 : M) a b) ∈ free ρ F := by
      rw [Matrix.one_apply]
      split
      · exact (free ρ F).one_mem
      · exact (free ρ F).zero_mem
    simp only [w, blk_apply, tiny, Matrix.of_apply]
    split_ifs
    · exact (free ρ F).zero_mem
    · exact he
    · exact (free ρ F).neg_mem he
    · exact (free ρ F).zero_mem
  let g := shear t * w
  have hg : IsUnit g := (shear_unit _).mul hw
  have hfee : fee ρ F g ≤ charge ρ F t := by
    have := fee_mul ρ F (shear_unit t) hw
    rwa [zero, add_zero] at this
  have un : IsUnit t :=
    Pi.isUnit_iff.mpr fun u => Pi.isUnit_iff.mpr fun i =>
      ⟨⟨t u i, _, ht u i, ht u i⟩, rfl⟩
  have pass : fee ρ F (g * g * g) =
      Real.sqrt (Nat.card (Bits ι)) * fee ρ F t := by
    refine fee_passive _ _ (Equiv.refl (B × B)) un ((hg.mul hg).mul hg) ?_
    intro u i p a r b
    simp only [g, shear, w, Pi.mul_apply, Equiv.refl_apply]
    rw [blk_cube _ (ht u i), blk_apply]
    rcases casesB p with rfl | rfl <;> rcases casesB r with rfl | rfl <;> rfl
  rw [← pass, show (3 : ℝ) = 2 + 1 by norm_num, add_mul, two_mul, one_mul]
  exact (fee_mul _ _ (hg.mul hg) hg).trans
    (add_le_add ((fee_mul _ _ hg hg).trans (add_le_add hfee hfee)) hfee)

/-- Scalar coefficients: old register is passive. -/
lemma charge_scalar (z : U → ι → k) :
    charge ρ F (fun u i => z u i • 1) =
      Real.sqrt (Nat.card (Bits ι)) * fee ρ F (fun u i => tiny 1 (z u i) 0 1) := by
  rw [charge]
  refine fee_passive _ _ (Equiv.prodComm B B) ?_ (shear_unit _) ?_
  · exact Pi.isUnit_iff.mpr fun _ => Pi.isUnit_iff.mpr fun _ => tiny_unit _
  · intro u i p a r b
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, shear, blk_apply, tiny, Matrix.of_apply]
    split_ifs <;> simp_all [Matrix.one_apply]

end

/-! ## Paying for separated entries -/

variable [C.Full] [Finite S] {X : S → C.Obj} {ρ : (U → k) →+* (C.pi X).End}
variable {q : U → S} (π : S → Equiv.Perm ι) (F : (C.pi X).Flt)

lemma charge_atom (h : Standard ρ q) (a b : B)
    (L R : ι → U → k) (hl : ∀ i, L i ∈ free ρ F) (hr : ∀ i, R i ∈ free ρ F) :
    charge ρ F (fun u i => Matrix.single a b (L i u * R (π (q u) i) u)) ≤
      4 * Real.sqrt (Nat.card (Bits ι)) * payment π F := by
  let z (u) (i) := R (π (q u) i) u
  have small : fee ρ F (fun u i => tiny 1 (z u i) 0 1) ≤ 2 * payment π F := by
    apply fee_remote _ _ h (y := fun u i => tiny 1 (R i u) 0 1)
    · exact Pi.isUnit_iff.mpr fun _ => Pi.isUnit_iff.mpr fun _ => tiny_unit _
    · exact Pi.isUnit_iff.mpr fun _ => Pi.isUnit_iff.mpr fun _ => tiny_unit _
    · intro i p r
      simp only [tiny, Matrix.of_apply]
      split_ifs
      · exact (free ρ F).one_mem
      · exact hr _
      · exact (free ρ F).zero_mem
      · exact (free ρ F).one_mem
    · exact fun _ _ => rfl
  have eq : (fun u i => Matrix.single a b (L i u * R (π (q u) i) u)) =
      (fun u i => Matrix.single a b (L i u)) * fun u i => z u i • (1 : M) := by
    funext u i
    rw [Pi.mul_apply, Pi.mul_apply, Matrix.mul_smul, mul_one, Matrix.smul_single, smul_eq_mul,
      mul_comm (L i u)]
  rw [eq]
  refine (charge_single_mul _ _ _ _ _ hl _).trans ?_
  rw [charge_scalar]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left small (Real.sqrt_nonneg _)) (by norm_num)).trans_eq (by ring)

/-- Displacement cost of a Kronecker product of sitewise involutions.
Each entry must admit an expansion in separated terms, with a fixed number
of terms and coefficients local (in the cost-preserving ring). -/
public theorem move_kron_le (h : Standard ρ q)
    (t : U → ι → Matrix (ZMod 2) (ZMod 2) k)
    (ht : ∀ u i, t u i * t u i = 1)
    {J : Type} [Fintype J]
    (hs : ∀ a b : ZMod 2, ∃ L R : J → ι → U → k,
      (∀ j i, L j i ∈ free ρ F) ∧ (∀ j i, R j i ∈ free ρ F) ∧
      ∀ u i, t u i a b = ∑ j, L j i u * R j (π (q u) i) u) :
    move (Flt.copies (Bits ι) F) (rack ρ (fun u => kron (t u))) ≤
      48 * Fintype.card J * move (Flt.copies (Bits ι) F) (bitPerm X π).hom := by
  choose L R hl hr he using hs
  let atom (p : B × B × J) (u : U) (i : ι) : M :=
    Matrix.single p.1 p.2.1 (L p.1 p.2.1 p.2.2 i u * R p.1 p.2.1 p.2.2 (π (q u) i) u)
  have expn : t = ∑ p, atom p := by
    ext u i a b
    simp [Fintype.sum_prod_type, Finset.sum_apply, Matrix.sum_apply, atom, Matrix.single,
      ite_and, he]
  let H := Real.sqrt (Nat.card (Bits ι))
  have each (p : B × B × J) : charge ρ F (atom p) ≤ 4 * H * payment π F :=
    charge_atom _ _ h _ _ _ _ (hl _ _ _) (hr _ _ _)
  have bound : charge ρ F t ≤
      (Fintype.card (B × B × J) : ℝ) * (4 * H * payment π F) := by
    rw [expn]
    refine (charge_sum ..).trans (Finset.sum_le_sum (fun p _ => each p) |>.trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card] at bound
  push_cast at bound
  change fee ρ F t ≤ 48 * Fintype.card J * payment π F
  have pos : 0 < H := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)
  apply le_of_mul_le_mul_left _ pos
  refine (fee_involution _ _ t ht).trans ?_
  exact (mul_le_mul_of_nonneg_left bound (by norm_num)).trans_eq (by ring)

end OAI.NumberTheory.BSD.MRP.Parity
