module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.OuterTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.BridgeTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Item

/-!
# Changing tensor components in matching

The linear maps on symmetric tensor components (metric `up/down`,
contravariant densities `carry/uncarry`) preserve parity, prices,
and also profile classes in families.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer.Truck

set_option autoImplicit false

noncomputable section

open ZoomCalc AxK
open scoped Matrix

open Wave Wave.Lab Echo Hear Tip Outer Kin

variable [Request] [Design] [Block] [Loom]

def uncarry (Q : KMat 3 3) : KMat 4 4 →ₗ[K] KMat 4 4 where
  toFun g := (8 : K) • (cabinMat Q * g * (cabinMat Q)ᵀ)
  map_add' _ _ := by rw [mul_add, add_mul, smul_add]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; exact smul_comm ..

structure Good (L : KMat 4 4 →ₗ[K] KMat 4 4) : Prop where
  price {v} {g} : Price v g → Price v (L g)
  symm {g} : g.IsSymm → (L g).IsSymm
  parity (g) : L (parityM * g * parityM) = parityM * L g * parityM

variable {Q : KMat 3 3}

abbrev Axes (Q : KMat 3 3) := Qᵀ * Q = 1 ∧ Q.det = 1

theorem inner_eq (m) (Q) (g : LabTen) (y) :
    inner m Q g y = (kZ (toLab m Q y) ^ 2)⁻¹ • up Q (g 0 (toLab m Q y)) := rfl

theorem innerF_eq (m) (Q) (f : LabTen) (y) :
    innerF m Q f y =
      (m ^ 2 * kZ (toLab m Q y) ^ 2) • carry Q (f 0 (toLab m Q y)) := by
  unfold innerF
  dsimp [carry]
  rw [smul_smul, div_eq_mul_inv, mul_right_comm]

omit [Loom] in
theorem mirDisk_eq : mirDisk = parityM := by
  rw [mirDisk, parityM, keta, Matrix.diagonal_neg]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem invtT_iff {f : LabTen} {U} :
    InvtT f U ↔ ∀ θ x, x ∈ U → EvenAt (f θ) x := by
  unfold InvtT EvenAt parity
  rw [mirDisk_eq]
  constructor
  · intro h θ x hx
    specialize h θ (x 0) (ksp x)
    rw [ktx_ksp] at h
    exact h hx
  · intro h θ t x hx
    simpa using h θ _ hx

section
omit [Loom]
variable {C : KMat 4 4}

private theorem block_commute (A : Fin 3 → KV 3) :
    Commute (Matrix.of (Fin.cons dt fun i => ktx 0 (A i))) parityM := by
  unfold Commute SemiconjBy
  rw [← mirDisk_eq, mirDisk]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  revert i j
  refine Fin.cases (Fin.cases ?_ (fun j => ?_)) (fun i => Fin.cases ?_ (fun j => ?_)) <;>
    simp [dt, vec4]

private theorem tr_commute (h : Commute C parityM) : Commute Cᵀ parityM := by
  have hsym : parityMᵀ = parityM := by rw [parityM, Matrix.transpose_neg, transpose_keta]
  have := congrArg Matrix.transpose h.symm.eq
  rwa [Matrix.transpose_mul, Matrix.transpose_mul, hsym] at this

private theorem tr_price (h : Price 0 C) : Price 0 Cᵀ :=
  price_matrix_iff.mpr fun i j => h.entry j i

private theorem is_good {L : KMat 4 4 →ₗ[K] KMat 4 4} {a : K}
    (hc : Commute C parityM) (hp : Price 0 C) (ha : Price 0 a)
    (h : ∀ g, L g = a • (Cᵀ * g * C)) : Good L where
  price hg := by
    rw [h]
    simpa using ha.smul (((tr_price hp).matMul hg).matMul hp)
  symm hg := by
    rw [h]
    apply Matrix.IsSymm.smul
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      hg.eq, Matrix.transpose_transpose, mul_assoc]
  parity g := by
    rw [h, h, Matrix.mul_smul, Matrix.smul_mul]
    simp only [← mul_assoc]
    rw [(tr_commute hc).eq, hc.right_comm]

private theorem no_scalar {L : KMat 4 4 →ₗ[K] KMat 4 4}
    (hc : Commute C parityM) (hp : Price 0 C) (h : ∀ g, L g = Cᵀ * g * C) :
    Good L :=
  is_good hc hp Price.one fun g => by rw [one_smul, h]

theorem cabin_parity (Q) : Commute (cabinMat Q) parityM := block_commute _
end

section
variable [BridgeTheory]

private theorem tv (h : Axes Q) : Transfer 1 Q := transfer ⟨one_pos, h⟩

theorem cabin_inv_parity (h : Axes Q) : Commute (cabinMat Q)⁻¹ parityM := by
  rw [(tv h).cabin_inv]
  exact block_commute _

theorem cabin_unit (h : Axes Q) : IsUnit (cabinMat Q).det := by
  rw [(tv h).cabin_det]
  norm_num

theorem up_good (h : Axes Q) : Good (up Q) :=
  no_scalar (cabin_parity _) (tv h).cabin_price.1 fun _ => rfl

theorem down_good (h : Axes Q) : Good (down Q) :=
  no_scalar (cabin_inv_parity h) (tv h).cabin_price.2 fun _ => rfl

omit [Loom] [BridgeTheory] in
theorem eighth : Price 0 (8 : K)⁻¹ := by simpa [map_ofNat] using Price.real 8⁻¹

theorem carry_good (h : Axes Q) : Good (carry Q) :=
  is_good (tr_commute (cabin_inv_parity h)) (tr_price (tv h).cabin_price.2) eighth
    fun _ => by rw [Matrix.transpose_transpose]; rfl

theorem uncarry_good (h : Axes Q) : Good (uncarry Q) :=
  is_good (tr_commute (cabin_parity _)) (tr_price (tv h).cabin_price.1) (Price.ofNat 8)
    fun _ => by rw [Matrix.transpose_transpose]; rfl

omit [Loom] [BridgeTheory] in
private theorem pair {A B : KMat 4 4} (h : A * B = 1) (g) :
    Bᵀ * (Aᵀ * g * A) * B = g := by
  simp only [← mul_assoc]
  rw [← Matrix.transpose_mul, h, Matrix.transpose_one, one_mul, mul_assoc, h, mul_one]

theorem down_up (h : Axes Q) (g) : down Q (up Q g) = g :=
  pair (Matrix.mul_nonsing_inv _ (cabin_unit h)) g

theorem up_down (h : Axes Q) (g) : up Q (down Q g) = g :=
  pair (Matrix.nonsing_inv_mul _ (cabin_unit h)) g

omit [Loom] [BridgeTheory] in
private theorem pair' {A B : KMat 4 4} {c d : K} (h : B * A = 1) (e : c * d = 1) (g) :
    c • (B * (d • (A * g * Aᵀ)) * Bᵀ) = g := by
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, e, one_smul]
  have hh : Aᵀ * Bᵀ = 1 := by rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  simpa using pair hh g

theorem uncarry_carry (h : Axes Q) (g) : uncarry Q (carry Q g) = g :=
  pair' (c := 8) (d := 8⁻¹) (Matrix.mul_nonsing_inv _ (cabin_unit h)) (by norm_num) g

theorem carry_uncarry (h : Axes Q) (g) : carry Q (uncarry Q g) = g :=
  pair' (c := 8⁻¹) (d := 8) (Matrix.nonsing_inv_mul _ (cabin_unit h)) (by norm_num) g

end

/-! ## Truck operation in families -/

variable {X R : Type} [Reps X R] {S : Scope X} {j v : ℝ}
local notation "M" => KMat 4 4

structure Frame (S : Scope X) (j : ℝ) (L : X → M →ₗ[K] M) : Prop where
  valid : S.Valid j
  good {a} : a ∈ S.F.dom → Good (L a)
  item {g} : Price 0 g → S.Item 0 (fun a => L a g)

theorem axes (hs : S.Valid j) {a} (ha : a ∈ S.F.dom) : Axes (S.Q a) :=
  (hs.range _ ha).axes

section
variable {F : Family X}

private theorem grid {g : X → M} (h : ∀ i k, F.Item 0 (fun a => g a i k)) :
    F.Item 0 g where
  price a ha := price_matrix_iff.mpr fun i k => (h i k).price a ha
  lifts := .matrix fun i k => (h i k).lifts
  arc hμ i k := (h i k).arc hμ

private theorem slot {n} {g : X → KMat n n} (h : F.Item 0 g) (i k) :
    F.Item 0 (fun a => g a i k) where
  price a ha := (h.price a ha).entry i k
  lifts := h.lifts.entry i k
  arc hμ := (h.arc hμ).entry i k

private theorem tr {g : X → M} (h : F.Item 0 g) : F.Item 0 (fun a => (g a)ᵀ) :=
  grid fun i k => slot h k i

private theorem times {f g : X → M} (hf : F.Item 0 f) (hg : F.Item 0 g) :
    F.Item 0 (fun a => f a * g a) := by
  apply grid; intro i k
  simp only [Matrix.mul_apply]
  apply Family.Item.sum
  intro l _
  simpa only [zero_add] using (slot hf i l).mul (slot hg l k)

private theorem as_block {A : X → Fin 3 → KV 3} (h : ∀ i k, F.Item 0 (fun a => A a i k)) :
    F.Item 0 (fun a => Matrix.of (Fin.cons dt fun i => ktx 0 (A a i))) := by
  apply grid
  refine Fin.cases (Fin.cases ?_ (fun k => ?_)) (fun i => Fin.cases ?_ (fun k => ?_))
  · exact .one
  · simp [dt, vec4]
    exact .zero
  · exact .zero
  · simpa using h i k
end

theorem cabin_item (hs : S.Valid j) : S.Item 0 (fun a => cabinMat (S.Q a)) where
  agree sync := congrArg _ (hs.sync sync).axes
  item := by
    apply as_block; intro i k
    have : Price 0 (2 : K)⁻¹ := by simpa [map_ofNat] using Price.real 2⁻¹
    simpa using (Family.Item.const this).smul (slot hs.axes i k)

section
variable [BridgeTheory]

theorem inv_item (hs : S.Valid j) : S.Item 0 (fun a => (cabinMat (S.Q a))⁻¹) where
  agree sync := congrArg (fun Q => (cabinMat Q)⁻¹) (hs.sync sync).axes
  item := by
    refine Family.Item.congr ?_ hs.family (fun a ha => (tv (axes hs ha)).cabin_inv.symm)
    apply as_block; intro i k
    simpa using (Family.Item.const (Price.ofNat 2)).smul (slot hs.axes k i)

theorem frame_up (hs : S.Valid j) : Frame S j (fun a => up (S.Q a)) where
  valid := hs
  good ha := up_good (axes hs ha)
  item {g} hg := by
    refine ⟨?_, fun sync => congrArg (fun Q => up Q g) (hs.sync sync).axes⟩
    have C := (cabin_item hs).item
    exact times (times (tr C) (.const hg)) C

theorem frame_down (hs : S.Valid j) : Frame S j (fun a => down (S.Q a)) where
  valid := hs
  good ha := down_good (axes hs ha)
  item {g} hg := by
    refine ⟨?_, fun sync => congrArg (fun Q => down Q g) (hs.sync sync).axes⟩
    have C := (inv_item hs).item
    exact times (times (tr C) (.const hg)) C

theorem frame_carry (hs : S.Valid j) : Frame S j (fun a => carry (S.Q a)) where
  valid := hs
  good ha := carry_good (axes hs ha)
  item {g} hg := by
    refine ⟨?_, fun sync => congrArg (fun Q => carry Q g) (hs.sync sync).axes⟩
    have C := (inv_item hs).item
    have h := times (times C (.const hg)) (tr C)
    simpa only [zero_add] using! (Family.Item.const eighth).smul h

theorem frame_uncarry (hs : S.Valid j) : Frame S j (fun a => uncarry (S.Q a)) where
  valid := hs
  good ha := uncarry_good (axes hs ha)
  item {g} hg := by
    refine ⟨?_, fun sync => congrArg (fun Q => uncarry Q g) (hs.sync sync).axes⟩
    have C := (cabin_item hs).item
    have h := times (times C (.const hg)) (tr C)
    simpa only [zero_add] using! (Family.Item.const (Price.ofNat 8)).smul h

end

namespace Frame
variable {L : X → M →ₗ[K] M}

theorem assemble (F : Frame S j L) {A B : Type} (u : X → A → B → M)
    {P : (X → A → B → M) → Prop}
    (z : P (fun _ _ _ => 0))
    (add : ∀ {f g}, P f → P g → P (fun a x y => f a x y + g a x y))
    (basis : ∀ i (v : X → M), S.Item 0 v →
      P (fun a x y => Cart.coord (u a x y) i • v a)) :
    P (fun a x y => L a (u a x y)) := by
  classical
  let : Fintype (Cart.Index M) := Fintype.ofFinite _
  let w i a x y := Cart.coord (u a x y) i • L a (Cart.unit i)
  have ps (s : Finset (Cart.Index M)) : P (fun a x y => ∑ i ∈ s, w i a x y) := by
    induction s using Finset.induction with
    | empty => simpa
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact add (basis i _ (F.item (Cart.price_unit i))) ih
  simpa only [w, ← map_smul, ← map_sum, Cart.sum_coord] using ps Finset.univ

theorem mantle [HearTheory] (F : Frame S j L) {m} (hm : Mass m)
    {u : X → LabTen} (hu : S.Mantle m j v u) :
    S.Mantle m j v (fun a θ x => L a (u a θ x)) := by
  have h := F.valid
  refine F.assemble u (.zero h hm) (fun hf hg => .add hf hg h hm) ?_
  intro i c hc
  simpa using (hu.coord h hm i).smul (.of_item h hm hc) h hm

theorem field [HearTheory] (F : Frame S j L) {m} (hm : Mass m)
    {u : X → LabTen} (hu : S.FieldOK m j v u) :
    S.FieldOK m j v (fun a θ x => L a (u a θ x)) := by
  have h := F.valid
  refine F.assemble u (.zero h hm) (fun hf hg => .add hf hg h hm) ?_
  intro i c hc
  simpa using (hu.coord h hm i).smul (.of_item h hm hc) h hm

theorem root [HearMatchTheory] (F : Frame S j L) {u : X → Ch} (hu : S.Root v u) :
    S.Root v (fun a t y => L a (u a t y)) := by
  have h := F.valid
  refine F.assemble u (.zero h) (fun hf hg => .add hf hg h) ?_
  intro i c hc
  have b : S.Bell 0 (fun a _ => c a) :=
    ⟨Rings.item hc.item, fun sync => funext fun _ => hc.agree sync⟩
  simpa using (hu.coord h i).smul (.of_bell h b) h

theorem notch [HearMatchTheory] (F : Frame S j L) {u : X → Ch} (hu : S.Notch v u) :
    S.Notch v (fun a t y => L a (u a t y)) := by
  have h := F.valid
  refine F.assemble u (.zero h) (fun hf hg => .add hf hg h) ?_
  intro i c hc
  have b : S.Bell 0 (fun a _ => c a) :=
    ⟨Rings.item hc.item, fun sync => funext fun _ => hc.agree sync⟩
  simpa using (hu.coord h i).smul (.of_bell h b) h

end Frame

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer.Truck
