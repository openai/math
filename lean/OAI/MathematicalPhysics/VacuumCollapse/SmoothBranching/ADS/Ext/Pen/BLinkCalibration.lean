module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Print
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkKit

/-!
# Palette calibration

Compare bchirp on the choice of families and resonances (also
the section on the two-leaf power response for our solo lanes).

Starting with proper real families (see `Press`), manufacture the
conserving weights and payments. We get exact identities over
any field extending the reals. For our palette designs, we also
check resonances for all hard labels and the format for use with
arbitrary screening metrics (even ones changing along rulings or
in the course of an iteration).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc
open scoped Matrix

/-! ## Some linearity identities -/

namespace Moments

section
variable {A B : Type} [CommRing A] [CommRing B]

def wt (f : A →+* B) (w : Weights A) : Weights B := fun i => f (w i)
def vel (f : A →+* B) (t : Velocity A) : Velocity B := fun i j => f (t i j)
def sol (f : A →+* B) (s : Fin 24 → Mat A) : Fin 24 → Mat B := fun i => (s i).map f

theorem counts_add (w w' : Weights A) (c : Voice) :
    counts (w+w') c = counts w c + counts w' c :=
  funext fun _ => mul_add ..

theorem counts_smul (a : A) (w : Weights A) (c : Voice) :
    counts (a • w) c = a • counts w c :=
  funext fun _ => mul_left_comm ..

theorem counts_map (f : A →+* B) (w : Weights A) (c : Voice) :
    counts (wt f w) c = wt f (counts w c) := by
  funext i
  simp [counts, wt]

theorem momentA_add (w w' : Weights A) : momentA (w+w') = momentA w + momentA w' :=
  Finset.sum_add_distrib

theorem momentA_smul (a : A) (w : Weights A) : momentA (a • w) = a * momentA w :=
  (Finset.mul_sum ..).symm

theorem momentA_map (f : A →+* B) (w : Weights A) :
    momentA (wt f w) = f (momentA w) :=
  (map_sum ..).symm

theorem momentH_add (w w' : Weights A) : momentH (w+w') = momentH w + momentH w' := by
  rw [momentH, counts_add, momentA_add]; rfl

theorem momentH_smul (a : A) (w : Weights A) : momentH (a • w) = a * momentH w := by
  rw [momentH, counts_smul, momentA_smul]; rfl

theorem momentH_map (f : A →+* B) (w : Weights A) :
    momentH (wt f w) = f (momentH w) := by
  rw [momentH, counts_map, momentA_map]; rfl

theorem momentT_add (t : Velocity A) (w w' : Weights A) :
    momentT t (w+w') = momentT t w + momentT t w' := by
  ext
  simp [momentT, add_mul, Finset.sum_add_distrib]

theorem momentT_smul (t : Velocity A) (a : A) (w : Weights A) :
    momentT t (a • w) = a • momentT t w := by
  ext
  simp [momentT, mul_assoc, Finset.mul_sum]

theorem momentT_map (f : A →+* B) (t : Velocity A) (w : Weights A) :
    momentT (vel f t) (wt f w) = fun i => f (momentT t w i) := by
  ext
  simp [momentT, vel, wt]

theorem momentL_add (t : Velocity A) (w w' : Weights A) :
    momentL t (w+w') = momentL t w + momentL t w' := by
  ext
  simp [momentL, add_mul, Finset.sum_add_distrib]

theorem momentL_smul (t : Velocity A) (a : A) (w : Weights A) :
    momentL t (a • w) = a • momentL t w := by
  ext
  simp [momentL, mul_assoc, Finset.mul_sum]

theorem momentL_map (f : A →+* B) (t : Velocity A) (w : Weights A) :
    momentL (vel f t) (wt f w) = (momentL t w).map f := by
  ext
  simp [momentL, vel, wt]

theorem repair_add (s : Fin 24 → Mat A) (M N : Mat A) :
    repair s (M + N) = repair s M + repair s N := by
  funext i; simp [repair, contract, mul_add, Finset.sum_add_distrib]

theorem repair_smul (s : Fin 24 → Mat A) (a : A) (M : Mat A) :
    repair s (a • M) = a • repair s M :=
  funext fun _ => contract_smul_right ..

theorem repair_map (f : A →+* B) (s : Fin 24 → Mat A) (M : Mat A) :
    repair (sol f s) (M.map f) = wt f (repair s M) := by
  funext i; simp [repair, contract, sol, wt]

theorem momentT_sum (t : Velocity A) (w : Weights A) :
    momentT t w = ∑ i, w i • t i := by
  funext j; rw [Finset.sum_apply]; rfl

theorem momentL_sum (t : Velocity A) (w : Weights A) :
    momentL t w = ∑ i, w i • Matrix.vecMulVec (t i) (t i) := by
  ext; rw [Matrix.sum_apply]; rfl

theorem contract_trace (S M : Mat A) : contract S M = (S * Mᵀ).trace := rfl

theorem momentT_mul (T : Mat A) (t : Velocity A) (w : Weights A) :
    momentT (fun i => T *ᵥ t i) w = T *ᵥ momentT t w := by
  simp only [momentT_sum, Matrix.mulVec_sum, Matrix.mulVec_smul]

theorem momentL_mul (T : Mat A) (t : Velocity A) (w : Weights A) :
    momentL (fun i => T *ᵥ t i) w = T * momentL t w * Tᵀ := by
  simp only [momentL_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

theorem discr_mul (T : Mat A) (t : Velocity A) (w : Weights A) :
    discr (fun i => T *ᵥ t i) w = T * discr t w * Tᵀ := by
  rw [discr, discr, momentT_mul, momentL_mul, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

theorem repair_mul (s : Fin 24 → Mat A) (S M : Mat A) :
    repair (fun i => Sᵀ * s i * S) M = repair s (S * M * Sᵀ) := by
  funext i
  change contract _ _ = contract _ _
  simp only [contract_trace, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Sᵀ]
  simp only [Matrix.mul_assoc]

theorem discr_map (f : A →+* B) (t : Velocity A) (w : Weights A) :
    discr (vel f t) (wt f w) = (discr t w).map f := by
  rw [discr, momentA_map, momentT_map, momentL_map]
  ext
  simp [discr, Matrix.vecMulVec_apply]

end

end Moments

open Moments

section

variable {A B : Type} [CommRing A] [CommRing B] {t : Velocity A}
  {w w' : Weights A} {M M' : Mat A}

theorem Balance.add (h : Balance t w M) (h' : Balance t w' M') :
    Balance t (w+w') (M+M') where
  scalar := by rw [momentA_add, h.scalar, h'.scalar, add_zero]
  vector := by rw [momentT_add, h.vector, h'.vector, add_zero]
  matrix := by rw [momentL_add, h.matrix, h'.matrix]

theorem Balance.smul (a : A) (h : Balance t w M) : Balance t (a • w) (a • M) where
  scalar := by rw [momentA_smul, h.scalar, mul_zero]
  vector := by rw [momentT_smul, h.vector, smul_zero]
  matrix := by rw [momentL_smul, h.matrix]

theorem Balance.map (f : A →+* B) (h : Balance t w M) :
    Balance (vel f t) (wt f w) (M.map f) where
  scalar := by rw [momentA_map, h.scalar, map_zero]
  vector := by rw [momentT_map, h.vector]; ext; exact map_zero f
  matrix := by rw [momentL_map, h.matrix]

theorem Balance.mul (T : Mat A) (h : Balance t w M) :
    Balance (fun i => T *ᵥ t i) w (T * M * Tᵀ) where
  scalar := h.scalar
  vector := by rw [momentT_mul, h.vector, Matrix.mulVec_zero]
  matrix := by rw [momentL_mul, h.matrix]

/-- Test a linear predicate on symmetric matrices using symmetric
matrices from the base. -/
theorem Moments.of_map (f : A →+* B) (P : Mat B → Prop)
    (hm : ∀ X : Mat A, Xᵀ = X → P (X.map f))
    (ha : ∀ X Y, P X → P Y → P (X + Y))
    (hs : ∀ (a : B) X, P X → P (a • X))
    (X : Mat B) (hx : Xᵀ = X) : P X := by
  let e : Mat A := !![1,0;0,0]
  let g : Mat A := !![0,0;0,1]
  let k : Mat A := !![0,1;1,0]
  have he : X 1 0 = X 0 1 := congrFun (congrFun hx 0) 1
  have ex : X = X 0 0 • e.map f + X 1 1 • g.map f + X 0 1 • k.map f := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e,g,k,he]
  rw [ex]
  refine ha _ _ (ha _ _ (hs _ _ (hm _ ?_)) (hs _ _ (hm _ ?_))) (hs _ _ (hm _ ?_))
  all_goals ext i j; fin_cases i <;> fin_cases j <;> rfl

variable {s : Fin 24 → Mat A} {optic : Bool}

theorem Repairs.map (f : A →+* B) (h : Repairs t s optic) :
    Repairs (vel f t) (sol f s) optic where
  balance := by
    apply Moments.of_map f
    · intro X hX; rw [repair_map]; exact (h.balance _ hX).map _
    · intro X Y hX hY; rw [repair_add]; exact hX.add hY
    · intro a X hX; rw [repair_smul]; exact hX.smul a
  half M hM ho := by
    refine of_map f (fun X => momentH (repair (sol f s) X) = 0) ?_ ?_ ?_ M hM
    · intro X hX; rw [repair_map, momentH_map, h.half _ hX ho, map_zero]
    · intro X Y hX hY; rw [repair_add, momentH_add, hX, hY, add_zero]
    · intro a X hX; rw [repair_smul, momentH_smul, hX, mul_zero]

theorem Repairs.mul {T S : Mat A} (h : Repairs t s optic) (hTS : T * S = 1) :
    Repairs (fun i => T *ᵥ t i) (fun i => Sᵀ * s i * S) optic := by
  have sym (M : Mat A) (hM : Mᵀ = M) : (S * M * Sᵀ)ᵀ = S * M * Sᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hM, Matrix.mul_assoc]
  constructor
  · intro M hM; rw [repair_mul]
    have e := (h.balance _ (sym M hM)).mul T
    rwa [← Matrix.mul_assoc T, ← Matrix.mul_assoc T, hTS, one_mul, Matrix.mul_assoc M,
      ← Matrix.transpose_mul, hTS, Matrix.transpose_one, mul_one] at e
  · intro M hM ho; rw [repair_mul]
    exact h.half _ (sym M hM) ho

end

namespace Family

variable {A : Type} [Field A] [Algebra ℝ A] {optic : Bool}
local notation "F" => algebraMap ℝ A

theorem weights_eq (p : Family) (d : A) :
    p.weights d = Moments.wt F p.wt + d • Moments.wt F p.shim := rfl

theorem Proper.balance {p : Family} (h : p.Proper optic) (T : Mat A) (d : A) :
    Balance (p.velocities T) (p.weights d) 0 := by
  have e := ((h.wt.map F).add ((h.shim.map F).smul d)).mul T
  have he : (0 : Mat ℝ).map F = 0 := by ext; exact map_zero F
  rw [he, smul_zero, add_zero, mul_zero, zero_mul] at e
  exact e

theorem Proper.repairs {p : Family} (h : p.Proper optic) {T S : Mat A} (hTS : T * S = 1) :
    Repairs (p.velocities T) (p.solver S) optic :=
  (h.solve.map F).mul hTS

theorem weights_long (p : Family) (d : A) (c : Voice) :
    momentA (counts (p.weights d) c) =
      F (momentA (counts p.wt c)) + d * F (momentA (counts p.shim c)) := by
  rw [weights_eq, counts_add, counts_smul, counts_map, counts_map, momentA_add, momentA_smul,
    momentA_map, momentA_map]

theorem Proper.momentH {p : Family} (h : p.Proper optic) (d : A) (ho : optic = true) :
    momentH (p.weights d) = d := by
  rw [weights_eq, momentH_add, momentH_smul, momentH_map, momentH_map, h.half_wt ho,
    h.half_shim ho, map_zero, map_one, zero_add, mul_one]

end Family

section

variable {A : Type} [CommRing A]

/-- Total longitudinal momentum depends only on label if
the full weight conserves it. -/
theorem Moments.long_congr {w : Weights A} (hw : momentA w = 0)
    {c d : Voice} (he : c.label = d.label) :
    momentA (counts w c) = momentA (counts w d) := by
  have e : counts w c = counts w d + ((c 0 : A) - d 0) • w := by
    funext i
    have h : c.label.miss 0 = d.label.miss 0 := congrArg _ he
    rw [Label.miss_label, Label.miss_label] at h
    have h' : c i = d i + (c 0 - d 0) := by have := congrFun h i; omega
    simp [counts, h', add_mul]
  rw [e, momentA_add, momentA_smul, hw, mul_zero, add_zero]

theorem Moments.long_half (w : Weights A) (n : ℤ) :
    momentA (counts w (.half n)) = (n : A) * momentH w := by
  rw [momentH, ← momentA_smul]
  apply congrArg
  funext i
  by_cases h : i.val < 12 <;> simp [counts, Voice.half, h]

end

namespace Print

variable {A : Type} [Field A]

theorem yaw_unyaw {ζ : A} (h : ζ ≠ 0) (v : A) : yaw ζ v * unyaw ζ v = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, yaw, unyaw, h, ← mul_assoc]

theorem unyaw_yaw {ζ : A} (h : ζ ≠ 0) (v : A) : unyaw ζ v * yaw ζ v = 1 :=
  mul_eq_one_comm.mp (yaw_unyaw h v)

end Print

/-! ## Approximation for the resonance checks

All the error propagation here is polynomial on the price-zero ring.
-/

variable [Zoom]

namespace Moments

structure Approx (p : ℝ) (x y : K) : Prop where
  left : Price 0 x
  right : Price 0 y
  error : Price p (x-y)

namespace Approx

variable {p : ℝ} {x y u v : K}

theorem refl (h : Price 0 x) : Approx p x x :=
  ⟨h, h, by rw [sub_self]; exact Price.zero⟩

theorem sub (h : Approx p x y) (g : Approx p u v) : Approx p (x-u) (y-v) where
  left := h.left.sub g.left
  right := h.right.sub g.right
  error := by rw [sub_sub_sub_comm]; exact h.error.sub g.error

theorem mul (h : Approx p x y) (g : Approx p u v) : Approx p (x*u) (y*v) where
  left := zero_add (0:ℝ) ▸ h.left.mul g.left
  right := zero_add (0:ℝ) ▸ h.right.mul g.right
  error := by
    apply Price.sub_trans (b := y*u)
    · rw [← sub_mul]
      exact add_zero p ▸ h.error.mul g.left
    · rw [← mul_sub]
      exact zero_add p ▸ h.right.mul g.error

theorem sum {ι : Type} [Fintype ι] {f g : ι → K} (h : ∀ i, Approx p (f i) (g i)) :
    Approx p (∑ i, f i) (∑ i, g i) where
  left := Price.sum fun i _ => (h i).left
  right := Price.sum fun i _ => (h i).right
  error := by rw [← Finset.sum_sub_distrib]; exact Price.sum fun i _ => (h i).error

theorem discr {t t' : Velocity K} {w w' : Weights K}
    (ht : ∀ i j, Approx p (t i j) (t' i j)) (hw : ∀ i, Approx p (w i) (w' i)) (i j) :
    Approx p (discr t w i j) (discr t' w' i j) :=
  ((sum hw).mul (sum fun a => (hw a).mul ((ht a i).mul (ht a j)))).sub
    ((sum fun a => (hw a).mul (ht a i)).mul (sum fun a => (hw a).mul (ht a j)))

end Approx

end Moments

namespace Print
local notation "R" => algebraMap ℝ K

/-- Line vector. -/
def direction (v : K) (i : Fin 2) : K := if i = 0 then 1 else v

theorem yaw_rank (v : K) (M : Mat K) :
    yaw 0 v * M * (yaw 0 v)ᵀ =
      M 0 0 • Matrix.vecMulVec (direction v) (direction v) := by
  have e (i) : yaw 0 v i 1 = 0 := by simp [yaw]
  have f (i) : yaw 0 v i 0 = direction v i := by simp [yaw, direction]
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two, e, f, Matrix.vecMulVec_apply]
  ac_rfl

theorem yaw_discr (p : Family) (v : K) (w : Weights ℝ) :
    discr (p.velocities (yaw 0 v)) (wt R w) =
      R (p.discriminant w) • Matrix.vecMulVec (direction v) (direction v) := by
  rw [show p.velocities (yaw 0 v) =
    fun i => yaw 0 v *ᵥ vel R p.velocity i from rfl,
    discr_mul, discr_map, yaw_rank]
  have he : p.discriminant w = discr p.velocity w 0 0 := by
    rw [Family.discriminant, sq]; rfl
  rw [he]; rfl

theorem approx_vel {a : ℝ} (ha : 0 ≤ a) {ζ v : K} (p : Family)
    (hζ : Price a ζ) (hv : Price 0 v) (i j) :
    Approx a (p.velocities (yaw ζ v) i j) (p.velocities (yaw 0 v) i j) := by
  have he (k) : Approx a (yaw ζ v j k) (yaw 0 v j k) := by
    simp only [yaw, Matrix.of_apply]
    split_ifs
    · exact .refl .one
    · exact .refl .zero
    · exact .refl hv
    · exact ⟨hζ.mono ha, .zero, by rwa [sub_zero]⟩
  exact Approx.sum fun k => (he k).mul (.refl (.real _))

theorem approx_wt {a : ℝ} (ha : 0 ≤ a) {d : K} (p : Family)
    (hd : Price a d) (i) :
    Approx a (p.weights d i) (wt R p.wt i) := by
  have he : Price a (d * R (p.shim i)) := add_zero a ▸ hd.mul (.real _)
  exact ⟨(Price.real _).add (he.mono ha), .real _, by
    rw [Family.weights, wt, add_sub_cancel_left]; exact he⟩

theorem price_discr_error {a : ℝ} (ha : 0 ≤ a) {ζ v d : K} (p : Family)
    (hζ : Price a ζ) (hv : Price 0 v) (hd : Price a d) (c : Voice) :
    Price a (discr (p.velocities (yaw ζ v)) (counts (p.weights d) c) -
      R (p.discriminant (counts p.wt c)) • Matrix.vecMulVec (direction v) (direction v)) := by
  rw [← yaw_discr, ← counts_map]
  have hg (i) : Approx a (counts (p.weights d) c i) (counts (wt R p.wt) c i) :=
    (Approx.refl (.intCast _)).mul (approx_wt ha p hd i)
  exact fun i j => (Approx.discr (approx_vel ha p hζ hv) hg i j).error

theorem price_solver {a : ℝ} (p : Family) (S : Mat K) (h : Price a S) :
    Price (a+a) (p.solver S) := by
  intro i
  have ht : Price a Sᵀ := fun i j => h.entry _ _
  have hm : Price 0 ((p.solve i).map R) := fun _ _ => .real _
  have he := ht.matMul hm
  rw [add_zero] at he
  exact he.matMul h

theorem price_unyaw {a : ℝ} (ha : 0 ≤ a) {ζ v : K} (hζ : Low a ζ) (hv : Price 0 v) :
    Price (-a) (unyaw ζ v) := by
  intro i j
  simp only [unyaw, yaw, Matrix.of_apply]
  split_ifs
  · exact Price.one.mono (neg_nonpos.mpr ha)
  · exact Price.zero
  · exact add_zero (-a) ▸ (hζ.inv.mul hv).neg
  · exact hζ.inv

/-! ## Lane calibration -/

theorem txn_fine [Press] {k : Key} {ζ v d : K} {D : Mat K} {optic : Bool}
    (hζ : ExactPrice (k.w 100) ζ) (hv : Price 0 v) (hd : Price (k.w 160000) d)
    (hl : optic = true → Low (k.w 160000) d) (hD : Price (k.w 150) D) (hs : D.IsSymm)
    (pol : Pols) : (txnPaint ζ v d D optic pol).Fine k false := by
  let p := Press.family optic
  have hp : p.Proper optic := Press.proper optic
  have hb := hp.balance (yaw ζ v) d
  refine ⟨fun i => (approx_wt (k.pos _).le p hd i).left,
    fun i j => (approx_vel (k.pos _).le p hζ.price hv i j).left, ?_, hD, hs,
    fun _ => ⟨hb, hp.repairs (yaw_unyaw hζ.low.ne_zero _), ?_, ?_, ?_⟩, by simp⟩
  · refine (price_solver p _ (price_unyaw (k.pos _).le hζ.low hv)).mono ?_
    linarith only [k.gap 100 101 (by decide) (by decide), k.pos 100]
  · intro c hc hn
    change ExactPrice 0 (momentA (counts (p.weights d) c))
    rw [p.weights_long]
    apply (ExactPrice.real (hp.long hc hn)).add
    apply (hd.mul (.real _)).high
    rw [add_zero]; exact k.pos _
  · rintro c ⟨n, hne, hc⟩ ho
    change ExactPrice _ (momentA (counts (p.weights d) c))
    rw [long_congr hb.scalar (d := .half n) hc, long_half, hp.momentH d ho]
    have he := ExactPrice.real (show (n : ℝ) ≠ 0 by exact_mod_cast hne)
    rw [map_intCast] at he
    exact zero_add (k.w 160000) ▸ he.mul ⟨hd, hl ho⟩
  · intro c hc hn
    refine ⟨_, direction v, .mk (ExactPrice.real (hp.nonvertex hc hn)) ?_ rfl ?_⟩
    · intro i
      by_cases hi : i = 0
      · rw [direction, ite_eq_left hi]; exact Price.one
      · rwa [direction, ite_eq_right hi]
    · exact price_discr_error (k.pos _).le p (hζ.price.mono (k.mono (by decide))) hv
        (hd.mono (k.mono (by decide))) c

theorem price_iso (i : Fin 6) : Price 0 (iso i : Fin 2 → K) := by
  intro j
  unfold iso
  split <;> (try split_ifs) <;> first | exact Price.zero | exact Price.one | exact Price.ofNat 2

theorem solo_fine (k : Key) (i : Fin 6) : (soloPaint i).Fine k true where
  wt _ := Price.one
  t _ := price_iso i
  solve := Price.zero
  D := Price.zero
  symm := Matrix.isSymm_zero
  txn := by simp
  solo_ok _ := ⟨rfl, rfl, rfl, rfl⟩

theorem paint_fine [Press] {k : Key} {ζ q small : K} (hζ : ExactPrice (k.w 100) ζ)
    (hq : ExactPrice (k.w 160000) q) (hs : Price (k.w 150) small)
    {l n : ℕ} (p : Shape l n) :
    (paint ζ q small p).Fine k p.isSolo := by
  cases p with
  | solo i => exact solo_fine k i
  | phys d pol =>
    rw [paint]
    refine txn_fine hζ Price.zero Price.zero (by simp) ?_ ?_ pol
    · intro i j
      simp only [offset, Matrix.of_apply]
      split_ifs <;> first | exact hs | exact Price.zero
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
  | optic line node pol =>
    rw [paint]
    have he := hq.mul (ExactPrice.real (show (node.val : ℝ) + 1 ≠ 0 from
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos).ne'))
    rw [map_add, map_natCast, map_one, add_zero] at he
    exact txn_fine hζ (Price.natCast _) he.price (fun _ => he.low) Price.zero
      Matrix.isSymm_zero pol

end Print

theorem Setting.inv {w : ℝ} {x : K} (h : Setting w x) : Setting (-w) x⁻¹ :=
  ⟨h.toExactPrice.inv, inv_pos.mpr h.pos⟩

namespace Print

theorem dials_fine {k : Key} {knobs : ℕ → K} (h : ∀ i, Setting (k.w i) (knobs i)) :
    (dials knobs).Fine k :=
  ⟨h _, (h _).inv, h _, (h _).inv, fun _ => (h _).inv, (h _).inv, h _, h _,
    (h _).inv, h _, h _⟩

theorem build_fine [Request] [Design] [Forecast] [Press] (m : Menu)
    {k : Key} {knobs : ℕ → K} (h : ∀ i, Setting (k.w i) (knobs i)) :
    (build m knobs).Fine k where
  dials := dials_fine h
  paint l := paint_fine (h _).toExactPrice (h _).toExactPrice (h _).price (shape m l)
  tests := m.pos (by decide +kernel)

/-! ## Rendering -/

theorem reads_iso (i : Fin 6) : Reads (iso i : Fin 2 → K) (iso i) := by
  apply reads_pi_iff.mpr; intro j
  have z : Reads (0 : K) 0 := .zero
  have o : Reads (1 : K) 1 := .one
  have t : Reads (2 : K) 2 := .ofNat 2
  fin_cases i <;> fin_cases j <;> first | exact z | exact o | exact t

theorem solo_renders (i : Fin 6) : (soloPaint i).Renders (soloPaint i) where
  t := fun _ => reads_iso i
  wt := fun _ => .one
  solve := .zero
  D := .zero
  optic := .bool _
  pol := Ev.of_forall (fun [_] => rfl)

variable {ζ v d : K} {z vr dr : Hy ℝ}

theorem reads_yaw (hζ : Reads ζ z) (hv : Reads v vr) : Reads (yaw ζ v) (yaw z vr) := by
  apply reads_matrix_iff.mpr; intro i j
  simp only [yaw, Matrix.of_apply]
  split_ifs
  · exact Reads.one
  · exact Reads.zero
  · exact hv
  · exact hζ

theorem reads_velocities (p : Family) {T : Mat K} {t : Hy (Mat ℝ)} (h : Reads T t) :
    Reads (p.velocities T) (p.velocities t) := by
  apply reads_pi_iff.mpr; intro i
  simp only [Family.velocities, Algebra.algebraMap_self_apply]
  exact h.mulVec (fun _ => .real _)

theorem reads_weights (p : Family) (h : Reads d dr) : Reads (p.weights d) (p.weights dr) := by
  apply reads_pi_iff.mpr; intro i
  simp only [Family.weights, Algebra.algebraMap_self_apply]
  exact (Reads.real _).add (h.mul (.real _))

theorem reads_solver (p : Family) {S : Mat K} {s : Hy (Mat ℝ)} (h : Reads S s) :
    Reads (p.solver S) (p.solver s) := by
  have hT : Reads Sᵀ sᵀ := fun _ _ => h _ _
  apply reads_pi_iff.mpr; intro i
  simp only [Family.solver]
  refine (hT.matMul ?_).matMul h
  apply reads_matrix_iff.mpr; intro j k
  simp only [Matrix.map_apply, Algebra.algebraMap_self_apply]
  exact Reads.real _

theorem txn_renders [Press] {D : Mat K} {Dr : Hy (Mat ℝ)}
    (hζ : Reads ζ z) (hv : Reads v vr) (hd : Reads d dr) (hD : Reads D Dr)
    (hne : ζ ≠ 0) (optic : Bool) (pol : Pols) :
    (txnPaint ζ v d D optic pol).Renders (txnPaint z vr dr Dr optic pol) where
  t := reads_velocities _ (reads_yaw hζ hv)
  wt := reads_weights _ hd
  solve := reads_solver _ (reads_yaw (hζ.inv hne) ((hζ.inv hne).mul hv).neg)
  D := hD
  optic := .bool _
  pol := Ev.of_forall (fun [_] => rfl)

theorem paint_renders [Press] {q small : K} {qr sr : Hy ℝ}
    (hζ : Reads ζ z) (hq : Reads q qr) (hs : Reads small sr) (hne : ζ ≠ 0)
    {l n : ℕ} (p : Shape l n) :
    (paint ζ q small p).Renders (paint z qr sr p) := by
  cases p with
  | solo i => exact solo_renders i
  | phys i pol =>
    simp only [paint]
    refine txn_renders hζ .zero .zero ?_ hne false pol
    apply reads_matrix_iff.mpr; intro a b
    simp only [offset, Matrix.of_apply]
    split_ifs <;> first | exact hs | exact Reads.zero
  | optic line node pol =>
    simp only [paint]
    exact txn_renders hζ (.natCast _) (hq.mul ((Reads.natCast _).add .one)) .zero hne true pol

variable {knobs : ℕ → K} {kr : Hy (ℕ → ℝ)}

theorem dials_renders (h : ∀ i, Reads (knobs i) (kr i)) (hne : ∀ i, knobs i ≠ 0) :
    (dials knobs).Renders (dials kr) :=
  ⟨h _, (h _).inv (hne _), h _, (h _).inv (hne _), fun _ => (h _).inv (hne _),
    (h _).inv (hne _), h _, h _, (h _).inv (hne _), h _, h _⟩

theorem build_renders [Request] [Design] [Forecast] [Press] (m : Menu)
    (h : ∀ i, Reads (knobs i) (kr i)) (hne : ∀ i, knobs i ≠ 0) :
    (build m knobs).Renders (build m kr) where
  dials := dials_renders h hne
  paint l := paint_renders (h _) (h _) (h _) (hne _) (shape m l)
  tests := Ev.of_forall (fun [_] => rfl)

end Print

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
