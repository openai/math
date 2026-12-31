module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Observer.Band
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Observer.Wall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSLinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Rotations of fields; angular estimates and the low-band tests

Pass to matrix-valued fields on spacetime. Our filter averages the
rotated fields against a polynomial kernel. We also give the angular
derivative estimate in scaled Cartesian terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Observer

set_option autoImplicit false

@[expose] public section

noncomputable section
section
open ZoomCalc hiding wide
open AxK Ext SS Kiosk
open scoped Matrix FastAdd

open Matrix
open KS3 (rotate)

variable [Zoom]

/-- Rotate spacetime. -/
def R (q : KS3) : KMat 4 4 :=
  Matrix.of (Fin.cons (ktx 1 0) (fun i => ktx 0 (rotate q i)))

theorem dot_ktx (t s : K) (u v : KV 3) :
    ktx t u ⬝ᵥ ktx s v = t*s + u ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_succ (n := 3), ktx_zero, ktx_succ]

theorem dot_components (u v : KV 4) :
    u ⬝ᵥ v = u 0 * v 0 + ksp u ⬝ᵥ ksp v := by
  rw [← dot_ktx, ktx_ksp, ktx_ksp]

theorem R_band (i j) : Band 1 (fun q => R q i j) := by
  cases i using Fin.cases with
  | zero => exact Band.const (ktx 1 (0:KV 3) j)
  | succ i =>
    cases j using Fin.cases with
    | zero => exact Band.const 0
    | succ j => exact Band.entry i j

theorem R_lifts : Lifts R := .matrix fun i j => (R_band i j).lifts

theorem R_vec (q : KS3) (x : KV 4) :
    R q *ᵥ x = ktx (x 0) (rotate q *ᵥ ksp x) := by
  ext i
  cases i using Fin.cases with
  | zero =>
    change ktx 1 0 ⬝ᵥ x = x 0
    rw [dot_components, ktx_zero, ksp_ktx, zero_dotProduct, one_mul, add_zero]
  | succ i =>
    change ktx 0 (rotate q i) ⬝ᵥ x = rotate q i ⬝ᵥ ksp x
    rw [dot_components, ktx_zero, ksp_ktx, zero_mul, zero_add]

theorem R_ktx (q : KS3) (t) (v) : R q *ᵥ ktx t v = ktx t (rotate q *ᵥ v) := by
  rw [R_vec, ktx_zero, ksp_ktx]

theorem R_dot (q : KS3) (x y : KV 4) : (R q *ᵥ x) ⬝ᵥ (R q *ᵥ y) = x ⬝ᵥ y := by
  rw [R_vec, R_vec, dot_ktx, KS3.rotate_dot, ← dot_components]

theorem R_time (q : KS3) (x : KV 4) : (R q *ᵥ x) 0 = x 0 := by rw [R_vec, ktx_zero]

theorem R_rad (q : KS3) (x : KV 4) : srad (R q *ᵥ x) = srad x := by
  rw [srad, R_vec, ksp_ktx, KS3.rotate_dot]
  rfl

theorem R_dr (q : KS3) (x : KV 4) : dr (R q *ᵥ x) = R q *ᵥ dr x := by
  rw [dr, R_rad, R_vec, ksp_ktx, dr, R_ktx, mulVec_smul]

theorem R_parity (q : KS3) (x : KV 4) :
    R q *ᵥ parity x = parity (R q *ᵥ x) := by
  rw [parity, R_ktx, parity, R_vec, mulVec_neg, ktx_zero, ksp_ktx]

theorem R_spatial [AxK.Theory] (q : KS3) : R q * spatial = spatial * R q :=
  ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, spatial_ktx, spatial_ktx, R_ktx, R_vec, ksp_ktx]

theorem R_scale [AxK.Theory] (q : KS3) : R q * scaleJ = scaleJ * R q := by
  rw [scaleJ, mul_smul_comm, smul_mul_assoc, R_spatial]

theorem R_place [AxK.Theory] (q : KS3) (t n r) :
    R q *ᵥ place t n r = place t (turn q n) r := by
  rw [place_eq, place_eq, R_ktx, mulVec_smul]
  rfl

theorem R_face (q : KS3) (t n) : R q *ᵥ Kin.face t n = Kin.face t (turn q n) := by
  rw [Kin.face, R_ktx, mulVec_smul]; rfl

theorem R_needle (q : KS3) (n) : R q *ᵥ needle n = needle (turn q n) :=
  R_ktx ..

@[simp] theorem R_one : R 1 = 1 :=
  ext_of_mulVec_single fun i => by rw [R_vec, rotate_one, one_mulVec, one_mulVec, ktx_ksp]

theorem R_mul (p q : KS3) : R (p*q) = R p * R q :=
  ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, R_vec (p*q), R_vec q, R_ktx, rotate_mul, mulVec_mulVec]

theorem R_inv (q : KS3) : R q⁻¹ = (R q)ᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · rfl
  · rfl
  · rename_i i j
    exact congrArg (fun M => M i j) (rotate_inv q)

@[simp] theorem R_trans_mul (q : KS3) : (R q)ᵀ * R q = 1 := by
  rw [← R_inv, ← R_mul, inv_mul_cancel, R_one]

@[simp] theorem R_mul_trans (q : KS3) : R q * (R q)ᵀ = 1 := by
  rw [← R_inv, ← R_mul, mul_inv_cancel, R_one]

theorem R_limited (q : KS3) : Limited (R q) := by
  refine limited_matrix_iff.mpr fun i j => ?_
  have e : R q i ⬝ᵥ R q i = 1 :=
    (congrArg (fun M => M i i) (R_mul_trans q)).trans (one_apply_eq _)
  exact limited_pi_iff.mp (limited_unit e) j

theorem R_price (q : KS3) : Price 0 (R q) := (R_limited q).price

variable {w : ℝ} {x : KV 4}

theorem R_ext (q : KS3) (hx : x ∈ extAF w) : R q *ᵥ x ∈ extAF w := by
  change srad _ ∈ seat w
  rw [R_rad]
  exact hx

/-- Tensor rotation. -/
def spin (q : KS3) (h : Ten) : Ten :=
  fun x => (R q)ᵀ * h (R q *ᵥ x) * R q

def carry (q : KS3) (X : Vec) : Vec :=
  fun x => (R q)ᵀ *ᵥ X (R q *ᵥ x)

theorem spin_schwarz [AxK.Theory] (q : KS3) (hx : Beyond x) :
    spin q schwarzPilot.g x = schwarzPilot.g x := by
  have he (v) : schwarzPilot.g (R q *ᵥ x) *ᵥ (R q *ᵥ v) =
      R q *ᵥ (schwarzPilot.g x *ᵥ v) := by
    have hy : Beyond (R q *ᵥ x) := R_ext _ hx
    rw [hy.schwarz_loom, hx.schwarz_loom, loom_vec, loom_vec, R_dr]
    have hdt : R q *ᵥ dt = dt := by
      rw [show dt = ktx 1 0 by ext i; cases i using Fin.cases <;> simp [dt_eq], R_ktx, mulVec_zero]
    simp only [lapse, R_rad, R_time, R_dot, mulVec_add, mulVec_smul, hdt]
  refine ext_of_mulVec_single fun i => ?_
  rw [spin, ← mulVec_mulVec, ← mulVec_mulVec, he, mulVec_mulVec, R_trans_mul, one_mulVec]

/-- Rotation filter on a matrix-valued orbit. -/
def shake (k : KS3 → K) (F : KS3 → KMat 4 4) :=
  ∫ᶻ q, k q • ((R q)ᵀ * F q * R q) ∂kArea3

def tooth (k : KS3 → K) (i j a b : Fin 4) (q : KS3) :=
  k q * R q a i * R q b j

theorem shake_entry (k F i j) :
    shake k F i j =
      ∑ b, ∑ a, ∫ᶻ q, tooth k i j a b q * F q a b ∂kArea3 := by
  change entryLinearMap K K i j (shake k F) = _
  unfold shake
  rw [map_integralZ]
  simp only [entryLinearMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply,
    Finset.sum_mul, Finset.mul_sum, integralZ_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    congrArg (integralZ _) (funext fun q => ?_)
  unfold tooth
  ring

def sieve (k : KS3 → K) (h : Ten) : Ten := fun x =>
  ∫ᶻ q, k q • spin q h x ∂kArea3

def sift (k : KS3 → K) (X : Vec) : Vec := fun x =>
  ∫ᶻ q, k q • carry q X x ∂kArea3

variable {d : ℕ} {k : KS3 → K} {h : Ten}

theorem Band.tooth (hk : Band d k) (i j a b) : Band (d+2) (tooth k i j a b) :=
  (hk.mul (R_band a i)).mul (R_band b j)

theorem Comb.tooth_price (hk : Comb d k) (i j a b q) :
    Price 0 (tooth k i j a b q) :=
  (((hk.price q).mul ((R_price q).entry a i)).mul ((R_price q).entry b j)).mono (by simp)

/-- A scalar field in a low angular band. -/
def Orbit (w : ℝ) (d : ℕ) (f : KV 4 → K) : Prop :=
  ∀ x ∈ extAF w, Band d (fun q => f (R q *ᵥ x))

def TOrbit (w : ℝ) (d : ℕ) (h : Ten) : Prop :=
  ∀ i j, Orbit w d (fun x => h x i j)

theorem sieve_low [KAreaSym] (hk : Band d k) (hh : LiftsOn h (extAF w)) :
    TOrbit w (d+2) (sieve k h) := by
  intro i j x hx
  change Band _ (fun p => shake k (fun q => h (R q *ᵥ R p *ᵥ x)) i j)
  simp only [shake_entry, mulVec_mulVec, ← R_mul]
  have hl : Lifts (fun q => h (R q *ᵥ x)) :=
    hh.comp (R_lifts.mulVec (.const x)) (fun q _ => R_ext q hx)
  exact Band.sum fun b _ => Band.sum fun a _ =>
    (hk.tooth i j a b).filter (g := fun q => h (R q *ᵥ x) a b) (hl.entry a b)

theorem Comb.retain (hk : Comb (d+2) k)
    (hh : ∀ i j, Band d (fun q => h (R q *ᵥ x) i j)) :
    sieve k h x = h x := by
  ext i j
  have hb : Band (d+2) (fun q => spin q h x i j) := by
    simp only [spin, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [show d+2 = 1+d+1 by omega]
    exact Band.sum fun b _ => Band.sum fun a _ =>
      ((R_band a i).mul (hh a b)).mul (R_band b j)
  change entryLinearMap K K i j (sieve k h x) = _
  unfold sieve
  rw [map_integralZ]
  exact (hk.reproduce _ hb).trans (by simp [spin])

def orbitMap (q : KS3) : KV 4 →ₗ[K] KV 4 := (R q).mulVecLin

theorem R_hol (q : KS3) (x) : HolAt (fun x => R q *ᵥ x) x :=
  HolAt.id.linear (orbitMap q)

theorem R_dif [ArcTheory] (q : KS3) (x v) :
    difZ (fun x => R q *ᵥ x) x v = R q *ᵥ v :=
  (HolAt.id.difZ_linear (orbitMap q) v).trans (congrArg (orbitMap q) (difZ_id x v))

section

variable [AFTheory] [ArcTheory] {f : KV 4 → K}

theorem Orbit.dif (hw : 0 ≤ w) (hf : Orbit w d f)
    (ha : ∀ x ∈ extAF w, HolAt f x) (v : KV 4) :
    Orbit w (d+1) (fun x => difZ f x v) := by
  intro x hx
  let hq (q) := ha _ (R_ext q hx)
  have hb (u : KV 4) : Band d (fun q => difZ f (R q *ᵥ x) (R q *ᵥ u)) := by
    have h := Band.dif (F := fun q x => f (R q *ᵥ x))
      (Filter.eventually_of_mem (extAF_mem hw hx) hf)
      (fun q => HolAt.comp (f := fun x => R q *ᵥ x) (hq q) (R_hol q x)) u
    refine h.congr fun q => ?_
    rw [(hq q).difZ_comp (f := fun x => R q *ᵥ x) (R_hol q x), R_dif]
  let a := fun q => (R q)ᵀ *ᵥ v
  have ba (i) : Band 1 (fun q => a q i) :=
    Band.sum (s := Finset.univ) fun j _ => (R_band j i).mul_const (v j)
  have e (q) : v = ∑ i : Fin 4, a q i • (R q *ᵥ Pi.single i 1) := by
    calc
      _ = orbitMap q (a q) := by
        change v = R q *ᵥ (R q)ᵀ *ᵥ v
        rw [mulVec_mulVec, R_mul_trans, one_mulVec]
      _ = _ := by
        nth_rw 1 [← Finset.univ_sum_single (a q)]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ =>
          (congrArg (orbitMap q) (show Pi.single i (a q i) = a q i • Pi.single i (1:K)
            by simp [← Pi.single_smul])).trans (map_smul _ _ _)
  rw [Nat.add_comm]
  refine (Band.sum (s := Finset.univ) fun i _ => (ba i).mul (hb (Pi.single i 1))).congr (fun q => ?_)
  beta_reduce
  conv => rhs; rw [e q, (hq q).difZ_dir_sum]
  simp only [(hq q).difZ_dir_smul, smul_eq_mul]

variable [AxK.Theory]

theorem Orbit.bound_tangent (hw : 0 ≤ w) (hf : Orbit w d f)
    (hx : x ∈ extAF w) (ha : HolAt f x)
    (ht : difZ f x dt = 0)
    (c : K) (hp : ∀ q, Limited (c * f (R q *ᵥ x)))
    (v : KV 4) (hv : dr x ⬝ᵥ v = 0) (hl : Limited v) :
    Limited (c * srad x * difZ f x v) := by
  obtain ⟨n, hn, he⟩ := as_place hw hx
  let L : KV 3 →ₗ[K] KV 4 :=
    { toFun := ktx 0
      map_add' := fun u v => by rw [← ktx_add, add_zero]
      map_smul' := fun a v => by simp only [RingHom.id_apply, ← ktx_smul, mul_zero] }
  let z := fun u => (x 0) • dt + srad x • L u
  have en : z n.val = x := he
  have eq (q) : z (rotate q *ᵥ n.val) = R q *ᵥ x :=
    calc _ = place (x 0) (turn q n) (srad x) := rfl
         _ = _ := by rw [← R_place, he]
  have hl3 : Limited (ksp v) := limited_pi_iff.mpr fun i => limited_pi_iff.mp hl i.succ
  rw [dot_components, dr_zero, zero_mul, zero_add, ← hn, needle, ksp_ktx] at hv
  have hL := HolAt.id.linear (x := n.val) L
  have hz : HolAt z n.val := .add (.const _) (.smul (.const _) hL)
  have ha' : HolAt f (z n.val) := by rw [en]; exact ha
  have dz : difZ z n.val (ksp v) = srad x • (v - v 0 • dt) := by
    unfold z
    rw [(HolAt.const _).difZ_add (.smul (.const _) hL), hL.difZ_const_smul,
      HolAt.id.difZ_linear, difZ_id, difZ_const, zero_add, ← spatial_vec, spatial_ktx]
    rfl
  have hd := angular_bound (d := d) ((HolAt.const c).smul (ha'.comp hz))
    (by simpa only [eq, smul_eq_mul] using (hf x hx).const_mul c) (fun q => by
      simpa only [eq, smul_eq_mul] using hp q) hv hl3
  rw [(ha'.comp hz).difZ_const_smul, ha'.difZ_comp hz, en, dz,
      ha.difZ_dir_smul, ha.difZ_dir_sub, ha.difZ_dir_smul, ht] at hd
  simpa [mul_assoc] using hd

end

/-! ### Tests -/

/-- The test property we need: weak data on the wall imply pointwise
smallness of the filtered data. -/
def Sees (J : Tests) (d : ℕ) : Prop :=
  ∀ {F : Fin 2 → KS2 → KMat 4 4} {r : ℝ} {k},
    Weak J r F →
    (∀ i n, (F i n).IsSymm) →
    (∀ i n, F i (-n) = parityM * F i n * parityM) →
    Comb d k →
    ∀ i n, Price r (shake k (fun q => F i (turn q n)))

section
variable {A B : KMat 4 4} {φ : KS2 → K}

def swap (A : KMat 4 4) := parityM * A * parityM

def spike (i j : Fin 4) : KMat 4 4 := single i j 1 + single j i 1

def probe (i j) (φ : KS2 → K) (n : KS2) :=
  φ n • spike i j + φ (-n) • swap (spike i j)

theorem spike_symm (i j) : (spike i j).IsSymm := by
  rw [spike, Matrix.IsSymm, transpose_add, transpose_single, transpose_single, add_comm]

theorem spike_price (i j) : Price 0 (spike i j) := by
  have h (i j : Fin 4) : Price 0 (single i j (1:K)) := by
    intro a b; rw [single_apply]; split
    · exact .one
    · exact .zero
  exact (h i j).add (h j i)

def sign (i : Fin 4) : K := if i.val = 0 then -1 else 1

theorem swap_entry (A) (a b) : swap A a b = sign a * A a b * sign b := by
  simp [swap, parityM, keta, sign]

  split <;> simp

theorem swap_adjoint (A B) : EE.pair (swap A) B = EE.pair A (swap B) := by
  simp only [EE.pair, swap_entry]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem swap_symm (h : A.IsSymm) : (swap A).IsSymm := by
  ext i j
  rw [transpose_apply, swap_entry, swap_entry, h.apply]
  ring

theorem swap_price (h : Price 0 A) : Price 0 (swap A) := by
  have hs (i) : Price 0 (sign i) := by unfold sign; split; exact Price.one.neg; exact .one
  intro i j
  rw [swap_entry]
  exact (((hs i).mul (h.entry i j)).mul (hs j)).mono (by simp)

theorem swap_swap (A) : swap (swap A) = A := by
  ext i j
  rw [swap_entry, swap_entry]
  unfold sign; split <;> split <;> ring

theorem opp_opp (n : KS2) : - -n = n := Subtype.ext (neg_neg _)

theorem Rolled.opp (h : Rolled d φ) : Rolled d (fun n => φ (-n)) where
  lifts := h.lifts.comp (f := fun n => -n)
    ⟨fun x => -x, fun _ _ _ h => h.ksph_neg⟩ (Set.mapsTo_univ ..)
  orbit n := by simp only [← turn_neg]; exact h.orbit _

theorem probe_ok [ArcTheory] (i j) (h : Rolled d φ) (hp : ∀ n, Price 0 (φ n)) :
    GoodTest (probe i j φ) where
  reg := (h.regular.smul (.const _)).add (h.opp.regular.smul (.const _))
  price n := ((hp n).smul (spike_price i j) |>.mono (by simp)).add
    (((hp _).smul (swap_price (spike_price i j))).mono (by simp))
  symm _ := ((spike_symm i j).smul _).add ((swap_symm (spike_symm i j)).smul _)
  parity n := by
    rw [probe, probe, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, opp_opp, add_comm]
    change _ = _ • swap _ + _ • swap (swap _)
    rw [swap_swap]

theorem pair_add_left (A B C : KMat 4 4) : EE.pair (A+B) C = EE.pair A C + EE.pair B C := by
  simp [EE.pair, add_mul, Finset.sum_add_distrib]

theorem pair_smul_left (A B : KMat 4 4) (c : K) : EE.pair (c • A) B = c * EE.pair A B := by
  simp [EE.pair, mul_assoc, Finset.mul_sum]

theorem pair_spike (i j) (h : A.IsSymm) : EE.pair (spike i j) A = 2 * A i j := by
  rw [spike, pair_add_left, two_mul]
  simp [EE.pair, single_apply, ite_and, ite_mul]
  exact h.apply i j

variable [KAreaSym]

theorem probe_moment {D : KS2 → KMat 4 4} (hl : Lifts D)
    (hs : ∀ n, (D n).IsSymm) (he : ∀ n, D (-n) = swap (D n)) (hv : Lifts φ) (i j) :
    (∫ᶻ n, EE.pair (probe i j φ n) (D n) ∂kArea2) = 4 * moment φ (fun n => D n i j) := by
  have e (n) : EE.pair (probe i j φ n) (D n) =
      2 * (φ n * D n i j + φ (-n) * D (-n) i j) := by
    rw [probe, pair_add_left, pair_smul_left, pair_smul_left, swap_adjoint, ← he,
      pair_spike i j (hs n), pair_spike i j (hs _)]
    ring
  simp only [e, integralZ_const_mul, integralZ_add, moment]
  have h := kArea_neg (hv.mul (hl.entry i j))
  beta_reduce at h
  rw [h]
  ring

variable [KAreaDetect] [KAreaRender] [ArcTheory] [GenericTheory]

theorem tests (d : ℕ) : ∃ J : Tests, Sees J d := by
  obtain ⟨P⟩ := Songs.exists_songs (rolled (d+2)) (fun _ => Rolled.lifts)
  let I := Fin P.size × Fin 4 × Fin 4
  let e := Fintype.equivFin I
  let b := fun i => show Rolled (d+2) _ from P.mem i
  let t := fun x : I => probe x.2.1 x.2.2 (P.b x.1)
  let J : Tests := {
    n := Fintype.card I
    test := fun i => t (e.symm i)
    ok := fun _ => probe_ok _ _ (b _) (P.rolled_price _) }
  refine ⟨J, ?_⟩
  intro F r k hw hs he hk i n
  have hd (a b' j) : Price r (moment (P.b j) (fun n => F i n a b')) := by
    have h := hw.price i (e (j, a, b'))
    change Price r (∫ᶻ n, EE.pair (t (e.symm (e (j, a, b'))) n) (F i n) ∂kArea2) at h
    rw [e.symm_apply_apply] at h
    have hc : Price r (4 * moment (P.b j) (fun n => F i n a b')) :=
      probe_moment (hw.lifts i) (hs i) (he i) (b j).lifts a b' ▸ h
    zprice [hc]
  intro s t
  rw [shake_entry]
  exact .sum fun b' _ => .sum fun a _ =>
    filtered_price P (hk.band.tooth s t a b') (hk.tooth_price s t a b')
      ((hw.lifts i).entry a b') (hd a b') n

end

/-! ### Performance of the filter -/

variable {X : Vec} {e b : ℝ} {l : ℤ}

def spinK (k : KS3 → K) (h : Ten) (q : KS3) : Ten := k q • spin q h
def carryK (k : KS3 → K) (X : Vec) (q : KS3) : Vec := k q • carry q X

def cloud (w : ℝ) : Set (KS3 × KV 4) := kArea3.set ×ˢ extAF w

theorem lifts_R_fst : LiftsOn (fun z => R z.1) (cloud w) :=
  R_lifts.comp LiftsOn.id.fst (Set.mapsTo_univ ..)

theorem lifts_Rt_fst : LiftsOn (fun z => (R z.1)ᵀ) (cloud w) :=
  .matrix fun i j => lifts_R_fst.entry j i

theorem lifts_spin (hk : Lifts k) (hh : LiftsOn h (extAF w)) :
    LiftsOn (Function.uncurry (spinK k h)) (cloud w) :=
  (hk.comp LiftsOn.id.fst (Set.mapsTo_univ ..)).smul ((lifts_Rt_fst.mul <|
    hh.comp (lifts_R_fst.mulVec LiftsOn.id.snd) (fun _ hx => R_ext _ hx.2)).mul lifts_R_fst)

theorem lifts_carry (hk : Lifts k) (hh : LiftsOn X (extAF w)) :
    LiftsOn (Function.uncurry (carryK k X)) (cloud w) :=
  (hk.comp LiftsOn.id.fst (Set.mapsTo_univ ..)).smul (lifts_Rt_fst.mulVec <|
    hh.comp (lifts_R_fst.mulVec LiftsOn.id.snd) (fun _ hx => R_ext _ hx.2))

theorem Rt_price (q) : Price 0 (R q)ᵀ := fun i j => (R_price q).entry j i

section
variable [AFTheory]

theorem Comb.spin_bound (hk : Comb d k) (hh : BoundAF w 0 b e h) (q) :
    BoundAF w 0 b e (spinK k h q) :=
  .of_val fun _ hx _ hr =>
    let hv := hh.val (R_ext q hx) (by rw [R_rad]; exact hr)
    ((hk.price q).smul (((Rt_price q).mul hv).mul (R_price q))).mono (by simp)

theorem Comb.carry_bound (hk : Comb d k) (hh : BoundAF w 0 b e X) (q) :
    BoundAF w 0 b e (carryK k X q) :=
  .of_val fun _ hx _ hr =>
    let hv := hh.val (R_ext q hx) (by rw [R_rad]; exact hr)
    ((hk.price q).smul ((Rt_price q).mulVec hv)).mono (by simp)

variable [KAreaRender] [GenericTheory]

theorem average_bound {E S : Type} [AddCommGroup E] [AddCommGroup S] [Module K E]
    [Prices E] [Arcs E] [Cart E] [Reps E S] [Module ℝ S] [RepsCart E S]
    {F : KS3 → KV 4 → E}
    (hl : LiftsOn (Function.uncurry F) (cloud w))
    (hp : ∀ q, BoundAF w 0 b e (F q)) :
    BoundAF w 0 b e (fun x => ∫ᶻ q, F q x ∂kArea3) :=
  .of_val fun x hx _ hr =>
    price_area (hl.comp (f := fun q => (q, x)) (.pair .id (.const x))
      (fun _ _ => ⟨by simp [kArea3, kArea_set], hx⟩))
      (fun q => (hp q).val hx hr)

theorem Comb.sieve_bound (hk : Comb d k) (hl : LiftsOn h (extAF w)) (hh : BoundAF w 0 b e h) :
    BoundAF w 0 b e (sieve k h) :=
  average_bound (lifts_spin hk.band.lifts hl) (hk.spin_bound hh)

end

theorem R_commute [AxK.Theory] (q : KS3) : parityM * R q = R q * parityM :=
  ext_of_mulVec_single fun _ => by simp only [← mulVec_mulVec, parityM_mulVec, R_parity]

theorem spin_symm (q) (hh : (h (R q *ᵥ x)).IsSymm) : (spinK k h q x).IsSymm := by
  rw [spinK, Pi.smul_apply]
  refine Matrix.IsSymm.smul ?_ _
  rw [spin, Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hh.eq, Matrix.mul_assoc]

theorem spin_even [AxK.Theory] (q) (hh : EvenAt h (R q *ᵥ x)) : EvenAt (spinK k h q) x := by
  simp only [EvenAt, spinK, Pi.smul_apply, spin, R_parity]
  rw [hh, mul_smul_comm, smul_mul_assoc, ← R_inv]
  simp only [Matrix.mul_assoc, R_commute]
  simp only [← Matrix.mul_assoc, R_commute]

theorem carry_even [AxK.Theory] (q) (hh : X (parity (R q *ᵥ x)) = parity (X (R q *ᵥ x))) :
    carryK k X q (parity x) = parity (carryK k X q x) := by
  simp only [carryK, Pi.smul_apply, carry, R_parity, hh, ← R_inv, parity_smul]

theorem spin_normal (N : Normal w h) (q) : Normal w (spinK k h q) := by
  intro x hx
  simp only [spinK, Pi.smul_apply, spin]
  rw [smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← R_dr, N _ (R_ext q hx), mulVec_zero, smul_zero]

theorem sieve_normal (N : Normal w h) : Normal w (sieve k h) := by
  intro x hx
  let l := (Matrix.mulVecBilin (m := Fin 4) K K).flip (dr x)
  change l (∫ᶻ q, spinK k h q x ∂kArea3) = 0
  rw [map_integralZ, show (fun q => l (spinK k h q x)) = (fun _ => 0)
    from funext fun q => spin_normal N q x hx, integralZ_zero]

theorem rotate_orth (q) : (rotate q)ᵀ * rotate q = 1 := by
  rw [← rotate_inv, ← rotate_mul, inv_mul_cancel, rotate_one]

variable [Tip.EarTheory]

theorem spin_ear (hw : 0 ≤ w) (hh : Ear w w 1 l h) (q) : Ear w w 1 l (spinK k h q) := by
  have hh' := hh.comp_action (tuned hw) (rotate_orth q)
  unfold spinK
  apply hh'.linear (LinearMap.mulLeftRight K ((R q)ᵀ, R q)) |>.const_smul (k q) |>.congr (tuned hw)
  intro x _
  rw [Pi.smul_apply, spin, R_vec]; rfl

theorem carry_ear (hw : 0 ≤ w) (hh : Ear w w 1 l X) (q) : Ear w w 1 l (carryK k X q) := by
  have hh' := hh.comp_action (tuned hw) (rotate_orth q)
  unfold carryK
  apply hh'.linear (R q)ᵀ.mulVecLin |>.const_smul (k q) |>.congr (tuned hw)
  intro x _
  rw [Pi.smul_apply, carry, R_vec]; rfl

variable [AFTheory] [KAreaRender] [GenericTheory]

theorem Mark.sieve (H : Mark w l e h) (hk : Comb d k) :
    Mark w l e (sieve k h) where
  width := H.width
  ear := Ear.integral (μ := kArea3) (tuned H.width) (fun _ _ => spin_ear H.width H.ear _)
    (lifts_spin hk.band.lifts H.ear.reg.lifts) (fun _ _ => hk.spin_bound H.bound _)
  bound := hk.sieve_bound H.ear.reg.lifts H.bound

variable [AxK.Theory]

theorem Form.sieve (H : Form w l e h) (hk : Comb d k) :
    Form w l e (sieve k h) where
  toMark := H.toMark.sieve hk
  symm x hx := by
    let t := (transposeLinearEquiv (Fin 4) (Fin 4) K K).toLinearMap
    change t (∫ᶻ q, spinK k h q x ∂kArea3) = _
    rw [map_integralZ]
    exact congrArg (integralZ kArea3) (funext fun q => spin_symm q (H.symm _ (R_ext q hx)))
  even x hx := by
    change _ = (LinearMap.mulLeftRight K (parityM, parityM))
      (∫ᶻ q, spinK k h q x ∂kArea3)
    rw [map_integralZ]
    exact congrArg (integralZ kArea3) (funext fun q => spin_even q (H.even _ (R_ext q hx)))

theorem Spar.sift (H : Spar w l e X) (hk : Comb d k) :
    Spar w l e (sift k X) where
  width := H.width
  ear := Ear.integral (μ := kArea3) (tuned H.width) (fun _ _ => carry_ear H.width H.ear _)
    (lifts_carry hk.band.lifts H.ear.reg.lifts) (fun _ _ => hk.carry_bound H.bound _)
  bound := average_bound (lifts_carry hk.band.lifts H.ear.reg.lifts) (hk.carry_bound H.bound)
  even x hx := by
    rw [← parityM_mulVec (Observer.sift _ _ x)]
    change _ = parityM.mulVecLin (∫ᶻ q, carryK k X q x ∂kArea3)
    rw [map_integralZ]
    exact congrArg (integralZ kArea3) (funext fun q =>
      (carry_even q (H.even _ (R_ext q hx))).trans (parityM_mulVec _).symm)
  screen t n := by
    simp only [Observer.sift, carry, R_face, H.screen, mulVec_zero, smul_zero, integralZ_zero]

end

/-!
# Rotation averaging of the field equations
-/

open ZoomCalc hiding wide
open AxK Ext SS Kiosk
open scoped Matrix FastAdd

open Matrix

variable [Zoom] {w : ℝ} {x : KV 4} {h : Ten} {X : Vec} {k : KS3 → K}

/-- A regular field and its family of summands. -/
structure Rain {E S : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
    [Cart E] [Reps E S] (w : ℝ) (F : KS3 → KV 4 → E) (g : KV 4 → E) : Prop where
  width : 0 ≤ w
  reg : RegAF w g
  family (q) : RegAF w (F q)
  lifts {x : KV 4} : x ∈ extAF w → Lifts (fun q => F q x)
  val {x : KV 4} : x ∈ extAF w → g x = ∫ᶻ q, F q x ∂kArea3

def leg (i : Fin 4) : KV 4 := Pi.single i 1

section
variable [ArcTheory]

theorem dm_eq (hh : HolAt h x) (i) : EE.Spot.dm h x i = difZ h x (leg i) := by
  ext j k
  simp only [EE.Spot.dm, of_apply, Cal.D_zoom]
  exact hh.difZ_linear (entryLinearMap K K j k) _

variable [AFTheory]

theorem ddm_eq (hw : 0 ≤ w) (hh : RegAF w h) (hx : x ∈ extAF w) (i j) :
    EE.Spot.ddm h x i j = difZ (fun x => difZ h x (leg j)) x (leg i) := by
  rw [← dm_eq ((hh.dif hw (leg j)).holAt hx)]
  ext a b
  dsimp only [EE.Spot.ddm, EE.Spot.dm, of_apply]
  rw [Cal.D_zoom, Cal.D_zoom i]
  exact difZ_congr (Filter.eventually_of_mem (extAF_mem hw hx) fun y hy =>
    congrArg (fun M => M a b) (dm_eq (hh.holAt hy) j)) _

end

namespace Rain

variable [AFTheory] [IntegrationTheory] [KAreaRender]

theorem dif {E S : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    [AddCommGroup S] [Module ℝ S] [Reps E S] [RepsCart E S]
    {F : KS3 → KV 4 → E} {g} (H : Rain w F g) (v) :
    Rain w (fun q x => difZ (F q) x v) (fun x => difZ g x v) := by
  have both {x} (hx : x ∈ extAF w) :
      Lifts (fun q => difZ (F q) x v) ∧ difZ g x v = ∫ᶻ q, difZ (F q) x v ∂kArea3 := by
    rw [difZ_congr (Filter.eventually_of_mem (extAF_mem H.width hx) (fun _ => H.val))]
    obtain ⟨s, _, p⟩ := exists_cost H.width hx
    apply dif_area (q := w-s)
    · rw [← discAF_eq p]; exact fun q => (H.family q).hol x hx
    · rw [← discAF_eq p]; exact fun _ hy => H.lifts (discAF_subset H.width hx hy)
  exact ⟨H.width, H.reg.dif H.width v, fun q => (H.family q).dif H.width v,
    fun hx => (both hx).1, fun hx => (both hx).2⟩

section
variable [ArcTheory] {F : KS3 → Ten}

open Ext.EE.Spot

theorem bulk (H : Rain w F h) (p : Pilot) (hx : x ∈ extAF w) :
    A p h x = ∫ᶻ q, A p (F q) x ∂kArea3 := by
  have d : dm h x = ∫ᶻ q, dm (F q) x ∂kArea3 := by
    funext i
    rw [integralZ_apply, dm_eq (H.reg.holAt hx)]
    simp only [fun q => dm_eq ((H.family q).holAt hx)]
    exact (H.dif _).val hx
  have dd : ddm h x = ∫ᶻ q, ddm (F q) x ∂kArea3 := by
    funext i j
    rw [integralZ_apply, integralZ_apply, ddm_eq H.width H.reg hx]
    simp only [fun q => ddm_eq H.width (H.family q) hx]
    exact ((H.dif _).dif _).val hx
  let a := (EE.linEinstein_linear 0 (p.g x) (p.g x)⁻¹ (dm p.g x) (ddm p.g x)).toLinearMap
  change a (h x, dm h x, ddm h x) = _
  rw [H.val hx, d, dd, ← integralZ_pair, ← integralZ_pair, map_integralZ]
  rfl

end

omit [AFTheory] [IntegrationTheory] [KAreaRender] in
theorem int_left (M : KMat 4 4) (f : KS3 → KMat 4 4) :
    (∫ᶻ q, M * f q ∂kArea3) = M * ∫ᶻ q, f q ∂kArea3 :=
  (map_integralZ kArea3 f (LinearMap.mulLeft K M)).symm

omit [AFTheory] [IntegrationTheory] [KAreaRender] in
theorem int_right (f : KS3 → KMat 4 4) (M : KMat 4 4) :
    (∫ᶻ q, f q * M ∂kArea3) = (∫ᶻ q, f q ∂kArea3) * M :=
  (map_integralZ kArea3 f (LinearMap.mulRight K M)).symm

theorem wall [AxK.Theory] {F : KS3 → Ten} (H : Rain w F h) (i n) :
    cauchy h i n = ∫ᶻ q, cauchy (F q) i n ∂kArea3 := by
  have d := (H.dif (needle n)).val (face_ext w n)
  beta_reduce at d
  dsimp only [cauchy]
  split
  · exact H.val (face_ext w n)
  · rw [integralZ_add, integralZ_add, int_left, int_right, ← H.val (face_ext w n), ← d]

variable [Cal.ZoomTheory] {F : KS3 → Vec}

theorem jac (H : Rain w F X) (hx : x ∈ extAF w) :
    Cal.Jac X x = ∫ᶻ q, Cal.Jac (F q) x ∂kArea3 := by
  refine ext_of_mulVec_single fun i => ?_
  rw [jac_vec (H.reg.holAt hx)]
  change _ = (mulVecBilin K K).flip (leg i) _
  rw [map_integralZ]
  refine ((H.dif _).val hx).trans (congrArg (integralZ _) (funext fun q =>
    (jac_vec ((H.family q).holAt hx) _).symm))

theorem lie [ArcTheory] (H : Rain w F X) (p : Pilot) (hx : x ∈ extAF w) (hg : HolAt p.g x) :
    L p X x = ∫ᶻ q, L p (F q) x ∂kArea3 := by
  simp only [L, lie_eval (Cal.niceM_zoom.mpr hg)]
  have d : difZ p.g x (X x) = ∫ᶻ q, difZ p.g x (F q x) ∂kArea3 := by
    rw [H.val hx]
    exact map_integralZ _ _ ⟨⟨_, hg.difZ_dir_add⟩, hg.difZ_dir_smul⟩
  have t : (Cal.Jac X x)ᵀ = ∫ᶻ q, (Cal.Jac (F q) x)ᵀ ∂kArea3 := by
    rw [H.jac hx]
    exact map_integralZ _ _ (transposeLinearEquiv (Fin 4) (Fin 4) K K).toLinearMap
  rw [integralZ_add, integralZ_add, int_right, int_left, ← d, ← t, ← H.jac hx]

end Rain

/-! ### Covariance -/

theorem R_det (q) : (R q).det ≠ 0 :=
  left_ne_zero_of_mul (by rw [← det_mul, R_mul_trans, det_one]; exact one_ne_zero)

section
variable [ArcTheory]

theorem hol_spin (q) (H : HolAt h (R q *ᵥ x)) : HolAt (spin q h) x :=
  (H.comp (R_hol q x)).linear (LinearMap.mulLeftRight K ((R q)ᵀ, R q))

theorem hol_carry (q) (H : HolAt X (R q *ᵥ x)) : HolAt (carry q X) x :=
  (H.comp (R_hol q x)).linear (R q)ᵀ.mulVecLin

theorem spin_dif (q) (H : HolAt h (R q *ᵥ x)) (v) :
    difZ (spin q h) x v = (R q)ᵀ * difZ h (R q *ᵥ x) (R q *ᵥ v) * R q := by
  let f := fun x => R q *ᵥ x
  let a := LinearMap.mulLeftRight K ((R q)ᵀ, R q)
  change difZ (fun x => a (h (f x))) _ _ = _
  have hf : HolAt f x := R_hol q x
  rw [(H.comp hf).difZ_linear, H.difZ_comp hf, R_dif]
  rfl

theorem carry_jac [Cal.ZoomTheory] (q) (H : HolAt X (R q *ᵥ x)) :
    Cal.Jac (carry q X) x = (R q)ᵀ * Cal.Jac X (R q *ᵥ x) * R q := by
  refine ext_of_mulVec_single fun i => ?_
  rw [jac_vec (hol_carry q H), ← mulVec_mulVec, ← mulVec_mulVec, jac_vec H]
  let f := fun x => R q *ᵥ x
  have hf : HolAt f x := R_hol q x
  change difZ (fun x => (R q)ᵀ.mulVecLin (X (f x))) _ _ = _
  rw [(H.comp hf).difZ_linear, H.difZ_comp hf, R_dif]
  rfl

variable [AFTheory] [AxK.Theory]

theorem spin_wall (H : RegAF w h) (q i n) :
    cauchy (spinK k h q) i n = k q • ((R q)ᵀ * cauchy h i (turn q n) * R q) := by
  dsimp only [cauchy]
  have v := H.holAt (R_ext q (face_ext w n))
  have d := (hol_spin q v).difZ_const_smul (k q) (needle n)
  change difZ (spinK k h q) _ _ = _ at d
  split
  · simp only [spinK, spin, Pi.smul_apply, R_face]
  simp only [d, spin_dif q v, R_needle]
  simp only [spinK, Pi.smul_apply, spin, R_face, mul_smul_comm, smul_mul_assoc,
    ← smul_add, mul_add, add_mul]
  rw [← R_inv]
  simp only [← Matrix.mul_assoc, R_scale]
  simp only [Matrix.mul_assoc, R_scale]

omit [ArcTheory] in
theorem invariant (q) (hx : Beyond x) :
    Filter.EventuallyEq (nhdsZ x) (spin q schwarzPilot.g) schwarzPilot.g :=
  Filter.eventually_of_mem (extAF_mem le_rfl hx) fun _ => spin_schwarz q

theorem spin_lie [Cal.ZoomTheory] (q) (hx : Beyond x) (H : HolAt X (R q *ᵥ x)) :
    L schwarzPilot (carry q X) x = spin q (L schwarzPilot X) x := by
  have hy : Beyond (R q *ᵥ x) := R_ext _ hx
  have c : R q *ᵥ carry q X x = X (R q *ᵥ x) := by
    rw [carry, mulVec_mulVec, R_mul_trans, one_mulVec]
  rw [spin, L, L, lie_eval (Cal.niceM_zoom.mpr hx.hol_g),
    lie_eval (Cal.niceM_zoom.mpr hy.hol_g), carry_jac q H,
    ← difZ_congr (invariant q hx), spin_dif q hy.hol_g, c, ← spin_schwarz q hx, spin]
  have e (M : KMat 4 4) : R q * ((R q)ᵀ * M) = M := by
    rw [← Matrix.mul_assoc, R_mul_trans, one_mul]
  simp only [transpose_mul, transpose_transpose, mul_add, add_mul, Matrix.mul_assoc, e]

end

/-! ### Filter commutation -/

variable {l : ℤ} {e r : ℝ} {d : ℕ}

theorem lifts_cloud {E S : Type} [Reps E S] {F : KS3 → KV 4 → E}
    (hl : LiftsOn (Function.uncurry F) (cloud w)) (hx : x ∈ extAF w) :
    Lifts (fun q => F q x) :=
  hl.comp (f := fun q => (q, x)) (.pair .id (.const _)) (fun _ _ => ⟨by simp [kArea3, kArea_set], hx⟩)

section
variable [AFTheory] [AxK.Theory] [Tip.EarTheory] [KAreaRender] [GenericTheory]

theorem sieve_rain (hk : Comb d k) (H : Form w l e h) :
    Rain w (spinK k h) (sieve k h) where
  width := H.width
  reg := (H.sieve hk).ear.reg
  family q := (spin_ear H.width H.ear q).reg
  lifts := lifts_cloud (lifts_spin hk.band.lifts H.ear.reg.lifts)
  val _ := rfl

theorem sift_rain (hk : Comb d k) (H : Spar w l e X) :
    Rain w (carryK k X) (sift k X) where
  width := H.width
  reg := (H.sift hk).ear.reg
  family q := (carry_ear H.width H.ear q).reg
  lifts := lifts_cloud (lifts_carry hk.band.lifts H.ear.reg.lifts)
  val _ := rfl

variable [ArcTheory] [IntegrationTheory]

theorem Sees.wall {J : Tests} (hj : Sees J d) (hk : Comb d k)
    (H : Form w l e h) (hw : Weak J r (cauchy h)) (i n) :
    Price r (cauchy (sieve k h) i n) := by
  rw [(sieve_rain hk H).wall]
  simp only [spin_wall H.ear.reg]
  exact hj hw (cauchy_symm H.width H.ok) (cauchy_even H.width H.ok) hk i n

variable [LinearTheory] [ToolsTheory]

theorem A_sieve (hk : Comb d k) (H : Form w l e h) (hx : x ∈ extAF w) :
    A schwarzPilot (sieve k h) x = sieve k (A schwarzPilot h) x := by
  rw [(sieve_rain hk H).bulk _ hx]
  refine congrArg (integralZ _) (funext fun q => ?_)
  have hr : RegAF w (spin q h) := by
    simpa only [spinK, one_smul] using (spin_ear (k := fun _ => 1) H.width H.ear q).reg
  have a := (schwarz_okay H.width).linear
  rw [spinK, a.A.smul hr _ hx, Pi.smul_apply]
  have hy := R_ext q hx
  exact congrArg (k q • ·) (a.A_pull (R_det q) hx hy (invariant q (beyond H.width hx))
    (H.ear.reg.holAt hy) (Filter.eventually_of_mem (extAF_mem H.width hy) H.symm))

theorem L_sift [Cal.ZoomTheory] (hk : Comb d k) (H : Spar w l e X) (hx : x ∈ extAF w) :
    L schwarzPilot (sift k X) x = sieve k (L schwarzPilot X) x := by
  have hb := beyond H.width hx
  rw [(sift_rain hk H).lie _ hx hb.hol_g]
  refine congrArg (integralZ _) (funext fun q => ?_)
  have hr : RegAF w (carry q X) := by
    simpa only [carryK, one_smul] using (carry_ear (k := fun _ => 1) H.width H.ear q).reg
  rw [carryK, (schwarz_okay H.width).linear.L.smul hr _ hx, Pi.smul_apply,
    spin_lie q hb (H.ear.reg.holAt (R_ext q hx))]

end

theorem sieve_sub (k) (f g : Ten) : sieve k (f-g) = sieve k f - sieve k g := by
  funext x
  simp [sieve, spin, mul_sub, sub_mul, smul_sub, integralZ_sub]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Observer
