module

public import OAI.NumberTheory.BSD.AG.Metric.Peak
import OAI.NumberTheory.BSD.AG.Metric.PeakSection
import OAI.NumberTheory.BSD.AG.Metric.Unary
import OAI.NumberTheory.BSD.AG.Jet.Order
import OAI.NumberTheory.BSD.C04.Small.Orbit
import Mathlib.Analysis.Complex.AbsMax

/-!
## Peak matrix

At each archimedean world take a degree-four seed section peaking
at a point (see PeakSection). Raise it to a power. The j-th jet
functional applied to such a power admits a discount:

* split the seed section into components u,v where v vanishes
  at the target point;
* attach variable z to v; the resulting polynomial after applying
  the functional has degree ≤ j by the jet flag;
* estimate this polynomial on the circle of radius 1/2, which
  already gives the exponential discount by seed construction;
* hence at 1 lose only 2^j by maximum principle.

By translations (the unaryOrbit theorem) obtain a well-conditioned
basis, with decay bounds on each column. Finally perturb its
matrix in the reference unary basis to one over ℚ(i).
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG

open RankCircuits RankCircuits.EC ShaFiniteness Real

namespace Peak

variable {E : Geo}

def power (s : Sects E 1 4) (m : ℕ) : Sects E 1 (m*4) :=
  ⟨s.val^m,Sects.pow s.property m⟩

lemma power_high (v : Sects E 1 4) {P : Pt} (hv : v.val P = 0) (k : ℕ) :
    k ≤ unaryOrder E (k*4) P (v.val^k) := by
  have h : 1 ≤ unaryOrder E 4 P v :=
    Order.one_le_iff_ne_zero.mpr (by simpa [unaryOrder_eq_zero v.property] using hv)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, unaryOrder_mul (Sects.pow v.property k) v.property,
      Nat.cast_succ]
    exact add_le_add ih h

def term (u v : Sects E 1 4) {m : ℕ} (k : Fin (m+1)) : Sects E 1 (m*4) :=
  ⟨v.val ^ k.val * u.val ^ (m-k.val), by
    rw [show m*4 = k.val*4 + (m-k.val)*4 by omega]
    exact Sects.mul (Sects.pow v.property _) (Sects.pow u.property _)⟩

lemma term_high (u v : Sects E 1 4) {m : ℕ} (k : Fin (m+1)) {P : Pt} (hv : v.val P = 0) :
    k.val ≤ unaryOrder E (m*4) P (term u v k) := by
  change _ ≤ unaryOrder _ _ _ (_ * _)
  rw [show m*4 = k.val*4 + (m-k.val)*4 by omega,
    unaryOrder_mul (Sects.pow v.property _) (Sects.pow u.property _)]
  exact (power_high v hv k.val).trans le_self_add

lemma expand_power (u v : Sects E 1 4) (z : ℂ) (m : ℕ) :
    power (u + z • v) m =
      ∑ k : Fin (m+1), (z^k.val * m.choose k.val) • term u v k := by
  ext P
  simp only [power,term,Submodule.coe_add,Submodule.coe_smul_of_tower,Submodule.coe_sum,
    Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.smul_apply, Finset.sum_apply,smul_eq_mul]
  rw [add_comm (u.val P), add_pow, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow]
  ring

lemma exterior {m : ℕ} (c : Fin (m+1) → ℂ) (j : ℕ)
    (hc : ∀ k : Fin (m+1), j < k.val → c k = 0)
    (p : ℂ → ℂ) (hp : ∀ z, p z = ∑ k : Fin (m+1), z ^ k.val * c k)
    {B : ℝ} (h : ∀ z : ℂ, ‖z‖ = 1/2 → ‖p z‖ ≤ B) :
    ‖p 1‖ ≤ 2^j * B := by
  let q (z : ℂ) := ∑ k : Fin (m+1), z ^ (j-k.val) * c k
  have e (z : ℂ) (hz : z ≠ 0) : q z = z ^ j * p z⁻¹ := by
    rw [hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases le_or_gt k.val j with hk|hk
    · rw [pow_sub₀ _ hz hk,inv_pow,mul_assoc]
    · rw [hc k hk];simp
  rw [← show q 1 = p 1 by simp [e]]
  have d : Differentiable ℂ q := by unfold q; fun_prop
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (isCompact_closedBall (0 : ℂ) 2).isBounded
    ⟨d.differentiableOn,d.continuous.continuousOn⟩ ?_ (subset_closure (by norm_num))
  rw [frontier_closedBall _ (by norm_num)]
  intro z hz
  have hz' : ‖z‖ = 2 := by simpa using hz
  rw [e z (norm_pos_iff.mp (by rw [hz']; norm_num)),norm_mul,norm_pow,hz']
  exact mul_le_mul_of_nonneg_left (h _ (by rw [norm_inv,hz',one_div])) (by positivity)

variable {n : ℕ} {g : AutC}

local notation:max "S" n:max => Sects E 1 n
local notation:max "N" n:max => supS E n (World.inf g)

structure Test (P : Pt) (j : ℕ) (b : ℝ) (L : S n →ₗ[ℂ] ℂ)
    (g : AutC) : Prop where
  bound (x : S n) : ‖g (L x)‖ ≤ exp b * supS E n (.inf g) x
  vanishes (k : ℕ) (h : j < k) (hk : k < n)
    (x : S n) (hx : k ≤ unaryOrder E n P x) : L x = 0

def disk (r : ℝ) (n j : ℕ) (d : ℝ) := min 0 ((j : ℝ) - r * n * d^2)

structure Good (g : AutC) (r : ℝ) (a : Pt) (t : S n) : Prop where
  norm : supS E n (.inf g) t = 1
  peak {P : Pt} {j : ℕ} {b : ℝ} {L : S n →ₗ[ℂ] ℂ} (h : Test P j b L g) :
    ‖g (L t)‖ ≤ exp (b + disk r n j (dist (E.auto g P) a))

lemma good {c : ℝ} {a : Pt} (s : S 4) (hs : N 4 s = 1)
    (h : ∀ P : Pt, ∃ u v : S 4, s = u + v ∧ v.val P = 0 ∧
      ∀ z : ℂ, ‖z‖ = 1/2 →
        N 4 (u + g.symm z • v : S 4) ≤ exp (-c * dist (E.auto g P) a ^ 2))
    (m : ℕ) : Good g (c/4) a (power s m) := by
  have h1 : N (m*4) (power s m) = 1 := by
    simp [power,supS_pow,hs]
  refine ⟨h1,?_⟩
  intro P j b L hL
  obtain ⟨u,v,rfl,hv,hz⟩ := h P
  unfold disk
  rw [add_min, (exp_monotone).map_min]
  refine le_min ?_ ?_
  · simpa only [add_zero,h1,mul_one] using hL.bound (power (u+v) m)
  let p (z : ℂ) := g (L (power (u + g.symm z • v) m))
  let d := -c * dist (E.auto g P) a ^ 2
  let t (k : Fin (m+1)) := m.choose k.val * g (L (term u v k))
  have hx : ‖p 1‖ ≤ 2^j * (exp b * exp d ^ m) := by
    refine exterior t j ?_ _ ?_ ?_
    · intro k hk
      unfold t
      rw [hL.vanishes k.val hk (by omega) _ (term_high u v k hv),map_zero,mul_zero]
    · intro z
      simp [p,t,expand_power,mul_assoc]
    · intro z hz'
      refine (hL.bound _).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
      rw [power]
      change N (m*4) (_ ^ m) ≤ _
      rw [supS_pow]
      exact pow_le_pow_left₀ (supS_nonneg ..) (hz z hz') _
  rw [← show p 1 = g (L (power (u+v) m)) by simp [p]]
  refine hx.trans ?_
  rw [show b + ((j:ℝ) - c/4 * ((m*4:ℕ):ℝ) * dist (E.auto g P) a ^ 2) = j * 1 + (b + m * d) by unfold d; push_cast; ring]
  rw [exp_add,exp_add,exp_nat_mul,exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
    (by linarith [add_one_le_exp 1]) _) (by positivity)

lemma Good.translate {r : ℝ} {a : Pt} {s : S n} (hs : Good g r a s)
    (T : Pt) (R : S n ≃ₗ[ℂ] S n)
    (hf : ∀ w x P, feeS E 1 n w (R x) P = feeS E 1 n w x (P + T))
    (ho : ∀ x P, unaryOrder E n P (R x) = unaryOrder E n (P + T) x) :
    Good g r (a - E.auto g T) (R s) := by
  have e (x : S n) : N n (R x) = N n x := by
    unfold supS
    simp_rw [hf]
    exact (Equiv.addRight T).surjective.iSup_comp _
  refine ⟨(e s).trans hs.norm,?_⟩
  intro P j b L h
  have h' : Test (P+T) j b (L.comp R.toLinearMap) g :=
    ⟨fun x => (h.bound (R x)).trans_eq (by rw [e]),
      fun k hk hk' x hx => h.vanishes k hk hk' (R x) (by rwa [ho])⟩
  refine (hs.peak h').trans_eq ?_
  rw [map_add,dist_eq_norm, dist_eq_norm,
    show E.auto g P + E.auto g T - a = E.auto g P - (a-E.auto g T) by abel]


/-! Gaussian-rational approximation. -/

open Filter Topology

lemma approx (g : AutC) (x : ℂ) :
    ∃ y : ℕ → ℂ, (∀ (K : Amb), Complex.I ∈ K → ∀ m, y m ∈ K) ∧
      Tendsto (fun m => g (y m)) atTop (𝓝 (g x)) := by
  have dense (b : ℝ) :
      ∃ s : ℕ → ℚ, Tendsto (fun m => (s m : ℂ)) atTop (𝓝 (b : ℂ)) := by
    obtain ⟨s, -, -, hs⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto
      (fun _ _ h => by exact_mod_cast h) b
    exact ⟨s, by simpa [Function.comp_def] using hs.ofReal⟩
  obtain ⟨a,ha⟩ := dense (g x).re
  obtain ⟨b,hb⟩ := dense (g x).im
  refine ⟨fun m => a m + b m * g.symm Complex.I, fun K h m => ?_, ?_⟩
  · have e : g.symm Complex.I ^ 2 = Complex.I ^ 2 := by
      rw [← map_pow, Complex.I_sq]; simp
    have h' : g.symm Complex.I ∈ K := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e | e
      · exact e.symm ▸ h
      rw [e]
      exact K.neg_mem h
    exact K.add_mem (SubfieldClass.ratCast_mem K _) (K.mul_mem (SubfieldClass.ratCast_mem K _) h')
  · simpa using ha.add (hb.mul_const Complex.I)

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

lemma approxMat (g : AutC) (A : Mat n) (hA : A.det ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Mat n, B.det ≠ 0 ∧
      (∀ (K : Amb), Complex.I ∈ K → ∀ i j, B i j ∈ K) ∧
      (∀ i j, ‖g (B i j - A i j)‖ ≤ ε) ∧
      (∀ i j, ‖g (B⁻¹ i j - A⁻¹ i j)‖ ≤ ε) := by
  choose y hy h using fun i j => approx g (A i j)
  let B (m) : Mat n := Matrix.of fun i j => y i j m
  let G : Mat n →+* Mat n := g.toRingHom.mapMatrix
  have hlim : Tendsto (fun m => G (B m)) atTop (𝓝 (G A)) := by
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)
  have det (X : Mat n) : (G X).det ≠ 0 ↔ X.det ≠ 0 := by
    rw [show (G X).det = g X.det from (g.toRingHom.map_det X).symm]
    simp
  have ev : ∀ᶠ m in atTop, (G (B m)).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.tendsto.comp hlim).eventually
      (eventually_ne_nhds ((det A).mpr hA))
  have c : ContinuousAt Inv.inv (G A) := by
    apply continuousAt_matrix_inv
    rw [show Ring.inverse = (Inv.inv : ℂ → ℂ) from funext fun _ => Ring.inverse_eq_inv _]
    exact continuousAt_inv₀ ((det A).mpr hA)
  have close {X : ℕ → Mat n} {Y} (h : Tendsto X atTop (𝓝 Y)) :
      ∀ᶠ m in atTop, ∀ i j, ‖X m i j - Y i j‖ ≤ ε := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h' := ((continuous_id.matrix_elem i j).continuousAt.tendsto.comp h).eventually
      (Metric.closedBall_mem_nhds _ hε)
    simpa only [Function.comp_def,id_eq,Metric.mem_closedBall,dist_eq_norm] using h'
  obtain ⟨m,hd,h₁,h₂⟩ := (ev.and ((close hlim).and (close (c.tendsto.comp hlim)))).exists
  have hB := (det (B m)).mp hd
  refine ⟨B m,hB,fun K h i j => hy i j K h m, fun i j => by rw [map_sub]; exact h₁ i j, ?_⟩
  have inv (X : Mat n) (hx : X.det ≠ 0) : (G X)⁻¹ = G (X⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [← map_mul, Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hx), map_one]
  intro i j
  rw [map_sub]
  have h' : ‖(G (B m))⁻¹ i j - (G A)⁻¹ i j‖ ≤ ε := h₂ i j
  rw [inv _ hB, inv _ hA] at h'
  exact h'

lemma disk_lower {r : ℝ} (hr : 0 ≤ r) (n j : ℕ) (a b : Pt) :
    -(r*n) ≤ disk r n j (dist a b) := by
  have hd : dist a b ≤ 1 := by rw [dist_eq_norm]; linarith [(a-b).norm_le]
  refine le_min (neg_nonpos.mpr (by positivity)) ?_
  have hm := mul_le_mul_of_nonneg_left (pow_le_one₀ dist_nonneg hd (n := 2))
    (show 0 ≤ r * (n:ℝ) from by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) j]

variable (E)

def base (n : ℕ) := log (max 1 (n : ℝ)) + unaryErr E n

def cost {n : ℕ} (F : Amb) (P : Pt) (p : Nat.Primes) (j : Fin n) :=
  n * height E P + jetCost E * j.val * log (exp 1 * n / j.val)
    + jetErr E F p n

lemma exp_base (n : ℕ) [NeZero n] :
    exp (base E n) = n * exp (unaryErr E n) := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_neZero n
  rw [base,max_eq_right hn,exp_add,exp_log (by positivity)]

variable [UnaryBasisAPI]

lemma base_nonneg (n : ℕ) : 0 ≤ base E n :=
  add_nonneg (log_nonneg (le_max_left ..)) (UnaryBasisAPI.err_nonneg E n)

lemma lim : Tendsto (fun n => (base E n + log 2) / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => log (n:ℝ) / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun n : ℕ => log 2 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := (h.add (UnaryBasisAPI.err_lim E)).add h'
  rw [add_zero,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [base, max_eq_right (by exact_mod_cast hn : 1 ≤ (n:ℝ)), add_div]

variable [JetMatAPI]
variable {E} {P : Pt} {F : Amb}

omit [UnaryBasisAPI] in
lemma row_bound [NeZero n] [NumberField F] (hP : P ∈ Defined E F)
    (g : AutC) (p : Nat.Primes) (j : Fin n) (x : Fin n → ℂ) {b : ℝ}
    (hb : ∀ i, ‖g (x i)‖ ≤ b) :
    ‖g ((jetMat E n F P p).mulVec x j)‖ ≤ n * (exp (cost E F P p j) * b) := by
  rw [Matrix.mulVec,dotProduct,map_sum]
  calc
    _ ≤ ∑ _ : Fin n, exp (cost E F P p j) * b := by
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [map_mul,norm_mul]
      exact mul_le_mul ((jetMat_spec hP n p).arch g j i) (hb i) (norm_nonneg _) (exp_pos _).le
    _ = _ := by simp

lemma sharp [NeZero n] [NumberField F] (hP : P ∈ Defined E F)
    (p : Nat.Primes) (j : Fin n) {r : ℝ} {a : Pt} {s : S n}
    (h : Good g r a s) :
    ‖g ((jetMat E n F P p).mulVec ((unaryBasis E n).repr s) j)‖ ≤
      exp (cost E F P p j + base E n + disk r n j.val (dist (E.auto g P) a)) := by
  let L := (LinearMap.proj j).comp <| (jetMat E n F P p).mulVecLin.comp
    (unaryBasis E n).equivFun.toLinearMap
  have e (t : S n) :
      L t = (jetMat E n F P p).mulVec ((unaryBasis E n).repr t) j := by simp [L]
  rw [← e]
  refine h.peak ⟨fun x => ?_, fun k h1 h2 x hx => ?_⟩
  · rw [e,exp_add,exp_base]
    exact (row_bound hP g p j _ (UnaryBasisAPI.coord E n (.inf g) x)).trans_eq (by ring)
  · rw [e]
    exact ((jetMat_spec hP n p).flag h2 ((unaryBasis E n).repr x)).mpr
      (by
        rw [← (unaryBasis E n).sum_repr x] at hx
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hx) j h1


omit [UnaryBasisAPI] [JetMatAPI] in
lemma add_error (g : AutC) (x y : ℂ) (b : ℝ) (h : ‖g x‖ ≤ exp b)
    (h' : ‖g (y-x)‖ ≤ exp b) :
    ‖g y‖ ≤ exp (b + log 2) := by
  rw [exp_add,exp_log (by norm_num),mul_two,← sub_add_cancel y x,map_add]
  exact (norm_add_le ..).trans (add_le_add h' h)

lemma sharpApprox [NeZero n] [NumberField F] (hP : P ∈ Defined E F)
    (p : Nat.Primes) (j : Fin n) {r : ℝ} {a : Pt} {s : S n}
    (h : Good g r a s) (hr : 0 ≤ r) (y : Fin n → ℂ)
    (hy : ∀ i, ‖g (y i - (unaryBasis E n).repr s i)‖ ≤ exp (-(r*n))) :
    ‖g ((jetMat E n F P p).mulVec y j)‖ ≤
      exp (cost E F P p j + (base E n + log 2) + disk r n j.val (dist (E.auto g P) a)) := by
  rw [← add_assoc,add_right_comm _ (log 2)]
  refine add_error _ _ _ _ (sharp hP p j h) ?_
  rw [← Pi.sub_apply,← Matrix.mulVec_sub]
  refine (row_bound hP g p j _ hy).trans ?_
  have hb : n ≤ exp (base E n) := by
    rw [exp_base]
    exact le_mul_of_one_le_right n.cast_nonneg
      (one_le_exp (UnaryBasisAPI.err_nonneg E n))
  rw [exp_add,exp_add,mul_left_comm (n:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hb (exp_le_exp.mpr (disk_lower hr ..))
    (exp_pos _).le (exp_pos _).le) (exp_pos _).le

lemma fromGood [NeZero n] {r : ℝ} {a : Pt} {s : S n}
    (h : Good g r a s) (hr : 0 ≤ r) :
    ∃ f B, PeakSpec E n g r (base E n + log 2) f B := by
  obtain ⟨v,hv,coord⟩ := unaryOrbit E n g s h.norm.ge
  have hc : ∀ i, ∃ a', Good g r a' (v i) := by
    intro i
    obtain ⟨T,R,e,hf,ho⟩ := hv i
    rw [e]
    exact ⟨_,h.translate T R hf ho⟩
  choose f hf using hc
  let u := unaryBasis E n
  let A := u.toMatrix v
  have hmul : A * v.toMatrix u = 1 := by
    unfold A
    rw [u.toMatrix_mul_toMatrix,u.toMatrix_self]
  have hA : A.det ≠ 0 :=
    left_ne_zero_of_mul (by rw [← Matrix.det_mul,hmul, Matrix.det_one]; exact one_ne_zero)
  obtain ⟨B,hB,hm,h₁,h₂⟩ := approxMat g A hA (exp_pos (-(r*n)))
  have he : exp (-(r*n)) ≤ exp (base E n) :=
    exp_le_exp.mpr ((neg_nonpos.mpr (by positivity)).trans (base_nonneg E n))
  refine ⟨f,B,hB,fun h => hm _ h, fun i j => add_error _ _ _ _ ?_ ((h₁ i j).trans he),
    fun i j => add_error _ _ _ _ ?_ ((h₂ i j).trans he), ?_⟩
  · refine (UnaryBasisAPI.coord E n (.inf g) (v j) i).trans ?_
    rw [(hf j).norm,mul_one,exp_base]
    exact le_mul_of_one_le_left (exp_pos _).le (by exact_mod_cast Nat.pos_of_neZero n)
  · rw [Matrix.inv_eq_right_inv hmul,v.toMatrix_apply,exp_base]
    exact (coord i (u j)).trans (mul_le_mul_of_nonneg_left
      (UnaryBasisAPI.arch E n g j) n.cast_nonneg)
  · intro _ F _ P hP p j i
    exact sharpApprox hP p j (hf i) hr (fun k => B k i) (fun k => h₁ k i)

end Peak

open Peak

public theorem peakAPI [UnaryBasisAPI] [JetMatAPI] : PeakAPI where
  exists_spec E := by
    obtain ⟨c,hc,a,h⟩ := seed E
    have herr (n) := add_nonneg (base_nonneg E n) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    have claim (n : ℕ) (g) :
        ∃ f B, PeakSpec E n g (c/4) (Peak.base E n + log 2) f B := by
      by_cases hd : 4 ∣ n ∧ n ≠ 0
      · obtain ⟨⟨m,e⟩,hn⟩ := hd
        rw [mul_comm] at e
        subst n
        let : NeZero (m*4) := ⟨hn⟩
        obtain ⟨s,hs,h'⟩ := h g
        exact fromGood (good s hs h' m) (by positivity)
      have b (i j : Fin n) : ‖g ((1 : Mat n) i j)‖ ≤ exp (Peak.base E n + log 2) := by
        refine le_trans ?_ (one_le_exp (herr n))
        rw [Matrix.one_apply]
        split <;> simp
      refine ⟨0,1,by simp,?_,b,by rw [inv_one]; exact b,?_⟩
      · intro K _ i j
        rw [Matrix.one_apply]
        split
        · exact K.one_mem
        · exact K.zero_mem
      · intro hn _ _ _ _ _ j
        exact (hd ⟨hn, (Nat.zero_le j.val |>.trans_lt j.isLt).ne'⟩).elim
    choose f B hB using claim
    exact ⟨⟨c/4,fun n => Peak.base E n + log 2,f,B⟩,div_pos hc (by norm_num),herr,lim E,hB⟩

end OAI.NumberTheory.BSD.AG
