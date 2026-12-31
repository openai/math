module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeWardSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.FormPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Kinetic row identities

For `Sym.API` (tube symbol algebra). See ADS, "The characteristic
and its current", and e.g. the aligned response and phase dispersion
calculations of the continuation argument.

For the dispersion coefficient we can stay entirely algebraic,
by polarizing the pole identity. We also give an explicit simple
bivector calculation for the aligned response.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace ADS.Tube
open scoped Extensions.Matrix
open CEFE
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

namespace Sym
open scoped PolyFamily VRing
open CEFE.Wave

/-! ## Optical data -/

variable {m : Mat 4 4} {p : V 4} {d : Prism}

lemma dotQ_inside (m : Mat 4 4) (p q : V 4) :
    dotQ m p q = mdot (inside m p) (inside m q) := by
  rw [dotQ, vec, dualVec, show ∀ v, dot4 p (push m⁻¹ v) = mdot (inside m p) v by
    intro; unfold inside; generalize m⁻¹ = f; vring]
  rfl

lemma dotQ_symm (m : Mat 4 4) (p q : V 4) :
    dotQ m p q = dotQ m q p := by
  rw [dotQ_inside, dotQ_inside]
  generalize inside m p = x, inside m q = y
  vring

lemma dotQ_self (m : Mat 4 4) (p : V 4) :
    dotQ m p p = quad m p := by
  rw [dotQ_inside, inside, quad]
  generalize pull₁ m⁻¹ p = x
  vring

lemma dot4_pos (hp : p ≠ 0) : 0 < dot4 p p := by
  rw [show dot4 p p = ∑ i, p i * p i by rw [Fin.sum_univ_four]; vring]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

lemma dot_test (hp : p ≠ 0) :
    dot4 p (test p) = 1 := by
  calc dot4 p (test p)
    _ = (dot4 p p)⁻¹ * dot4 p p := by vring
    _ = 1 := inv_mul_cancel₀ (dot4_pos hp).ne'

lemma dot_contract (p q : V 4) : dot4 p q = contract4 p q := by vring

lemma push_eq (m : Mat 4 4) (x : V 4) :
    push m x = m *ᵥ x := by vring

lemma Light.det (hp : Light m p) : m.det ≠ 0 := hp.1.det

lemma inside_eq (hm : m.det ≠ 0) (p : V 4) :
    inside m p = m *ᵥ vec m p := by
  rw [← push_eq, vec, dualVec, ← push_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm),
    push_one]
  rfl

lemma dot_nn (u : V 3) : 0 ≤ dot u u := by
  rw [show dot u u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 by vring]
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

lemma dot_lt_time {u : V 4} (hu : timelike u) {n : V 3} (hn : dot n n = 1) :
    dot (tail u) n < u 0 := by
  -- |u_sp − u₀ n|² ≥ 0
  let v := tail u - u 0 • n
  have e : 2 * u 0 * (u 0 - dot (tail u) n) = dot v v - mdot u u := by
    calc _
      _ = dot v v - mdot u u - (u 0)^2 * (dot n n - 1) := by dsimp [v]; vring
      _ = _ := by rw [hn]; simp
  exact sub_pos.mp (pos_of_mul_pos_right (e.symm ▸ sub_pos.mpr (hu.2.trans_le (dot_nn v)))
    (mul_nonneg (by norm_num) hu.1.le))

lemma dir_freq (hm : m.det ≠ 0) {t : ℝ} (ht : t ≠ 0) (n : V 3) :
    index m (freq m t n) = t ∧ direction m (freq m t n) = n := by
  unfold direction index inside
  rw [int_freq hm]
  have e : (t • join 1 n) 0 = t := by vring
  rw [e]
  constructor
  · rfl
  · rw [show tail (raiseSlot (t • join 1 n)) = t • n by vring, inv_smul_smul₀ ht]

variable [KineticAPI]

lemma Light.freq_spec (hp : Light m p) :
    index m p ≠ 0 ∧ dot (direction m p) (direction m p) = 1 ∧
    freq m (index m p) (direction m p) = p := by
  obtain ⟨t,n,ht,hn,rfl⟩ := KineticAPI.exists_freq hp.det hp.2.1 hp.2.2
  obtain ⟨e,f⟩ := dir_freq hp.det ht n
  rw [e, f]
  exact ⟨ht, hn, rfl⟩

lemma Light.index_ne (hp : Light m p) : index m p ≠ 0 := hp.freq_spec.1

lemma Light.dot_test₀ (hp : Light m p) : dot4 p (test₀ m p) = 1 := by
  calc _
    _ = (index m p)⁻¹ * index m p := by
      unfold test₀ index
      generalize m⁻¹ = f
      vring
    _ = 1 := inv_mul_cancel₀ hp.index_ne

lemma Light.pp_time (hp : Light m p) :
    0 < pp m p 0 0 := by
  obtain ⟨t,n,ht,hn,rfl⟩ := KineticAPI.exists_freq hp.det hp.2.1 hp.2.2
  rw [pp, inside, vec, dualVec_freq hp.det, raise_freq hp.det]
  have h := dot_lt_time hp.1.dt hn
  unfold ray
  generalize m⁻¹ = f at h ⊢
  let x := long4 (push f (rayInt t n)) (rayInt t n)
  change 0 < x 0 0
  rw [show x 0 0 = (f 0 0 - dot (tail (f 0)) n) * t^2 by dsimp [x]; vring]
  exact mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero ht)

lemma Light.vec_time_ne (hp : Light m p) : vec m p 0 ≠ 0 :=
  left_ne_zero_of_mul hp.pp_time.ne'

lemma Light.time_ne (hp : Light m p) : p 0 ≠ 0 := by
  obtain ⟨t,n,ht,hn,rfl⟩ := KineticAPI.exists_freq hp.det hp.2.1 hp.2.2
  let u := m *ᵥ join 1 0
  have hn' : dot (-n) (-n) = 1 := by rw [show dot (-n) (-n) = dot n n by vring, hn]
  have h : dot (tail u) (-n) < u 0 := dot_lt_time hp.1.time hn'
  rw [show freq m t n 0 = t * (u 0 - dot (tail u) (-n)) by dsimp [u]; vring]
  exact mul_ne_zero ht (sub_pos.mpr h).ne'

lemma Light.cross_pair (hp : Light m p) (t : ℝ) :
    readPP m p (t • pp m p) = t :=
  mul_div_cancel_right₀ t hp.pp_time.ne'

namespace Bright

lemma freq_eq (hd : Bright d) : freq d.m d.t d.n = d.p := hd.light.freq_spec.2.2
lemma t_ne (hd : Bright d) : d.t ≠ 0 := hd.light.index_ne
lemma dot_n (hd : Bright d) : dot d.n d.n = 1 := hd.light.freq_spec.2.1

lemma inside_ray (hd : Bright d) : inside d.m d.p = rayInt d.t d.n := by
  rw [inside, ← hd.freq_eq, raise_freq hd.light.det]

lemma vec_ray (hd : Bright d) : vec d.m d.p = ray d.m d.t d.n := by
  rw [vec, ← hd.freq_eq, dualVec_freq hd.light.det]

/-! ## TT coordinates -/

omit [KineticAPI] in
lemma dot_screen {n : V 3} (hn : dot n n = 1) (v : V 3) :
    dot n (screen n v) = 0 ∧
    dot (screen n v) (screen n v) = dot v v - (dot n v)^2 := by
  constructor
  · rw [show dot n (screen n v) = dot n v * (1 - dot n n) by vring, hn]; simp
  · vring_mod [hn]

omit [KineticAPI] in
lemma screen_len {v : V 4} {n : V 3} {t : ℝ} (ht : t ≠ 0) (hn : dot n n = 1)
    (hv : mdot v (rayInt t n) = 0) :
    dot (screen n (tail v)) (screen n (tail v)) = mdot v v := by
  rw [show mdot v (rayInt t n) = t * (dot n (tail v) + v 0) by vring] at hv
  have e : dot n (tail v) = -v 0 :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hv).resolve_left ht)
  rw [(dot_screen hn _).2, e]
  unfold mdot
  ring

lemma nh (hd : Bright d) : dot d.n (horiz d) = 0 := (dot_screen hd.dot_n _).1

lemma hh (hd : Bright d) :
    dot (horiz d) (horiz d) = quad d.m d.v := by
  rw [← dotQ_self, dotQ_inside]
  exact screen_len hd.t_ne hd.dot_n (by rw [← hd.inside_ray, ← dotQ_inside, hd.transverse])

omit [KineticAPI] in
lemma nv (d : Prism) : dot d.n (vert d) = 0 := by
  unfold vert; generalize d.n = n, horiz d = u; vring

omit [KineticAPI] in
lemma hv (d : Prism) : dot (horiz d) (vert d) = 0 := by
  unfold vert; generalize d.n = n, horiz d = u; vring

lemma vv (hd : Bright d) :
    dot (vert d) (vert d) = quad d.m d.v := by
  have eq (n u : V 3) :
      dot (cross n u) (cross n u) = dot n n * dot u u - (dot n u)^2 := by vring
  rw [vert, eq, hd.dot_n, hd.hh, hd.nh]
  simp

lemma ket_tt (hd : Bright d) (t : V 2) :
    IsTT d.n (ket d t) := by
  have nx := hd.nh
  have ny := nv d
  have xx := hd.hh
  have yy := hd.vv
  have xy := hv d
  unfold ket plus times
  generalize d.n = n, horiz d = x, vert d = y, quad d.m d.v = r at *
  constructor
  · -- transverse
    have lin : IsLinearMap ℝ (contract3 (E := V 3) n) := by poly_fam
    have con (u v : V 3) : contract3 n (long3 u v) = dot n u • v := by vring
    simp only [lin.map_add, lin.map_smul, lin.map_sub, con, nx, ny, zero_smul, smul_zero,
      add_zero, sub_self]
  · intro i j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, long3, smul_eq_mul]
    ring
  · have lin : IsLinearMap ℝ tracePol := by poly_fam
    have tr (u v : V 3) : tracePol (long3 u v) = dot u v := by vring
    simp only [lin.map_add, lin.map_smul, lin.map_sub, tr, show dot y x = dot x y by vring,
      xx, yy, xy, smul_zero, add_zero, sub_self]

lemma basis_ortho (hd : Bright d) :
    dotPol (plus d) (plus d) = 2 ∧ dotPol (plus d) (times d) = 0 ∧
    dotPol (times d) (times d) = 2 := by
  have xx := hd.hh
  have yy := hd.vv
  have xy := hv d
  have hr := hd.spacelike.ne'
  unfold plus times
  generalize horiz d = x, vert d = y, quad d.m d.v = r at *
  have L (v) : IsLinearMap ℝ (dotPol v) := by poly_fam
  have R (v) : IsLinearMap ℝ (fun z => dotPol z v) := by poly_fam
  have dn (u v s t : V 3) :
      dotPol (long3 u v) (long3 s t) = dot u s * dot v t := by vring
  simp only [(L _).map_add, (L _).map_sub, (L _).map_smul, (R _).map_add, (R _).map_sub,
    (R _).map_smul, dn, xx, yy, show dot y x = dot x y by vring, xy, smul_eq_mul]
  constructor
  · field_simp; ring
  constructor
  · ring
  · field_simp; ring

lemma bra_ket (hd : Bright d) (t : V 2) : bra d (ket d t) = t := by
  obtain ⟨pp,pt,tt⟩ := hd.basis_ortho
  have L (v) : IsLinearMap ℝ (dotPol v) := by poly_fam
  funext i
  rw [bra, ket, (L _).map_add, (L _).map_smul, (L _).map_smul]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · rw [ite_eq_left rfl, pp, pt, smul_eq_mul, smul_eq_mul]
    ring
  · rw [ite_eq_right (by decide), tt, dotPol_flip, pt, smul_eq_mul, smul_eq_mul]
    ring

variable [LiftAPI]

lemma kin_castTT (hd : Bright d) (t : V 2) :
    kin d.m d.p (castTT d t) = 0 := by
  rw [← hd.freq_eq]
  exact LiftAPI.kin_wave _ _ hd.dot_n _

lemma read_castTT (hd : Bright d) (t : V 2) :
    readTT d (castTT d t) = t := by
  rw [readTT, castTT, KineticAPI.readWave_wave hd.light.det hd.t_ne hd.dot_n,
    LiftAPI.tt_fixed hd.dot_n (hd.ket_tt t), hd.bra_ket]

omit [KineticAPI] in
lemma test_wave (hd : Bright d) (v : Pol) :
    contract4 (test₀ d.m d.p) (waveA d.m d.t d.n v) = 0 := by
  have h := congrFun (LiftAPI.in_frame hd.light.det d.t d.n v) 0
  change contract4 (fun i => d.m⁻¹ i 0) _ = 0 at h
  rw [test₀, Rules.bi.contract4.smul_left, h, smul_zero]

omit [KineticAPI] in
lemma test_castTT (hd : Bright d) (t : V 2) :
    contract4 (test₀ d.m d.p) (castTT d t) = 0 := hd.test_wave _

/-- Completeness follows from chirality count (real kernel dimension). -/
lemma cast_read (hd : Bright d) {a : Pot} (ha : kin d.m d.p a = 0)
    (hg : contract4 (test₀ d.m d.p) a = 0) :
    castTT d (readTT d a) = a := by
  let K : Pot →ₗ[ℝ] Tri HP := IsLinearMap.mk' (kin d.m d.p) (by poly_fam)
  let G : Pot →ₗ[ℝ] LorAlg := IsLinearMap.mk' (contract4 (test₀ d.m d.p)) (by poly_fam)
  let S : Submodule ℝ Pot := LinearMap.ker K ⊓ LinearMap.ker G
  let L : V 2 →ₗ[ℝ] S := (IsLinearMap.mk' (castTT d) (by poly_fam)).codRestrict S
    fun t => ⟨hd.kin_castTT t, hd.test_castTT t⟩
  have rank : Module.finrank ℝ (V 2) = Module.finrank ℝ S := by
    have h : contract4 d.p (test₀ d.m d.p) = 1 := by rw [← dot_contract, hd.light.dot_test₀]
    rw [KineticAPI.finrank_kernel hd.light.det h S (fun _ => .rfl),
      ite_eq_left hd.light.2.2]
    exact Module.finrank_fin_fun _
  have rd (t) : readTT d (L t).1 = t := hd.read_castTT t
  have hi : Function.Injective L := by
    intro x y e
    rw [← rd x, ← rd y, e]
  obtain ⟨t,ht⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp hi ⟨a, ha, hg⟩
  have he : castTT d t = a := congrArg Subtype.val ht
  rw [← he, hd.read_castTT]

lemma ket_bra (hd : Bright d) {v : Pol} (hv : tt d.n v = v) :
    ket d (bra d v) = v := by
  have h := hd.cast_read (by rw [← hd.freq_eq]; exact LiftAPI.kin_wave _ _ hd.dot_n v)
    (hd.test_wave v)
  have hv' := KineticAPI.readWave_wave hd.light.det hd.t_ne hd.dot_n
  rw [readTT, hv', hv, castTT] at h
  have e := congrArg (readWave d.m d.t d.n) h
  rwa [hv', hv', hv, LiftAPI.tt_fixed hd.dot_n (hd.ket_tt _)] at e

omit [LiftAPI] in
lemma read_long (hd : Bright d) (z : LorAlg) :
    readTT d (long4 d.p z) = 0 := by
  rw [readTT, ← hd.freq_eq, KineticAPI.readWave_long hd.light.det _ hd.dot_n]
  exact (plin% (bra d)).map_zero

end Bright

/-! ## Complementary rows -/

omit [KineticAPI] in
lemma contract_long {E : Type} [AddCommGroup E] [Module ℝ E] (v p : V 4) (x : E) :
    contract4 v (long4 p x) = dot4 p v • x := by
  rw [show dot4 p v = contract4 v p by vring]
  simp only [contract4, long4, sum4, smul_smul, smul_eq_mul, add_smul]

omit [KineticAPI] in
lemma linear_contract (E : Type) [AddCommGroup E] [Module ℝ E] (v : V 4) :
    IsLinearMap ℝ (contract4 (E := E) v) := by poly_fam

namespace Bright
variable [LiftAPI]

lemma test_offKer (hd : Bright d) (a : Pot) :
    contract4 (test₀ d.m d.p) (offKer d a) = 0 := by
  rw [offKer, (linear_contract LorAlg _).map_sub, (linear_contract LorAlg _).map_sub,
    contract_long, hd.light.dot_test₀, one_smul, hd.test_castTT, sub_zero, sub_self]

lemma read_offKer (hd : Bright d) (a : Pot) :
    readTT d (offKer d a) = 0 := by
  have L := plin% (readTT d)
  rw [offKer, L.map_sub, L.map_sub, hd.read_castTT, hd.read_long, sub_zero, sub_self]

lemma test_cmp (hd : Bright d) (h : Tri HP) :
    contract4 (test₀ d.m d.p) (cmp d h) = 0 := hd.test_offKer _

lemma read_cmp (hd : Bright d) (h : Tri HP) :
    readTT d (cmp d h) = 0 := hd.read_offKer _

lemma kin_offKer (hd : Bright d) (a : Pot) :
    kin d.m d.p (offKer d a) = kin d.m d.p a := by
  rw [offKer, (LiftAPI.linear_kin ..).map_sub, (LiftAPI.linear_kin ..).map_sub,
    kin_long, hd.kin_castTT, sub_zero, sub_zero]

lemma cmp_kin (hd : Bright d) (a : Pot) :
    cmp d (kin d.m d.p a) = offKer d a := by
  let h := kin d.m d.p a
  have zk : kin d.m d.p (cmp d h) = h := by
    have ho : obstruction d.m d.n h = 0 := by
      unfold h
      rw [← hd.freq_eq, KineticAPI.obstruction_kin hd.light.det _ hd.dot_n]
    rw [cmp, hd.kin_offKer, ← hd.freq_eq, KineticAPI.kin_nullSolve hd.light.det hd.t_ne hd.dot_n
       (kin_low ..) (by rw [hd.freq_eq]; exact kin_div ..),
      ho, (KineticAPI.linear_obstructLift ..).map_zero, sub_zero]
  have hr : readTT d (cmp d h - offKer d a) = 0 := by
    rw [(plin% (readTT d)).map_sub, hd.read_cmp, hd.read_offKer, sub_zero]
  apply sub_eq_zero.mp
  rw [← hd.cast_read (a := cmp d h - offKer d a), hr, (plin% (castTT d)).map_zero]
  · rw [(LiftAPI.linear_kin ..).map_sub, hd.kin_offKer, zk, sub_self]
  · rw [(linear_contract LorAlg _).map_sub, hd.test_cmp, hd.test_offKer, sub_self]

omit [LiftAPI] in
lemma cok_kin (hd : Bright d) (a : Pot) :
    cok d (kin d.m d.p a) = 0 := by
  rw [cok, ← hd.freq_eq, KineticAPI.obstruction_kin hd.light.det _ hd.dot_n,
    (plin% (bra d)).map_zero, smul_zero]

lemma kin_cmp (hd : Bright d) {h : Tri HP}
    (hlo : lowSlot (colegs d.m) h = 0) (hc : contract4 d.p h = 0) :
    h = kin d.m d.p (cmp d h) -
      vec d.m d.p 0 • obstructLift d.m d.n (ket d (cok d h)) := by
  have hk := KineticAPI.kin_nullSolve hd.light.det hd.t_ne hd.dot_n hlo
    (by rwa [hd.freq_eq])
  rw [hd.freq_eq] at hk
  rw [cmp, hd.kin_offKer, hk, cok, (plin% (ket d)).map_smul,
    hd.ket_bra (KineticAPI.tt_obstruction _ hd.dot_n _),
    (KineticAPI.linear_obstructLift ..).map_smul, smul_smul, mul_neg,
    mul_inv_cancel₀ hd.light.vec_time_ne, neg_one_smul, sub_neg_eq_add, sub_add_cancel]

lemma kin_cmp_eq (hd : Bright d) {h : Tri HP}
    (hlo : lowSlot (colegs d.m) h = 0) (hc : contract4 d.p h = 0) (ho : cok d h = 0) :
    kin d.m d.p (cmp d h) = h := by
  have hk := hd.kin_cmp hlo hc
  rw [ho, (plin% (ket d)).map_zero, (KineticAPI.linear_obstructLift ..).map_zero, smul_zero,
    sub_zero] at hk
  exact hk.symm

end Bright

/-! ### Mixed (nonnull) momentum

We also let the test vector vary: this makes it easy to use a
specific oblique gauge with good extension across the slab.
-/

/-- Alternative mixed row (at a chosen test vector). -/
def oblique (m : Mat 4 4) (p v : V 4) (h : Tri HP) : Pot :=
  (quad m p)⁻¹ • (pole m p h - long4 p (contract4 v (pole m p h)))

omit [KineticAPI] in
lemma test_oblique (m : Mat 4 4) {v : V 4} (hv : dot4 p v = 1) (h : Tri HP) :
    contract4 v (oblique m p v h) = 0 := by
  rw [oblique, (linear_contract LorAlg _).map_smul, (linear_contract LorAlg _).map_sub,
    contract_long, hv, one_smul, sub_self, smul_zero]

omit [KineticAPI] in
lemma linear_long (E : Type) [AddCommGroup E] [Module ℝ E] (p : V 4) :
    IsLinearMap ℝ (long4 (E := E) p) := by poly_fam

lemma oblique_kin (hm : m.det ≠ 0) (hp : quad m p ≠ 0)
    {v : V 4} (hv : dot4 p v = 1) (a : Pot) :
    oblique m p v (kin m p a) = a - long4 p (contract4 v a) := by
  rw [oblique, KineticAPI.pole_kin hm,
    (linear_contract LorAlg _).map_sub, (linear_contract LorAlg _).map_smul,
    contract_long, hv, one_smul, (linear_long LorAlg _).map_sub, (linear_long LorAlg _).map_smul,
    sub_sub_sub_cancel_right, ← smul_sub, inv_smul_smul₀ hp]

lemma kin_oblique (hm : m.det ≠ 0) (hp : quad m p ≠ 0) (v : V 4)
    {h : Tri HP} (hlo : lowSlot (colegs m) h = 0) (hc : contract4 p h = 0) :
    kin m p (oblique m p v h) = h := by
  have L := plin% (kin m p)
  rw [oblique, L.map_smul, L.map_sub, KineticAPI.kin_pole hm hlo hc, kin_long, sub_zero,
    inv_smul_smul₀ hp]

omit [KineticAPI] in
lemma test_cmpMix (m : Mat 4 4) (hp : p ≠ 0) (h : Tri HP) :
    contract4 (test p) (cmpMix m p h) = 0 := test_oblique m (dot_test hp) h

lemma cmpMix_kin (hm : m.det ≠ 0) (hp : quad m p ≠ 0) (a : Pot) :
    cmpMix m p (kin m p a) = a - long4 p (contract4 (test p) a) := by
  have h : p ≠ 0 := by
    rintro rfl
    apply hp
    rw [← dotQ_self, dotQ]
    generalize vec m 0 = x
    vring
  exact oblique_kin hm hp (dot_test h) a

lemma kin_cmpMix (hm : m.det ≠ 0) (hp : quad m p ≠ 0)
    {h : Tri HP} (hlo : lowSlot (colegs m) h = 0) (hc : contract4 p h = 0) :
    kin m p (cmpMix m p h) = h := kin_oblique hm hp (test p) hlo hc

/-! ## Transport identities -/

section Linear
omit [KineticAPI]

lemma kinM (p : V 4) (a : Pot) : IsLinearMap ℝ (fun m => kin m p a) := by poly_fam
lemma kinQ (m : Mat 4 4) (a : Pot) : IsLinearMap ℝ (fun p => kin m p a) := by poly_fam
lemma kinA (m : Mat 4 4) (p : V 4) : IsLinearMap ℝ (kin m p) := by poly_fam
lemma cokL (d : Prism) : IsLinearMap ℝ (cok d) := by poly_fam
lemma dotQL (m : Mat 4 4) (p : V 4) : IsLinearMap ℝ (dotQ m p) := by poly_fam
lemma dotQR (m : Mat 4 4) (p : V 4) : IsLinearMap ℝ (fun q => dotQ m q p) := by poly_fam

lemma kin_exchange (m : Mat 4 4) (p q : V 4) (z : LorAlg) :
    kin m q (long4 p z) = -kin m p (long4 q z) := by
  rw [kin, kin, show wedgeK q (long4 p z) = -wedgeK p (long4 q z) by vring,
    (plin% (hWedge (colegs m))).map_neg]

end Linear

namespace Bright

lemma cok_angle (hd : Bright d) {a : Pot} (ha : kin d.m d.p a = 0) (ζ : V 4) :
    cok d (kin d.m ζ a) =
      (dotQ d.m ζ d.p / vec d.m d.p 0) • readTT d a := by
  have repr := KineticAPI.null_kernel hd.light.det hd.t_ne hd.dot_n (a := a)
    (by rwa [hd.freq_eq])
  rw [hd.freq_eq] at repr
  nth_rw 1 [repr]
  rw [(kinA ..).map_add, (cokL d).map_add, kin_exchange, (cokL d).map_neg,
    hd.cok_kin, neg_zero, add_zero]
  rw [cok, KineticAPI.obstruction_wave hd.light.det ζ _ hd.dot_n,
    (plin% (bra d)).map_smul, KineticAPI.tt_readWave _ _ hd.dot_n, readTT,
    dotQ, dot_contract, ← hd.vec_ray, smul_smul, neg_mul_neg, div_eq_inv_mul]

end Bright

/-! ### Variation of coframe

Move the frequency by keeping its internal coordinates fixed.
In the kernel, amplitudes continue linearly under this variation:
use the explicit wave lift plus longitudinal with the coframe
replaced. Thus the corresponding derivative of the kinetic symbol,
applied to such an amplitude, is in the image of the symbol.

We write the coefficient argument without limits. -/

def moved (m : Mat 4 4) (p : V 4) (f : Mat 4 4) : V 4 :=
  pull₁ f (pull₁ m⁻¹ p)

omit [KineticAPI] in
lemma sweep_eq (m : Mat 4 4) (p : V 4) (f : Mat 4 4) :
    sweep m p f = dotQ m (moved m p f) p := by
  rw [sweep, inside, dotQ, moved]
  generalize pull₁ m⁻¹ p = x, vec m p = y
  vring

omit [KineticAPI] in
lemma kin_first {m f : Mat 4 4} {p ζ : V 4} {a c : Pot}
    (hf : kin f ζ c = 0)
    (hs : kin (m + f) (p + ζ) (a + c) = 0) (ht : kin (m - f) (p - ζ) (a - c) = 0) :
    kin f p a + kin m ζ a + kin m p c = 0 := by
  apply (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp
  have e := sub_eq_zero.mpr (hs.trans ht.symm)
  simp only [(kinM ..).map_add, (kinM ..).map_sub, (kinQ ..).map_add, (kinQ ..).map_sub,
    (kinA ..).map_add, (kinA ..).map_sub, hf] at e
  rw [← e, two_smul]
  abel

lemma Light.kin_var [LiftAPI] (hp : Light m p) {a : Pot} (ha : kin m p a = 0)
    (f : Mat 4 4) :
    ∃ c, kin f p a + kin m (moved m p f) a + kin m p c = 0 := by
  obtain ⟨t,n,ht,hn,rfl⟩ := KineticAPI.exists_freq hp.det hp.2.1 hp.2.2
  have hmoved : moved m (freq m t n) f = freq f t n := by
    rw [moved, int_freq hp.det]; rfl
  rw [hmoved]
  let v := readWave m t n a
  let b := t⁻¹ • pull₁ m⁻¹ a 0
  let A (g : Mat 4 4) := waveA g t n v + long4 (freq g t n) b
  have hrepr : A m = a := (KineticAPI.null_kernel hp.det ht hn ha).symm
  have eq (g : Mat 4 4) : kin g (freq g t n) (A g) = 0 := by
    unfold A
    rw [(kinA ..).map_add, LiftAPI.kin_wave _ _ hn, kin_long, add_zero]
  have L : IsLinearMap ℝ A := by unfold A; poly_fam
  have Lp : IsLinearMap ℝ (fun g => freq g t n) := by poly_fam
  refine ⟨A f, kin_first (eq f) ?_ ?_⟩
  · simpa only [Lp.map_add, L.map_add, hrepr] using eq (m + f)
  · simpa only [Lp.map_sub, L.map_sub, hrepr] using eq (m - f)

lemma Bright.cok_speed [LiftAPI] (hd : Bright d) {a : Pot}
    (ha : kin d.m d.p a = 0) (f : Mat 4 4) :
    cok d (kin f d.p a) = (-speed d.m d.p f) • readTT d a := by
  obtain ⟨c,e⟩ := hd.light.kin_var ha f
  have h := congrArg (cok d) e
  rw [(cokL d).map_add, (cokL d).map_add, hd.cok_kin, add_zero, hd.cok_angle ha,
    (cokL d).map_zero] at h
  rw [neg_smul, speed, sweep_eq]
  exact eq_neg_of_add_eq_zero_left h

/-! ### Dispersion

This is second order reduction at a conormal shift ζ of p.
First we read obstruction on closed allowed sources using the
numerator of the inverse (the pole identity). Then the reduced
symbol calculation requires only the same pole identity and its
polarization.
-/

omit [KineticAPI] in
lemma quad_add (m : Mat 4 4) (p q : V 4) :
    quad m (p+q) = quad m p + 2 * dotQ m q p + quad m q := by
  rw [← dotQ_self, (dotQL ..).map_add, (dotQR ..).map_add,
    (dotQR ..).map_add, dotQ_self, dotQ_self, dotQ_symm m p q]
  ring

lemma pole_kin (hm : m.det ≠ 0) (p : V 4) (a : Pot) :
    pole m p (kin m p a) =
      quad m p • a - long4 p (contract4 (vec m p) a) :=
  KineticAPI.pole_kin hm p a

lemma pole_kin_add (hm : m.det ≠ 0) (p q : V 4) (a : Pot) :
    pole m p (kin m q a) + pole m q (kin m p a) =
      (2 * dotQ m q p) • a -
        long4 p (contract4 (vec m q) a) - long4 q (contract4 (vec m p) a) := by
  have P : IsBilinearMap ℝ (pole m) := by poly_fam
  have e := pole_kin hm (p + q) a
  simp only [P.add_left, (kinQ ..).map_add, P.add_right, pole_kin hm, quad_add, add_smul,
    (plin% (vec m)).map_add, Rules.bi.contract4.add_left, Rules.bi.long4.add_left,
    Rules.bi.long4.add_right] at e
  -- cancel diagonal terms
  apply sub_eq_zero.mp
  rw [← sub_eq_zero.mpr e]
  abel

omit [KineticAPI] in
lemma long_inj {E : Type} [AddCommGroup E] [Module ℝ E] (hp : p ≠ 0) :
    Function.Injective (long4 (E := E) p) := by
  intro x y h
  have e := congrArg (contract4 (test p)) h
  rwa [contract_long, contract_long, dot_test hp, one_smul, one_smul] at e

lemma Light.pole (hp : Light m p) (a : Pot) :
    Wave.pole m p (kin m p a) = -long4 p (contract4 (vec m p) a) := by
  rw [pole_kin hp.det, hp.2.2, zero_smul, zero_sub]

lemma Light.annihilates (hp : Light m p) {a : Pot} (ha : kin m p a = 0) :
    contract4 (vec m p) a = 0 := by
  have e := hp.pole a
  rw [ha, (KineticAPI.linear_pole ..).map_zero, eq_comm, neg_eq_zero] at e
  exact long_inj hp.2.1 (e.trans (linear_long _ _).map_zero.symm)

lemma Light.pole_on (hp : Light m p) {a : Pot} (ha : kin m p a = 0) (q : V 4) :
    Wave.pole m p (kin m q a) =
      (2 * dotQ m q p) • a - long4 p (contract4 (vec m q) a) := by
  have e := pole_kin_add hp.det p q a
  simp only [ha, (KineticAPI.linear_pole ..).map_zero, add_zero, hp.annihilates ha,
    (linear_long LorAlg _).map_zero, sub_zero] at e
  exact e

omit [KineticAPI] in
lemma contract_kin_exchange (m : Mat 4 4) (p q : V 4) (a : Pot) :
    contract4 p (kin m q a) = -contract4 q (kin m p a) := by
  have e := kin_div m (p+q) a
  rw [(kinQ ..).map_add, Rules.bi.contract4.add_left,
    Rules.bi.contract4.add_right, Rules.bi.contract4.add_right,
    kin_div, kin_div, add_zero, zero_add] at e
  exact eq_neg_of_add_eq_zero_left e

omit [KineticAPI] in
lemma contract_kin {a : Pot} (ha : kin m p a = 0) (q : V 4) :
    contract4 p (kin m q a) = 0 := by
  rw [contract_kin_exchange, ha, (linear_contract HP _).map_zero, neg_zero]

namespace Bright
variable [LiftAPI]

lemma read_pole (hd : Bright d) {h : Tri HP}
    (hlo : lowSlot (colegs d.m) h = 0) (hc : contract4 d.p h = 0) :
    readTT d (pole d.m d.p h) = (2 * vec d.m d.p 0) • cok d h := by
  let a := castTT d (cok d h)
  let q : V 4 := join 1 0
  let k := kin d.m q a
  have dq : dotQ d.m q d.p = vec d.m d.p 0 := by
    rw [dotQ]
    generalize vec d.m d.p = v
    unfold q
    vring
  have ha := hd.kin_castTT (cok d h)
  have ko : cok d k = cok d h := by
    rw [show k = kin d.m q (castTT d (cok d h)) by rfl, hd.cok_angle ha, hd.read_castTT, dq,
      div_self hd.light.vec_time_ne, one_smul]
  have hz : kin d.m d.p (cmp d (h - k)) = h - k := by
    apply hd.kin_cmp_eq
    · rw [(plin% (lowSlot (colegs d.m))).map_sub, hlo, kin_low, sub_zero]
    · rw [(linear_contract HP _).map_sub, hc, contract_kin ha, sub_zero]
    · rw [(cokL d).map_sub, ko, sub_self]
  have L := plin% (readTT d)
  have e : readTT d (pole d.m d.p h) = readTT d (pole d.m d.p k) := by
    apply sub_eq_zero.mp
    rw [← L.map_sub, ← (KineticAPI.linear_pole ..).map_sub, ← hz, hd.light.pole,
      L.map_neg, hd.read_long, neg_zero]
  rw [e, hd.light.pole_on ha, L.map_sub, hd.read_long, sub_zero, L.map_smul,
    hd.read_castTT, dq]

lemma reduced_quad (hd : Bright d) {a : Pot} (ha : kin d.m d.p a = 0)
    {ζ : V 4} (hζ : dotQ d.m ζ d.p = 0) :
    (2 * vec d.m d.p 0) • cok d (kin d.m ζ (cmp d (kin d.m ζ a))) =
      -quad d.m ζ • readTT d a := by
  let b := cmp d (kin d.m ζ a)
  have e : kin d.m d.p b = kin d.m ζ a :=
    hd.kin_cmp_eq (kin_low ..) (contract_kin ha _)
      (by rw [hd.cok_angle ha, hζ, zero_div, zero_smul])
  have hc : contract4 d.p (kin d.m ζ b) = 0 := by
    rw [contract_kin_exchange, e, kin_div, neg_zero]
  have g := congrArg (pole d.m d.p) e
  rw [hd.light.pole, hd.light.pole_on ha, hζ, mul_zero, zero_smul, zero_sub, neg_inj] at g
  have k := long_inj hd.light.2.1 g
  have e' : pole d.m d.p (kin d.m ζ b) =
      -(quad d.m ζ • a) - long4 d.p (contract4 (vec d.m ζ) b) := by
    have t := pole_kin_add hd.light.det d.p ζ b
    rw [e, pole_kin hd.light.det, hζ, mul_zero, zero_smul, k] at t
    rw [← eq_sub_iff_add_eq] at t
    rw [t]
    abel
  have L := plin% (readTT d)
  rw [← hd.read_pole (kin_low ..) hc, e', L.map_sub, hd.read_long, sub_zero,
    L.map_neg, L.map_smul, neg_smul]

lemma cok_dispersion (hd : Bright d) {a : Pot}
    (ha : kin d.m d.p a = 0) {η ζ : V 4}
    (hη : dotQ d.m η d.p = 0) (hζ : dotQ d.m ζ d.p = 0) :
    cok d (kin d.m ζ (cmp d (kin d.m η a))) +
        cok d (kin d.m η (cmp d (kin d.m ζ a))) =
      (-dotQ d.m η ζ / vec d.m d.p 0) • readTT d a := by
  have h : dotQ d.m (ζ+η) d.p = 0 := by rw [(dotQR ..).map_add, hζ, hη, add_zero]
  have t := hd.reduced_quad ha h
  simp only [(kinQ ..).map_add, (kinA ..).map_add, (plin% (cmp d)).map_add,
    (cokL d).map_add, smul_add, hd.reduced_quad ha hζ, hd.reduced_quad ha hη,
    quad_add, neg_add, add_smul] at t
  have r := hd.light.vec_time_ne
  apply smul_right_injective _ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) r)
  have e (x : ℝ) : 2 * vec d.m d.p 0 * (-x / vec d.m d.p 0) = -(2 * x) := by
    rw [mul_assoc, mul_div_cancel₀ _ r, mul_neg]
  dsimp only
  rw [smul_smul, e, smul_add]
  apply sub_eq_zero.mp
  rw [← sub_eq_zero.mpr t]
  abel

end Bright

/-! ## The aligned source -/

section
omit [KineticAPI]

lemma strike_flat {p v : V 4} (hp : mdot p p = 0) (hv : mdot v p = 0) :
    hWedge flatLegs (wedgeK p (long4 v (skew (raiseSlot v) (raiseSlot p)))) =
      -(mdot v v) • long4 (raiseSlot p) ((0, raiseSlot p) : HP) := by
  -- Preload one variable so leading monomials can be coprime.
  vring_mod [show v 3 = v 3 by rfl, hp, hv]

lemma pull_long {E : Type} [AddCommGroup E] [Module ℝ E] (m : Mat 4 4) (v : V 4) (z : E) :
    pull₁ m (long4 v z) = long4 (pull₁ m v) z := FormCalc.pull₁_rank1 ..

lemma push_long {E : Type} [AddCommGroup E] [Module ℝ E] (m : Mat 4 4) (v : V 4) (z : E) :
    push m (long4 v z) = long4 (push m v) z := FormCalc.push_rank1 ..

lemma pull₃L {E : Type} [AddCommGroup E] [Module ℝ E] (m : Mat 4 4) :
    IsLinearMap ℝ (pull₃ (E := E) m) := by poly_fam

lemma push_inside (m : Mat 4 4) (p : V 4) :
    push m⁻¹ (inside m p) = vec m p := rfl

lemma ppH_as (m : Mat 4 4) (p : V 4) :
    ppH m p = long4 (vec m p) (0, inside m p) := by
  funext i
  change (0, vec m p i • inside m p) = (vec m p i • 0, _)
  rw [smul_zero]

lemma flat_ppH (hm : m.det ≠ 0) (p : V 4) :
    pull₃ m (long4 (inside m p) ((0, inside m p) : HP)) =
      m.det • ppH m p := by
  rw [pull₃_inv_formula m hm, push_long, push_inside, ppH_as]

lemma kin_flat (hm : m.det ≠ 0) (p v : V 4) (n : LorAlg) :
    kin m p (long4 v n) =
      pull₃ m (hWedge flatLegs
        (wedgeK (pull₁ m⁻¹ p) (long4 (pull₁ m⁻¹ v) n))) := by
  rw [← pull_long, ← pull₂_wedgeK_lor, ← pull₁_colegs_inv hm, hWedge_pull, ← pull₃_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm), pull₃_one]
  rfl

lemma dotQ_co (m : Mat 4 4) (p q : V 4) :
    dotQ m p q = mdot (pull₁ m⁻¹ p) (pull₁ m⁻¹ q) := by
  rw [dotQ_inside, inside, inside]
  generalize pull₁ m⁻¹ p = x, pull₁ m⁻¹ q = y
  vring

lemma strike_kin₀ (hm : m.det ≠ 0) {v : V 4} (hp : quad m p = 0) (hv : dotQ m v p = 0) :
    kin m p (long4 v (skew (inside m v) (inside m p))) =
      -(quad m v * m.det) • ppH m p := by
  rw [dotQ_co] at hv
  rw [kin_flat hm, inside, inside, strike_flat hp hv,
    (pull₃L (E := HP) m).map_smul, ← inside, flat_ppH hm, smul_smul, neg_mul]
  rfl

lemma kin_span (m : Mat 4 4) (p v ζ : V 4) (s t : ℝ)
    (e : ζ = s • p + t • v) (x : V 4) (hx : dot4 ζ x = 1) (n : LorAlg) :
    kin m ζ (long4 (dot4 x p • v - dot4 x v • p) n) =
      kin m p (long4 v n) := by
  have en : s * dot4 x p + t * dot4 x v = 1 := by
    rw [← hx, e]; vring
  have L := plin% (fun u => long4 u n)
  simp only [e, L.map_sub, L.map_smul, (kinQ ..).map_add, (kinQ ..).map_smul, (kinA ..).map_sub,
    (kinA ..).map_smul, kin_long, smul_zero, sub_zero, zero_sub]
  rw [kin_exchange m p v, smul_neg, smul_neg, smul_neg, neg_neg, smul_smul, smul_smul,
    ← add_smul, en, one_smul]

lemma Bright.strike_kin (hd : Bright d) {ζ : V 4} (hne : ζ ≠ 0)
    (s t : ℝ) (hζ : ζ = s • d.p + t • d.v) :
    kin d.m ζ (strike d ζ) = ppH d.m d.p := by
  rw [strike]
  have h := mul_ne_zero hd.spacelike.ne' hd.light.det
  rw [(kinA ..).map_smul, kin_span _ _ _ _ s t hζ _ (dot_test hne),
    strike_kin₀ hd.light.det hd.light.2.2 hd.transverse,
    smul_smul, neg_mul_neg, inv_mul_cancel₀ h, one_smul]

lemma Kills.smul {p : V 4} {a : LorAlg} (ha : Kills p a) (s : ℝ) :
    Kills p (s • a) := by
  change (s • a).act p = 0 ∧ (s • a).dual.act p = 0
  rw [Rules.bi.LorAlg.act.smul_left, (plin% LorAlg.dual).map_smul,
    Rules.bi.LorAlg.act.smul_left, ha.1, ha.2, smul_zero]
  exact ⟨rfl, rfl⟩

lemma Kills.skew {p v : V 4} (hp : mdot p p = 0) (hv : mdot v p = 0) :
    Kills p (CEFE.skew v p) := by
  constructor
  · rw [show (CEFE.skew v p).act p = mdot p p • v - mdot v p • p by vring,
      hp, hv, zero_smul, zero_smul, sub_zero]
  · vring

lemma Bright.strike_kills (hd : Bright d) (ζ : V 4) (i : Fin 4) :
    Kills (inside d.m d.p) (strike d ζ i) := by
  apply Kills.smul
  apply Kills.smul
  exact Kills.skew (by rw [← dotQ_inside, dotQ_self, hd.light.2.2])
    (by rw [← dotQ_inside, hd.transverse])

lemma read_sq {p : V 4} (hp : mdot p p = 0) (i : Fin 3) :
    Kills p (readH (long4 p (0, p)) i) := by
  constructor <;> fin_cases i <;> vring_mod [hp]

lemma pp_allowed_det (hm : m.det ≠ 0) (p : V 4) :
    lowSlot (colegs m) (ppH m p) = 0 := by
  have alg (u v : V 4) :
      lowSlot (colegs m) (long4 v ((0, u) : HP)) = (skew (m *ᵥ v) u).dual := by vring
  rw [ppH_as, alg, ← inside_eq hm]
  exact (show ∀ x, (skew x x).dual = 0 by intro; vring) _

lemma Light.pp_allowed (hp : Light m p) :
    lowSlot (colegs m) (ppH m p) = 0 := pp_allowed_det hp.det p

lemma Light.pp_kills (hp : Light m p) (i : Fin 3) :
    Kills (inside m p) (readAt m (ppH m p) i) := by
  have h := congrArg (pull₃ m⁻¹) (flat_ppH hp.det p)
  rw [← pull₃_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det), pull₃_one,
    (pull₃L (E := HP) _).map_smul] at h
  have e : pull₃ m⁻¹ (ppH m p) = m.det⁻¹ • long4 (inside m p) (0, inside m p) := by
    rw [h, inv_smul_smul₀ hp.det]
  rw [readAt, e, (plin% readH).map_smul, Pi.smul_apply]
  apply Kills.smul
  exact read_sq (by rw [← dotQ_inside, dotQ_self, hp.2.2]) i

end

lemma Bright.cok_pp (hd : Bright d) : cok d (ppH d.m d.p) = 0 := by
  rw [← hd.strike_kin hd.light.2.1 1 0 (by simp), hd.cok_kin]

/-! ## Flux and paired symbols -/

omit [KineticAPI] in
lemma JC_polar [EngineAPI] (e : Frm (V 4)) (a c : Pot) :
    JC e a c = waveCurrent e (a+c) - waveCurrent e a - waveCurrent e c := by
  have eq (x) : waveCurrent e x = (2⁻¹ : ℝ) • JC e x x := rfl
  simp only [eq, (Rules.bi.JC e).add_left, (Rules.bi.JC e).add_right, EngineAPI.JC_symm e c a]
  module

omit [KineticAPI] in
lemma dotPol_pos {v : Pol} (hv : v ≠ 0) : 0 < dotPol v v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  rw [dotPol_eq]
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨(i,j), Finset.mem_univ _, mul_self_pos.mpr hj⟩

omit [KineticAPI] in
lemma dot4_symm (p q : V 4) : dot4 p q = dot4 q p := by vring

namespace Light
variable [LiftAPI]

lemma current_pp (hp : Light m p) {a : Pot} (ha : kin m p a = 0) :
    ∃ r : ℝ, waveCurrent (colegs m) a = r • pp m p ∧ (wedgeK p a ≠ 0 → 0 < m.det * r) := by
  obtain ⟨t,n,ht,hn,rfl⟩ := KineticAPI.exists_freq hp.det hp.2.1 hp.2.2
  let v := readWave m t n a
  have hv : tt n v = v := KineticAPI.tt_readWave m t hn a
  let z := t⁻¹ • pull₁ m⁻¹ a 0
  have e : a = waveA m t n v + long4 (freq m t n) z :=
    KineticAPI.null_kernel hp.det ht hn ha
  refine ⟨dotPol v v / 4 * m.det, ?_, fun hx => ?_⟩
  · rw [e, KineticAPI.current_long (LiftAPI.kin_wave _ _ hn _),
      LiftAPI.current_wave hp.det _ hn, hv, smul_smul, pp, vec, inside, dualVec_freq hp.det,
      raise_freq hp.det]
  · have hne : v ≠ 0 := by
      intro h0
      apply hx
      rw [e, h0, (LiftAPI.linear_waveA ..).map_zero, zero_add]
      exact (show ∀ q (x : LorAlg), wedgeK q (long4 q x) = 0 by intros; vring) (freq m t n) z
    rw [mul_left_comm]
    exact mul_pos (div_pos (dotPol_pos hne) (by norm_num)) (mul_self_pos.mpr hp.det)

lemma flux_pos (hp : Light m p) {a : Pot}
    (ha : kin m p a = 0) (hx : wedgeK p a ≠ 0) :
    0 < m.det * waveCurrent (colegs m) a 0 0 := by
  obtain ⟨r,e,h⟩ := hp.current_pp ha
  rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  exact mul_pos (h hx) hp.pp_time

variable [EngineAPI]

lemma JC_pp (hp : Light m p) {a c : Pot}
    (ha : kin m p a = 0) (hc : kin m p c = 0) :
    JC (colegs m) a c = readPP m p (JC (colegs m) a c) • pp m p := by
  obtain ⟨_,e,_⟩ := hp.current_pp ha
  obtain ⟨_,f,_⟩ := hp.current_pp hc
  obtain ⟨_,g,_⟩ := hp.current_pp (a := a + c) (by rw [(kinA ..).map_add, ha, hc, add_zero])
  rw [JC_polar, g, e, f, ← sub_smul, ← sub_smul, hp.cross_pair]

lemma variation (hp : Light m p) {a c : Pot}
    (ha : kin m p a = 0) (hc : kin m p c = 0) (f : Mat 4 4) :
    pair13 a (kin f p c) =
      (sweep m p f * readPP m p (JC (colegs m) a c)) • inside m p := by
  obtain ⟨b,e⟩ := hp.kin_var hc f
  have he := congrArg (pair13 a) e
  have hz : pair13 a (kin m p b) = 0 := KineticAPI.pair_kin ha b
  rw [Rules.bi.pair13.add_right, hz, add_zero, Rules.bi.pair13.add_right,
    (plin% (pair13 a)).map_zero, EngineAPI.pair13_kin a m, hp.JC_pp ha hc,
    (linear_contract (V 4) _).map_smul, pp, contract_long,
    dot4_symm (vec m p), ← dotQ, ← sweep_eq,
    smul_smul, mul_comm _ (sweep m p f), ← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

end Light

/-! ## Torsion response -/

section
omit [KineticAPI]

lemma torsion_closed {a : Pot} (ha : kin m p a = 0) :
    w12 (· • ·) p (torsionSrc m a) = 0 := by
  rw [kin_eq] at ha
  rw [torsionSrc]
  generalize kinetic (colegs m) a = q at ha ⊢
  have e : w12 (· • ·) p (map₂ Prod.fst q) = Prod.fst ∘ w12 (· • ·) p q := by
    funext i; fin_cases i <;> rfl
  rw [e, ha]; rfl

lemma torsion_exact (v : V 4) (q : Two (V 4)) (hv : dot4 p v = 1)
    (hq : w12 (· • ·) p q = 0) :
    wedgeK p (ctr₂ v q) = q := by
  let i (r : Tri (V 4)) : Two (V 4) :=
    (-cross3 (tail v) (tail r), long3 (tail v) (r 0) - v 0 • tail r)
  have e : wedgeK p (ctr₂ v q) + i (w12 (· • ·) p q) = dot4 p v • q := by vring
  rwa [hq, show i 0 = 0 by vring, add_zero, hv, one_smul] at e

lemma wedge_torso {a : Pot} (ha : kin m p a = 0) {v : V 4} (hv : dot4 p v = 1) :
    wedgeK p (colegs (torso m v a)) = torsionSrc m a :=
  torsion_exact v _ hv (torsion_closed ha)

lemma ctr_wedgeK (ζ : V 4) (f : Mat 4 4) (v r : V 4) :
    contract4 r (ctr₂ v (wedgeK ζ (colegs f))) =
      dot4 ζ v • (f *ᵥ r) - dot4 ζ r • (f *ᵥ v) := by vring

lemma ctr_torsion (m : Mat 4 4) (c : Pot) (v r : V 4) :
    contract4 r (ctr₂ v (torsionSrc m c)) =
      (contract4 v c).act (m *ᵥ r) - (contract4 r c).act (m *ᵥ v) := by vring

lemma act_skew (x : LorAlg) (v r : V 4) :
    mdot v (x.act r) = -mdot (x.act v) r := by vring

/-- Test against the null direction. All error terms are visible,
for later use when torsion is solved modulo lower orders. -/
lemma speed_torsion (hm : m.det ≠ 0) (p ζ v : V 4) (f : Mat 4 4) (c : Pot) (s : ℝ) :
    mdot (inside m p) (contract4 (vec m p) (ctr₂ v (wedgeK ζ (colegs f) -
      s • torsionSrc m c))) =
    dot4 ζ v * sweep m p f - dotQ m ζ p * mdot (inside m p) (f *ᵥ v) -
      s * mdot ((contract4 (vec m p) c).act (inside m p)) (m *ᵥ v) := by
  have ctr : IsLinearMap ℝ (ctr₂ (E := V 4) v) := by poly_fam
  have L := linear_contract (V 4) (vec m p)
  have D := plin% (mdot (inside m p))
  have skew (x : LorAlg) (u : V 4) : mdot u (x.act u) = 0 := by vring
  rw [ctr.map_sub, ctr.map_smul, L.map_sub, L.map_smul, ctr_wedgeK, ctr_torsion, ← inside_eq hm]
  simp only [D.map_sub, D.map_smul, skew, smul_eq_mul, zero_sub, act_skew, neg_neg]
  rfl

end

lemma Light.sweep_zero (hp : Light m p) {a : Pot} (ha : kin m p a = 0)
    {f : Mat 4 4} (s : ℝ) (hf : wedgeK p (colegs f) = s • torsionSrc m a) :
    sweep m p f = 0 := by
  have e := speed_torsion hp.det p p (test p) f a s
  rw [hf, sub_self, dot_test hp.2.1, one_mul, dotQ_self, hp.2.2, zero_mul, sub_zero,
    hp.annihilates ha] at e
  have l := plin% (ctr₂ (E := V 4) (test p))
  have z (u v : V 4) : mdot (LorAlg.act 0 u) v = 0 := by vring
  rw [l.map_zero, (linear_contract (V 4) _).map_zero,
    (plin% (mdot (inside m p))).map_zero, z, mul_zero, sub_zero] at e
  exact e.symm

theorem makeAPI [LiftAPI] [EngineAPI] : API where
  dot_test := dot_test
  dot_test₀ := Light.dot_test₀
  index_ne := Light.index_ne
  vec_time_ne := Light.vec_time_ne
  time_ne := Light.time_ne
  pp_time := Light.pp_time
  dotQ_symm := dotQ_symm
  dotQ_self := dotQ_self
  cross_pair := Light.cross_pair
  kin_castTT := Bright.kin_castTT
  test_castTT := Bright.test_castTT
  read_castTT := Bright.read_castTT
  read_long := Bright.read_long
  test_cmp := Bright.test_cmp
  read_cmp := Bright.read_cmp
  cmp_kin := Bright.cmp_kin
  cok_kin := Bright.cok_kin
  kin_cmp := Bright.kin_cmp
  test_cmpMix m _ hp := test_cmpMix m hp
  cmpMix_kin hm _ hp := cmpMix_kin hm hp
  kin_cmpMix hm _ hp := kin_cmpMix hm hp
  cok_angle := Bright.cok_angle
  cok_speed := Bright.cok_speed
  cok_dispersion := Bright.cok_dispersion
  strike_kin := Bright.strike_kin
  pp_allowed := Light.pp_allowed
  cok_pp := Bright.cok_pp
  strike_kills := Bright.strike_kills
  pp_kills := Light.pp_kills
  JC_pp := Light.JC_pp
  flux_pos := Light.flux_pos
  variation := Light.variation
  wedge_torso := wedge_torso
  sweep_zero := Light.sweep_zero

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.Sym.makeAPI

/-! ## More optical geometry -/

section
omit [KineticAPI]

def lower (m : Mat 4 4) (x : V 4) : V 4 :=
  pull₁ m (raiseSlot (push m x))

lemma quad_smul (m : Mat 4 4) (p : V 4) (r : ℝ) :
    quad m (r • p) = r^2 * quad m p := by
  rw [← dotQ_self, (dotQR ..).map_smul, (dotQL ..).map_smul, dotQ_self]
  simp only [smul_eq_mul]; ring

lemma ray_shift (hp : quad m p = 0) (q : V 4) (r : ℝ) :
    quad m (q + r • p) = quad m q + 2 * r * dotQ m q p := by
  rw [quad_add, (dotQR ..).map_smul, quad_smul, hp, dotQ_symm m p]
  simp only [smul_eq_mul]; ring

lemma raise_twice (p : V 4) : raiseSlot (raiseSlot p) = p := by vring

lemma lower_vec (hm : m.det ≠ 0) (p : V 4) : lower m (vec m p) = p := by
  have u := isUnit_iff_ne_zero.mpr hm
  rw [lower, vec, dualVec, ← push_mul, Matrix.mul_nonsing_inv _ u, push_one, raise_twice,
    ← pull₁_mul, Matrix.nonsing_inv_mul _ u, pull₁_one]

lemma vec_lower (hm : m.det ≠ 0) (x : V 4) : vec m (lower m x) = x := by
  have u := isUnit_iff_ne_zero.mpr hm
  rw [vec, dualVec, lower, ← pull₁_mul, Matrix.mul_nonsing_inv _ u, pull₁_one, raise_twice,
    ← push_mul, Matrix.nonsing_inv_mul _ u, push_one]

lemma quad_index_zero (hm : m.det ≠ 0) (hp : p ≠ 0) (h : index m p = 0) :
    0 < quad m p := by
  have hn : pull₁ m⁻¹ p ≠ 0 := by
    intro e
    apply hp
    calc
      _ = pull₁ m (pull₁ m⁻¹ p) := by
        rw [← pull₁_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm), pull₁_one]
      _ = 0 := by rw [e]; vring
  rw [← dotQ_self, dotQ_co]
  unfold index at h
  generalize pull₁ m⁻¹ p = x at *
  rw [show mdot x x = dot4 x x - 2 * (x 0)^2 by vring]
  simpa [h] using dot4_pos hn

lemma Light.orth (hp : Light m p) {q : V 4} (hq : dotQ m q p = 0) :
    (∃ a : ℝ, q = a • p) ∨ 0 < quad m q := by
  have hn : index m p ≠ 0 := fun h => (quad_index_zero hp.det hp.2.1 h).ne' hp.2.2
  let r := -(index m q / index m p)
  have e : index m (q + r • p) = 0 := by
    rw [(plin% (index m)).map_add, (plin% (index m)).map_smul, smul_eq_mul]
    simp [r, div_mul_cancel₀ _ hn]
  by_cases h : q + r • p = 0
  · exact .inl ⟨-r, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h⟩
  · exact .inr (by simpa [ray_shift hp.2.2, hq] using quad_index_zero hp.det h e)

lemma Light.collinear (hp : Light m p) {q : V 4} (hq : dotQ m q p = 0) (hn : quad m q = 0) :
    ∃ a : ℝ, q = a • p :=
  (hp.orth hq).resolve_right (fun h => h.ne' hn)

/-! ### A coframe adapted to an optical sheet -/

structure Compass (m : Mat 4 4) (p : V 4) (y z : Frm (V 4)) : Prop where
  thread : Thread m 0
  one : y 1 = p
  orth (i : Fin 4) : i ≠ 0 → dotQ m (y i) p = 0
  dual (i j : Fin 4) : dot4 (y i) (z j) = if i = j then 1 else 0

def span3 (y : Frm (V 4)) (k : V 3) : V 4 :=
  k 0 • y 1 + k 1 • y 2 + k 2 • y 3

def span2 (y : Frm (V 4)) (k : V 2) : V 4 :=
  k 0 • y 2 + k 1 • y 3

/-- The other light covector in the longitudinal plane, normalized
to have pairing 1 with p. Here v is the dual to p in the basis. -/
def rear (m : Mat 4 4) (p v : V 4) : V 4 :=
  lower m v + (-quad m (lower m v) / 2) • p

poly_compile [span3, span2, lower, rear]

lemma euclid_r (x : V 4) : IsLinearMap ℝ (fun q => dot4 q x) := by poly_fam

lemma euclid_dot (x q : V 4) : dot4 x q = x ⬝ᵥ q := by vring

namespace Compass

variable {y z : Frm (V 4)}

lemma dot (h : Compass m p y z) (i : Fin 4) :
    dot4 p (z i) = if i = 1 then 1 else 0 := by
  rw [← h.one, h.dual]; simp only [eq_comm]

lemma null (h : Compass m p y z) : dotQ m p p = 0 := by
  simpa [h.one] using h.orth 1 (by decide)

lemma light (h : Compass m p y z) : Light m p :=
  ⟨h.thread, fun e => by simpa [e,(euclid_r ..).map_zero] using h.dot 1,
   (dotQ_self ..).symm.trans h.null⟩

lemma span3_dot (h : Compass m p y z) (k : V 3) (i : Fin 3) :
    dot4 (span3 y k) (z i.succ) = k i := by
  simp only [span3, (euclid_r ..).map_add, (euclid_r ..).map_smul, h.dual, smul_eq_mul]
  fin_cases i <;> simp +decide only [↓reduceIte, mul_zero, mul_one, add_zero, zero_add] <;> rfl

lemma span2_dot (h : Compass m p y z) (k : V 2) (i : Fin 2) :
    dot4 (span2 y k) (z i.succ.succ) = k i := by
  simp only [span2, (euclid_r ..).map_add, (euclid_r ..).map_smul, h.dual, smul_eq_mul]
  fin_cases i <;> simp +decide only [↓reduceIte, mul_zero, mul_one, add_zero, zero_add] <;> rfl

lemma span3_ne (h : Compass m p y z) {k : V 3} (hk : k ≠ 0) : span3 y k ≠ 0 := by
  intro e
  apply hk
  funext i
  rw [← h.span3_dot k i, e, (euclid_r ..).map_zero]; rfl

lemma bright (h : Compass m p y z) {k : V 2} (hk : k ≠ 0) :
    Bright (m,p,span2 y k) := by
  have e : dotQ m (span2 y k) p = 0 := by
    simp only [span2, (dotQR ..).map_add, (dotQR ..).map_smul,
      h.orth 2 (by decide), h.orth 3 (by decide), smul_zero, add_zero]
  refine ⟨h.light,e,(h.light.orth e).resolve_left ?_⟩
  rintro ⟨a,he⟩
  apply hk
  funext i
  rw [← h.span2_dot k i, he, (euclid_r ..).map_smul, h.dot,
    ite_eq_right (show i.succ.succ ≠ 1 by fin_cases i <;> decide), smul_zero]
  rfl

lemma pair_base (h : Compass m p y z) : dotQ m p (lower m (z 1)) = 1 := by
  rw [dotQ, vec_lower h.light.det, h.dot, ite_eq_left rfl]

lemma pair (h : Compass m p y z) : dotQ m p (rear m p (z 1)) = 1 := by
  rw [rear, (dotQL ..).map_add, h.pair_base, (dotQL ..).map_smul, h.null, smul_zero, add_zero]

lemma rear_light (h : Compass m p y z) : Light m (rear m p (z 1)) := by
  refine ⟨h.thread, fun e => by simpa [e,(dotQL ..).map_zero] using h.pair, ?_⟩
  rw [rear, ray_shift h.light.2.2, dotQ_symm, h.pair_base]; ring

lemma rear_orth (h : Compass m p y z) {i : Fin 4} (hi : 2 ≤ i) :
    dotQ m (y i) (rear m p (z 1)) = 0 := by
  have hi0 : i ≠ 0 := fun e => (by decide : ¬ (2 : Fin 4) ≤ 0) (e ▸ hi)
  have hi1 : i ≠ 1 := fun e => (by decide : ¬ (2 : Fin 4) ≤ 1) (e ▸ hi)
  rw [rear, (dotQL ..).map_add, (dotQL ..).map_smul, h.orth i hi0, dotQ,
    vec_lower h.light.det, h.dual, ite_eq_right hi1, smul_zero, add_zero]

lemma ext (h : Compass m p y z) {u v : V 4}
    (e : ∀ i, dotQ m (y i) u = dotQ m (y i) v) : u = v := by
  let Y : Mat 4 4 := y
  let Z : Mat 4 4 := z
  have e1 : Y * Zᵀ = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change y i ⬝ᵥ z j = _
    rw [← euclid_dot, h.dual]
  have e2 : Y *ᵥ vec m u = Y *ᵥ vec m v := by
    funext i
    change y i ⬝ᵥ vec m u = y i ⬝ᵥ vec m v
    rw [← euclid_dot, ← euclid_dot]
    exact e i
  have g := congrArg (Zᵀ *ᵥ ·) e2
  simp only [Matrix.mulVec_mulVec, mul_eq_one_comm.mp e1, Matrix.one_mulVec] at g
  rw [← lower_vec h.light.det u, g, lower_vec h.light.det]

lemma first_ne (h : Compass m p y z) : dotQ m (y 0) p ≠ 0 := by
  intro e
  apply h.light.2.1
  apply h.ext
  intro i
  rw [(dotQL ..).map_zero]
  by_cases hi : i = 0
  · exact hi ▸ e
  · exact h.orth i hi

lemma span (h : Compass m p y z) {u : V 4} (hu : ∀ i : Fin 4, 2 ≤ i → dotQ m (y i) u = 0) :
    ∃ a b : ℝ, u = b • rear m p (z 1) + a • p := by
  refine ⟨(dotQ m (y 0) u - dotQ m p u * dotQ m (y 0) (rear m p (z 1))) / dotQ m (y 0) p,
    dotQ m p u,h.ext (fun i => ?_)⟩
  rw [(dotQL ..).map_add, (dotQL ..).map_smul, (dotQL ..).map_smul,
    smul_eq_mul, smul_eq_mul]
  by_cases hi : i = 0
  · rw [hi, div_mul_cancel₀ _ h.first_ne]; ring
  rw [h.orth i hi, mul_zero, add_zero]
  by_cases hi' : i = 1
  · rw [hi', h.one, h.pair, mul_one]
  have hi'' : 2 ≤ i := by omega
  rw [hu i hi'', h.rear_orth hi'', mul_zero]

lemma rays (h : Compass m p y z) {u : V 4} (hu : ∀ i : Fin 4, 2 ≤ i → dotQ m (y i) u = 0)
    (hn : quad m u = 0) :
    (∃ a : ℝ, u = a • p) ∨ (∃ b : ℝ, u = b • rear m p (z 1)) := by
  obtain ⟨a,b,rfl⟩ := h.span hu
  rw [ray_shift h.light.2.2, quad_smul, h.rear_light.2.2, mul_zero, zero_add,
    dotQ_symm, (dotQL ..).map_smul, h.pair, smul_eq_mul, mul_one] at hn
  rcases mul_eq_zero.mp hn with hn|rfl
  · exact .inr ⟨b, by rw [(mul_eq_zero.mp hn).resolve_left (by norm_num), zero_smul, add_zero]⟩
  · exact .inl ⟨a, by rw [zero_smul, zero_add]⟩

end Compass

end
end Sym
end ADS.Tube

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
