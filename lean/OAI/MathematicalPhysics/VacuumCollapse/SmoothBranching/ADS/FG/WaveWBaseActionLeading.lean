module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionOutward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionIndicial

/-!
# Leading terms and finite part

Here we deal with the order-three tracefree slot in wall asymptotics,
its symmetries, and compute the finite part of the flux.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG

set_option autoImplicit false

@[expose] public section
noncomputable section

open Collar Cal Filter Ext WAction
open Ext.EE.Spot
open scoped Matrix

variable {F E : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Streets F] [Spots F F] [City F] [Laws F F]
  [Field E] [Algebra F E] [Spots F E] [Laws F E]
  {k h j : Disk F E} {t : F} {w : V3 F} {x : V4 F} [Collar.Theory]

local notation "φ" => algebraMap F E

/-! ## Leading terms of Einstein -/

variable [Factor F E]

theorem OrderM.succ {p} (hh : OrderM p h x)
    (hz : ∀ᶠ y in hood x, z y = 0 → stripM p h y = 0) :
    OrderM (p+1) h x :=
  ((orderM_one hh.strip hz).mul_powZ p).congr hh.eqn.symm

theorem lead_order_proof [EE.Theory] [Algebra ℚ E]
    (hx : z x = 0) (hk : MetricSide k x)
    (hu : ∀ᶠ q in hood x, z q = 0 → UnitNormal k q)
    (hh : SymSide h x) (hl : LeadTF k h x) (o : Kind) {μ} (hμ : nice μ x) :
    OrderM 4 (dT o z μ k h) x ∧ OrderM 4 (T o z μ (k+h) - T o z μ k) x := by
  have hd : OrderM 4 (dT o z μ k h) x := by
    apply (graded_dT o hk.nice hk.det_ne hμ hl.order).succ
    filter_upwards [hk.eventually, hu, hh.eventually, hμ.eventually, hl.lead, hl.order.eventually]
      with y hk hu hh hμ hl ho hz
    rw [(graded_dT_strip o hk.nice hk.det_ne hμ ho).2, stripJet, Nat.cast_ofNat]
    refine tf_indicial hz ⟨hk.isSymm hz.ge, ?_⟩ (hu hz) (hh.stripM hz.ge _)
      (hl hz).1 (by simp) (hl hz).2 ..
    exact isUnit_iff_ne_zero.mpr hk.det_ne
  have ed : k + h - k = h := add_sub_cancel_left _ _
  have hd' : ((k + h) x).det ≠ 0 := by
    rw [Pi.add_apply, hl.order.eq_zero hx (by decide), add_zero]
    exact hk.det_ne
  suffices hv : Order 4 (fun y => EE.pair (k y)⁻¹ (h y)ᵀ) x by
    have e := approx_T (j := k+h) hk.nice hk.det_ne (hk.nice.add hh.nice) hd'
      (by rw [ed]; exact hl.order) (by decide : 4 ≤ 3+3) hμ (ν := μ)
      (by
        simp only [ed, sub_self, zero_sub]
        exact (Order.nice_mul ((nice_const _).mul hμ) hv).neg) o
    rw [ed] at e
    exact ⟨hd, (e.add hd).congr (Eventually.of_forall fun _ => sub_add_cancel ..)⟩
  have hz : Order 1 (fun y => EE.pair (k y)⁻¹ (stripM 3 h y)ᵀ) x := by
    apply order_one (nice_pair (hk.nice.inv hk.det_ne) hl.order.strip.transpose)
    filter_upwards [hh.eventually, hl.lead] with y hh hl hy
    rw [hh.stripM hy.ge]
    exact (hl hy).2
  apply (hz.mul_powZ 3).congr
  filter_upwards [hl.order.eqn] with y he
  rw [he, ← algebraMap_smul E, ← algebraMap_smul E (z y ^ 3), Matrix.transpose_smul,
    EE.pair_smul, smul_eq_mul]

/-! ## Symmetries of leading terms -/

omit [Factor F E] in
theorem LeadTF.of_factor {g : Disk F E}
    (hg : niceM g x) (he : ∀ᶠ y in hood x, h y = z y ^ 3 • g y)
    (ht : ∀ᶠ y in hood x, z y = 0 →
      g y *ᵥ sharpZ k y = 0 ∧ EE.pair (k y)⁻¹ (g y) = 0) :
    LeadTF k h x := by
  refine ⟨OrderM.of_factor hg he, ?_⟩
  filter_upwards [hg.eventually, hood_hood he, ht] with y hg he ht hz
  rw [stripM_factor hg he]
  exact ht hz

omit [Collar.Theory] in
private theorem tf_iff {g h b : M4 E} {n : V4 E} (hg : g.IsSymm) (he : h * g⁻¹ = b) :
    h *ᵥ (g⁻¹ *ᵥ n) = 0 ∧ EE.pair g⁻¹ h = 0 ↔ b *ᵥ n = 0 ∧ b.trace = 0 := by
  have e : EE.pair g⁻¹ h = b.trace := by
    rw [← he, EE.pair_comm, show EE.pair h g⁻¹ = (h * (g⁻¹)ᵀ).trace from rfl, hg.inv]
  rw [Matrix.mulVec_mulVec, he, e]

omit [Factor F E] in
theorem lead_pull_proof {f : V4 F → V4 F} {ρ : V4 F → F}
    (hf : niceV f x) (hj : (Jac f x).det ≠ 0)
    (hρ : nice ρ x) (hr : ρ x ≠ 0)
    (he : ∀ᶠ q in hood x, z q = ρ q * z (f q))
    (hk : MetricSide k (f x)) (hl : LeadTF k h (f x)) :
    LeadTF (pull f ρ k) (pull f ρ h) x := by
  have hr' : φ (ρ x) ≠ 0 := (map_ne_zero _).mpr hr
  have hf' := tendsto_hood hf
  have hj' : (WAction.jac E f x).det ≠ 0 := by
    change ((φ).mapMatrix (Jac f x)).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero _).mpr hj
  have hd : (pull f ρ k x).det ≠ 0 := by
    rw [det_pull]
    exact smul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hr) hj)) hk.det_ne
  refine LeadTF.of_factor
    ((nice_pull hf hρ hl.order.strip).smul (((nice_map hρ).inv hr').pow 3)) ?_ ?_
  · filter_upwards [hf'.eventually hl.order.eqn, (nice_map hρ).eventually_ne hr', he]
      with y hl hr he
    rw [WAction.pull, WAction.pull, hl, Matrix.mul_smul, Matrix.smul_mul, he,
      ← algebraMap_smul E (ρ y ^ 2), ← algebraMap_smul E (z (f y) ^ 3),
      ← algebraMap_smul E ((ρ y * z (f y)) ^ 3)]
    rw [← algebraMap_smul E (ρ y ^ 2)]
    simp only [smul_smul, map_pow, map_mul]
    congr 1
    field_simp
  · filter_upwards [hf'.eventually hk.eventually, hf'.eventually hl.lead,
      hf.eventually, hρ.eventually, hρ.eventually_ne hr, hood_hood he,
      (nice_jac hf).det.eventually_ne hj', (nice_pull hf hρ hk.nice).det.eventually_ne hd]
      with y hk hl hf hρ hr he hj hd hz
    have hz' : z (f y) = 0 := (mul_eq_zero.mp ((hood_self he).symm.trans hz)).resolve_left hr
    let A := (WAction.jac E f y)ᵀ
    have ha : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ (by
      rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hj)
    have hn : dz E z y = φ (ρ y) • (A *ᵥ dz E z (f y)) := by
      funext i
      rw [dz, D_map (nice_z _), D_congr (nice_z _) he, D_mul hρ ((nice_z _).comp hf), hz',
        mul_zero, zero_add, D_comp (nice_z _) hf, map_mul, map_sum]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, map_mul, dz,
        D_map (nice_z _)]
      rfl
    have hs := hk.isSymm hz'.ge
    let b := stripM 3 h (f y) * (k (f y))⁻¹
    have hb : b * k (f y) = stripM 3 h (f y) := by
      rw [show b = _ from rfl, mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hk.det_ne), mul_one]
    have e : A * b * A⁻¹ * pull f ρ k y = pull f ρ (stripM 3 h) y := by
      rw [WAction.pull, WAction.pull, Matrix.mul_smul]
      change _ • (_ * (A * _ * _)) = _
      rw [mul_assoc, ← mul_assoc A⁻¹, ← mul_assoc A⁻¹, ha, one_mul,
        ← mul_assoc, mul_assoc A b, hb]
    obtain ⟨ht, ht'⟩ := (tf_iff hs (b := b) rfl).mp (hl hz')
    rw [← e, sharpZ, tf_iff (pull_symm hs) rfl, Matrix.smul_mul,
      mul_assoc _ (pull f ρ k y), Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
      mul_one, Matrix.trace_smul, Matrix.trace_mul_cycle, ha, one_mul, ht',
      hn, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      mul_assoc, ha, mul_one, ← Matrix.mulVec_mulVec, ht]
    simp

section

variable {X : V4 F → V4 E} {a : V4 F → E}

omit [Field F] [Factor F E] [Collar.Theory] [Laws F E] [Laws F F] [City F]
    [IsStrictOrderedRing F] [LinearOrder F] [Spots F F] [Streets F] [Algebra F E] in
private theorem lie_eq :
    wLie .ric X a h x =
      ((∑ i, X x i • dm h x i)
        + Matrix.of (dv X x) * h x + h x * (Matrix.of (dv X x))ᵀ - (2 * a x) • h x) := by
  ext
  simp [wLie, lieCov, EE.lieCov, Matrix.mul_apply, Matrix.sum_apply,
    Finset.sum_add_distrib, mul_comm]

theorem wall_diff_zero {g : V4 F → E} {v : V4 E} (hx : z x = 0) (hv : v ⬝ᵥ dz E z x = 0)
    (hg : nice g x) (hz : ∀ᶠ y in hood x, z y = 0 → g y = 0) :
    ∑ i, v i * D i g x = 0 := by
  have ho := order_one hg hz
  have e : g =ᶠ[hood x] fun y => φ (z y) * strip 1 g y := by
    filter_upwards [ho.eqn] with y hy
    rw [hy, pow_one, Algebra.smul_def]
  simp_rw [D_congr hg e, D_mul (nice_map (nice_z _)) ho.strip, hx, map_zero,
    zero_mul, add_zero, ← mul_assoc, ← Finset.sum_mul]
  exact mul_eq_zero_of_left hv _

private theorem tf_adv (hx : z x = 0) (hX : niceV X x) (ha : nice a x)
    (he : ∀ᶠ y in hood x, X y ⬝ᵥ dz E z y = z y • a y)
    {b : Disk F E} (hb : niceM b x)
    (ht : ∀ᶠ y in hood x, z y = 0 → b y *ᵥ dz E z y = 0 ∧ (b y).trace = 0) :
    let A := Matrix.of (dv X x)
    let c := (∑ i, X x i • dm b x i) + A * b x - b x * A
    c *ᵥ dz E z x = 0 ∧ c.trace = 0 := by
  intro A
  have hn : niceV (dz E z) x := nice_dz (nice_z _)
  have hz : nice (fun x => φ (z x)) x := nice_map (nice_z _)
  have hv : X x ⬝ᵥ dz E z x = 0 := by rw [hood_self he, hx, zero_smul]
  have en : (∑ i, X x i • dv (dz E z) x i) + A *ᵥ dz E z x = a x • dz E z x := by
    funext j
    have hd : nice (fun y => X y ⬝ᵥ dz E z y) x := nice_sum fun i => (hX i).mul (hn i)
    have e := D_congr hd (he.mono fun _ h => h.trans (Algebra.smul_def ..)) j
    rw [D_dotProduct hX hn, D_mul hz ha, hx, map_zero, zero_mul, add_zero, mul_comm _ (a x)] at e
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change _ + _ = a x * D j (fun y => φ (z y)) x
    rw [← e, add_comm, Finset.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg _ (D_comm hz i j)
  dsimp only
  constructor
  · have e : ∑ i, X x i • dv (fun y => b y *ᵥ dz E z y) x i = 0 := by
      funext j
      rw [Finset.sum_apply]
      exact wall_diff_zero hx hv (hb.mulVec hn j) (ht.mono fun _ h hy => congrFun (h hy).1 j)
    simp_rw [dv_mulVec hb hn, smul_add, ← Matrix.smul_mulVec, Finset.sum_add_distrib,
      ← Matrix.sum_mulVec] at e
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, (hood_self ht hx).1,
      Matrix.mulVec_zero, add_zero, ← Matrix.mulVec_mulVec, eq_sub_iff_add_eq'.mpr en,
      Matrix.mulVec_sub, Matrix.mulVec_smul, (hood_self ht hx).1, smul_zero,
      zero_sub, sub_neg_eq_add, Matrix.mulVec_sum]
    simpa only [Matrix.mulVec_smul, Matrix.smul_mulVec] using e
  · rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_mul_comm A, add_sub_cancel_right,
      Matrix.trace_sum]
    have tr : nice (fun y => (b y).trace) x := nice_sum fun i => hb i i
    have dt i : (dm b x i).trace = D i (fun y => (b y).trace) x :=
      (D_sum (fun i => hb i i) i).symm
    simp_rw [Matrix.trace_smul, dt]
    exact wall_diff_zero hx hv tr (ht.mono fun _ h hy => (h hy).2)

omit [Factor F E] in
private theorem lie_pow (hh : OrderM 3 h x) (he : X x ⬝ᵥ dz E z x = z x • a x) :
    let b := stripM 3 h
    wLie .ric X a h x = z x ^ 3 • (wLie .ric X a b x + (3 * a x) • b x) := by
  intro b
  have f : h =ᶠ[hood x] fun y => (φ (z y)) ^ 3 • b y := hh.eqn.mono fun _ e => by
    dsimp only
    rw [← map_pow, algebraMap_smul]; exact e
  have hb : niceM b x := hh.strip
  have hz : nice (fun y => φ (z y)) x := nice_map (nice_z _)
  rw [lie_eq, lie_eq, dm_congr hh.nice f, hood_self f, Matrix.mul_smul, Matrix.smul_mul,
    ← algebraMap_smul E (z x ^ 3), map_pow]
  have ed : ∑ i, X x i * D i (fun y => φ (z y) ^ 3) x = φ (z x) ^ 3 * (3 * a x) := by
    simp_rw [D_pow hz, mul_left_comm (X x _), ← Finset.mul_sum]
    rw [show (∑ i, X x i * D i (fun y => φ (z y)) x) = _ from he, Algebra.smul_def]
    ring
  simp_rw [dm_smul (hz.pow 3) hb, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
    ed, mul_comm (X x _) ((φ (z x))^3), ← smul_smul, ← Finset.smul_sum]
  module

theorem lead_lie_proof
    (hk : MetricSide k x) (hl : LeadTF k h x)
    (hX : niceV X x) (ha : nice a x)
    (he : ∀ᶠ y in hood x, X y ⬝ᵥ dz E z y = z y • a y)
    (hK : ∀ᶠ y in hood x, z y = 0 → wLie .ric X a k y = 0) :
    LeadTF k (wLie .ric X a h) x := by
  let g := stripM 3 h
  have hg : niceM g x := hl.order.strip
  refine LeadTF.of_factor ((nice_wLie .ric hX ha hg).add
    (hg.smul ((nice_const 3).mul ha))) ?_ ?_
  · filter_upwards [hl.order.eventually, he] with y ho he using lie_pow ho he
  let b := fun y => g y * (k y)⁻¹
  have hb : niceM b x := hg.mul (hk.nice.inv hk.det_ne)
  have ht : ∀ᶠ y in hood x, z y = 0 → b y *ᵥ dz E z y = 0 ∧ (b y).trace = 0 := by
    filter_upwards [hl.lead, hk.eventually] with y hl hk hz
    exact (tf_iff (hk.isSymm hz.ge) rfl).mp (hl hz)
  have heq : g =ᶠ[hood x] fun y => b y * k y := by
    filter_upwards [hk.eventually] with y hk
    simp only [b, mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hk.det_ne), mul_one]
  filter_upwards [hk.eventually, hX.eventually, ha.eventually, hood_hood he, hg.eventually,
    hood_hood heq, hood_hood ht, hb.eventually, hK] with y hk hX ha he hg heq ht hb hK hz
  let A := Matrix.of (dv X y)
  let c := (∑ i, X y i • dm b y i) + A * b y - b y * A
  have hL : wLie .ric X a g y = c * k y := by
    rw [← add_zero (c * _), ← mul_zero (b y), ← hK hz, lie_eq, lie_eq, dm_congr hg heq,
      hood_self heq]
    simp only [dm_mul hb hk.nice, c, A, smul_add, Finset.sum_add_distrib, add_mul, sub_mul,
      Finset.sum_mul, mul_sub, mul_add, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      mul_assoc]
    abel
  rw [sharpZ, tf_iff (hk.isSymm hz.ge) rfl, hL, hood_self heq, ← Matrix.smul_mul, ← add_mul,
    mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hk.det_ne), mul_one]
  have hc : c *ᵥ dz E z y = 0 ∧ c.trace = 0 := tf_adv hz hX ha he hb ht
  simp [Matrix.add_mulVec, Matrix.smul_mulVec, hc, hood_self ht hz]

end

/-! ## Collar coefficients -/

section

omit [Collar.Theory]
variable {α β : Type} {f g : V4 F → Matrix α β E}

/-- Taylor coefficient in the first variable, at zero. -/
def YC (n : ℕ) (f : V4 F → Matrix α β E) (w : V3 F) :=
  coeffM n (fun y => f (put y w)) 0

omit [Factor F E] in
lemma YC_factor (hf : niceM f (put 0 w)) (hg : niceM g (put 0 w))
    {m : ℕ} (he : ∀ᶠ x in hood (put 0 w), f x = (x 0)^m • g x) (n) :
    YC n f w = if m ≤ n then YC (n-m) g w else 0 := by
  unfold YC
  rw [← coeffM_pow_smul (hg.compAt (niceAt_put_left w 0))]
  exact coeffM_congr (hf.compAt (niceAt_put_left w 0))
    ((niceAt_put_left w 0).tendsto.eventually he) _

lemma YC_vanish [Finite α] [Finite β] (hf : niceM f (put 0 w)) {m : ℕ}
    (h : ∀ᶠ v in hood w, ∀ n < m, YC n f v = 0) :
    ∃ g, niceM g (put 0 w) ∧ ∀ᶠ x in hood (put 0 w), f x = (x 0)^m • g x := by
  have he (i : α) (j : β) :
      ∃ g, nice g (put 0 w) ∧ ∀ᶠ x in hood (put 0 w), f x i j = (x 0)^m • g x := by
    have hd : niceJoint (fun y v => f (put y v) i j) 0 w := by
      apply Laws.comp (f := fun y => f y i j) (g := fun y => put (y none) (fun j => y (some j)))
      · exact hf i j
      · exact nice_put (nice_proj none) (fun j => nice_proj (some j))
    obtain ⟨g, hg, he⟩ := joint_factor hd (h.mono fun _ h n hn =>
      congrArg (fun b => b i j) (h n hn))
    have et : Tendsto (fun x => (x 0, tail x)) (hood (put 0 w)) (hoodJoint 0 w) := by
      simpa only [tail_put] using! tendsto_hoodJoint (p := put 0 w) (nice_proj 0) nice_tail
    refine ⟨fun x => g (x 0) (tail x), niceJoint.comp_spatial ?_ (nice_proj 0) nice_tail, ?_⟩
    · rw [tail_put]; exact hg
    · simpa only [put_tail] using et.eventually he
  choose g hg he using he
  refine ⟨fun x => Matrix.of fun i j => g i j x, hg, ?_⟩
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (he i))] with x hx
  ext
  exact hx ..

end

/-- Pull in a collar chart; agrees with `collar` on regular points. -/
def via (t : F) (h : Disk F E) :=
  WAction.pull (col t) (fun x => co (x 0)) h

section
omit [Factor F E]

omit [Laws F F] [Collar.Theory] in
lemma coeffM_conjugate {α : Type} [Fintype α] {f : F → Matrix α α E} (hf : niceAtM f t)
    (a b : Matrix α α E) (n) :
    coeffM n (fun y => a * f y * b) t = a * coeffM n f t * b := by
  have e (i j) : coeff n (fun y => (a * f y) i j) t = (a * coeffM n f t) i j :=
    (coeff_sum (fun k => (niceAt.const (a i k)).mul (hf k j)) n).trans
      (Finset.sum_congr rfl fun k _ => coeff_const_mul _ (hf k j) n)
  ext i j
  have hg := (niceAtM.const a).mul hf
  exact (coeff_sum (fun k => (hg i k).mul (niceAt.const (b k j))) n).trans
    (Finset.sum_congr rfl fun k _ =>
      (coeff_mul_const (hg i k) _ n).trans (congrArg (· * _) (e i k)))

lemma Panel.nice_via (p : Panel x) (hh : niceM h (col t x)) : niceM (via t h) x :=
  nice_pull (p.chart _).nice (nice_co.comp_spatial (nice_proj 0)) hh

lemma nice_via (hw : w ⬝ᵥ w = 1) (hh : niceM h (put t w)) : niceM (via t h) (put 0 w) :=
  (panel_put (by norm_num) hw).nice_via (by rw [col_put hw, pt_zero]; exact hh)

lemma YC_via (hw : w ≠ 0) (hh : niceM h (put (t + radius w - 1) (unit w))) (n) :
    YC n (via t h) w =
      let b := (turn w).map φ
      border bᵀ * packCoef n h (t + radius w - 1) (unit w) * border b := by
  have hx : Panel (put 0 w) := ⟨by simp, by rwa [tail_put]⟩
  have hh' : niceM h (col t (put 0 w)) := by simpa [col, pt_zero] using hh
  dsimp only
  rw [packCoef, ← coeffM_conjugate (nice_pack_zero hh)]
  apply coeffM_congr ((hx.nice_via hh').compAt (niceAt_put_left w 0))
  filter_upwards [(niceAt_put_left w 0).tendsto.eventually hx.eventually] with y hy
    using (hy.pull_collar t h).trans (collar_put ..)

lemma YC_center (hw : w ⬝ᵥ w = 1) (hh : niceM h (put t w)) (n) :
    YC n (via t h) w = packCoef n h t w := by
  rw [YC_via (wall_ne hw) (by simpa [radius_unit hw, unit_eq hw])]
  simp [turn_unit hw, radius_unit hw, unit_eq hw, border_one]

lemma Panel.metric_via (p : Panel x) (hh : IsMetricAt h (col t x)) :
    IsMetricAt (via t h) x :=
  metric_pull (p.chart _).nice (p.pos _).ne' (nice_co.comp_spatial (nice_proj 0))
    (co_pos _).ne' hh

lemma Panel.covariant [WAction.Theory] [Algebra ℚ E]
    (p : Panel x) (hx : x 0 ≠ 0) (hk : IsMetricAt k (col t x))
    {μ ν} {d : E} (hv : ν x = co (x 0)^4 • (d * μ (col t x))) :
    Covariant (col t) (fun q => co (q 0)) z (fun q => q 0) k x μ ν d :=
  WAction.Theory.covariant (by simp) (p.chart _).nice (p.pos _).ne'
    (nice_co.comp_spatial (nice_proj _)) (co_pos _).ne' (nice_z _)
    (fun e => hx (by rw [← p.rel t, e, mul_zero]))
    (p.eventually.mono fun _ h => (h.rel t).symm) hk μ ν d hv

end

/-! ## Parity -/

/-!
We analyze the outgoing boundary flux as minus the `y`-component
of the current in a centered collar chart. To compute its odd-in-y
part through the cubic, we compare with its mirror reversal. The
inputs differ from their reversals at cubic order; hence it suffices
to know the indicial formula for the current.
-/

namespace FinitePart

def sign {R : Type} [Field R] (i : Fin 4) : R := if i = 0 then -1 else 1

def flipM (R : Type) [Field R] : M4 R := Matrix.diagonal sign

section
omit [Factor F E] [Collar.Theory]

lemma flip_apply (A : M4 E) (i j) :
    (flipM E * A * flipM E) i j = sign i * A i j * sign j := by
  simp [flipM]

lemma flip_square : flipM E * flipM E = 1 := by
  ext i j
  by_cases h : i = j
  · subst i; by_cases g : j = 0 <;> simp [g, flipM, sign]
  · simp [flipM, h]

lemma flip_comm (A : M3 E) : flipM E * border A = border A * flipM E := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [flipM, sign, border, put_succ, block_succ]

def flipX (x : V4 F) : V4 F := put (-x 0) (tail x)

omit [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F] [City F] [Laws F F] in
lemma flip_put (y : F) (w : V3 F) : flipX (put y w) = put (-y) w := by simp [flipX]

lemma nice_flipX : niceV flipX x := nice_put (nice_proj _).neg nice_tail

lemma Jac_flipX : Jac flipX x = flipM F := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Jac, flipX, D_neg (nice_proj (0 : Fin 4)), put_succ, tail, D_proj, flipM,
      Matrix.diagonal_apply, Ne.symm (Fin.succ_ne_zero _), sign, eq_comm]

omit [Spots F E] [Laws F E] in
lemma jac_flipX : WAction.jac E flipX x = flipM E := by
  rw [WAction.jac, Jac_flipX]
  ext i j
  simp [flipM, sign, Matrix.diagonal_apply, apply_ite φ]

def back (h : Disk F E) := WAction.pull flipX (fun _ => -1) h

omit [Spots F E] [Laws F E] in
lemma back_apply :
    back h x = flipM E * h (flipX x) * flipM E := by
  simp [back, WAction.pull, jac_flipX, flipM]

lemma nice_back (hh : niceM h (put 0 w)) : niceM (back h) (put 0 w) :=
  nice_pull nice_flipX (nice_const _) (by simpa [flip_put])

lemma YC_back (hh : niceM h (put 0 w)) (n) :
    YC n (back h) w = flipM E * ((-1:E)^n • YC n h w) * flipM E := by
  have hh' : niceAtM (fun y => h (put y w)) (-0) :=
    niceM.compAt (by simpa) (niceAt_put_left w _)
  simp only [YC, back_apply, flip_put]
  rw [coeffM_conjugate (hh'.comp niceAt.id.neg)]
  congr 2
  ext i j
  simpa only [neg_zero] using! coeff_flip (hh' i j) n

lemma YC_sub (hh : niceM h (put 0 w)) (hj : niceM j (put 0 w)) (n) :
    YC n (h - j) w = YC n h w - YC n j w :=
  coeffM_sub (hh.compAt (niceAt_put_left w 0)) (hj.compAt (niceAt_put_left w 0)) _

end

section
omit [Factor F E]
variable (hw : w ⬝ᵥ w = 1) (hh : SymSide h (put t w)) (hs : Soft h t w)
include hw hh hs

lemma pack_block : pack h 0 t w = block 0 0 0 (wall h t w) := by
  have e := hh.packCoef hw 0
  rw [packCoef_zero] at e
  exact sym_block_zero e hs.value

lemma low (n) (hn : n < 3) :
    let A := packCoef n h t w
    flipM E * ((-1:E)^n • A) * flipM E = A := by
  dsimp only
  have h0 : packCoef 0 h t w = block 0 0 0 (wall h t w) := packCoef_zero.trans (pack_block hw hh hs)
  have h1 (i j : Fin 3) : packCoef 1 h t w i.succ j.succ = 0 :=
    congrArg (fun a => a i j) hs.one
  have h2 (i : Fin 3) : packCoef 2 h t w 0 i.succ = 0 :=
    ((hh.packCoef hw _).apply _ _).trans (hs.mixed i)
  ext i j
  rw [flip_apply, Matrix.smul_apply, smul_eq_mul]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    rcases (by omega : n=0 ∨ n=1 ∨ n=2) with rfl|rfl|rfl <;>
    simp [sign, h0, put_succ, block_succ, h1, hs.mixed, h2, hs.radOne]

end

structure Weight (n : ℕ) (w : V3 F) (g : Disk F E) (a : M3 E) : Prop where
  symm : a.IsSymm
  fact : ∃ u, niceM u (put 0 w) ∧
    (∀ᶠ x in hood (put 0 w), g x = x 0 ^ n • u x) ∧
    u (put 0 w) = block 0 0 0 a

omit [Factor F E] [Collar.Theory] in
lemma Weight.niceM {n a} (h : Weight n w k a) : Cal.niceM k (put 0 w) := by
  obtain ⟨u, hu, he, _⟩ := h.fact
  exact (hu.smul_base ((nice_proj 0).pow n)).congr (he.mono fun _ h => h.symm)

lemma weights (hw : w ⬝ᵥ w = 1) (hh : SymSide h (put t w)) (hs : Here t w (Soft h)) :
    Weight 0 w (via t h) (wall h t w) ∧ Weight 0 w (back (via t h)) (wall h t w) ∧
    Weight 3 w (via t h - back (via t h)) ((2 : E) • coef 3 h t w) := by
  have hv := nice_via hw hh.nice
  have hd : niceM (via t h - back (via t h)) (put 0 w) := hv.sub (nice_back hv)
  have hp := panel_put (by norm_num : |(0:F)| < 2) hw
  have ht := tendsto_hood (x := w) (nice_put (nice_const 0) (fun j => nice_proj j))
  have ht' := (hp.tendsto t).comp ht
  rw [col_put hw, pt_zero] at ht'
  have vac : ∀ᶠ v in hood w, ∀ n < 3, YC n (via t h - back (via t h)) v = 0 := by
    filter_upwards [hs.patch hw, ht.eventually hv.eventually,
      ht.eventually hp.eventually, ht'.eventually hh.eventually] with v hs hv hp hh n hn
    simp only [Function.comp, col, tail_put, put_zero, pt_zero] at hh
    have ha : v ≠ 0 := by simpa using hp.tail_ne
    rw [YC_sub hv (nice_back hv), YC_back hv, YC_via ha hh.nice]
    dsimp only
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, mul_assoc (flipM E),
      mul_assoc _ _ (flipM E), ← flip_comm, ← mul_assoc, ← mul_assoc (flipM E),
      flip_comm, mul_assoc _ (flipM E), ← mul_assoc, mul_assoc _ _ (flipM E),
      low (dot_unit ha) hh hs n hn, sub_self]
  obtain ⟨g, hg, he⟩ := YC_vanish hd vac
  have e0 : via t h (put 0 w) = block 0 0 0 (wall h t w) := by
    rw [via, hp.pull_collar, collar_center hw]; exact pack_block hw hh (hs.self hw)
  refine ⟨⟨hh.wall hw, _, hv, by simp, e0⟩, ⟨hh.wall hw, _, nice_back hv, by simp, ?_⟩,
    (hh.coef hw 3).smul _, g, hg, he, ?_⟩
  · have e := hood_self he
    symm
    simpa [e0, sub_eq_zero] using e
  · have e := YC_factor hd hg he 3
    rw [YC_sub hv (nice_back hv), YC_back hv, YC_center hw hh.nice, ite_eq_left le_rfl,
      Nat.sub_self, YC, coeffM_zero] at e
    rw [← e]
    ext i j
    rw [Matrix.sub_apply, flip_apply, coef_tg]
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [sign, put_succ, block_succ, (hs.self hw).radThree, tg] <;> ring

/-! ## Outward flux in collar coordinates -/

def mass (E : Type) [Field E] [Algebra F E] (x : V4 F) : E :=
  algebraMap F E (co (x 0) * (1 - x 0 ^ 2 / 4) ^ 2)

section
omit [Factor F E]

omit [Collar.Theory] in
lemma nice_mass : nice (mass E) x :=
  nice_map ((nice_co.comp_spatial (nice_proj _)).mul (((nice_const _).sub
    (((nice_proj _).pow 2).div (nice_const _) (by norm_num))).pow 2))

omit [Spots F E] [Laws F E] in
lemma back_base (p : Panel x) :
    back (via t (base E)) x = via t (base E) x := by
  have e (y : F) (hy : |y| < 2) :
      via t (base E) (put y (tail x)) =
        let b := (turn (tail x)).map φ
        border (bᵀ * ((tang y (unit (tail x))).map φ) * b) := by
    have q : Panel (put y (tail x)) := ⟨hy, by rw [tail_put]; exact p.tail_ne⟩
    rw [via, q.pull_collar, collar_put, pack_base hy p.unit_dot]
    simp only [border_mul]
  rw [back_apply, flipX, e _ (by rw [abs_neg]; exact p.abs)]
  dsimp only
  rw [flip_comm, mul_assoc, flip_square, mul_one]
  have ep := e _ p.abs
  rw [put_tail] at ep
  simpa [tang, co] using ep.symm

variable [Algebra ℚ E]

def flux (h j : Disk F E) (t : F) (w : V3 F) (y : F) : E :=
  W (· 0) (mass E) (via t (base E)) h j (put y w) 0

lemma nice_flux (hw : w ⬝ᵥ w = 1) (hh : niceM h (put 0 w)) (hj : niceM j (put 0 w)) :
    niceAt (flux h j t w) 0 :=
  have hg := (panel_put (by norm_num) hw).metric_via (t := t) (E := E) metric_base
  (nice_W (nice_proj 0) nice_mass hg.nice hg.det_ne hh hj 0).compAt (niceAt_put_left w 0)

lemma nice_outW' (hh : niceM h (put t w)) (hj : niceM j (put t w)) :
    niceAt (outW h j t w) 0 := by
  have hm' : nice (fun q => factor (tail q)) (put t w) := by
    simpa [z] using (nice_z (put t w)).add (nice_const 1)
  have hm : nice (baseVol E) (put t w) := nice_map (hm'.pow _)
  have hv := nice_rayV (nice_W (nice_z _) hm nice_base det_base_ne hh hj)
  unfold outW
  simp only [Algebra.smul_def]
  refine niceAt.mul ?_ (niceAt_sum fun i => (niceAt.const _).mul (hv i))
  exact nice_map (((nice_rad zero_abs).pow 2).mul (nice_co.pow 3)).toNice

variable [WAction.Theory] {y : F}

lemma flux_back (hy : |y| < 2) (hne : y ≠ 0) (hw : w ⬝ᵥ w = 1)
    (hh : SymAt h (put y w)) (hj : SymAt j (put y w)) :
    flux (back h) (back j) t w (-y) = flux h j t w y := by
  let k := via t (base E)
  have ef : flipX (put (-y) w) = put y w := by rw [flip_put, neg_neg]
  have hjac : (Jac flipX (put (-y) w)).det ≠ 0 := by
    rw [Jac_flipX]
    have e := congrArg Matrix.det (flip_square (E := F))
    rw [Matrix.det_mul, Matrix.det_one] at e
    exact left_ne_zero_of_mul (e.symm ▸ one_ne_zero)
  have hc : Covariant flipX (fun _ => -1) (· 0) (· 0) k (put (-y) w) (mass E) (mass E) 1 :=
    WAction.Theory.covariant (by simp) nice_flipX hjac (nice_const _) (by norm_num)
      (nice_proj _) (by rw [ef]; exact hne) (Eventually.of_forall fun _ => by simp [flipX])
      (by rw [ef]; exact (panel_put hy hw).metric_via metric_base) _ _ _
      (by rw [ef]; norm_num [mass, co])
  have hp : Panel (put (-y) w) := panel_put (by simpa) hw
  unfold flux
  rw [W, data_congr (nice_proj _) (hp.metric_via metric_base).nice (.refl _ _)
    (hp.eventually.mono fun _ h => (back_base h).symm) (Eq.refl _), ← W, back, back, back,
    hc.W_pull (by rwa [ef]) (by rwa [ef]), pullJ, jac_flipX, Matrix.inv_eq_right_inv flip_square,
    ef]
  norm_num [flipM, sign, Matrix.mulVec_diagonal]
  rfl

lemma flux_out (hy : |y| < 2) (hne : y ≠ 0) (hw : w ⬝ᵥ w = 1)
    (hh : SymAt h (col t (put y w))) (hj : SymAt j (col t (put y w))) :
    flux (via t h) (via t j) t w y = -outW h j t w y := by
  have p := panel_put hy hw
  have e := z_pt hy hw t
  unfold z at e
  have hv : mass E (put y w) = co y^4 •
      (φ (-slope y * rad y ^ 2) * baseVol E (col t (put y w))) := by
    rw [mass, Algebra.smul_def, baseVol, ← map_mul, ← map_mul, col_put hw, put_zero]
    congr 1
    have e' : factor (tail (pt y t w)) = (y + co y) / co y :=
      (eq_div_iff (co_pos _).ne').mpr (by linarith only [e])
    have ec := (co_pos y).ne'
    have ey : 0 < 2 + y := by linarith only [(abs_lt.mp hy).1]
    rw [e', slope, rad]
    field_simp
    simp only [co]; ring
  let A := WAction.jac E (col t) (put y w)
  have ha : IsUnit A.det := by
    change IsUnit (((φ).mapMatrix _).det)
    rw [← RingHom.map_det]
    exact (isUnit_iff_ne_zero.mpr (p.pos t).ne').map _
  have ed := p.dr_pull t
  rw [p.dir, tail_put, unit_eq hw, put_zero] at ed
  have ed' : (φ ∘ put 0 w) ᵥ* A = φ ∘ put (slope y) 0 := by
    rw [← Matrix.mulVec_transpose]
    funext i
    exact (RingHom.map_mulVec φ _ _ i).symm.trans (congrArg (fun v => φ (v i)) ed)
  have eo (v) : (φ ∘ put 0 w) ⬝ᵥ v = φ (slope y) * (A⁻¹ *ᵥ v) 0 := by
    nth_rw 1 [← Matrix.one_mulVec v]
    rw [← Matrix.mul_nonsing_inv A ha, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ed']
    simp [dotProduct, Fin.sum_univ_succ, put_succ]
  rw [flux, via, via, via,
    (p.covariant (μ := baseVol E) hne metric_base hv).W_pull hh hj,
    pullJ, put_zero, col_put hw, outW, eo]
  simp only [A, Pi.smul_apply, smul_eq_mul]
  simp only [Algebra.smul_def, map_mul, map_neg, map_pow]
  ring

lemma flux_coeff (hw : w ⬝ᵥ w = 1) (hh : SymSide h (put t w)) (hj : SymSide j (put t w)) (n) :
    let g := via t h
    let b := via t j
    let c := coeff n (flux g b t w) 0
    c = -coeff n (outW h j t w) 0 ∧
    (-1)^n * coeff n (flux (back g) (back b) t w) 0 = c := by
  intro g b
  have fg : niceM g (put 0 w) := nice_via hw hh.nice
  have fb : niceM b (put 0 w) := nice_via hw hj.nice
  have he : ∀ᶠ y in hoodAt (0:F), 0 < y →
      flux g b t w y = - outW h j t w y ∧
      flux (back g) (back b) t w (-y) = flux g b t w y := by
    filter_upwards [abs_eventually zero_abs, side_ray hw (hh.interior.and hj.interior)]
      with y hy e hp
    simp only [← col_put hw] at e
    have f := ((panel_put hy hw).chart t).nice
    exact ⟨flux_out hy hp.ne' hw (e hp).1 (e hp).2,
      flux_back hy hp.ne' hw ((e hp).1.pull f (nice_co.comp_spatial (nice_proj _)))
        ((e hp).2.pull f (nice_co.comp_spatial (nice_proj _)))⟩
  have fo := nice_outW' hh.nice hj.nice
  dsimp only
  constructor
  · rw [← coeff_neg fo]
    exact coeff_of_pos (nice_flux hw fg fb) fo.neg (he.mono fun _ e hp => (e hp).1) n
  · have fn : niceAt (flux (back g) (back b) t w) (-0) := by
      rw [neg_zero]
      exact nice_flux hw (nice_back fg) (nice_back fb)
    have e := coeff_of_pos (fn.comp niceAt.id.neg) (nice_flux hw fg fb)
      (he.mono fun _ e hp => (e hp).2) n
    rwa [coeff_flip fn, neg_zero] at e

end

/-! ## Leading term -/

omit [Collar.Theory] in
lemma stress_block (g a b : M3 E) :
    EE.pair (EE.raise (border g⁻¹) (block 0 0 0 a)) (block 0 0 0 b)
      - EE.pair (border g⁻¹) (block 0 0 0 a) * EE.pair (border g⁻¹) (block 0 0 0 b) =
    EE.pair (stress g a) b := by
  have e (u : M3 E) : EE.pair (block 0 0 0 u) (block 0 0 0 b) = EE.pair u b := by
    simp [EE.pair, Fin.sum_univ_succ (n := 3), block_succ, put_succ]
  rw [stress, EE.sub_pair, EE.smul_pair, border_pair, border_pair]
  simp [tg_block, EE.raise, border, block_mul, e]

variable [Algebra ℚ E]

omit [Factor F E] in
lemma flux_lead {a b : M3 E} {n} (hw : w ⬝ᵥ w = 1)
    (hh : Weight n w h a) (hj : Weight 0 w j b) (t : F) {l} (hle : l ≤ n) :
    coeff l (flux h j t w) 0 =
      if l = n then n * EE.pair (stress (wall (base E) t w) a) b else 0 := by
  obtain ⟨u, hu, he, ha⟩ := hh.fact
  obtain ⟨v, hv, he', hb⟩ := hj.fact
  let Y := fun q : V4 F => q 0
  let k := via t (base E)
  let p := panel_put zero_abs hw
  have hk : IsMetricAt k (put 0 w) := p.metric_via metric_base
  let g y :=
    Raw.W (data Y (mass E) k (put y w))
      (jetWt Y (-2+n) u (put y w)) (jetWt Y (-2+0) v (put y w)) 0
  have hY : nice Y (put 0 w) := nice_proj 0
  have hg : niceAt g 0 :=
    (Raw.nice_W (nice_data hY nice_mass hk.nice hk.det_ne)
      (nice_jetWt _ _ hY hu) (nice_jetWt _ _ hY hv) 0).compAt (niceAt_put_left w 0)
  have e : flux h j t w =ᶠ[hoodAt 0] fun y => y ^ n • g y := by
    have ht := (niceAt_put_left w 0).tendsto
    filter_upwards [ht.eventually ((hu.eventually.and (hood_hood he)).and
      (hv.eventually.and (hood_hood he')))] with y h
    rw [flux, W, wjet_shift Y n (nice_proj 0) h.1.1 h.1.2, wjet_shift Y 0 (nice_proj 0) h.2.1 h.2.2,
      pow_zero, map_one, one_smul, Nat.cast_zero, (Raw.W_linear1 _ _).map_smul, algebraMap_smul]
    rfl
  rw [coeff_congr (nice_flux hw hh.niceM hj.niceM) e, coeff_pow_smul hg]
  obtain rfl|hne := hle.eq_or_lt
  swap
  · rw [ite_eq_right (not_le.mpr hne), ite_eq_right hne.ne]
  rw [ite_eq_left le_rfl, ite_eq_left rfl, Nat.sub_self, coeff_zero]
  have ez : dz E Y (put 0 w) = put 1 0 := by
    funext i
    cases i using Fin.cases <;> simp [dz, D_map hY, Y, D_proj, put_succ]
  have ed : k (put 0 w) = border (wall (base E) t w) :=
    (p.pull_collar t _).trans ((collar_center hw).trans
      (radial_base.pack_border zero_abs hw sym_base))
  have hb₀ := side_base.wall_ne (E := E) (t := t) hw (radial3_base hw)
  have en : (k (put 0 w))⁻¹ *ᵥ dz E Y (put 0 w) = put 1 0 := by
    rw [ed, border_inv hb₀, ez, border, block_mulVec]; simp
  have et (a : M3 E) : block 0 0 0 a *ᵥ (put 1 0) = 0 := by
    funext i
    cases i using Fin.cases <;> simp [block_mulVec, put_succ]
  have ee (r : V4 E) : dz E Y (put 0 w) ⬝ᵥ r = r 0 := by
    rw [ez]; simp [dotProduct, Fin.sum_univ_succ (n := 3), put_succ]
  dsimp only [g]
  rw [← ee (Raw.W _ _ _), W_jetWt (show Y (put 0 w) = 0 from rfl) hk.isMetric _ _ _ _ _, ed, ha, hb,
    border_inv hb₀, stress_block]
  · simp [mass, co]
  · rw [en, ez, dot_put]; simp
  · rw [ha, Matrix.IsSymm, block_transpose, hh.symm]
  · rw [en, ha, et]
  · rw [hb, Matrix.IsSymm, block_transpose, hj.symm]
  · rw [en, hb, et]

omit [Factor F E] in
lemma flux_diff (hw : w ⬝ᵥ w = 1) {h' j' : Disk F E}
    (hh : niceM h (put 0 w)) (hj : niceM j (put 0 w))
    (hh' : niceM h' (put 0 w)) (hj' : niceM j' (put 0 w)) (n) :
    coeff n (flux h j t w) 0 - coeff n (flux h' j' t w) 0 =
      coeff n (flux (h-h') j t w) 0 - coeff n (flux (j-j') h' t w) 0 := by
  rw [← coeff_sub (nice_flux hw hh hj) (nice_flux hw hh' hj'),
    ← coeff_sub (nice_flux hw (show niceM (h-h') _ from hh.sub hh') hj)
      (nice_flux hw (show niceM (j-j') _ from hj.sub hj') hh')]
  apply coeff_congr ((nice_flux hw hh hj).sub (nice_flux hw hh' hj'))
  filter_upwards [(niceAt_put_left w 0).tendsto.eventually
    ((hh.eventually.and hh'.eventually).and (hj.eventually.and hj'.eventually))]
    with y ⟨⟨a, b⟩, ⟨c, d⟩⟩
  dsimp only [flux]
  rw [(W_slot1 _ _ _ _ j).sub a b, W_skew _ _ _ (j-j'), Pi.neg_apply,
    (W_slot2 _ _ _ _ h').sub c d]
  simp only [Pi.sub_apply, Pi.neg_apply]
  abel

omit [Collar.Theory] [Algebra ℚ E] in
lemma stress_smul (b c : M3 E) (r : E) :
    stress b (r • c) = r • stress b c := by
  simp only [stress, EE.raise, Matrix.mul_smul, Matrix.smul_mul, EE.pair_smul,
    smul_sub, smul_smul]

theorem proof [WAction.Theory]
    (hw : w ⬝ᵥ w = 1)
    (hh : SymSide h (put t w)) (hj : SymSide j (put t w))
    (sh : Here t w (Soft h)) (sj : Here t w (Soft j)) :
    FinitePart h j t w := by
  obtain ⟨a, b, c⟩ := weights hw hh sh
  obtain ⟨d, f, g⟩ := weights hw hj sj
  let p (n) := flux_coeff hw hh hj n
  have H (n) (hle : n ≤ 3) (odd : (-1:E)^n = -1) :
      coeff n (outW h j t w) 0 =
        if n = 3 then
          (-3:E) * (EE.pair (stress (wall (base E) t w) (coef 3 h t w)) (wall j t w)
            - EE.pair (stress (wall (base E) t w) (coef 3 j t w)) (wall h t w))
        else 0 := by
    have e := flux_diff (t := t) hw a.niceM d.niceM b.niceM f.niceM n
    have ep := (p n).2
    rw [odd, neg_one_mul, (p n).1, neg_inj] at ep
    rw [flux_lead hw c d t hle, flux_lead hw g b t hle, (p n).1, ep,
      stress_smul, stress_smul, EE.smul_pair, EE.smul_pair, Nat.cast_ofNat] at e
    refine mul_left_cancel₀ (show (-2:E) ≠ 0 from by
      rw [← map_ofNat φ, ← map_neg, map_ne_zero]; norm_num) ?_
    rw [show ∀ x : E, -2 * x = -x - x by intro; ring, e]
    split <;> ring
  constructor
  · have e := (p 0).1
    rw [flux_lead hw a d t le_rfl] at e
    simpa [coeff_zero] using e.symm
  · exact H 1 (by decide) (by simp)
  · exact H 3 le_rfl (by ring)

end FinitePart

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG
