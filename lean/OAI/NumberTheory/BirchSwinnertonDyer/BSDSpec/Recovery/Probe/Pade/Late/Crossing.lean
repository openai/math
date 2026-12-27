module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade.Late.Predict
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Tools

/-!
DFT on a small circle in the east sector; crossing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade.Late

open Set Metric Filter
open scoped Topology

open Readout FP

def K (x : ℕ) := 128*x

def spot (a x j : ℕ) := world a (node (2*K x) j / 64)

variable {a x : ℕ} {T : Target}

private lemma grade : ulp (K x) = B x (-128) := by
  simpa [ulp,K] using twoB x 128

private lemma easts (ha : (100:ℝ) ≤ a) :
    ∀ z ∈ closedBall (a:ℂ) ((a:ℝ)/3), East z := by
  intro z hz
  rw [mem_closedBall,dist_eq_norm] at hz
  have hr := (neg_le_abs (z-(a:ℂ)).re).trans ((Complex.abs_re_le_norm _).trans hz)
  rw [Complex.sub_re,Complex.natCast_re] at hr
  have hi := (Complex.abs_im_le_norm _).trans hz
  rw [Complex.sub_im,Complex.natCast_im,sub_zero] at hi
  constructor <;> linarith

private lemma avoid (z : ℂ) (hz : East z) : z ∉ T.poles :=
  Set.disjoint_right.mp T.spectrum.avoids (show 1/2 < z.re by linarith [hz.1])

private lemma spot_dist (j : ℕ) :
    dist (spot a x j) (a:ℂ) = (a:ℝ)/4 := by
  simp [spot,world,dist_eq_norm]
  ring

private lemma blur (T : Target) (ha : (100:ℝ) ≤ a) :
    ∀ᶠ x in atTop, ∀ j z, ‖z-spot a x j‖ ≤ ulp (K x) →
      East z ∧ ‖T.Q z - T.Q (spot a x j)‖ ≤ B x (-127) := by
  let s := closedBall (a:ℂ) ((a:ℝ)/3)
  have hf : AnalyticOnNhd ℂ T.Q s :=
    fun z hz => T.spectrum.analytic _ (avoid z (easts ha _ hz))
  obtain ⟨C,hC⟩ := (isCompact_closedBall ..).bddAbove_image hf.deriv.continuousOn.norm
  filter_upwards [eventual_B C] with x h j z hz
  have ht : spot a x j ∈ s := by
    dsimp only [s]
    rw [mem_closedBall,spot_dist]
    linarith
  rw [grade] at hz
  have hz' : z ∈ s := by
    apply (dist_triangle _ (spot a x j) _).trans
    rw [spot_dist,dist_eq_norm]
    have : B x (-128) ≤ 1 := (bm (by decide)).trans_eq (B_zero _)
    linarith
  refine ⟨easts ha _ hz',?_⟩
  exact ((convex_closedBall ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hf w hw).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun w hw => hC ⟨w,hw,rfl⟩) ht hz').trans
      ((mul_le_mul h hz (norm_nonneg _) bp.le).trans_eq ba.symm)

private lemma extract (ha : (100:ℝ) ≤ a) (F : Album T a) :
    ∀ᶠ x in atTop, ∀ Y : ℕ → ℂ,
      (∀ j, ‖Y j - T.Q (spot a x j)‖ ≤ B x (-126)) →
      ∀ y : ℕ → ℂ,
      (∀ i, ‖y i - (64:ℂ)^i * dft (K x) Y (K x+i)‖ ≤ ulp (K x)) →
      Known F x y := by
  obtain ⟨C,hC⟩ := F.base
  filter_upwards [eventual_B C, eventually_gt_atTop 0] with x h hx Y hY y hy i hi
  let A := fun j => F.source j / (64:ℂ)^j
  have hs (j) : ‖Y j - (cut (K x) A (node (2*K x) j) +
      invcut (K x) (fun _ => 0) (node (2*K x) j))‖ ≤ B x (-125) := by
    simp only [invcut,zero_div,Finset.sum_const_zero,add_zero]
    let w := node (2*K x) j / 64
    have hw : ‖w‖ = 1/64 := by simp [w]
    have hz : world a w ∉ T.poles := avoid _ (easts ha (spot a x j)
      (by rw [mem_closedBall,spot_dist]; linarith))
    rw [show cut (K x) A (node (2*K x) j) = cut (K x) F.source w by
      simp [Readout.cut,A,w,div_pow,div_mul_eq_mul_div,mul_div_assoc]]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (T.Q (spot a x j)) _).trans
    refine (add_le_add (hY j) (show _ ≤ B x (-127) from ?_)).trans (sumB hx (by decide))
    rw [norm_sub_rev]
    apply (hC _ w hw hz).trans
    rw [K,twoB]
    exact (mul_le_mul_of_nonneg_right h bp.le).trans_eq ba.symm
  have hi' : i < 9*x := by unfold order at hi; omega
  have he := dft_band hs (show K x+i < 2*K x by unfold K; omega)
  rw [band,ite_eq_right (by omega),Nat.add_sub_cancel_left] at he
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((64:ℂ)^i * dft (K x) Y (K x+i)) _).trans
  refine (add_le_add ((hy i).trans_eq grade) (show _ ≤ B x (-71) from ?_)).trans
    (sumB hx (by decide))
  rw [show F.source i = (64:ℂ)^i * A i by unfold A; field, ← mul_sub]
  refine bmul (i := 54) ?_ he
  norm_num
  refine (pow_le_pow_right₀ (by norm_num) hi'.le).trans ?_
  rw [show (64:ℝ) = 2^6 by norm_num,← pow_mul,B, show 6*(9*x) = x*54 by ring,pow_mul]
  exact le_rfl

@[fun_prop] lemma f_K {α : Type} [Code α] {x : α → ℕ} (hx : F x) :
    F (fun t => K (x t)) := by
  unfold K
  with_reducible_and_instances fun_prop

def Ready (g : Report) (T : Target) (b t : ℕ) : Prop :=
  ∀ q : Gauss, East (embed q) →
    ‖g ((T.entry b,q),t) - T.Q (embed q)‖ ≤ B (bits b t) (-128)

lemma photograph (g : (Input × Gauss) × ℕ → ℂ) (hg : FC g) :
    ∃ y : (Input × ℕ × ℕ) × ℕ → ℂ, FC y ∧
      ∀ (T : Target) (a : ℕ), (100:ℝ) ≤ a → ∀ F : Album T a,
        ∀ᶠ b in atTop, ∀ t, start b ≤ t → Ready g T b t →
          Known F (bits b t) (fun i => y ((T.entry b,t,a),i)) := by
  obtain ⟨point,hpt,ept⟩ : AC (fun u : ℕ × ℕ × ℕ => spot u.1 u.2.1 u.2.2) := by
    unfold spot world
    with_reducible_and_instances fun_prop
  let x (u : Input × ℕ × ℕ) := bits u.1.1 u.2.1
  let Y (u : Input × ℕ × ℕ) (j) :=
    g ((u.1, point ((u.2.2,x u,j),K (x u))),u.2.1)
  obtain ⟨Z,hZ,eZ⟩ : AC (fun u : (Input × ℕ × ℕ) × ℕ =>
    64^u.2 * dft (K (x u.1)) (Y u.1) (K (x u.1)+u.2)) := by
    dsimp only [dft,Y,x]
    with_reducible_and_instances fun_prop
  refine ⟨fun u => embed (Z (u,K (x u.1))), by
    unfold x; with_reducible_and_instances fun_prop, ?_⟩
  intro T a ha F
  filter_upwards [per_scale (extract ha F),per_scale (blur T ha),
    per_scale (eventually_gt_atTop 0)] with b he hb hx t ht hr
  let u := (T.entry b,t,a)
  refine he t ht (Y u) ?_ _ (fun i => eZ (u,i) (K (bits b t)))
  intro j
  obtain ⟨hz,h⟩ := hb t ht j _ (ept (a,bits b t,j) _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (hr _ hz) h).trans (sumB (hx t ht) (by decide)))

private def pick (b : ℕ) (z : ℂ) :=
  100 + Nat.findGreatest (fun n => (n:ℝ)^2 ≤ 4 * Complex.normSq z) b

@[fun_prop] private lemma f_pick {α : Type} [Code α] {b : α → ℕ} {z : α → ℂ}
    (hb : F b) (hz : FC z) : F (fun x => pick (b x) (z x)) := by
  unfold pick
  with_reducible_and_instances fun_prop

private lemma menu (T : Target) {C : ℝ} (hc : 0 < C) :
    ∃ s : Set ℕ, s.Finite ∧ (∀ a ∈ s, (100:ℝ) ≤ a) ∧
      ∀ᶠ b in atTop, ∀ z, Clear T C b z → ¬East z →
        pick b z ∈ s ∧ 2*‖z‖ ≤ pick b z := by
  obtain ⟨N,hN⟩ := exists_nat_gt (100 + 2*(2*C+2))
  refine ⟨Icc 100 N,finite_Icc ..,fun a ha => by exact_mod_cast ha.1,?_⟩
  filter_upwards [eventually_ge_atTop N] with b hb z hz he
  have ht : ‖z‖ ≤ 2*C+2 := by
    have hr : z.re ≤ C+2 := le_of_not_gt fun h => he
      ⟨by linarith, hz.im.trans (by linarith)⟩
    have : |z.re| ≤ C+2 := abs_le.mpr ⟨by linarith [hz.re],hr⟩
    linarith [Complex.norm_le_abs_re_add_abs_im z,hz.im]
  let P := fun n : ℕ => (n:ℝ)^2 ≤ 4 * Complex.normSq z
  let k := Nat.findGreatest P b
  have iffP (n : ℕ) : P n ↔ (n:ℝ) ≤ 2*‖z‖ := by
    unfold P
    rw [Complex.normSq_eq_norm_sq,
      ← sq_le_sq₀ (Nat.cast_nonneg _) (show 0 ≤ 2*‖z‖ by positivity)]
    rw [mul_pow]; norm_num
  have hk : (k:ℝ) ≤ 2*‖z‖ := (iffP _).mp
    (Nat.findGreatest_spec (Nat.zero_le _) ((iffP 0).mpr (by push_cast; positivity)))
  have hkb : 100+k ≤ N := by
    exact_mod_cast (show (100:ℝ)+k ≤ N by linarith)
  refine ⟨⟨Nat.le_add_right ..,hkb⟩,?_⟩
  have h : ¬ P (k+1) := Nat.findGreatest_is_greatest
    (show Nat.findGreatest P b < k+1 from Nat.lt_succ_self _) (by omega)
  rw [iffP] at h
  change _ ≤ ((100+k:ℕ):ℝ)
  push_cast at h ⊢
  linarith

private lemma roundtrip {z : ℂ} (hz : 2*‖z‖ ≤ a) (ha : (100:ℝ) ≤ a) :
    world a (here a z) = z ∧ ‖here a z‖ ∈ Icc (1/32) (1/8) := by
  have ha0 : 0 < (a:ℝ) := by linarith
  have ha' : a ≠ 0 := by exact_mod_cast ha0.ne'
  unfold world here
  constructor
  · field
  have hn : ‖(16:ℂ)*a‖ = 16*a := by simp
  have hr := norm_le_norm_sub_add (a:ℂ) z
  rw [Complex.norm_natCast,norm_sub_rev] at hr
  have hs := norm_sub_le z (a:ℂ)
  rw [Complex.norm_natCast] at hs
  rw [norm_div,hn,mem_Icc, le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith

@[fun_prop] lemma f_east {α : Type} [Code α] {z : α → ℂ}
    (hz : FC z) : F (fun x => East (z x)) := by
  simp only [East,abs_le]
  with_reducible_and_instances fun_prop

theorem crossing : EastExists → CrossExists := by
  classical
  rintro ⟨g,hg,h⟩
  obtain ⟨y,hy,ey⟩ := photograph g hg
  refine ⟨fun u =>
    let z := embed u.1.2
    let a := pick u.1.1.1 z
    if East z then g u
    else predict (order (bits u.1.1.1 u.2))
      (fun i => y ((u.1.1,u.2,a),i)) (here a z),
    ?_, ?_⟩
  · dsimp only [here,order]
    with_reducible_and_instances fun_prop
  intro T s hs C hc
  obtain ⟨A,hA,ha,hm⟩ := menu T hc
  have hp : ∀ᶠ b in atTop, ∀ a ∈ A, ∀ t, start b ≤ t → Ready g T b t →
      ∀ z, Clear T C b z → 2*‖z‖ ≤ a →
        ‖predict (order (bits b t))
          (fun i => y ((T.entry b,t,a),i)) (here a z) - T.Q z‖ ≤ B (bits b t) (-4) := by
    rw [eventually_all_finite hA]
    intro a hmem
    have haa := ha a hmem
    obtain ⟨F⟩ := album T haa
    filter_upwards [ey T a haa F,F.accurate haa C] with b hy hf t ht hr z hz hh
    obtain ⟨he,hw⟩ := roundtrip hh haa
    have hb := hf t ht _ (hy t ht hr) _ hw (by rwa [he])
    rwa [he] at hb
  filter_upwards [h T s hs,hp,hm] with b hb hp hm q hq t ht ht'
  dsimp only
  split
  next he => exact (hb q he t ht ht').trans (bm (by decide))
  next he =>
    obtain ⟨ha,hz⟩ := hm _ hq he
    exact hp _ ha t ht (fun z he => hb z he t ht ht') _ hq hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade.Late
