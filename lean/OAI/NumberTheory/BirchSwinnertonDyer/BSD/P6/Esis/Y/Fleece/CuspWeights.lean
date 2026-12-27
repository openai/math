module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Wave.Wave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Thews
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Theta

/-!
# Packets from vertical derivatives

We show that logarithmic derivatives of theta in the elliptic direction
give weight-one packets after marking evaluation. The coefficients,
pointwise identities and holomorphy are treated together at an auxiliary
higher level, then descended.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Fleece

open Garden Polar Edge
open BSD.Modular GF Auto UpperHalfPlane Filter _root_.Topology Topology

section Descent

variable {D L : ℕ} [NeZero D] [NeZero L] {k : ℤ}

open CongruenceSubgroup

/-- Reflection of packet weight. -/
lemma weight_of_lift (d : D ∣ L) {f : GL2 (ZMod D) → Mer}
    (hf : Weight L k (fun g => f (GL2.map (ZMod.castHom d _) g))) :
    Weight D k f := by
  have hs : Function.Surjective (GL2.map (ZMod.castHom d (ZMod D))) := by
    intro g
    obtain ⟨M,e⟩ := redLabel_surjective d g.gl
    exact ⟨GL2.gl.symm M,GL2.gl.injective e⟩
  have sl g γ : Mer.slash (GQ.int γ) (f g) = den γ ^ k * f (g * GF.red D γ) := by
    obtain ⟨a,rfl⟩ := hs g
    rw [hf.slash,map_mul,cast_red]
  have has (g) : ∃ s, (f g).HasQ D s := by
    obtain ⟨a,rfl⟩ := hs g
    apply (hf.has a).choose_spec.growth.exists_q (NeZero.pos D)
    -- Translation by D; cf Mer.Invariance.period
    let t := ModularGroup.T ^ (D : ℤ)
    have e : GQ.upper D = GQ.int t := by
      ext i j
      rw [GQ.int_apply, ModularGroup.coe_T_zpow]
      fin_cases i <;> fin_cases j <;> simp
    have p : GF.red D t = 1 := (mem_gamma _).mp (by
      simpa only [Int.natAbs_natCast] using ModularGroup_T_pow_mem_Gamma D D dvd_rfl)
    have u : den t = 1 := Mer.ext fun τ => by
      rw [den_apply, Mer.one_apply, ModularGroup.coe_T_zpow]
      simp
    rw [Mer.Period, e, sl, p, u, one_zpow, mul_one, one_mul]
  refine ⟨sl,fun g σ => ?_⟩
  obtain ⟨s,h⟩ := has g
  obtain ⟨t,r⟩ := has (g * dmat D σ)
  refine ⟨s,h,?_⟩
  obtain ⟨a,rfl⟩ := hs g
  obtain ⟨n,rfl⟩ := d
  have : NeZero n := ⟨right_ne_zero_of_mul (NeZero.ne (D*n))⟩
  have q := hf.coeff (h.dilate n) σ
  rw [map_mul, cast_dmat, coeffMap_dilate] at q
  rwa [← (dilate n).injective ((r.dilate n).unique q)]

def Spun (v : Label D → ℍ → ℂ) :=
  ∃ f : Label D → Mer, Weight D 1 (fun g => f g.gl) ∧
    ∀ M τ, (f M).Spec τ (v M τ)

variable {u v : Label D → ℍ → ℂ}

lemma Spun.zero : Spun (D := D) (fun _ _ => 0) :=
  ⟨fun _ => 0,Weight.zero,fun _ _ => Mer.Spec.zero⟩

lemma Spun.add (h : Spun u) (g : Spun v) : Spun (fun M τ => u M τ + v M τ) := by
  obtain ⟨f,a,c⟩ := h
  obtain ⟨p,b,r⟩ := g
  exact ⟨fun M => f M + p M,a.add b,fun M τ => (c M τ).add (r M τ)⟩

lemma Spun.sub (h : Spun u) (g : Spun v) : Spun (fun M τ => u M τ - v M τ) := by
  obtain ⟨f,a,c⟩ := h
  obtain ⟨p,b,r⟩ := g
  exact ⟨fun M => f M - p M,a.sub b,fun M τ => (c M τ).sub (r M τ)⟩

lemma Spun.sum {ι : Type*} {f : ι → Label D → ℍ → ℂ} (s : Finset ι)
    (h : ∀ i, Spun (f i)) : Spun (fun M τ => ∑ i ∈ s, f i M τ) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Spun.zero (D := D)
  | insert i s hi ih => simpa [hi] using (h i).add ih

lemma Spun.of_lift (d : D ∣ L) (h : Spun (fun M => v (redLabel d M))) : Spun v := by
  obtain ⟨f,a,b⟩ := h
  choose s hs using redLabel_surjective d
  have c M τ : (f (s M)).Spec τ (v M τ) := by simpa [hs] using b (s M) τ
  exact ⟨_,weight_of_lift d (a.congr' (fun g =>
    Mer.ext fun τ => ((b g.gl τ).eq.trans (c (redLabel d g.gl) τ).eq.symm))),c⟩

lemma spun_tip {h x : Tile D} (hh : h ≠ 0)
    (hx : ∀ M, ord (spot M h) (spot M x) = 0) :
    Spun (fun M τ => tipSlope τ (spot M h) (spot M x)) := by
  have w : Weight D 0 (fun _ => 2) := by simpa using Weight.rat (N := D) 2
  refine ⟨fun M => 2 * Ell.Y (display M x) / (Ell.X (display M x) - Ell.X (display M h)),
    (w.mul (Ell.wt_Y x)).div ((Ell.wt_X x).sub (Ell.wt_X h)),fun M τ => ?_⟩
  have a P : (Ell.X (display M P)).Spec τ (Wave.tx τ (spot M P)) := by
    refine ⟨Ell.hol_X _ _,?_⟩
    rw [Ell.X_apply,← Wave.tx_per,Wave.per_loc]; rfl
  have b : (Ell.Y (display M x)).Spec τ (Wave.ty τ (spot M x)) := by
    refine ⟨Ell.hol_Y _ _,?_⟩
    rw [Ell.Y_apply,← Wave.ty_per,Wave.per_loc]; rfl
  exact ((Mer.Spec.ofNat 2).mul b).div ((a x).sub (a h))
    (Bracer.w_ne τ.im_pos ((map_ne_zero_iff _ (spot_injective M)).mpr hh) (hx M))

end Descent

variable {D : ℕ} [Tall D] {c : ℕ} {d : ℕ} {P : Tile D}

private lemma spun_sprig (hp : c • P ≠ 0) (h : Fold D c) :
    Spun (fun M τ => sprigSlope τ (spot M h) (spot M P)) := by
  have lo (M : Label D) : c • spot M h = 0 := by rw [← map_nsmul,h.2.1,map_zero]
  simp_rw [sprigSlope, ← map_add]
  exact (spun_tip h.2.2 (fun M => by rw [map_add]; exact low_ord1 (lo M) (nsmul_spot_ne hp M))).sub
    (spun_tip h.2.2 (fun M => by rw [map_add,map_add]; exact low_ord2 (lo M) (nsmul_spot_ne hp M)))

lemma spun_high (hp : c • P ≠ 0) (hd : c ∣ D) :
    Spun (fun M τ => V c P M τ) := by
  let := Fintype.ofFinite (Fold D c)
  convert Spun.sum Finset.univ (spun_sprig hp) using 1
  funext M τ
  rw [V,thetaSlope,_root_.ite_eq_left (nsmul_spot_ne hp M),
    ← finsum_comp_equiv (Equiv.ofBijective _ (Fold.pt_bijective hd M)),
    finsum_eq_sum_of_fintype]
  rfl

variable (c d) (P) (Q : Tile D)

lemma spun_V : Spun (fun M τ => V c P M τ) := by
  by_cases h : c • P = 0
  · simp_rw [V,thetaSlope,← map_nsmul,h,map_zero,_root_.ite_eq_right (not_not.mpr rfl)]
    exact Spun.zero
  have : NeZero c := ⟨by rintro rfl; simp at h⟩
  have := Tall.of_dvd (dvd_mul_right D c)
  let e : D*c = D*c := rfl
  apply Spun.of_lift (dvd_mul_right D c)
  simp_rw [V, ← spot_thick e]
  exact spun_high (by rwa [← map_nsmul,map_ne_zero_iff _ (thick_injective e)]) (dvd_mul_left _ _)

/-- V as a meromorphic packet. -/
def Vmer (M : Label D) : Mer :=
  (spun_V c P).choose M

lemma V_weight : Weight D 1 (fun g => Vmer c P g.gl) :=
  (spun_V c P).choose_spec.1

lemma V_hol (M) : (Vmer c P M).Hol :=
  fun τ => ((spun_V c P).choose_spec.2 M τ).reg

lemma Vmer_apply (M) (τ : ℍ) : Vmer c P M τ = V c P M τ :=
  ((spun_V c P).choose_spec.2 M τ).eq

def denominator (D : ℕ) [Tall D] : Shore D :=
  D^2 * Wave.norm 2 (fun _ => Mer.theta F.j.mer) ((F.wt_j.lift_const D).theta)
    (fun _ => F.hol_j.theta)

lemma eval_denominator (M : Label D) (τ : ℍ) :
    Shore.eval M τ (denominator D) =
      D^2 * (Wave.scale M τ ^ 2 * Mer.theta F.j.mer τ) := by
  rw [denominator,map_mul,map_pow,map_natCast,Wave.eval_norm]

lemma denominator_ne (D : ℕ) [Tall D] : denominator D ≠ 0 := by
  intro e
  apply F.theta_j_ne
  ext τ
  have f := (eval_denominator (D := D) 1 τ).symm
  rw [e,map_zero,mul_eq_zero,or_iff_right (pow_ne_zero _ (NeZero.ne _)),mul_eq_zero,
    or_iff_right (pow_ne_zero _ (Wave.scale_ne _ _))] at f
  rw [f,Mer.zero_apply]

def v : Shore D :=
  Wave.norm 1 (Vmer c P) (V_weight c P) (V_hol c P)

def numerator : Shore D :=
  v c P * v d Q

def wool (M : Label D) (z : ℂ) :=
  rho * V c P M z * V d Q M z / D^2

variable (M : Label D) {z : ℂ}

lemma eval_v (τ : ℍ) :
    Shore.eval M τ (v c P) = Wave.scale M τ * V c P M τ := by
  rw [v,Wave.eval_norm,pow_one,Vmer_apply]

lemma analytic_V (hz : 0 < z.im) : AnalyticAt ℂ (V c P M) z :=
  (V_hol c P M ⟨z,hz⟩).congr (by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    rw [Function.comp_apply,ofComplex_apply ⟨w,hw⟩,Vmer_apply])

lemma analytic_wool (hz : 0 < z.im) : AnalyticAt ℂ (wool c d P Q M) z :=
  ((analyticAt_const.mul (analytic_V _ _ _ hz)).mul (analytic_V _ _ _ hz)).div
    analyticAt_const (pow_ne_zero _ (NeZero.ne _))

lemma V_switch (γ : Mob) (hz : 0 < z.im) :
    V c P (tag γ M) (mz γ z) = md γ z * V c P M z := by
  let τ : ℍ := ⟨z,hz⟩
  have e := (V_weight c P).slash_apply (fun _ => V_hol _ _ _)
    (GL2.gl.symm (tag γ M)) γ τ
  change Vmer c P (tag γ M) _ = _ * Vmer c P (tag γ M * incl D (Esis.red D γ)) τ at e
  rw [zpow_one, show tag γ M * _ = M by simp [tag],Vmer_apply,Vmer_apply] at e
  rwa [mz_smul γ τ]

lemma wool_switch (γ : Mob) (hz : 0 < z.im) :
    wool c d P Q (tag γ M) (mz γ z) = md γ z ^ 2 * wool c d P Q M z := by
  rw [wool,wool,V_switch _ _ _ _ hz,V_switch _ _ _ _ hz]
  ring

lemma wool_spun (τ : ℍ) :
    Shore.eval M τ (denominator D) * V c P M τ * V d Q M τ =
      D^2 * Shore.eval M τ (numerator c d P Q) * Mer.theta F.j.mer τ := by
  rw [numerator,eval_denominator,map_mul,eval_v,eval_v]
  ring

lemma wool_spun' (τ : ℍ) :
    Shore.eval M τ (denominator D) * wool c d P Q M τ =
      Shore.eval M τ (numerator c d P Q) * (rho * Mer.theta F.j.mer τ) := by
  rw [wool, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ (NeZero.ne _))]
  linear_combination rho * wool_spun c d P Q M τ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Fleece
