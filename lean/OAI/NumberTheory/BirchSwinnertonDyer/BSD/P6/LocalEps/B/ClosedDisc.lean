module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.B.Point
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DiscPhi

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

namespace B
open Stock Filter
open scoped Topology

variable {I J : Band}


/-!
# Restriction of the closed Disc to bands right of one

At the boundary `r` the Disc embeds with closed range. We will also
use compatibility with de Rham expansion, and an almost divisibility
lemma descended from the disc calculation.
-/

open InvertP

namespace Compare

abbrev Pole (p : Nat.Primes) := InvertP p (AInf p)

def toRaw (p : Nat.Primes) : Pole p →ₐ[ℚ_[p]] Raw p :=
  liftAlg p { __ := witt, commutes' := fun _ => rfl }

def toDisc (p : Nat.Primes) : Pole p →ₐ[ℚ_[p]] Disc p :=
  liftAlg p (IsScalarTower.toAlgHom ℤ_[p] _ _)

lemma toDisc_ainf (z : AInf p) : toDisc p (algebraMap _ _ z) = algebraMap _ _ z := by
  rw [toDisc, liftAlg_algebraMap]
  rfl

def toBand (J : Band) : Pole p →ₐ[ℚ_[p]] B p J :=
  (center J).comp (toRaw p)

lemma toBand_ainf (J : Band) (z : AInf p) : toBand J (algebraMap _ _ z) = W J z := by
  rw [toBand, AlgHom.comp_apply, toRaw, liftAlg_algebraMap]
  exact center_witt ..

lemma toDisc_inj (p : Nat.Primes) : Function.Injective (toDisc p) :=
  lift_injective p _ (isUnit_p p _) (Disc.ainf_inj p)

lemma toDisc_rational (x : Pole p) : Disc.Rational (toDisc p x) := by
  obtain ⟨n,z,hz⟩ := clear p x
  have h := congrArg (toDisc p) hz
  rw [map_mul, map_pow, map_natCast, toDisc_ainf] at h
  refine ⟨n,z,?_⟩
  rw [IsScalarTower.algebraMap_apply _ (Disc p) _ z, ← h, map_mul, map_pow, map_natCast]

lemma dense_disc (p : Nat.Primes) : DenseRange (toDisc p) := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨m,hm⟩ := ((tendsto_rad_natCast p).eventually (gt_mem_nhds hε)).exists
  obtain ⟨y,h,hy⟩ := Disc.approx x m
  refine ⟨y, ?_, by rw [dist_eq_norm]; exact hy.trans_lt hm⟩
  obtain ⟨n,z,hz⟩ := h.clear
  exact ⟨pp p (-n) * algebraMap _ _ z, by
    rw [map_mul, map_pp, toDisc_ainf, ← hz, ← pp_natCast, pp_neg_mul_cancel]⟩

lemma z_bound (p : Nat.Primes) (h : r ≤ J.lo) :
    ‖W J (AInf.z p)‖ ≤ q p := by
  rw [AInf.z, W_teich, norm_T, w, w, norm_flat]
  have H (s : Rad) (hs : r ≤ s) : q p ^ s.val ≤ q p := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_ge (q_pos p) (q_lt_one p).le
      (show (1 : ℝ) ≤ s.val from hs))
    rw [Real.rpow_one]
  exact max_le (H _ h) (H _ (h.trans J.le))

open IsUltrametricDist

lemma band_ball (h : r ≤ J.lo) (x : Pole p) (hx : ‖toDisc p x‖ ≤ 1) :
    ‖toBand J x‖ ≤ 1 := by
  let P (y : Disc p) := ∃ x, toDisc p x = y ∧ ‖toBand J x‖ ≤ 1
  suffices P (toDisc p x) by
    obtain ⟨u,hu,hu'⟩ := this
    rwa [← toDisc_inj p hu]
  refine Disc.raw_induction ?_ ?_ ?_ ?_ (toDisc_rational x) hx
  · exact fun z => ⟨_, toDisc_ainf z, by rw [toBand_ainf]; exact W_bound ..⟩
  · refine ⟨pp p (-1) * algebraMap _ _ (AInf.z p), ?_, ?_⟩
    · rw [map_mul, map_pp, toDisc_ainf]; rfl
    rw [← InvertP.algebraMap_zpow, ← Algebra.smul_def, map_smul, norm_smul,
      norm_zpow, zpow_neg_one, Padic.norm_p, toBand_ainf]
    exact (inv_mul_le_one₀ (q_pos p)).mpr (z_bound p h)
  · rintro _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    refine ⟨_, map_sub _ a b, ?_⟩
    rw [map_sub, sub_eq_add_neg]
    exact (norm_add_le_max ..).trans (max_le ha (by rwa [norm_neg]))
  · rintro _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    refine ⟨_, map_mul _ a b, ?_⟩
    rw [map_mul]
    exact (norm_mul_le ..).trans (_root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) ha) hb)

lemma norm_disc_z (p : Nat.Primes) :
    ‖algebraMap _ (Disc p) (AInf.z p)‖ ≤ q p := by
  have h := Disc.norm_Z p
  rw [Disc.Z, norm_pp_mul, rad, zpow_neg_one, Padic.norm_p] at h
  exact (inv_mul_le_one₀ (q_pos p)).mp h

lemma disc_digit (a : TiltInt p) (n : ℕ) (ha : w r a.val ≤ q p ^ n) :
    ‖algebraMap _ (Disc p) (AInf.teich a)‖ ≤ q p ^ n := by
  rw [w, show r.val = 1 from rfl, Real.rpow_one] at ha
  let z := (pFlat p).val ^ n
  have hz : ‖z‖ = q p ^ n := by rw [norm_pow, norm_flat]
  have hz' : 0 < ‖z‖ := hz.symm ▸ pow_pos (q_pos p) n
  let b : TiltInt p := ⟨a.val/z, show ‖a.val/z‖ ≤ 1 from by
    rwa [norm_div, div_le_one hz', hz]⟩
  have he : b * pFlat p ^ n = a :=
    Subtype.ext (div_mul_cancel₀ _ (norm_pos_iff.mp hz'))
  rw [← he, map_mul, map_pow, map_mul, map_pow]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (Disc.norm_ainf ..)).trans
    ((_root_.norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_disc_z p) n)))

lemma disc_cost (z : AInf p) (n : ℕ) (h : g r z ≤ q p ^ n) :
    ‖algebraMap _ (Disc p) z‖ ≤ q p ^ n := by
  induction n generalizing z with
  | zero => rw [pow_zero]; exact Disc.norm_ainf ..
  | succ n ih =>
    rw [← tail_spec z, map_add, map_mul, map_natCast]
    rw [g_eq, max_le_iff] at h
    refine (norm_add_le_max ..).trans (max_le (disc_digit _ _ h.1) ?_)
    have hh := h.2
    rw [pow_succ', mul_le_mul_iff_right₀ (q_pos p)] at hh
    rw [← pp_one, norm_pp_mul, rad, zpow_one, Padic.norm_p, pow_succ']
    exact mul_le_mul_of_nonneg_left (ih _ hh) (q_pos p).le

lemma disc_ball (x : Pole p) (hx : ‖toBand (Band.pt r) x‖ ≤ 1) :
    ‖toDisc p x‖ ≤ 1 := by
  obtain ⟨n,z,hz⟩ := clear p x
  have hb : g r z ≤ q p ^ n := by
    rw [← norm_pt_W, ← toBand_ainf, ← hz, map_mul, map_pow, map_natCast, norm_mul,
      norm_pow, norm_p]
    exact mul_le_of_le_one_right (pow_nonneg (q_pos p).le _) hx
  have hh := disc_cost z n hb
  rw [← toDisc_ainf, ← hz, map_mul, map_pow, map_natCast, norm_p_pow_mul, rad_natCast,
    Padic.norm_p] at hh
  exact (mul_le_mul_iff_right₀ (pow_pos (q_pos p) n)).mp (by rwa [mul_one])

lemma compare_ball {E F : Type*} [SeminormedCommRing E] [SeminormedCommRing F]
    [NormedAlgebra ℚ_[p] E] [NormedAlgebra ℚ_[p] F]
    (f : Pole p →ₐ[ℚ_[p]] E) (g : Pole p →ₐ[ℚ_[p]] F)
    (h : ∀ x, ‖f x‖ ≤ 1 → ‖g x‖ ≤ 1) (x : Pole p) :
    ‖g x‖ ≤ p.val * ‖f x‖ := by
  by_contra! hn
  obtain ⟨i,hi,hi'⟩ := bracket p (‖g x‖ / p.val)
    (div_pos ((mul_nonneg (ppos p).le (norm_nonneg _)).trans_lt hn) (ppos p))
  specialize h (((p : ℚ_[p]) ^ i)⁻¹ • x)
  rw [map_smul, map_smul, norm_smul, norm_smul, norm_inv, norm_zpow,
    show ‖(p : ℚ_[p])‖ = q p from Padic.norm_p, inv_mul_le_one₀ (zpow_pos (q_pos p) _),
    inv_mul_le_one₀ (zpow_pos (q_pos p) _)] at h
  rw [mul_div_cancel₀ _ (ppos p).ne'] at hi'
  exact hi'.not_ge (h (((lt_div_iff₀' (ppos p)).mpr hn).le.trans hi))

end Compare
open Compare

private lemma disc_exists (p : Nat.Primes) (h : r ≤ J.lo) :
    ∃ f : Disc p →ₐ[ℚ_[p]] B p J, Continuous f ∧ ∀ x, f (toDisc p x) = toBand J x :=
  extend_alg _ (dense_disc p) _ p.val (compare_ball _ _ (band_ball h))

@[no_expose]
def disc (h : r ≤ J.lo) : Disc p →ₐ[ℚ_[p]] B p J := (disc_exists p h).choose

@[fun_prop] lemma continuous_disc (h : r ≤ J.lo) : Continuous (disc (p:=p) h) :=
  (disc_exists p h).choose_spec.1

lemma disc_pole (h : r ≤ J.lo) (x : Pole p) : disc h (toDisc p x) = toBand J x :=
  (disc_exists p h).choose_spec.2 _

lemma disc_ainf (h : r ≤ J.lo) (z : AInf p) : disc h (algebraMap _ _ z) = W J z := by
  rw [← toDisc_ainf, disc_pole, toBand_ainf]

lemma at_r : r ≤ (Band.pt r).lo := le_rfl

lemma disc_closed (p : Nat.Primes) :
    Topology.IsClosedEmbedding (disc (p:=p) at_r) := by
  have hl (x : Disc p) : ‖x‖ ≤ p.val * ‖disc at_r x‖ := by
    induction x using (dense_disc p).induction_on with
    | hp => exact isClosed_le continuous_norm (by fun_prop)
    | ih x =>
      rw [disc_pole]
      exact compare_ball _ _ disc_ball _
  have ha : AntilipschitzWith ⟨p.val, (ppos p).le⟩ (disc (p:=p) at_r) :=
    AntilipschitzWith.of_le_mul_dist fun x y => by
      rw [dist_eq_norm_sub, dist_eq_norm_sub, ← map_sub]; exact hl _
  exact ha.isClosedEmbedding
    (uniformContinuous_of_continuousAt_zero _ (continuous_disc _).continuousAt)

lemma disc_induction (x : Disc p) {P : Disc p → Prop}
    (ainf : ∀ z : AInf p, P (algebraMap _ _ z))
    (scalar : ∀ (c : ℚ_[p]) y, P y → P (c • y))
    (closed : IsClosed {y | P y}) : P x := by
  refine (dense_disc p).induction_on x closed fun y => ?_
  obtain ⟨n,z,hz⟩ := (toDisc_rational y).clear
  have hc := scalar ((p : ℚ_[p]) ^ (-(n:ℤ))) _ (ainf z)
  rwa [Algebra.smul_def, InvertP.algebraMap_zpow, ← hz, ← pp_natCast,
    pp_neg_mul_cancel] at hc

lemma disc_res (h : r ≤ I.lo) (k : J ≤ I) (x : Disc p) :
    res k (disc h x) = disc (h.trans k.1) x := by
  induction x using disc_induction with
  | ainf => rw [disc_ainf, disc_ainf, res_W]
  | scalar c y ih => rw [map_smul, map_smul, map_smul, ih]
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)

lemma disc_phi (h : r ≤ J.lo) (h' : r ≤ I.lo) (k : J.shift p ≤ I) (x : Disc p) :
    phi k (disc h' x) = disc h (Disc.phi x) := by
  induction x using disc_induction with
  | ainf => rw [Disc.phi_ainf, disc_ainf, disc_ainf, phi_W]
  | scalar c y ih => rw [map_smul, map_smul, map_smul, map_smul, ih]
  | closed =>
    exact isClosed_eq (by fun_prop) ((continuous_disc h).comp (Disc.continuous_phi p))

def discJet (p : Nat.Primes) (n : ℕ) : Disc p →ₗ[ℚ_[p]] Jet p n :=
  ((BDR.jet n).restrictScalars _).comp (IsScalarTower.toAlgHom ℚ_[p] _ _).toLinearMap

lemma continuous_discJet (p : Nat.Primes) (n : ℕ) : Continuous (discJet p n) := by
  let C := (‖(p : ℚ_[p])‖ ^ BDR.outer.e (n-1))⁻¹
  have hb (x : Disc p) (hx : ‖x‖ ≤ 1) : ‖discJet p n x‖ ≤ C := by
    obtain ⟨a, rfl⟩ := (InvertP.norm_le_one _).mp hx
    change ‖BDR.jet n (algebraMap _ _ _)‖ ≤ _
    rw [← IsScalarTower.algebraMap_apply]
    exact BDR.outer.norm_jet_wide ((DiscInt.isEnv p).wide a) n
  refine ((discJet p n).mkContinuous C fun x => ?_).continuous
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨c,hc⟩ := InvertP.norm_mem x
  have hc' : 0 < ‖c‖ := hc ▸ norm_pos_iff.mpr hx
  have := hb (c⁻¹ • x) (by rw [norm_smul, hc, norm_inv, inv_mul_cancel₀ hc'.ne'])
  rw [map_smul, norm_smul, norm_inv, inv_mul_le_iff₀ hc'] at this
  rwa [hc, mul_comm]

lemma dr_disc (x : Disc p) :
    algebraMap _ (BDR p) (dr le_rfl (disc at_r x)) = algebraMap _ _ x := by
  refine BDR.jet_ext ((BDR.mem_plus ..).mpr ⟨_,rfl⟩) (Disc.mem_plus p x) ?_
  intro n
  rw [BDR.jet_algebraMap, dr_expan]
  change _ = discJet p n x
  induction x using disc_induction with
  | ainf z =>
    rw [disc_ainf, expan_W]
    change _ = BDR.jet n (algebraMap _ _ _)
    rw [← IsScalarTower.algebraMap_apply, BDR.jet_of]
  | scalar c y ih => rw [map_smul, map_smul, map_smul, ih]
  | closed => exact isClosed_eq (by fun_prop) (continuous_discJet p n)

/-! ## Almost positivity -/

open scoped NNRat in
lemma in_disc (x : B p (Band.pt r))
    (h : ∀ a : TiltInt p, ‖a.val‖ < 1 → ∃ y, disc at_r y = T _ a.val * x) :
    ∃ y, disc at_r y = x := by
  have small (ε : ℝ) (hε : 0 < ε) :
      ∃ (a : TiltInt p) (b : ℝ), Tilt.v (AInf.red (AInf.teich a)).val = b ∧ b < ε ∧
        a ≠ 0 ∧ ∃ y, disc at_r y = W _ (AInf.teich a) * x := by
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    let e : ℚ≥0 := 1 / (n+1)
    have he : 0 < (e : ℝ) := by unfold e; push_cast; positivity
    have he' : (e : ℝ) < ε := by unfold e; push_cast; exact hn
    refine ⟨pFlatPow p e, e, ?_⟩
    rw [AInf.red_teich, W_teich]
    have hv := v_pFlatPow p e
    refine ⟨hv, he', ?_, h _ ?_⟩
    · intro hz
      have hp : 0 < ‖(pFlatPow p e).val‖ := by rw [norm_of_v hv]; exact size_pos ..
      rw [hz] at hp
      exact (norm_pos_iff.mp hp) rfl
    · rw [norm_of_v hv]
      exact size_small p he
  obtain ⟨a,b,hv,hb,ha,y,hy⟩ := small 1 zero_lt_one
  have hd : algebraMap _ _ (AInf.teich a) ∣ y := by
    apply Disc.dvd_of_almost hv hb
    intro ε hε
    obtain ⟨a',b',hv',hb',_,z,hz⟩ := small ε hε
    refine ⟨_, _, hv', hb', z, (disc_closed p).injective ?_⟩
    rw [map_mul, map_mul, disc_ainf, disc_ainf, hy, hz, mul_assoc, mul_comm x]
  obtain ⟨z, hz⟩ := hd
  rw [hz, map_mul, disc_ainf] at hy
  exact ⟨_, (allowed _ a ha).mul_left_cancel hy⟩

end B
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
