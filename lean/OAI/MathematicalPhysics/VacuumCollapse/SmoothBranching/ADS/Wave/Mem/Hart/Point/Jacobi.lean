module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import Mathlib.Analysis.PSeries

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point.Log

/-!
# The secular Jacobi matrix

The logarithmic cost is an unbounded diagonal plus two shifts. Sobolev
and counting estimates here work for all angular sectors at once.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open Pack ZoomCalc
open scoped ComplexConjugate

/-- Common package of prerequisites for analysis of the point trap. -/
class Stage : Prop where
  gal : GalTheory
  sob : SobTheory
  integration : IntegrationTheory
  generic : GenericTheory
  kip : KIPTheory
  quad : QuadTheory
  polar : PolarTheory
  arc : ArcTheory
  linchange : LinChangeTheory
  mode : ModeTheory
  rotate : RotateTheory

namespace Stage
attribute [scoped instance] Stage.gal
  Stage.sob
  Stage.integration
  Stage.generic
  Stage.kip
  Stage.quad
  Stage.polar
  Stage.arc
  Stage.linchange
  Stage.mode
  Stage.rotate
end Stage

theorem stage
    [GalTheory] [SobTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [QuadTheory]
    [PolarTheory] [ArcTheory] [LinChangeTheory] [ModeTheory] [RotateTheory] : Stage where
  gal := inferInstance
  sob := inferInstance
  integration := inferInstance
  generic := inferInstance
  kip := inferInstance
  quad := inferInstance
  polar := inferInstance
  arc := inferInstance
  linchange := inferInstance
  mode := inferInstance
  rotate := inferInstance

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Hart.Point.stage

open scoped Stage
open Filter

variable [Zoom]
variable {u v : Orbital} {p q B : K}

def rdiag (n : ℕ) : ℝ := (∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)) / 2

section
omit [Zoom]

@[simp] theorem rdiag_zero : rdiag 0 = 0 := by simp [rdiag]

theorem rdiag_succ (n : ℕ) :
    rdiag (n + 1) = rdiag n + (1 / 2) / (n + 1) := by
  unfold rdiag
  rw [Finset.sum_range_succ]
  karith

theorem rdiag_mem (n : ℕ) : rdiag n ∈ Set.Icc 0 (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rdiag_succ, Nat.cast_succ]
    exact ⟨add_nonneg ih.1 (by positivity), add_le_add ih.2
      ((div_le_one (by positivity)).mpr (by karith [Nat.cast_nonneg (α := ℝ) n]))⟩

theorem rdiag_tendsto : Tendsto rdiag atTop atTop :=
  Real.tendsto_sum_range_one_div_nat_succ_atTop.atTop_div_const zero_lt_two

end

theorem Occ.max (hp : Occ p) (hq : Occ q) : Occ (max p q) :=
  (le_total p q).elim (fun h => by rwa [max_eq_right h]) (fun h => by rwa [max_eq_left h])

@[simp] theorem diag_zero : diag 0 = 0 := sub_self _

section

variable [Stage]

theorem diag_succ (hp : Occ p) :
    diag (p+1) = diag p + (1 / 2) / (p + 1) := by
  have h : 0 < p + 1 := add_pos_of_nonneg_of_pos hp.2 zero_lt_one
  rw [← diag_step hp, mul_div_cancel_left₀ _ h.ne', add_sub_cancel]

theorem diag_nat (n : ℕ) : diag n = K.real (rdiag n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, diag_succ (.natCast n), ih, rdiag_succ]; simp [map_ofNat]

theorem diag_lifts (B) : LiftsOn diag (row B).set := by
  obtain ⟨w,hw,l⟩ := ((eventually_ge_atTop 0).and (budget B)).exists
  have h := clear_Lag LiftsOn.id (.const 0) hw (fun _ => dial_row l) (fun _ _ => .zero)
  exact (lifts_logB h h).re.sub (.const _)

theorem diag_mono (hp : Occ p) (hq : Occ q) (h : p ≤ q) : diag p ≤ diag q := by
  apply neg_le_neg_iff.mp
  refine walk_down hp hq h _ (diag_lifts q).neg (fun j hj _ _ => neg_le_neg ?_)
  rw [diag_succ hj]
  have := hj.2
  exact le_add_of_nonneg_right (by positivity)

theorem diag_nonneg (hp : Occ p) : 0 ≤ diag p := diag_zero ▸ diag_mono .zero hp hp.2

end

/-! ## Operators -/

def J (u : Orbital) := H u - offset • u

def residual (e : K) (u : Orbital) := J u - e • u

def bill (u : Orbital) : K := (kip2 u (J u)).re

def Dg (u : Orbital) := band 0 u - offset • u

def Up (u : Orbital) := -(2 : K)⁻¹ • band 1 u

def Down (u : Orbital) := -(2 : K)⁻¹ • band (-1) u

def hop (p q : K) := -(2 : K)⁻¹ * cell p q (p+1) (q+1)

theorem J_matrix (u) : J u = Dg u + Down u + Up u := by
  unfold J H hband Dg Down Up
  rw [zero_sub, zero_add, neg_smul, neg_smul, smul_add]
  abel

section

variable [Stage] {e : K}

theorem soft_H (hu : SoftZ u) : SoftZ (H u) := soft_hband .zero hu

theorem soft_J (hu : SoftZ u) : SoftZ (J u) := soft_sub (soft_H hu) (soft_real _ hu)

theorem soft_Dg (hu : SoftZ u) : SoftZ (Dg u) := soft_sub (soft_band .zero hu) (soft_real _ hu)

theorem soft_Down (hu : SoftZ u) : SoftZ (Down u) := soft_real _ (soft_band (.neg .one) hu)

theorem soft_Up (hu : SoftZ u) : SoftZ (Up u) := soft_real _ (soft_band .one hu)

theorem soft_residual (e) (hu : SoftZ u) : SoftZ (residual e u) :=
  soft_sub (soft_J hu) (soft_real _ hu)

theorem adj_J (hu : SoftZ u) (hv : SoftZ v) :
    kip2 (J u) v = kip2 u (J v) := by
  rw [J, J, kip2_sub_left, kip2_sub_right, kip2_real_left, kip2_real_right,
    H, H, adj_hband .zero hu hv, neg_zero]

theorem adj_residual (e) (hu : SoftZ u) (hv : SoftZ v) :
    kip2 (residual e u) v = kip2 u (residual e v) := by
  rw [residual, residual, kip2_sub_left, kip2_sub_right, kip2_real_left, kip2_real_right,
    adj_J hu hv]

theorem adj_Up (hu : SoftZ u) (hv : SoftZ v) :
    kip2 (Up u) v = kip2 u (Down v) := by
  rw [Up, Down, kip2_real_left, kip2_real_right, adj_band (dbl .one) hu hv]

theorem Down_bound (hu : SoftZ u) : knorm2 (Down u) ≤ knorm2 u / 4 := by
  rw [Down, knorm2_smulK, abs_neg, abs_of_pos (by positivity)]
  have h := bound_band (.neg .one) hu
  rw [abs_neg, abs_one, mul_one] at h
  karith [h]

theorem Up_bound (hu : SoftZ u) : knorm2 (Up u) ≤ knorm2 u / 4 := by
  rw [Up, knorm2_smulK, abs_neg, abs_of_pos (by positivity)]
  have h := bound_band .one hu
  rw [abs_one, mul_one] at h
  karith [h]

theorem cf_Dg (hu : SoftZ u) (p q) :
    cf (Dg u) p q = diag (max p q) • cf u p q := by
  rw [Dg, cf_sub, cf_band (dbl .zero) hu, sub_zero, sub_zero, cf_real, ← KC.smul_def]
  by_cases h : cf u p q = 0
  · simp [h]
  obtain ⟨hp,hq⟩ := valid_cf h
  rw [cell_diag hp hq, add_smul, add_sub_cancel_right]

theorem cf_Up (hu : SoftZ u) (p q) :
    cf (Up u) p q = hop (p-1) (q-1) • cf u (p-1) (q-1) := by
  rw [Up, cf_real, cf_band (dbl .one) hu, ← KC.smul_def, ← mul_smul,
    hop, sub_add_cancel, sub_add_cancel, cell_symm]

theorem cf_Down (hu : SoftZ u) (p q) :
    cf (Down u) p q = hop p q • cf u (p+1) (q+1) := by
  rw [Down, cf_real, cf_band (dbl (.neg .one)) hu, ← KC.smul_def, ← mul_smul,
    hop, sub_neg_eq_add, sub_neg_eq_add]

theorem cf_J (hu : SoftZ u) (p q) :
    cf (J u) p q = diag (max p q) • cf u p q +
      hop p q • cf u (p+1) (q+1) + hop (p-1) (q-1) • cf u (p-1) (q-1) := by
  rw [J_matrix, cf_add, cf_add, cf_Dg hu, cf_Down hu, cf_Up hu]

theorem hop_flip (p q) : hop q p = hop p q :=
  by rw [hop, hop, cell_flip]

theorem hop_m {m n} (hm : Occ m) (hn : Occ n) :
    hop (m+n) n = ratio m n / 4 := by
  rw [hop, cell_symm, add_assoc]
  change -(2:K)⁻¹ * slab m (n+1) n = _
  rw [slab_next hm hn]
  karith

theorem J_M (hu : SoftZ u) : J (M u) = M (J u) := by
  refine cf_ext (soft_J (soft_M hu)) (soft_M (soft_J hu)) fun p q _ _ => ?_
  rw [cf_J (soft_M hu), cf_M hu, cf_M hu, cf_M hu, cf_M (soft_J hu), cf_J hu,
    max_comm, hop_flip q p, hop_flip (q-1) (p-1)]

theorem kip_cs (hu : SoftZ u) (hv : SoftZ v) :
    (kip2 u v).abs ≤ knorm2 u * knorm2 v :=
  hu.integrableZ.kip2_abs_le hv.integrableZ

theorem kip_abs (hu : SoftZ u) (hv : SoftZ v) :
    |(kip2 u v).re| ≤ knorm2 u * knorm2 v :=
  (KC.abs_re_le_abs _).trans (kip_cs hu hv)

theorem cf_bound (hu : SoftZ u) (p q) : (cf u p q).abs ≤ knorm2 u := by
  by_cases h : cf u p q = 0
  · rw [h, KC.abs_zero]; exact knorm2_nonneg _
  obtain ⟨hp,hq⟩ := valid_cf h
  exact (kip_cs (soft_Lag ..) hu).trans (by rw [norm_Lag hp hq, one_mul])

theorem bill_split (hu : SoftZ u) :
    bill u = (kip2 u (Dg u)).re + 2 * (kip2 u (Down u)).re := by
  rw [bill, J_matrix, kip2_add_right, kip2_add_right,
    ← kip2_conj_symm u (Up u), adj_Up hu hu,
    KC.add_re, KC.add_re, KC.conj_re, add_assoc, two_mul]

theorem kip_residual (e) (hu : SoftZ u) :
    (kip2 u (residual e u)).re = bill u - e * knorm2 u ^ 2 := by
  rw [residual, kip2_sub_right, kip2_real_right, KC.sub_re, KC.smul_re, kip_re hu, bill]

end

theorem conj_prod (x : KC) : (conj x * x).re = x.abs^2 := by
  rw [mul_comm, KC.mul_conj, KC.ofK_re, KC.sq_abs]

theorem abs_smul (a : K) (x : KC) : (a • x).abs = |a| * x.abs := by
  rw [KC.smul_def, KC.abs_mul, KC.abs_ofK]

theorem conj_prod_smul (x y : KC) (a : K) :
    (conj x * (a • y)).re = a * (conj x * y).re := by
  rw [mul_smul_comm, KC.smul_re]

section

variable [Stage]

theorem bill_diag (hu : SoftZ u) {d : K}
    (h : ∀ p q, cf u p q ≠ 0 → d ≤ diag (max p q)) :
    (d - 1/2) * knorm2 u ^ 2 ≤ bill u := by
  have a : (kip2 u (d • u)).re ≤ (kip2 u (Dg u)).re := by
    refine form_le hu (soft_real d hu) hu (soft_Dg hu) fun p q _ _ => ?_
    rw [cf_real, cf_Dg hu, conj_prod_smul, conj_prod_smul, conj_prod]
    by_cases z : cf u p q = 0
    · simp [z]
    exact mul_le_mul_of_nonneg_right (h _ _ z) (sq_nonneg _)
  rw [kip2_real_right, KC.smul_re, kip_re hu] at a
  have b := (kip_abs hu (soft_Down hu)).trans
    (mul_le_mul_of_nonneg_left (Down_bound hu) (knorm2_nonneg _))
  rw [bill_split hu]
  karith [a,(abs_le.mp b).1]

theorem bill_min (hu : SoftZ u) : -(1/2) * knorm2 u ^ 2 ≤ bill u := by
  rw [← zero_sub]
  refine bill_diag hu fun p q h => ?_
  obtain ⟨hp,hq⟩ := valid_cf h
  exact diag_nonneg (hp.max hq)

theorem cf_compare (hu : SoftZ u) (hv : SoftZ v)
    (h : ∀ p q, Occ p → Occ q → (cf u p q).abs ≤ (cf v p q).abs) :
    knorm2 u ≤ knorm2 v := by
  apply le_of_sq_le_sq _ (knorm2_nonneg _)
  rw [← kip_re hu, ← kip_re hv]
  refine form_le hu hu hv hv fun p q hp hq => ?_
  rw [conj_prod, conj_prod]
  exact pow_le_pow_left₀ (KC.abs_nonneg _) (h _ _ hp hq) _

end

/-! ## Weighted estimates

The diagonal grows (slowly) without bound; hence low-energy
eigenstates have all Sobolev estimates. The argument applies
also in Galerkin compression and with forcing.
-/

def liftWeight (j : ℕ) (n : K) : K := K.sqrt (1+n)^j

theorem wt_nonneg (j n) : 0 ≤ liftWeight j n := pow_nonneg (K.sqrt_nonneg _) _

theorem wt_mono (j) : Monotone (liftWeight j) :=
  fun _ _ h => pow_le_pow_left₀ (K.sqrt_nonneg _) (K.sqrt_mono (by gcongr)) _

section

variable [Stage]

theorem soft_W (j) (hu : SoftZ u) : SoftZ (sobOp j u) :=
  softZ_kSymbolOp unitary_one (((LiftsOn.const 1).add
    (lifts_kDeg.mono (Set.subset_univ _))).sqrt.pow j).ofK hu

theorem cf_W (j) (hu : SoftZ u) (p q) :
    cf (sobOp j u) p q = liftWeight j (p+q) • cf u p q := by
  rw [← cf_arr, kCoeff_sobOp hU hu, degree_arr, cf_arr, liftWeight]

theorem sob_Down (hu : SoftZ u) (j) : sob j (Down u) ≤ sob j u / 4 := by
  have w := soft_W j hu
  refine le_trans ?_ (Down_bound w)
  refine cf_compare (soft_W j (soft_Down hu)) (soft_Down w) fun p q _ _ => ?_
  rw [cf_W _ (soft_Down hu), cf_Down hu, cf_Down w, cf_W _ hu, smul_comm]
  rw [abs_smul, abs_smul, abs_smul, abs_smul,
    abs_of_nonneg (wt_nonneg ..), abs_of_nonneg (wt_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (wt_mono _ (by karith))
    (KC.abs_nonneg _)) (abs_nonneg _)

theorem sob_Up (hu : SoftZ u) (j) {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (step : ∀ x, 0 ≤ x → liftWeight j (x+2) ≤ a * liftWeight j x + b) :
    sob j (Up u) ≤ (a * sob j u + b * knorm2 u) / 4 := by
  have wa := soft_real a (soft_W j hu)
  have wb := soft_real b hu
  have h := triangle wa wb
  rw [knorm2_smulK, knorm2_smulK, abs_of_nonneg ha, abs_of_nonneg hb] at h
  have ww := soft_add wa wb
  refine le_trans ?_ ((Up_bound ww).trans (div_le_div_of_nonneg_right h (by norm_num)))
  refine cf_compare (soft_W j (soft_Up hu)) (soft_Up ww) fun p q _ _ => ?_
  rw [cf_W _ (soft_Up hu), cf_Up hu, cf_Up ww, cf_add, cf_real, cf_real, cf_W _ hu,
    ← mul_smul a, ← add_smul, smul_comm, abs_smul, abs_smul, abs_smul, abs_smul,
    abs_of_nonneg (wt_nonneg ..)]
  by_cases z : cf u (p-1) (q-1) = 0
  · simp [z]
  obtain ⟨i,k⟩ := valid_cf z
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (KC.abs_nonneg _))
    (abs_nonneg _)
  rw [show p+q = p-1+(q-1)+2 by karith]
  exact (step _ (add_nonneg i.2 k.2)).trans (le_abs_self _)

theorem gal_cf (hu : SoftZ u) :
    Gal B u ↔ ∀ p q, cf u p q ≠ 0 → p+q ≤ B := by
  rw [gal_iff hU B hu]
  exact ⟨fun h p q ne => degree_arr _ _ ▸ h (arr2 p q) ne, fun h m ne => by
    rw [plane_degree]; exact h _ _ (cf_pi u m ▸ ne)⟩

theorem gal_Dg (h : Gal B u) : Gal B (Dg u) :=
  (gal_cf (soft_Dg h.soft)).mpr fun p q ne => (gal_cf h.soft).mp h p q fun z =>
    ne (by rw [cf_Dg h.soft, z, smul_zero])

theorem diagonal_est (hu : SoftZ u) (j) {β e N c : K} (hp : 0 ≤ β) (hN : Occ N)
    (high : β + e ≤ diag N) (hc : 0 ≤ c) (low : (β + e) * liftWeight j (N+N) ≤ c) :
    β * sob j u ≤ sob j (Dg u - e • u) + c * knorm2 u := by
  have d := soft_sub (soft_Dg hu) (soft_real e hu)
  have wd := soft_W j d
  have t := soft_real c hu
  have h := triangle wd t
  rw [knorm2_smulK, abs_of_nonneg hc] at h
  rw [← abs_of_nonneg hp, sob, ← knorm2_smulK]
  refine le_trans ?_ h
  refine cf_compare (soft_real _ (soft_W j hu)) (soft_add wd t) fun p q hi hk => ?_
  rw [cf_real, cf_W _ hu, cf_add, cf_W _ d, cf_sub, cf_Dg hu, cf_real, cf_real, ← sub_smul,
    ← mul_smul, ← mul_smul, ← add_smul, abs_smul, abs_smul,
    abs_of_nonneg (mul_nonneg hp (wt_nonneg ..))]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_abs_self _)) (KC.abs_nonneg _)
  by_cases big : β + e ≤ diag (max p q)
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr big) (wt_nonneg ..)).trans
      (le_add_of_nonneg_right hc)
  have hm := hi.max hk
  have l : max p q ≤ N := le_of_not_ge (fun g => big (high.trans (diag_mono hN hm g)))
  obtain ⟨ip,iq⟩ := max_le_iff.mp l
  have l' := (diag_nonneg hm).trans (le_of_not_ge big)
  have t' := (mul_le_mul_of_nonneg_left (wt_mono j (add_le_add ip iq)) l').trans low
  karith [t', mul_nonneg (wt_nonneg j (p+q)) (diag_nonneg hm)]

theorem sob_sub (hu : SoftZ u) (hv : SoftZ v) (j) :
    sob j (u-v) ≤ sob j u + sob j v := by
  have h := sob_add_le hu (soft_real (-1) hv) j
  rwa [sob_smulK, neg_one_smul, abs_neg, abs_one, one_mul, ← sub_eq_add_neg] at h

theorem elliptic_est (h : Gal B u) (j) {a b e N c : K}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (step : ∀ x, 0 ≤ x → liftWeight j (x+2) ≤ a * liftWeight j x + b)
    (hN : Occ N) (high : (2+a)/4 + e ≤ diag N) (hc : 0 ≤ c)
    (low : ((2+a)/4 + e) * liftWeight j (N+N) ≤ c) :
    sob j u ≤ 4 * sob j (kProj B (residual e u)) + (b+4*c) * knorm2 u := by
  have hu := h.soft
  have l := diagonal_est hu j (by positivity) hN high hc low
  have d := soft_Down hu
  have t := soft_Up hu
  have p := soft_add d t
  have i : kProj B (residual e u) - kProj B (Down u + Up u) = Dg u - e • u := by
    rw [← galMap_apply, ← galMap_apply, ← map_sub,
      show residual e u - (Down u + Up u) = Dg u - e • u by rw [residual, J_matrix]; abel]
    exact ((gal_Dg h).sub (h.smulK e)).proj
  have r := sob_sub (softZ_kProj B (soft_residual e hu)) (softZ_kProj B p) j
  rw [i] at r
  have s := (sob_kProj_le p j B).trans ((sob_add_le d t j).trans
    (add_le_add (sob_Down hu j) (sob_Up hu j ha hb step)))
  karith [l,r,s]

theorem diag_large {x : K} (h : x ≲ₖ 1) : ∃ n : ℕ, x ≤ diag n := by
  obtain ⟨r,hr⟩ := kbound_one_iff.mp h
  obtain ⟨n,l⟩ := (rdiag_tendsto.eventually (eventually_ge_atTop r)).exists
  refine ⟨n, ?_⟩
  rw [diag_nat]
  exact (le_abs_self _).trans (hr.trans (K.real_strictMono.monotone l))

omit [Stage] in
theorem wt_succ (j) (x) (h : 0 ≤ x) :
    liftWeight j (x+2) ≤ 2^j * liftWeight j x + 0 := by
  rw [add_zero, liftWeight, liftWeight, ← mul_pow]
  refine pow_le_pow_left₀ (K.sqrt_nonneg _) (le_of_sq_le_sq ?_
    (mul_nonneg zero_le_two (K.sqrt_nonneg _))) _
  rw [mul_pow, K.sq_sqrt (by positivity), K.sq_sqrt (by positivity)]
  karith [h]

theorem elliptic (h : Gal B u) (j) {e : K} (he : e ≲ₖ 1) :
    sob j u ≲ₖ sob j (kProj B (residual e u)) + knorm2 u := by
  have a : (2+2^j)/4 + e ≲ₖ 1 := by
    refine KBound.add ?_ he
    simpa [map_ofNat] using KBound.real (b := Ultra.Budget.base) ((2+2^j)/4)
  obtain ⟨n,l⟩ := diag_large a
  have g := wt_nonneg j ((n : K)+n)
  have est := elliptic_est h j (by positivity) le_rfl (wt_succ j) (.natCast n) l
    (mul_nonneg (abs_nonneg _) g) (mul_le_mul_of_nonneg_right (le_abs_self _) g)
  rw [zero_add] at est
  have g' : liftWeight j ((n : K)+n) ≲ₖ 1 := by
    simpa [liftWeight, ← K.sqrt_real] using KBound.real (b := Ultra.Budget.base)
      (Real.sqrt (1+((n : ℝ)+n))^j)
  have f : 4 ≲ₖ 1 := by
    simpa [map_ofNat] using KBound.real (b := Ultra.Budget.base) 4
  exact (KBound.of_le (sob_nonneg ..) est).trans (.add
    (f.mul_left (.of_le (sob_nonneg ..) (le_add_of_nonneg_right (knorm2_nonneg _))))
    ((f.mul_left (a.abs.mul_left g')).mul_left (.of_le (knorm2_nonneg _)
      (le_add_of_nonneg_left (sob_nonneg ..)))))

theorem eventually_gal (hu : SoftZ u) : ∀ᶠ B in atTop, Gal B u := by
  obtain ⟨N,f⟩ := (eventually_fits hu).exists
  refine (eventually_ge_atTop (N+N)).mono fun B hb => (gal_cf hu).mpr fun p q ne => ?_
  exact (add_le_add (f p q ne).1 (f p q ne).2).trans hb

omit [Zoom] [Stage] in
theorem rdiag_ten : 1.4 ≤ rdiag 10 := by norm_num [rdiag, Finset.sum_range_succ]

omit [Stage] in
theorem map_ofScientific (n b k) :
    K.real (OfScientific.ofScientific n b k) = OfScientific.ofScientific n b k := by
  rw [← Rat.cast_ofScientific, map_ratCast, Rat.cast_ofScientific]

theorem diag_ten : 1.4 ≤ diag 10 := by
  have h := K.real_strictMono.monotone rdiag_ten
  rw [← diag_nat, map_ofScientific] at h
  exact h

theorem numeric_est (hu : SoftZ u) (j) {e d : K} (he : e ≤ 0.4)
    (step : ∀ x, 0 ≤ x → liftWeight j (x+2) ≤ 2 * liftWeight j x + 8)
    (hd : 8 + 4 * (1.4 * liftWeight j (10+10)) ≤ d) :
    sob j u ≤ 4 * sob j (residual e u) + d * knorm2 u := by
  obtain ⟨B,h,g⟩ := ((eventually_gal hu).and (eventually_gal (soft_residual e hu))).exists
  have l : (2+2)/4 + e ≤ 1.4 := by karith [he]
  have w := wt_nonneg j (10+10)
  have est := elliptic_est h j zero_le_two (by norm_num) step (.ofNat 10) (l.trans diag_ten)
    (mul_nonneg (by norm_num) w) (mul_le_mul_of_nonneg_right l w)
  rw [g.proj] at est
  exact est.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd (knorm2_nonneg _)))

omit [Stage] in
theorem wt_two {x : K} (h : 0 ≤ x) : liftWeight 2 x = 1+x := K.sq_sqrt (by positivity)

omit [Stage] in
theorem wt_four {x : K} (h : 0 ≤ x) : liftWeight 4 x = (1+x)^2 := by
  rw [liftWeight, show 4 = 2*2 by rfl, pow_mul, K.sq_sqrt (by positivity)]

theorem elliptic2 (hu : SoftZ u) {e : K} (he : e ≤ 0.4) :
    sob 2 u ≤ 4 * sob 2 (residual e u) + 130 * knorm2 u := by
  apply numeric_est hu 2 he
  · intro x h
    rw [wt_two (by positivity), wt_two h]
    karith [h]
  · rw [wt_two (by positivity)]
    norm_num

theorem elliptic4 (hu : SoftZ u) {e : K} (he : e ≤ 0.4) :
    sob 4 u ≤ 4 * sob 4 (residual e u) + 2500 * knorm2 u := by
  apply numeric_est hu 4 he
  · intro x h
    rw [wt_four (by positivity), wt_four h]
    karith [sq_nonneg (x-1)]
  · rw [wt_four (by positivity)]
    norm_num

end

/-! ## Counting below 0.49

Delete the square max(p,q) < 2, giving a form > 0.49 on the
remaining coordinates. This requires more precision than the
lower bound on the diagonal minus 1/2 at indices 2 and 3.
Charge some shift cost to the next index via a multiplier.
-/

namespace Charge

def w (x : K) := min 0.6 (0.494*(x-2))

def symbol (m : Y) : KC := w (max (m 0) (m 1))

theorem lifts_symbol : LiftsOn symbol gridZ.set :=
  ((LiftsOn.const _).min ((LiftsOn.const _).mul
    (((LiftsOn.id.apply _).max (LiftsOn.id.apply _)).sub (.const _)))).ofK

def W (u : Orbital) := kSymbolOp U symbol u

theorem large {x} (h : 4 ≤ x) : w x = 0.6 :=
  min_eq_left (by karith [h])

variable [Stage]

theorem edge {x} (h : Occ x) (i : 2 ≤ x) :
    1 ≤ (diag x - 0.491 - w x^2) * (16*w (x+1)^2) := by
  have A : Occ 2 := .ofNat 2
  have B : Occ 3 := .ofNat 3
  have d2 : diag 2 = 3/4 := by
    rw [show (2 : K) = 0+1+1 by norm_num, diag_succ Occ.zero.up, diag_succ Occ.zero, diag_zero]
    norm_num
  have d3 : diag 3 = 11/12 := by
    rw [show (3 : K) = 2+1 by norm_num, diag_succ A, d2]
    norm_num
  have d4 : diag 4 = 25/24 := by
    rw [show (4 : K) = 3+1 by norm_num, diag_succ B, d3]
    norm_num
  rcases i.eq_or_lt with rfl|i
  · rw [d2]
    norm_num [w]
  have j : 3 ≤ x := by karith [A.step h i]
  rw [large (show 4 ≤ x+1 by karith [j])]
  rcases j.eq_or_lt with rfl|j
  · rw [d3]
    norm_num [w]
  have k : 4 ≤ x := by karith [B.step h j]
  have l := diag_mono (.ofNat 4) h k
  rw [d4] at l
  rw [large k]
  karith [l]

theorem soft (hu : SoftZ u) : SoftZ (W u) := softZ_kSymbolOp hU lifts_symbol hu

theorem coeff (hu : SoftZ u) (p q) :
    cf (W u) p q = w (max p q) • cf u p q := by
  rw [W, ← cf_arr, kCoeff_kSymbolOp hU lifts_symbol hu, KC.smul_def]; rfl

theorem adj (hu : SoftZ u) (hv : SoftZ v) : kip2 u (W v) = kip2 (W u) v := by
  rw [W, W, kip2_kSymbolOp hU lifts_symbol hu hv,
    show (fun m => conj (symbol m)) = symbol by funext m; rw [symbol, KC.conj_ofK]]

omit [Stage] in
theorem matrix {d t : K} (h : 1 ≤ d * (16*t^2)) (x y : KC) :
    -16 * (t • y).abs^2 ≤ d * x.abs^2 + 2 * (conj x * y).re := by
  have hp : 0 < 16*t^2 := lt_of_le_of_ne (by positivity) fun e => by
    rw [← e, mul_zero] at h; exact not_le.mpr zero_lt_one h
  have l := (abs_le.mp (KC.abs_re_le_abs (conj x * y))).1
  rw [KC.abs_mul, KC.abs_conj] at l
  rw [abs_smul, mul_pow, sq_abs]
  apply (mul_le_mul_iff_right₀ hp).mp
  karith [sq_nonneg (x.abs - 16*t^2*y.abs),
    mul_le_mul_of_nonneg_left l hp.le, mul_le_mul_of_nonneg_right h (sq_nonneg x.abs)]

theorem count (hu : SoftZ u) (h : ∀ p q, cf u p q ≠ 0 → 2 ≤ max p q) :
    0.491 * knorm2 u ^ 2 ≤ bill u := by
  have w' := soft hu
  have d := soft_Down w'
  have l : (kip2 (Down (W u)) ((-16 : K) • Down (W u))).re ≤
      (kip2 u (Dg u - (0.491 : K) • u - W (W u) + (2 : K) • Down u)).re := by
    refine form_le d (soft_real _ d) hu
      (soft_add (soft_sub (soft_sub (soft_Dg hu) (soft_real _ hu)) (soft w'))
        (soft_real _ (soft_Down hu))) fun p q hp hq => ?_
    have e : cf (Down (W u)) p q = w (max p q + 1) • cf (Down u) p q := by
      rw [cf_Down w', coeff hu, cf_Down hu, max_add_add_right, smul_comm]
    rw [cf_real, conj_prod_smul, conj_prod, e, cf_add, cf_sub, cf_sub, cf_Dg hu,
      cf_real, cf_real, coeff w', coeff hu, ← sub_smul, ← mul_smul, ← sub_smul,
      mul_add, KC.add_re, conj_prod_smul, conj_prod, conj_prod_smul, ← sq]
    by_cases z : cf u p q = 0
    · simpa [z] using (mul_nonpos_of_nonpos_of_nonneg (show (-16:K) ≤ 0 by norm_num)
        (sq_nonneg (w (max p q + 1) • cf (Down u) p q).abs))
    exact matrix (edge (hp.max hq) (h p q z)) ..
  rw [kip2_real_right, kip2_add_right, kip2_sub_right, kip2_sub_right, kip2_real_right,
    adj hu w', kip2_real_right, KC.smul_re, kip_re d, KC.add_re, KC.sub_re, kip_re w',
    KC.sub_re, KC.smul_re, KC.smul_re, kip_re hu] at l
  rw [bill_split hu]
  karith [l, pow_le_pow_left₀ (knorm2_nonneg _) (Down_bound w') 2]

end Charge

/-! ## Galerkin variations -/

structure Jac (L : Orbital → Orbital) : Prop where
  soft {u : Orbital} : SoftZ u → SoftZ (L u)
  adj {u v : Orbital} : SoftZ u → SoftZ v → kip2 (L u) v = kip2 u (L v)
  lifts {α R : Type} [Reps α R] {s : Set α} {f : α → Orbital} {w : ℝ} :
    0 ≤ w → ClearOn w f s → LiftsOn (fun x => kip2 (f x) (L (f x))) s

variable {L L' : Orbital → Orbital}

theorem Jac.sub (h : Jac L) (g : Jac L') : Jac (fun u => L u - L' u) where
  soft hu := soft_sub (h.soft hu) (g.soft hu)
  adj hu hv := by rw [kip2_sub_left, kip2_sub_right, h.adj hu hv, g.adj hu hv]
  lifts hw hf := by simpa only [kip2_sub_right] using (h.lifts hw hf).sub (g.lifts hw hf)

section
open scoped OClear
variable [Stage]

theorem jac_mul (c : K) : Jac (fun u => c • u) where
  soft hu := soft_real _ hu
  adj hu hv := by rw [kip2_real_left, kip2_real_right]
  lifts _ hf := by simpa only [kip2_real_right] using (LiftsOn.const c).smul (hf.ip hf)

theorem jac_H : Jac H where
  soft := soft_H
  adj hu hv := by rw [H, H, adj_hband .zero hu hv, neg_zero]
  lifts {α R _ s f w} hw hf := by
    have h : LiftsOn (fun x => ∫ᶻ θ, wt θ • ray 0 θ (f x) (f x) ∂circleZ) s := by
      apply LiftsOn.integralZ_finite
      unfold Function.uncurry wt ray rotB
      refine LiftsOn.smul (by oclear) (LiftsOn.mul (by oclear) ?_)
      apply lifts_logB (p := w) <;> oclear
    refine h.congr fun x hx => ?_
    have hs := (hf.band x hx).softZ
    exact (kip_hband .zero hs hs).symm

theorem jac_J : Jac J := jac_H.sub (jac_mul _)

theorem jac_residual (e) : Jac (residual e) := jac_J.sub (jac_mul _)

namespace Jac

variable (h : Jac L)
include h

theorem map_sub (hu : SoftZ u) (hv : SoftZ v) : L (u-v) = L u - L v := by
  have i := soft_sub hu hv
  refine KIPTheory.kip2_ext (h.soft i) (soft_sub (h.soft hu) (h.soft hv)) fun x hx => ?_
  rw [← h.adj hx i, kip2_sub_right, kip2_sub_right, h.adj hx hu, h.adj hx hv]

theorem map_add (hu : SoftZ u) (hv : SoftZ v) : L (u+v) = L u + L v :=
  sub_eq_iff_eq_add.mp (by rw [← h.map_sub (soft_add hu hv) hv, add_sub_cancel_right])

theorem map_zero : L 0 = 0 := by
  simpa using h.map_sub (u := 0) (v := 0) .zero .zero

theorem map_smul (hu : SoftZ u) (c : KC) : L (c • u) = c • L u := by
  have i := soft_smul c hu
  refine KIPTheory.kip2_ext (h.soft i) (soft_smul _ (h.soft hu)) fun x hx => ?_
  rw [← h.adj hx i, kip2_smul_right, kip2_smul_right, h.adj hx hu]

theorem map_real (hu : SoftZ u) (c : K) : L (c • u) = c • L u := by
  rw [real_smul, real_smul (L u), h.map_smul hu]

end Jac

omit [Stage] in
theorem kip_re_symm (u v : Orbital) : (kip2 u v).re = (kip2 v u).re := by
  rw [← kip2_conj_symm u v, KC.conj_re]

theorem kip_gal (hu : Gal B u) (hv : SoftZ v) :
    kip2 u (kProj B v) = kip2 u v := by
  rw [kip2_kProj B hu.soft hv, hu.proj]

theorem kip_sub_sq (hu : SoftZ u) (hv : SoftZ v) :
    knorm2 (u-v)^2 = knorm2 u^2 + knorm2 v^2 - 2*(kip2 u v).re := by
  rw [← kip_re (soft_sub hu hv), kip2_sub_left, kip2_sub_right, kip2_sub_right,
    KC.sub_re, KC.sub_re, KC.sub_re, kip_re hu, kip_re hv, kip_re_symm v u]
  karith

theorem kip_same (hu : SoftZ u) (hv : SoftZ v)
    (hn : knorm2 u ≤ knorm2 v) (h : knorm2 v^2 ≤ (kip2 u v).re) : u = v := by
  refine sub_eq_zero.mp ((soft_sub hu hv).integrableZ.knorm2_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm ?_ (sq_nonneg _))))
  karith [kip_sub_sq hu hv, pow_le_pow_left₀ (knorm2_nonneg _) hn 2,h]

end

def target (L : Orbital → Orbital) (f u : Orbital) : K :=
  (kip2 u (L u)).re - 2 * (kip2 u f).re

theorem slope {a b : K} (h : ∀ t ∈ Set.Ioc (0 : K) 1, 0 ≤ a + t*b) : 0 ≤ a := by
  by_contra! l
  have i := h 1 ⟨zero_lt_one, le_rfl⟩
  have b0 : 0 < b := by karith [i,l]
  have t := h (-a/2/b) ⟨by exact div_pos (by karith [l]) b0,
    (div_le_one b0).mpr (by karith [l,i])⟩
  rw [div_mul_cancel₀ _ b0.ne'] at t
  karith [t,l]

namespace Jac

variable [Stage] (h : Jac L)
include h
variable {R : K} {f : Orbital}

theorem variation (hu : Gal B u) (hv : Gal B v) (t) :
    target L f (u + t • v) = target L f u + t *
      (2 * (kip2 v (kProj B (L u) - f)).re + t * (kip2 v (L v)).re) := by
  unfold target
  rw [h.map_add hu.soft (soft_real _ hv.soft), h.map_real hv.soft, kip2_sub_right,
    kip_gal hv (h.soft hu.soft)]
  simp only [kip2_add_left, kip2_add_right, kip2_real_left, kip2_real_right, KC.add_re,
    KC.smul_re, KC.sub_re]
  rw [← h.adj hu.soft hv.soft, kip_re_symm (L u) v]
  karith

theorem first_order (hu : Gal B u) (lu : knorm2 u ≤ R)
    (min : ∀ v, Gal B v → knorm2 v ≤ R → target L f u ≤ target L f v)
    (hv : Gal B v) (lv : knorm2 v ≤ R) :
    0 ≤ (kip2 (v-u) (kProj B (L u) - f)).re := by
  refine nonneg_of_mul_nonneg_right (slope (b := (kip2 (v-u) (L (v-u))).re) ?_) zero_lt_two
  rintro t ⟨ht,lt⟩
  apply nonneg_of_mul_nonneg_right _ ht
  apply nonneg_of_le_add_right (a := target L f u)
  rw [← variation h hu (hv.sub hu)]
  apply min _ (hu.add ((hv.sub hu).smulK _))
  have e : u + t • (v-u) = (1-t) • u + t • v := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [e]
  refine (triangle (soft_real _ hu.soft) (soft_real _ hv.soft)).trans ?_
  have i := sub_nonneg.mpr lt
  rw [knorm2_smulK, knorm2_smulK, abs_of_nonneg i, abs_of_pos ht]
  exact (add_le_add (mul_le_mul_of_nonneg_left lu i)
    (mul_le_mul_of_nonneg_left lv ht.le)).trans (by rw [sub_mul, one_mul, sub_add_cancel])

theorem normal (hR : 0 < R) (hf : Gal B f)
    (hu : Gal B u) (lu : knorm2 u ≤ R)
    (min : ∀ v, Gal B v → knorm2 v ≤ R → target L f u ≤ target L f v) :
    kProj B (L u) = f ∨ (knorm2 u = R ∧
      ∃ s : K, s < 0 ∧ kProj B (L u) - f = s • u) := by
  by_cases l : kProj B (L u) = f
  · exact .inl l
  let g := kProj B (L u) - f
  have hg : Gal B g := (Gal.kProj _ (h.soft hu.soft)).sub hf
  have pos := hg.soft.integrableZ.knorm2_pos.mpr (sub_ne_zero.mpr l)
  let t := R / knorm2 g
  have tp : 0 < t := div_pos hR pos
  let v := (-t) • g
  have hv : Gal B v := hg.smulK _
  have lv : knorm2 v = R := by
    rw [show v = (-t) • g from rfl, knorm2_smulK, abs_neg, abs_of_pos tp, div_mul_cancel₀ _ pos.ne']
  have i : 0 ≤ (kip2 (v-u) g).re := h.first_order hu lu min hv lv.le
  have j : (kip2 (v-u) v).re ≤ 0 := by
    change (kip2 (v-u) ((-t) • g)).re ≤ 0
    rw [kip2_real_right, KC.smul_re]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr tp.le) i
  rw [kip2_sub_left, KC.sub_re, kip_re hv.soft] at j
  have e := kip_same hu.soft hv.soft (lu.trans lv.ge) (sub_nonpos.mp j)
  refine .inr ⟨by rw [e, lv], (-t)⁻¹, inv_neg''.mpr (neg_lt_zero.mpr tp), ?_⟩
  change g = (-t)⁻¹ • u
  exact (inv_smul_eq_iff₀ (neg_ne_zero.mpr tp.ne')).mpr e |>.symm

theorem min_ball (hR : 0 < R) (hf : Gal B f) :
    ∃ u, Gal B u ∧ knorm2 u ≤ R ∧
      ∀ v, Gal B v → knorm2 v ≤ R → target L f u ≤ target L f v := by
  let S := {a : MapZ Y KC | Gal B a ∧ sob 0 a ≤ R}
  have c : CompactZ S := compact_gal ..
  obtain ⟨w,hw,l⟩ := ((eventually_ge_atTop 0).and (budget B)).exists
  have i : ClearOn w MapZ.val S := ⟨MapZ.eval.mono (Set.subset_univ _),
    fun _ hx => hx.1.band hw l⟩
  have j : LiftsOn (fun a : MapZ Y KC => target L f a) S :=
    (h.lifts hw i).re.sub ((LiftsOn.const 2).mul (i.ip (.const (hf.band hw l))).re)
  have mem (v) (hv : Gal B v) (lv : knorm2 v ≤ R) :
      (⟨v,hv.soft.lifts⟩ : MapZ Y KC) ∈ S :=
    ⟨hv,(sob_zero hv.soft).trans_le lv⟩
  obtain ⟨a,⟨ha,la⟩,m⟩ := c.exists_isMinOn
    ⟨_,mem 0 (Gal.zero _) (by simpa using hR.le)⟩ j
  rw [sob_zero ha.soft] at la
  exact ⟨a,ha,la,fun v hv lv => m (mem v hv lv)⟩

theorem semidefinite
    (no : ∀ u, Gal B u → knorm2 u = 1 → ∀ s : K, s < 0 → kProj B (L u) ≠ s • u)
    (hv : Gal B v) :
    0 ≤ (kip2 v (L v)).re := by
  obtain ⟨u,hu,lu,m⟩ := h.min_ball zero_lt_one (Gal.zero B)
  have i : kProj B (L u) = 0 := by
    rcases h.normal zero_lt_one (Gal.zero B) hu lu m with done|⟨n,s,hs,e⟩
    · exact done
    · rw [sub_zero] at e
      exact (no u hu n s hs e).elim
  have z (a) : target L 0 a = (kip2 a (L a)).re := by simp [target]
  let t := (1 + knorm2 v)⁻¹
  have p := add_pos_of_pos_of_nonneg zero_lt_one (knorm2_nonneg v)
  have tp : 0 < t := inv_pos.mpr p
  have n : knorm2 (t • v) ≤ 1 := by
    rw [knorm2_smulK, abs_of_pos tp, inv_mul_le_iff₀ p, mul_one]
    exact le_add_of_nonneg_left zero_le_one
  have j := m _ (hv.smulK _) n
  rw [z, z, ← kip_gal hu (h.soft hu.soft), i, kip2_zero_right, KC.zero_re,
    h.map_real hv.soft, kip2_real_right, kip2_real_left, KC.smul_re, KC.smul_re] at j
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right j tp) tp

theorem onto {d : K} (hd : 0 < d)
    (bound : ∀ v, Gal B v → d * knorm2 v^2 ≤ (kip2 v (L v)).re)
    (hf : Gal B f) : ∃ u, Gal B u ∧ kProj B (L u) = f := by
  let R := (1 + knorm2 f) / d
  have pr : 0 < R := div_pos (add_pos_of_pos_of_nonneg zero_lt_one (knorm2_nonneg _)) hd
  obtain ⟨u,hu,lu,m⟩ := h.min_ball pr hf
  refine ⟨u,hu,?_⟩
  rcases h.normal pr hf hu lu m with e|⟨n,s,hs,e⟩
  · exact e
  have i : d * knorm2 u^2 ≤ knorm2 u * knorm2 f := by
    refine (bound u hu).trans ?_
    rw [← kip_gal hu (h.soft hu.soft), sub_eq_iff_eq_add.mp e, kip2_add_right, kip2_real_right,
      KC.add_re, KC.smul_re, kip_re hu.soft]
    exact (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg hs.le (sq_nonneg _))).trans
      (abs_le.mp (kip_abs hu.soft hf.soft)).2
  rw [n, sq, mul_left_comm, mul_div_cancel₀ _ hd.ne',
    mul_le_mul_iff_right₀ pr] at i
  exact (not_le.mpr (lt_add_of_pos_left _ zero_lt_one) i).elim

end Jac

/-! ## Removing Galerkin cutoffs -/

abbrev roof : K := mon (-1)

theorem below {x : K} (h : Price 0 x) : x < roof :=
  (le_abs_self _).trans_lt (h.high (show (-1:ℝ) < 0 by norm_num)).abs_lt_mon

structure Regular (u : Orbital) : Prop where
  soft : SoftZ u
  sob : ∀ j, sob j u ≲ₖ 1

variable [Stage]

theorem sharp_band (hu : SoftZ u) :
    Band 0 u ↔ ∀ p q, cf u p q ≠ 0 → Price 0 (p+q) := by
  rw [band_iff hu le_rfl, mul_zero]
  constructor
  · intro h p q ne
    exact (h p q ne).1.add (h p q ne).2
  · intro h p q ne
    obtain ⟨hp,hq⟩ := valid_cf ne
    exact ⟨(h p q ne).of_le hp.2 (le_add_of_nonneg_right hq.2),
      (h p q ne).of_le hq.2 (le_add_of_nonneg_left hp.2)⟩

theorem roof_gal (hu : Band 0 u) : Gal roof u :=
  (gal_cf hu.softZ).mpr fun p q ne => (below ((sharp_band hu.softZ).mp hu p q ne)).le

theorem sharp_J (hu : Band 0 u) : Band 0 (J u) := by
  have b := (sharp_band hu.softZ).mp hu
  refine (sharp_band (soft_J hu.softZ)).mpr fun p q ne => ?_
  by_contra h
  apply ne
  have z : cf u p q = 0 := of_not_not fun t => h (b _ _ t)
  have a : cf u (p+1) (q+1) = 0 := of_not_not fun t => h (by
    rw [show p+q = (p+1)+(q+1) - (1+1) by karith]
    exact (b _ _ t).sub (Price.one.add .one))
  have c : cf u (p-1) (q-1) = 0 := of_not_not fun t => h (by
    rw [show p+q = (p-1)+(q-1) + (1+1) by karith]
    exact (b _ _ t).add (Price.one.add .one))
  rw [cf_J hu.softZ, z, a, c, smul_zero, smul_zero, smul_zero, add_zero, add_zero]

theorem Regular.band (h : Regular u) : Band 0 u := by
  refine (band_iff_sob h.soft le_rfl).mpr ⟨0, fun j => ?_⟩
  rw [mul_zero, sub_zero, price_iff_kbound, mon_zero]
  exact (h.sob j).up

theorem regular_iff : Regular u ↔ SchwartzCap Ultra.Budget.base 1 u := by
  rw [schwartzCap_iff_sob]
  exact ⟨fun h => ⟨h.band,h.sob⟩, fun h => ⟨h.1.softZ,h.2⟩⟩

namespace Regular

theorem norm (h : Regular u) : knorm2 u ≲ₖ 1 := by
  rw [← sob_zero h.soft]
  exact h.sob _

theorem gal (h : Regular u) (l : roof ≤ B) : Gal B u := (roof_gal h.band).mono l

theorem proj_residual (h : Regular u) (l : roof ≤ B) (e) :
    kProj B (residual e u) = residual e u :=
  (((roof_gal (sharp_J h.band)).mono l).sub ((h.gal l).smulK e)).proj

theorem of_gal (h : Gal B u) {e} (he : e ≲ₖ 1)
    (hn : knorm2 u ≲ₖ 1) (g : Regular (kProj B (residual e u))) :
    Regular u :=
  ⟨h.soft, fun j => (elliptic h j he).trans ((g.sob j).add hn)⟩

theorem zero : Regular 0 := by
  have h : SoftZ (0 : Orbital) := .zero
  exact ⟨h,fun j => by rw [(sob_eq_zero h j).mpr rfl]; exact .zero⟩

theorem of_eigen (hu : SoftZ u) {e} (he : e ≲ₖ 1) (hn : knorm2 u ≲ₖ 1)
    (h : J u = e • u) : Regular u := by
  obtain ⟨B,g⟩ := (eventually_gal hu).exists
  apply of_gal g he hn
  rw [residual, h, sub_self, (Gal.zero B).proj]
  exact zero

theorem sub (hu : Regular u) (hv : Regular v) : Regular (u-v) :=
  ⟨soft_sub hu.soft hv.soft, fun j =>
    (KBound.of_le (sob_nonneg ..) (sob_sub hu.soft hv.soft j)).trans
      ((hu.sob j).add (hv.sob j))⟩

theorem add (hu : Regular u) (hv : Regular v) : Regular (u+v) := by
  simpa using hu.sub (zero.sub hv)

theorem smul (hu : Regular u) {c : KC} (hc : c.abs ≲ₖ 1) : Regular (c • u) :=
  ⟨soft_smul _ hu.soft, fun j => by rw [sob_smul]; exact hc.mul_left (hu.sob j)⟩

theorem real (hu : Regular u) {c : K} (hc : c ≲ₖ 1) : Regular (c • u) := by
  rw [real_smul]
  exact hu.smul (by rw [KC.abs_ofK]; exact hc.abs)

theorem kip (hu : Regular u) (hv : Regular v) : (kip2 u v).abs ≲ₖ 1 :=
  (KBound.of_le (KC.abs_nonneg _) (kip_cs hu.soft hv.soft)).trans
    (hu.norm.mul_left hv.norm)

end Regular

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point
