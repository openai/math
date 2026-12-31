module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinAngle
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Basic algebra of scri traces and lapses -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ComplexConjugate ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Filter
open scoped Topology

/-! ### Access to trace components -/

section Emit

variable (e : ℝ) (L : Tilt) (S : Beam) (p : Sky) (b : Bill)

lemma emit_a : (emit e L S p b).a = 0 := by
  funext i
  fin_cases i <;> rfl

lemma emit_b : (emit e L S p b).b = -basis 1 := by
  funext i
  rw [Pi.neg_apply]
  fin_cases i <;> first | exact (neg_zero).symm | rfl

lemma emit_c : (emit e L S p b).c = quad 0 (conj (dot L S p)) ((e:ℂ)^2 / 2) 0 := rfl

lemma emit_t : (emit e L S p b).t = quad (e * dyad p.2 (L p.1).2) 0 (S p) 0 := rfl

lemma emit_q : (emit e L S p b).q =
    quad ((e:ℂ)^2 * ((L p.1).1 - (tilt L p : ℂ) / 2)) (e * conj (dz S p)) (e * dz S p) 0 := by
  change quad ((↑(e^2 * _ : ℝ) : ℂ)) (e * conj (dz S p)) (conj (e * conj (dz S p))) _ = _
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_ofNat, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]

lemma emit_ψ0 : (emit e L S p b).ψ 0 = weyl0 L S p := rfl
lemma emit_ψ1 : (emit e L S p b).ψ 1 = weyl1 e L S p := rfl
lemma emit_ψ2 : (emit e L S p b).ψ 2 = weyl2 e L S p b.mass := rfl
lemma emit_ψ3 : (emit e L S p b).ψ 3 = b.third := rfl
lemma emit_ψ4 : (emit e L S p b).ψ 4 = b.fourth := rfl

lemma emit_z : (emit e L S p b).z 0 = basis 1 := by
  funext i
  simp only [State.z, emit_b, Pi.neg_apply, neg_neg, Complex.ofReal_zero, zero_mul, add_zero]

lemma emit_k : (emit e L S p b).k 0 = 0 := by
  funext i
  simp only [State.k, emit_a, rc, Pi.zero_apply, map_zero, Complex.ofReal_zero, zero_mul, add_zero]

lemma gauge_emit : Gauge (emit e L S p b) :=
  ⟨emit_z .., emit_k .., rfl⟩

lemma encodes_emit : Encodes e L S p (emit e L S p b) := ⟨b,rfl⟩

end Emit

lemma Gauge.det {s : State} (h : Gauge s) : s.det 0 = 1 := by
  rw [State.det, h.dyad]
  change Complex.normSq 1 - Complex.normSq 0 = 1
  rw [map_one, map_zero, sub_zero]

lemma Gauge.good {s : State} (h : Gauge s) {l : ℝ} (hl : 0 < l) : s.Good 0 l :=
  ⟨hl,h.det.symm ▸ zero_lt_one⟩

variable {e : ℝ} {L : Tilt} {S : Beam} {p : Sky}

lemma Encodes.gauge {s : State} (h : Encodes e L S p s) : Gauge s := by
  obtain ⟨b,rfl⟩ := h
  exact gauge_emit ..

lemma Encodes.shear {s : State} (h : Encodes e L S p s) : s.t 2 = S p := by
  obtain ⟨b,rfl⟩ := h
  rfl

/-! ### Charge transport -/

lemma haul_self {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℝ)
    (f₀ : Q → F) (f : Sky → F) (u : Q) :
    haul a f₀ f (a,u) = f₀ u := by
  simp only [haul, intervalIntegral.integral_same, add_zero]

section
variable (e L S) (a : ℝ) (b : Q → Bill)

lemma pay_mass (p : Sky) : (pay e L S a b p).mass =
    haul a (fun u => (b u).mass) (flux L S) p := rfl

lemma pay_third (p : Sky) : (pay e L S a b p).third =
    haul a (fun u => (b u).third) (source e L S 2 (weyl1 e L S)
      (fun q => weyl2 e L S q (pay e L S a b q).mass)) p := rfl

lemma pay_fourth (p : Sky) : (pay e L S a b p).fourth =
    haul a (fun u => (b u).fourth) (source e L S 3
      (fun q => weyl2 e L S q (pay e L S a b q).mass) (fun q => (pay e L S a b q).third)) p := rfl

lemma pay_self (u : Q) : pay e L S a b (a,u) = b u := by
  simp only [pay, haul_self, Bill.mass, Bill.third, Bill.fourth]

lemma broadcast_self (u : Q) : broadcast e L S a b (a,u) = emit e L S (a,u) (b u) := by
  rw [broadcast, pay_self]

lemma encodes_broadcast (p : Sky) : Encodes e L S p (broadcast e L S a b p) :=
  encodes_emit ..

end

variable {k : ℕ∞ω} {I : Set ℝ}

/-! ### Lapse -/

lemma aim_add (b c : Shift) (N : Fin 3 → ℝ) : aim (b+c) N = aim b N + aim c N := by
  rw [aim, aim, aim, Prod.fst_add, Prod.snd_add, add_dotProduct, add_add_add_comm]

lemma aim_smul (r : ℝ) (b : Shift) (N : Fin 3 → ℝ) : aim (r • b) N = r * aim b N := by
  rw [aim, aim, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_add]

lemma aim_time (r : ℝ) (N : Fin 3 → ℝ) : aim (r,0) N = r := by
  rw [aim, zero_dotProduct, add_zero]

lemma contDiff_aim : ContDiff ℝ k (Function.uncurry aim) := by
  unfold Function.uncurry aim dotProduct
  fun_prop

lemma tilt_level (p : Sky) : tilt level p = 1 := aim_time ..

lemma lapse_level (p : Pt) : lapse level p = 1 := aim_time ..

lemma spinZero_tilt (L : Tilt) (v : ℝ) : SpinZero fun u => tilt L (v,u) :=
  spinZero_n.comp (aim (L v))

lemma isInv_lapse (L : Tilt) : IsInv (lapse L) := fun p hp d hd =>
  spinZero_tilt L p.v d p.u hd hp

lemma contDiffAt_tilt (h : ContDiffAt ℝ k L p.1) (hp : p.2 ≠ 0) :
    ContDiffAt ℝ k (tilt L) p :=
  contDiff_aim.comp_contDiffAt p <|
    (h.comp p contDiffAt_fst).prodMk ((contDiffAt_n hp).comp p contDiffAt_snd)

lemma contDiffAt_fill {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Sky → F} {p : Pt} (h : ContDiffAt ℝ k f (p.v,p.u)) : ContDiffAt ℝ k (fill f) p :=
  h.comp p (contDiffAt_fst.fst.prodMk contDiffAt_snd)

lemma contDiffAt_lapse {p : Pt} (h : ContDiffAt ℝ k L p.v) (hp : p.u ≠ 0) :
    ContDiffAt ℝ k (lapse L) p :=
  contDiffAt_fill <| contDiffAt_tilt h hp

lemma contDiff_here : ContDiff ℝ k here :=
  (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd

lemma fderiv_fill_dw {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Sky → F) (p : Pt) : fderiv ℝ (fill f) p dw = 0 := by
  by_cases h : DifferentiableAt ℝ (fill f) p
  · have path : HasDerivAt (fun w => ((p.v,w),p.u)) dw p.w :=
      ((hasDerivAt_const _ p.v).prodMk (hasDerivAt_id' _)).prodMk (hasDerivAt_const _ p.u)
    exact (h.hasFDerivAt.comp_hasDerivAt p.w path).unique
      (hasDerivAt_const _ (f (p.v,p.u)))
  · rw [fderiv_zero_of_not_differentiableAt h]; rfl

lemma fderiv_lapse_dw (L : Tilt) (p : Pt) : fderiv ℝ (lapse L) p dw = 0 :=
  fderiv_fill_dw (tilt L) p

lemma dot_level (f : Beam) : dot level f = dvS f := by
  funext p
  rw [dot, tilt_level, Complex.ofReal_one, div_one]

lemma kick_level (e : ℝ) (p : Sky) : kick e level p = 0 := by
  simp only [kick, level, dyad, dotProduct_zero, Complex.ofReal_zero,
    mul_zero, add_zero, zero_div]

lemma flux_nonneg (S : Beam) (h : 0 ≤ tilt L p) : 0 ≤ flux L S p :=
  mul_nonneg h (Complex.normSq_nonneg _)

/-! ### Regularity predicates -/

lemma Live.mono (h : Live L S I) {J : Set ℝ} (hJI : J ⊆ I) : Live L S J where
  cdL hv := h.cdL (hJI hv)
  pos hv := h.pos (hJI hv)
  cdS hv := h.cdS (hJI hv)
  spin := h.spin

lemma Live.singleton (h : Live L S I) {v : ℝ} (hv : v ∈ I) : Live L S {v} :=
  h.mono (singleton_subset_iff.mpr hv)

lemma Live.lapse_pos (h : Live L S I) {p : Pt} (hv : p.v ∈ I) (hu : p.u ≠ 0) : 0 < lapse L p :=
  h.pos hv _ hu

lemma Live.cd_lapse (h : Live L S I) {p : Pt} (hv : p.v ∈ I) (hu : p.u ≠ 0) :
    ContDiffAt ℝ ∞ (lapse L) p :=
  contDiffAt_lapse (h.cdL hv) hu

lemma Live.cd_tilt (h : Live L S I) (hv : p.1 ∈ I) (hu : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (tilt L) p :=
  contDiffAt_tilt (h.cdL hv) hu

lemma Live.ne (h : Live L S I) (hv : p.1 ∈ I) (hu : p.2 ≠ 0) : tilt L p ≠ 0 :=
  (h.pos hv _ hu).ne'

lemma Live.cd_S (h : Live L S I) (hv : p.1 ∈ I) (hu : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ S p :=
  h.cdS hv _ hu

lemma weight_zero (k : ℤ) : Weight k 0 := fun _ => spin_zero _

lemma contDiff_level : ContDiff ℝ k level := contDiff_const

lemma live_level_zero (I : Set ℝ) : Live level 0 I where
  cdL _ := contDiffAt_const
  pos _ _ _ := by rw [tilt_level]; exact zero_lt_one
  cdS _ _ _ := contDiffAt_const
  spin := weight_zero _

lemma cash_mass (m : ℝ) : Cash fun _ => (m,0,0) where
  cd _ := contDiffAt_const
  mass _ _ _ _ := rfl
  third := spin_zero _
  fourth := spin_zero _

lemma cash_zero : Cash 0 := cash_mass 0

lemma Cash.congr {b c : Q → Bill} (hb : Cash b) (h : ∀ u, u ≠ 0 → b u = c u) : Cash c where
  cd {u} hu := (hb.cd hu).congr_of_eventuallyEq <|
    (eventually_ne_nhds hu).mono fun v hv => (h v hv).symm
  mass d u hd hu := by
    dsimp only
    rw [← h _ (smul_ne_zero hd hu), ← h _ hu]
    exact hb.mass _ _ hd hu
  third := hb.third.congr fun u hu => congrArg Bill.third (h u hu)
  fourth := hb.fourth.congr fun u hu => congrArg Bill.fourth (h u hu)

/-! ### Empty radiation -/

lemma dvS_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : F) (p : Sky) :
    dvS (fun _ => a) p = 0 := deriv_const ..

lemma dz_const (a : ℂ) (p : Sky) : dz (fun _ => a) p = 0 := eth_const ..

lemma dzBar_const (a : ℂ) (p : Sky) : dzBar (fun _ => a) p = 0 := ethBar_const ..

lemma dvS_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    dvS (0 : Sky → F) = 0 := funext (dvS_const _)

lemma dz_zero : dz 0 = 0 := funext (dz_const 0)
lemma dzBar_zero : dzBar 0 = 0 := funext (dzBar_const 0)

lemma dot_zero (L : Tilt) : dot L 0 = 0 := by
  funext p
  simp only [dot, dvS_zero, Pi.zero_apply, zero_div]

variable (e L)

lemma weyl0_zero : weyl0 L 0 = 0 := by
  funext p
  simp only [weyl0, dot_zero, Pi.zero_apply, map_zero]

lemma weyl1_zero : weyl1 e L 0 = 0 := by
  funext p
  simp only [weyl1, dot_zero, dz_zero, Pi.zero_apply, map_zero, mul_zero]

lemma weyl2_zero (p : Sky) (m : ℝ) : weyl2 e L 0 p m = m := by
  simp only [weyl2, dz_zero, Pi.zero_apply, map_zero, mul_zero, zero_mul, sub_zero, zero_add]

lemma flux_zero : flux L 0 = 0 := by
  funext p
  simp only [flux, dot_zero, Pi.zero_apply, map_zero, mul_zero]

lemma haul_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℝ) (f₀ : Q → F) (p : Sky) : haul a f₀ 0 p = f₀ p.2 := by
  simp only [haul, Pi.zero_apply, intervalIntegral.integral_zero, add_zero]

lemma pay_zero_mass (a : ℝ) (b : Q → Bill) (p : Sky) :
    (pay e L 0 a b p).mass = (b p.2).mass := by
  rw [pay_mass, flux_zero, haul_zero]

lemma source_level_zero (j : ℕ) (a b : Beam) (p : Sky) :
    source e level 0 j a b p = e * dzBar b p := by
  simp only [source, tilt_level, kick_level, Pi.zero_apply, mul_zero, zero_mul,
    sub_zero, add_zero, Complex.ofReal_one, one_mul]

lemma Bill.ext {b c : Bill} (h : b.mass = c.mass) (i : b.third = c.third)
    (j : b.fourth = c.fourth) : b = c :=
  Prod.ext h (Prod.ext i j)

/-- Quiet transport of constant lower charges leaves all charges fixed. -/
lemma pay_level_zero_of_const (a : ℝ) (b : Q → Bill) (p : Sky) {m : ℝ} {ψ : ℂ}
    (hm : ∀ u, (b u).mass = m) (hψ : ∀ u, (b u).third = ψ) :
    pay e level 0 a b p = b p.2 := by
  have src (j : ℕ) (a : Beam) (z : ℂ) : source e level 0 j a (fun _ => z) = 0 := by
    funext q
    simp only [source_level_zero, dzBar_const, mul_zero, Pi.zero_apply]
  have thr (q) : (pay e level 0 a b q).third = (b q.2).third := by
    rw [pay_third]
    simp only [pay_zero_mass, weyl2_zero, hm, src, haul_zero]
  refine Bill.ext (pay_zero_mass ..) (thr p) ?_
  rw [pay_fourth]
  simp only [thr, hψ, src, haul_zero]

lemma pay_zero_zero (a : ℝ) : pay e L 0 a 0 = 0 := by
  have src (j : ℕ) (a : Beam) : source e L 0 j a (fun _ => 0) = 0 := by
    funext q
    simp only [source, dzBar_const, Pi.zero_apply, mul_zero, zero_mul, add_zero, sub_zero]
  have m (q) : (pay e L 0 a 0 q).mass = 0 := pay_zero_mass ..
  have thr (q) : (pay e L 0 a 0 q).third = 0 := by
    rw [pay_third]
    simp only [m, weyl2_zero, Complex.ofReal_zero, src, haul_zero]
    rfl
  funext p
  refine Bill.ext (m p) (thr p) ?_
  rw [pay_fourth]
  simp only [thr, src, haul_zero]
  rfl

lemma tail_zero : tail 0 = 0 := by
  funext p
  simp only [tail, dvS_zero, Pi.zero_apply, zero_div, ite_self]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri
