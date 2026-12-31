module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ.DZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Integrals
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import Mathlib.Algebra.Order.Star.Real

/-!
# Global gauge solver

Solve the second-order system DZ on the whole punctured space under
the matching condition, using the estimate of `DZ`.

* First construct weak solutions for compact right hand sides,
  by extending a linear functional (the estimate applies on the
  test side).
* Order bounds in moving frames, followed by the local elliptic
  regularity theorem, give classical solutions.
* The estimate applied on the solution side keeps the weak order
  bounds uniform as support grows. Take limits for general sources.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open WDZ Energy Energy.Size EAlg EAlg.Weak Ultra Cyl Matrix MeasureTheory Set Metric Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed
open scoped FastInstances.Elementwise Topology ENNReal

sb_fix_matrix

local notation "T" => V 4

variable {E : Type} {p : ℕ} {g : Tensor} {b : BlockField} {f : VField}

theorem inside_iff [Zero E] {f : T → E} : Inside X f ↔ Annular f := by
  constructor
  · exact fun h => ⟨_, h.1, fun he => h.2 he rfl, subset_tsupport _⟩
  · rintro ⟨K, hk, h0, hs⟩
    have ht := closure_minimal hs hk.isClosed
    exact ⟨hk.of_isClosed_subset isClosed_closure ht, fun _ hx e => h0 (e ▸ ht hx)⟩

local notation "Func" => VField →ₗ[ℝ] ℝ
variable {w : VField} {ι : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def wrap (l : ℕ) : (T → E) →ₗ[ℝ] (T → E) where
  toFun v x := rad x ^ l • v x
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' c v := funext fun x => smul_comm _ c (v x)

theorem wrap_apply (l) (v : T → E) (x) : wrap l v x = rad x ^ l • v x := rfl

section
variable {v : T → E} {n : WithTop ℕ∞}

theorem test_cd (h : Test n X v) : IsCd n v :=
  ⟨h.inside.off_eq (by simp), fun _ => h.cd.contDiffAt⟩

theorem wrap_reg (h : Weak.Reg n X v) (l) : Weak.Reg n X (wrap l v) :=
  fun _ hx => ((contDiffAt_rad hx).pow _).smul (h _ hx)

theorem wrap_test (h : Test n X v) (l) : Test n X (wrap l v) := by
  have hi : Inside X (wrap l v) := h.inside.post (fun x he => by
    change rad x ^ l • v x = _
    rw [he, smul_zero])
  exact ⟨hi.contDiff (wrap_reg h.reg l), hi⟩

end

section
variable {n : ℕ} {v : ι → T → E}

theorem wrap_local [FiniteDimensional ℝ E] {n : ℕ} {f : ι → T → E}
    (hf : LocalBounded n X f) (l : ℕ) :
    LocalBounded n X (fun i => wrap l (f i)) := by
  have w : Weak.Reg n X (fun x => rad x ^ l) :=
    fun _ hx => (contDiffAt_rad hx).pow _
  exact (w.constant.prod hf).map (fun p => p.1 • p.2) (by fun_prop)

theorem wrap_packet [FiniteDimensional ℝ E] (h : Packet n X v) (l) :
    Packet n X (fun i => wrap l (v i)) := by
  refine h.post (wrap_local h.loc l) ?_
  intro i x he
  change rad x ^ l • v i x = _
  rw [he, smul_zero]

theorem packet_cd (h : Packet n X v) : ∃ r ≥ 0, ∀ i, CdBall n (v i) r := by
  obtain ⟨K, hk, -, hv⟩ := h.supp
  obtain ⟨c, hc, bd⟩ := h.bound
  obtain ⟨r, hr⟩ := hk.bddAbove_image
    (((continuous_const (y := (1:ℝ))).max continuous_rad).pow n).continuousOn
  refine ⟨max (r*c) 0, le_max_right .., fun i =>
    ⟨test_cd (h.test i), le_max_right .., ?_⟩⟩
  intro x hx
  refine (cnorm_le_jnorm (h.test i).cd.contDiffAt).trans ?_
  by_cases hx : x ∈ tsupport (v i)
  · refine le_max_of_le_left (mul_le_mul_of_nonneg_left (bd i x) ?_ |>.trans ?_)
    · positivity
    · exact mul_le_mul_of_nonneg_right (hr (mem_image_of_mem _ (hv i hx))) hc
  rw [jnorm_congr (notMem_tsupport_iff_eventuallyEq.mp hx), jnorm_zero_fun, mul_zero]
  exact le_max_right ..

end

theorem unwrap_reg {f : T → E} {n} (l) (hf : IsCd n f) :
    Weak.Reg n X (unwrap l f) :=
  fun _ hx => (weight_cd l hx).smul (hf.contDiffAt hx)

theorem unwrap_test {f : T → E} {n} (l) (hf : Test n X f) :
    Test n X (unwrap l f) := by
  have hi : Inside X (unwrap l f) :=
    hf.inside.post fun x he => by rw [unwrap, he, smul_zero]
  exact ⟨hi.contDiff (unwrap_reg l (test_cd hf)), hi⟩

theorem test_scroll {f : T → E} {n} (h : Test n X f) (j : ℤ) :
    Test n X (scroll j f) := by
  have hi := inside_iff.mpr ((inside_iff.mp h.inside).recenter j)
  exact ⟨hi.contDiff (fun _ hx => ((test_cd h).recenter j).contDiffAt hx), hi⟩

theorem test_mem {f : T → E} {n : ℕ} (h : Test n X f) : (cdGauge n).mem f := by
  obtain ⟨_, _, h⟩ := packet_cd (h.packet (ι := Unit))
  exact ⟨_, h ()⟩

def bracket (f : VField) : Func := pairing (unwrap 4 f)

theorem bracket_split {l k : ℕ} (hl : l+k=4) (f v) :
    bracket f v = pairing (unwrap k f) (unwrap l v) := by
  change Tube.hamInt volume _ = Tube.hamInt volume _
  congr 1
  funext x
  rw [unwrap, unwrap, unwrap, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    ← mul_smul, ← mul_inv, ← pow_add, hl]

theorem pair_comm (f v : VField) : pairing f v = pairing v f := by
  change Tube.hamInt volume _ = Tube.hamInt volume _
  exact congrArg _ (funext fun _ => dotProduct_comm ..)

theorem bracket_int (hf : IsCd 0 f) {n v} (hv : Test n X v) :
    bracket f v = cInt (fun x => v x ⬝ᵥ f x) := by
  rw [bracket, pairing_eq hv (unwrap_reg _ hf), cInt]
  simp only [unwrap, dotProduct_smul]
  rfl

def feed (p l : ℕ) (i : ℤ) : (T → E) →ₗ[ℝ] (T → E) :=
  (scroll (-(i*p))).comp (wrap l)

theorem test_feed {n} {f : T → E} (h : Test n X f) (p l i) :
    Test n X (feed p l i f) :=
  test_scroll (wrap_test h l) _

theorem bracket_feed {l k : ℕ} (hl : l+k=4) (hf : IsCd 0 f) {n v} (hv : Test n X v) (p i) :
    bracket f (feed p l i v) = pairing (frame p k f i) v := by
  have s : bracket f (feed p l i v) = bracket (scroll (i*p) f) (wrap l v) := by
    rw [bracket_int hf (test_feed hv ..),
      bracket_int (show IsCd 0 (scroll (i*p) f) from hf.recenter _) (wrap_test hv _),
      ← cInt_recenter (i*p)]
    congr 1
    funext x
    change (wrap l v (dy _ (dy _ x))) ⬝ᵥ _ = _
    rw [dy_neg_dy]
    rfl
  rw [s, bracket_split hl, show unwrap l (wrap l v) = v from ?_]
  · rfl
  funext x
  rw [unwrap, wrap_apply]
  by_cases hx : x = 0
  · simp [hx, (test_cd hv).at_zero]
  exact inv_smul_smul₀ (pow_ne_zero _ (rad_pos_iff.mpr hx).ne') _

def physical (p : ℕ) (L : Func) (i : ℤ) : Func := L.comp (feed p 3 i)

/-- Auxiliary functional in the weak formulation. -/
structure Auxiliary (p : ℕ) (g : Tensor) (w : VField) (b : BlockField)
    (f : VField) (L : Func) : Prop where
  order : Order 1 X (physical p L)
  equation (v : VField) : Test 3 X v → Test 1 X (dz g w b v) →
    L (dz g w b v) = bracket f v

/-! ## Building a functional: compact source -/

theorem ll_small (hs : Setup p 0 g w b) {u : Hy VField}
    (hu : Ev ((cdGauge 3).mem u)) {ε : Hy ℝ} (he : Cost tiny ε)
    (hd : Ev (CdBall 0 (dz g w b u) ε)) (i : Hy ℤ) :
    LL tiny 2 (frame p 1 u i) := by
  refine ((hs.estimate hu ?_) i).zero
  intro j
  have cv : Converge 0 0 (scroll (j*p) (dz g w b u)) := by
    refine cv_cd (k := 0) .zero he ?_
    simpa [scroll_field] using hd.mono fun h => h.recenter (j*p)
  have sn : LL tiny 2 (scroll (j*p) (dz g w b u)) := by
    simpa using cv.diff.lower (show 2 ≤ ∞ from le_top)
  exact (LL.reg ∞ (k := 0) (fun _ hx => weight_cd 3 hx)).smul sn

theorem dz_linear (g : Tensor) (w : VField) (b : BlockField) (hc : IsCd 1 b) :
    Gravity.Linear 3 (dz g w b) where
  add hu hv := by
    unfold dz
    rw [(gaugeZ_linear _).add (hu.of_le (by decide)) (hv.of_le (by decide))]
    exact (D_linear _ _).add (gaugeZ_isCd hc (hu.of_le (by decide)))
      (gaugeZ_isCd hc (hv.of_le (by decide)))
  smul _ _ := dz_smul ..

theorem bracket_bound (hs : Setup p 0 g w b) (hf : Test 0 X f) :
    ∃ c > 0, ∀ u, (cdGauge 3).mem u → ∀ r, cdGauge 0 (dz g w b u) r →
      |bracket f u| ≤ c * r := by
  have small : ∃ ε > 0, ∀ u, (cdGauge 3).mem u → CdBall 0 (dz g w b u) ε →
      |bracket f u| < 1 := by
    apply threshold
    intro ε he _
    simp only [ev_forall, ev_imp]
    intro u hu hd
    have hy : LL tiny 2 (unwrap 1 u) := by simpa [frame] using ll_small hs hu he hd 0
    have c : Cost tiny (bracket f u) := by
      simp_rw [bracket_split (l := 1) (k := 3) rfl, pair_comm (unwrap 3 f)]
      exact hy.packet (n := 0) (unwrap_test 3 hf).packet ()
    simpa using c.strict.lt
  obtain ⟨ε, he, ht⟩ := small
  refine ⟨ε⁻¹, inv_pos.mpr he, fun u hu r hd => ?_⟩
  by_contra! h
  rw [inv_mul_lt_iff₀ he, mul_comm] at h
  have hz : 0 < |bracket f u| := pos_of_mul_pos_left ((CdBall.nonneg hd).trans_lt h) he.le
  have e := ht _ ((cdGauge_valid _).smul_mem |bracket f u|⁻¹ hu)
    (by
      rw [dz_smul]
      apply CdBall.mono ((cdGauge_valid _).smul _ hd)
      rw [abs_of_pos (inv_pos.mpr hz), inv_mul_le_iff₀ hz]
      exact h.le)
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hz), inv_mul_cancel₀ hz.ne'] at e
  exact lt_irrefl _ e
theorem factor_mem {E' : Type} [AddCommGroup E'] [Module ℝ E'] {F : Type}
    [AddCommGroup F] [Module ℝ F] {q : Gauge F} (hq : q.Valid)
    (D : E' →ₗ[ℝ] F) (v : E' →ₗ[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x r, q (D x) r → |v x| ≤ c*r) :
    ∃ L : F →ₗ[ℝ] ℝ, (∀ x r, q x r → |L x| ≤ c*r) ∧ ∀ x, q.mem (D x) → L (D x) = v x := by
  let R := hq.dom.comap D
  obtain ⟨L, hL, e⟩ := hq.factor_bound (D ∘ₗ R.subtype) (fun x => x.2)
    (v ∘ₗ R.subtype) hc (fun x => h x.val)
  exact ⟨L, hL, fun x hx => e ⟨x, hx⟩⟩

theorem aux_test (hs : Setup p 0 g w b) (hf : Test 0 X f) :
    ∃ L, Auxiliary p g w b f L := by
  let S : Submodule ℝ VField := (cdGauge_valid 3).dom
  have cs (x : S) : IsCd 3 x.val := CdBall.isCd x.property.choose_spec
  let D : S →ₗ[ℝ] VField := {
    toFun := fun x => dz g w b x.val
    map_add' := fun x y => (dz_linear _ _ _ (ev_const.mp hs.reg)).add (cs x) (cs y)
    map_smul' := fun _ _ => dz_smul .. }
  obtain ⟨c, hc, h⟩ := bracket_bound hs hf
  obtain ⟨L, hL, e⟩ := factor_mem (cdGauge_valid 0) D (bracket f ∘ₗ S.subtype) hc.le
    (fun x => h _ x.property)
  refine ⟨L, ?_, fun v hv hd => e ⟨_, test_mem (n := 3) hv⟩ (test_mem (hd.lower_nat (show 0 ≤ 1 by decide)))⟩
  intro σ i u hu
  obtain ⟨C, -, hC⟩ := packet_cd (wrap_packet hu 3)
  exact ⟨c*C, fun j => hL _ _ (((hC j).lower (by decide)).recenter _)⟩

/-! ## Equation in frames -/

theorem wrap_d (g : Tensor) (w : VField) {s : Tensor} (hs : Weak.Reg 1 X s) :
    WDZ.D g w (wrap 2 s) = wrap 3 (dOp (inflation g w) s) := by
  funext x
  rw [wrap_apply]
  by_cases hx : x = 0
  · simp [hx]
  have ds := (hs x hx).differentiableAt one_ne_zero
  rw [dOp_eq ds]
  exact physicalD hx g w ds

theorem wrap_z (hm : Match g w b) (hf : Weak.Reg 1 X f) :
    gaugeZ b (wrap 1 f) = wrap 2 (matOp (B b) (kOp (inflation g w) f)) := by
  funext x
  rw [wrap_apply]
  by_cases hx : x = 0
  · simp [hx]
  have df := (hf x hx).differentiableAt one_ne_zero
  rw [show wrap 1 f = fun x => rad x • f x by ext; simp [wrap_apply],
    physicalZ hx _ df, strain, hm.C_eq hx]
  change _ = _ • (B b x *ᵥ kOp _ f x)
  rw [kOp_eq df, killOp, k, sub_eq_add_neg]

theorem wrap_dz (hm : Match g w b) (hc : Coeff 2 X (inflation g w) (B b))
    (hf : Weak.Reg 2 X f) :
    dz g w b (wrap 1 f) = wrap 3 (elliptic (inflation g w) (B b) f) := by
  rw [dz, wrap_z hm (hf.of_le (by decide))]
  exact wrap_d _ _ ((hf.k (n := 1) hc.con).mat (hc.mat.of_le (by decide)))

theorem dz_scroll (j) (g : Tensor) (w : VField) (b : BlockField) (u : VField) :
    dz (scroll j g) (scroll j w) (scroll j b) (scroll j u) = scroll j (dz g w b u) := by
  unfold dz scroll
  rw [gaugeZ_dilate (by positivity), D_dilate (by positivity)]

def upper (p : ℕ) (g : Tensor) (w : VField) (i : ℤ) : Connection :=
  inflation (scroll (i*p) g) (scroll (i*p) w)

def lowerB (p : ℕ) (b : BlockField) (i : ℤ) := B (scroll (i*p) b)

structure Ready (n p : ℕ) (g : Tensor) (w : VField) (b : BlockField) : Prop where
  hn : 3 ≤ n
  setup : Setup p 0 g w b
  shift (i : ℤ) : Match (scroll (i*p) g) (scroll (i*p) w) (scroll (i*p) b)
  coeff : FieldCoeff (3+2*(n+6)) X (upper p g w) (lowerB p b)

namespace Ready

variable {n : ℕ} (h : Ready n p g w b) {L : Func}
include h

theorem coeff3 (i) : Coeff 3 X (upper p g w i) (lowerB p b i) :=
  (h.coeff.coeff i).lower (by omega)

theorem dz_feed (hf : Weak.Reg 2 X f) (i) :
    dz g w b (feed p 1 i f) =
      feed p 3 i (elliptic (upper p g w i) (lowerB p b i) f) := by
  have e := dz_scroll (-(i*p)) (u := wrap 1 f)
    (g := scroll (i*p) g) (w := scroll (i*p) w) (b := scroll (i*p) b)
  rw [wrap_dz (h.shift i) ((h.coeff3 i).lower (by decide)) hf] at e
  simp only [← scroll_add, neg_add_cancel, scroll_zero] at e
  exact e

theorem solves (hf : IsCd 0 f) (hL : Auxiliary p g w b f L) (i) :
    Solves 1 X (upper p g w i) (lowerB p b i) (physical p L i) (frame p 3 f i) := by
  intro v hv
  have hv₂ := hv.reg.lower_nat (show 2 ≤ 1+2 by decide)
  rw [physical, LinearMap.comp_apply, ← h.dz_feed hv₂,
    hL.equation _ (test_feed hv ..), bracket_feed (k := 3) rfl hf hv]
  rw [h.dz_feed hv₂]
  exact test_feed (hv.ell (n := 1) (h.coeff3 i)) _ _ _

end Ready

/-! ## Reading representatives back in cylinder variables -/

theorem frame_local [FiniteDimensional ℝ E] {n : ℕ} {f : T → E}
    (hf : (cdGauge n).mem f) (p l) :
    LocalBounded n X (frame p l f) :=
  (unwrap_local (scroll_local hf) l).pull _

variable {n : ℕ}

theorem scroll_mem {f : T → E} (hp : 0 < p) (cf : IsCd n f)
    (hf : LocalBounded n X (fun i : ℤ => scroll (i*p) f)) :
    (cdGauge n).mem f := by
  obtain ⟨C, hC⟩ := hf.2 (window p) window_compact window_sub
  have : Continuous (fun x : T => (max 1 (rad x))^n * C) :=
    ((continuous_const.max continuous_rad).pow n).mul continuous_const
  obtain ⟨R, hr⟩ := (window_compact (p := p)).bddAbove_image this.continuousOn
  refine ⟨max R 0, cf, le_max_right .., fun {x} hx => ?_⟩
  obtain ⟨i, hi⟩ := into hp hx
  have hw := interior_subset hi
  have h := (cnorm_le_jnorm (hf.1 (-i) _ (window_sub hw))).trans
    (mul_le_mul_of_nonneg_left (hC (-i) _ hw) (by positivity))
  change cnorm n (recenter (-i*p) f) _ ≤ _ at h
  rw [cnorm_recenter, neg_mul, dy_neg_dy] at h
  exact le_max_of_le_left (h.trans (hr (mem_image_of_mem _ hw)))

theorem Ready.classical (h : Ready n p g w b)
    (cf : (cdGauge (1+(n+6))).mem f) {L : Func} (hL : Auxiliary p g w b f L) :
    ∃ u, (cdGauge n).mem u ∧ dz g w b u = f ∧ ∀ v, Test 1 X v → L v = bracket u v := by
  have hn : 2 ≤ n := le_trans (by decide) h.hn
  have sol := h.solves ((cd cf).of_le bot_le) hL
  obtain ⟨y, hy, he⟩ := WKB.represent (n := n) hL.order sol h.coeff (frame_local cf ..) isOpen_X
  let u := wrap 1 (y 0)
  have cy := hy.1 0
  have cu : IsCd n u := ⟨by simp [u, wrap_apply], fun hx => wrap_reg cy 1 _ hx⟩
  have fr : EqOn (frame p 1 u 0) (y 0) X := fun x hx => by
    rw [frame, zero_mul, scroll_zero, unwrap, show u = wrap 1 _ from rfl, wrap_apply,
      pow_one, inv_smul_smul₀ (rad_pos_iff.mpr hx).ne']
  have rep (v) (hv : Test 1 X v) : L v = bracket u v := by
    have e : feed p 3 0 (unwrap 3 v) = v := by
      rw [feed, LinearMap.comp_apply, zero_mul, neg_zero, scroll_zero]
      exact rewrap _ (test_cd hv).at_zero
    rw [← e, bracket_feed (k := 1) rfl (cu.of_le bot_le) (unwrap_test 3 hv),
      pairing_congr (unwrap_test 3 hv).inside fr]
    exact he _ _ (unwrap_test 3 hv)
  refine ⟨u, ?_, ?_, rep⟩

  · have agree (i) : EqOn (frame p 1 u i) (y i) X := by
      refine eq_of_pairing isOpen_X (frame_reg cu i) (hy.1 i) ?_
      intro v hv
      rw [← bracket_feed (l := 3) rfl (cu.of_le bot_le) hv, ← rep _ (test_feed (hv.finite 1) ..)]
      exact he _ _ (hv.finite 1)
    apply scroll_mem h.setup.positive cu
    refine LocalBounded.of_local (fun x hx =>
      ⟨X, isOpen_X.mem_nhds hx, _, wrap_local hy 1, fun i t ht => ?_⟩)
    rw [wrap_apply, ← agree i ht, frame, unwrap, pow_one,
      smul_inv_smul₀ (rad_pos_iff.mpr ht).ne']
  · have cy₂ := cy.lower_nat hn
    have eq := (sol 0).strong isOpen_X (h.coeff3 0) (frame_reg (cd cf) 0) cy₂ (he 0)
    have ez : u = feed p 1 0 (y 0) := by simp [feed, u]
    rw [ez, h.dz_feed cy₂, feed, LinearMap.comp_apply, zero_mul, neg_zero, scroll_zero]
    refine Eq.trans ?_ (rewrap 3 (cd cf).at_zero)
    funext x
    rw [wrap_apply]
    by_cases hx : x = 0
    · simp [hx]
    rw [eq hx, frame, zero_mul, scroll_zero]

/-! ## Extension by limits -/

theorem bounded {x : Hy ℝ} (h : ∀ c : Hy ℝ, Cost tiny c → Cost tiny (c*x)) :
    Cost big x := by
  by_contra hn
  have hs : 1 ≺ x := hn
  have ci : Cost tiny x⁻¹ := by
    refine Little.strict ?_ (.of_forall one_ne_zero)
    intro C hc
    filter_upwards [hs.lt_mul hc, hs.nz] with i he hx
    rw [abs_inv, abs_one, mul_one, inv_le_comm₀ (abs_pos.mpr hx) hc,
      inv_le_iff_one_le_mul₀ hc]
    rw [mul_comm]
    exact (abs_one (α := ℝ) ▸ he).le
  obtain ⟨i, hi, hx⟩ := (((h _ ci).strict.lt).and hs.nz).exists
  rw [inv_mul_cancel₀ hx] at hi
  exact lt_irrefl _ hi

theorem packet_bound (hs : Setup p 0 g w b) {u : Hy VField}
    (hu : Ev ((cdGauge 3).mem u)) {C : ℝ}
    (hd : Ev (CdBall 0 (dz g w b u) C))
    (j : Hy ℤ) {v : ι → VField} (hv : Packet 1 X v) (i : Hy ι) :
    Cost big (bracket u (feed p 3 j (v i))) := by
  apply bounded
  intro c hc
  have ny := ll_small hs (hu.mono fun h => (cdGauge_valid _).smul_mem c h)
    (hc.abs.mul_right (Cost.const C)) (by
      simp_rw [dz_smul]; exact hd.mono fun h => (cdGauge_valid _).smul c h) j
  refine (ny.packet hv i).congr ?_
  filter_upwards [hu] with k hu
  rw [bracket_feed (k := 1) rfl ((cd hu).of_le bot_le) (hv.test i), frame_smul,
    pairing_smul]

theorem Ready.compact_source (h : Ready n p g w b) {C : ℝ}
    (cf : CdBall (1+(n+6)) f C) (K : Set T) (hK : IsCompact K) (hs : K ⊆ X) :
    ∃ u, (cdGauge 3).mem u ∧ CdBall 0 (dz g w b u) C ∧
      ∀ v, Test 3 X v → Test 1 X (dz g w b v) → tsupport v ⊆ K →
        bracket u (dz g w b v) = bracket f v := by
  obtain ⟨a, ca, ha, hx, eq, hb⟩ := tile_cutoff hK isOpen_X hs
  have hi : Inside X (fun x => a x • f x) :=
    (show Inside X a from ⟨ha,hx⟩).post fun x e => by rw [e, zero_smul]
  have ht : Test ↑(1+(n+6)) X (fun x => a x • f x) :=
    ⟨hi.contDiff fun _ hx =>
      ca.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top) |>.smul (cf.isCd.contDiffAt hx), hi⟩
  obtain ⟨L, hL⟩ := aux_test h.setup (ht.lower_nat (show 0 ≤ _ by omega))
  obtain ⟨u, cu, eu, rep⟩ := h.classical (test_mem ht) hL
  refine ⟨u, reduce cu h.hn, ?_, fun v hv hd hs => ?_⟩
  · rw [eu]
    refine ⟨(test_cd ht).of_le bot_le, cf.nonneg, ?_⟩
    intro x hx
    rw [cnorm_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb x).2).trans (cf.eval x)

  · rw [← rep _ hd, hL.equation v hv hd]
    change Tube.hamInt volume _ = Tube.hamInt volume _
    congr 1
    funext x
    by_cases hz : v x = 0
    · simp [hz]
    rw [unwrap, show a x = 1 from subset_of_mem_nhdsSet eq (hs (subset_tsupport _ hz)), one_smul]
    rfl

theorem Ready.solve (h : Ready n p g w b)
    (cf : (cdGauge (1+(n+6))).mem f) :
    ∃ u, (cdGauge n).mem u ∧ dz g w b u = f := by
  obtain ⟨R, hR, -⟩ := overspill (fun _ => True) (fun _ => .of_forall trivial)
  have r : Near atTop (fun [i : UIdx] => (R : ℝ)) := tendsto_natCast_atTop_atTop.comp hR
  obtain ⟨u, hu⟩ := ev_exists.mp (.of_forall (h.compact_source cf.choose_spec _
    (isCompact_band (-(R:ℝ)) R) (fun _ hx => hx.1)))
  obtain ⟨st, hs⟩ := st_exists
  let L : Func := st ∘ₗ LinearMap.pi (fun i => bracket (@u i))
  have hL : Auxiliary p g w b f L := by
    constructor
    · exact order_st (physical p (bracket u)) (fun i _ hv j =>
        packet_bound h.setup (hu.mono (fun h => h.1)) (hu.mono (fun h => h.2.1)) (i j) hv j) st hs
    intro v hv hd
    obtain ⟨a, d, hvb⟩ := (inside_iff.mp hv.inside).band
    have e : Ev (bracket u (dz g w b v) = bracket f v) := by
      filter_upwards [hu, near_atTop.mp r (-a), near_atTop.mp r d] with i hu ha hb
      exact hu.2.2 v hv hd fun x hx =>
        ⟨(hvb hx).1, (neg_le.mp ha).trans (hvb hx).2.1, (hvb hx).2.2.trans hb⟩
    exact tendsto_nhds_unique (hs _ ((Cost.const _).congr e)) (tendsto_const_nhds.congr' (EventuallyEq.symm e))
  obtain ⟨u, hu, eu, -⟩ := h.classical cf hL
  exact ⟨_, hu, eu⟩

/-- Phase transfers across inversion; the testing period here need
not be the frame-step used to obtain the estimate. -/
theorem Setup.twists (h : Setup p 0 g w b) {r : ℕ}
    (lg : Loops r g) (lw : Loops r w) (lb : Loops r b) {z : Circle}
    {u : Fin 2 → VField} (cu : ∀ i, (cdGauge 3).mem (u i))
    (ht : LoopTwist r z (fun i => dz g w b (u i))) :
    LoopTwist r z u := by
  intro i
  apply sub_eq_zero.mp
  have cx : (cdGauge 3).mem (scroll r (u i)) :=
    ⟨_, CdBall.recenter (cu i).choose_spec _⟩
  rw [cscale_apply, Fin.sum_univ_two]
  have c (j) := (cdGauge_valid _).smul_mem (cscaleMat z i j) (cu j)
  have ca := (cdGauge_valid _).add_mem (c 0) (c 1)
  refine ev_const.mp h.trivial ((cdGauge_valid _).sub_mem cx ca) ?_
  have l := dz_linear g w b (ev_const.mp h.reg)
  have e := dz_scroll r g w b (u i)
  rw [lg.eq, lw.eq, lb.eq] at e
  rw [l.sub (cd cx) (cd ca), l.add (cd (c 0)) (cd (c 1)), l.smul, l.smul,
    e, ht i, cscale_apply, Fin.sum_univ_two, sub_self]

theorem ready (hn : 3 ≤ n) (hs : Setup p 0 g w b)
    (hm : ∀ i : ℤ, Match (scroll (i*p) g) (scroll (i*p) w) (scroll (i*p) b))
    (cb : (cdGauge (3+2*(n+6))).mem b)
    (clean : ∀ A : Set T, IsCompact A → A ⊆ X →
      ∃ K, IsCompact K ∧ (∀ a ∈ K, Matrix.PosDef a) ∧ ∀ i, MapsTo (lowerB p b i) A K) :
    Ready n p g w b := by
  have c := (scroll_local cb).pull (fun i => i * p)
  refine ⟨hn, hs, hm, ?_, c.map Block.bMap Block.bMap.contDiff, clean⟩
  have t := unwrap_local (c.map Block.gammaMap Block.gammaMap.contDiff) 1
  exact (LocalBounded.of_local (fun _ hx =>
    ⟨_, isOpen_X.mem_nhds hx, _, t, fun i x hx => (hm i x hx).symm⟩)).lower (by omega)

theorem periodZ (hb : Loops p b) : PeriodOp 1 p (gaugeZ b) where
  at_zero _ := gaugeZ_at_zero ..
  congr _ _ _ := gaugeZ_congr .rfl
  map_add := (gaugeZ_linear b).add
  map_smul a _ := (gaugeZ_linear b).smul a _
  comm {f} _ := by
    change gaugeZ b (scroll p f) = scroll p (gaugeZ b f)
    rw [scroll, scroll, ← gaugeZ_dilate (by positivity)]
    exact congrArg (fun b => gaugeZ b _) hb.eq.symm

theorem periodWD (hg : Loops p g) (hw : Loops p w) :
    PeriodOp 1 p (WDZ.D g w) where
  at_zero _ := D_at_zero ..
  congr _ _ hx h := by
    rw [WDZ.D, WDZ.D, Pi.add_apply, Pi.add_apply, divert_congr .rfl h,
      puncture_eq _ hx, puncture_eq _ hx, h.eq_of_nhds]
  map_add := (D_linear g w).add
  map_smul a _ := (D_linear g w).smul a _
  comm {f} _ := by
    have e : WDZ.D (scroll p g) (scroll p w) (scroll p f) = scroll p (WDZ.D g w f) :=
      D_dilate (by positivity) _ _ _
    rw [hg.eq, hw.eq] at e
    exact e

/-! ## Weighted projection -/

theorem scroll_natural (g w j) :
    scroll j (natural g w) = natural (scroll j g) (scroll j w) := by
  unfold natural
  rw [block_scroll]
  rfl

variable [Tube.API]

structure Full (n : ℕ) (g : Tensor) (w : VField) : Prop where
  cg : (cdGauge (2*n+100)).mem g
  cw : (cdGauge (2*n+100)).mem w
  robust : Robust g
  modeled : WDZ.Modeled g w

theorem Full.ready (h : Full n g w) :
    Ready (n+3) 1 g w (natural g w) := by
  refine DZ.ready (by omega)
    (wexact (reduce h.cg (by omega)) (reduce h.cw (by omega)) h.robust h.modeled).setup
    (by simp_rw [scroll_natural]; intro; apply match_natural)
    (natural_mem h.robust (reduce h.cg (by omega)) (reduce h.cw (by omega)))
    (fun A _ ha => ⟨{1}, isCompact_singleton, ?_, ?_⟩)
  · simpa using (Matrix.PosDef.one (n := Fin 10) (R := ℝ))
  · intro i x hx
    rw [lowerB, B, scroll_natural, natural, block, tilt_B, tilt_B, canonical,
      puncture_eq _ (ha hx)]
    simp [Block.B, symmMat_of_isSymm isSymm_one]

theorem Full.project (h : Full n g w) {F : Tensor} (cF : (cdGauge (n+20)).mem F) :
    ∃ u, (cdGauge (n+3)).mem u ∧
      dz g w (natural g w) u = WDZ.D g w F ∧
      Projects n g w F u (F - gaugeZ (natural g w) u) := by
  obtain ⟨u, cu, eu⟩ := h.ready.solve (D_mem h.robust (reduce h.cg (by omega))
    (reduce h.cw (by omega)) (reduce cF (by omega)))
  have cw := reduce h.cw (show n+1 ≤ _ by omega)
  have cz : (cdGauge (n+1)).mem (gaugeZ (natural g w) u) := by
    simpa only [WDZ.Z, natural] using Z_mem (block_mem h.robust (reduce h.cg (by omega)) cw)
      cw (reduce cu (by omega))
  refine ⟨u, cu, eu, reduce cu (by omega), (cdGauge_valid _).sub_mem
    (reduce cF (by omega)) (reduce cz (by omega)), ?_, ?_⟩
  · rw [WDZ.Z, ← natural, sub_add_cancel]
  rw [(D_linear g w).sub (cd (reduce cF (show 1 ≤ _ by omega)))
    (cd (reduce cz (show 1 ≤ _ by omega)))]
  exact sub_eq_zero.mpr eu.symm

theorem weighted : WDZ.API where
  near cg cw cb h hb := (wnear_runs cg cw cb h hb).setup.wtriker
  rough := wrough
  project cg cw hr h _ cF := by
    obtain ⟨u, -, -, hu⟩ := Full.project ⟨cg, cw, hr, h⟩ cF
    exact ⟨_, _, hu⟩
  twist {p n g w} cg cw hr h lg lw {z F} tf cf := by
    have hf : Full n g w := ⟨cg, cw, hr, h⟩
    choose u cu eu rep using fun i => hf.project (cf i)
    have ln : Loops p (natural g w) := by rw [Loops, scroll_natural, lg.eq, lw.eq]
    have tu := hf.ready.setup.twists lg lw ln (fun i => reduce (cu i) (by omega))
      (z := z) (by
        simp_rw [eu]
        exact (periodWD lg lw).twists (fun i => cd (reduce (cf i) (show 1 ≤ _ by omega))) tf)
    exact ⟨u, _, tu, tf.sub ((periodZ ln).twists
      (fun i => cd (reduce (cu i) (show 1 ≤ _ by omega))) tu), rep⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.Cap.DZ.weighted

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ
