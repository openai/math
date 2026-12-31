module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.RuleAux -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcDomPow

-- internal

/-!
# Rules for the symbol estimates

These are all pointwise-symbol calculus (no quantization). For pointwise jet manipulations
one can also work directly with `Gauge.Sym`, e.g. on slices and with extra parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO

set_option autoImplicit false

public section
noncomputable section

open Torus
open RuleAux Gauge -- internal

open scoped Matrix.Norms.Elementwise ComplexConjugate

variable {d : ℕ}

namespace Rates
variable (r : Rates d)

lemma delta_lt (i : Fin d) : r.δ i < 1 := /-impl-/ by
  linarith [r.gain_le i, r.gain_pos, r.rho_le i]

lemma rho_pos (i : Fin d) : 0 < r.ρ i := /-impl-/ by
  linarith [r.gain_le i, r.gain_pos, r.delta_nn i]

lemma cost_lb (i : Letter d) : -1 ≤ r.cost i := /-impl-/ by
  cases i with
  | inl i => exact le_trans (by norm_num) (r.delta_nn i)
  | inr i => exact neg_le_neg (r.rho_le i)

lemma cost_ub (i : Letter d) : r.cost i < 1 := /-impl-/ by
  cases i with
  | inl i => exact r.delta_lt i
  | inr i => exact (neg_neg_of_pos (r.rho_pos i)).trans zero_lt_one

/-- A matched derivative pair always saves `gain`. -/
lemma gain_cost (i : Letter d) : r.cost i + r.cost i.swap ≤ -r.gain := /-impl-/ by
  cases i with
  | inl i =>
    change r.δ i + -r.ρ i ≤ _
    linarith [r.gain_le i]
  | inr i =>
    change -r.ρ i + r.δ i ≤ _
    linarith [r.gain_le i]

@[simp] lemma cost_inl (i : Fin d) : r.cost (.inl i) = r.δ i := rfl
@[simp] lemma cost_inr (i : Fin d) : r.cost (.inr i) = -r.ρ i := rfl
@[simp] lemma deg_nil : r.deg [] = 0 := rfl
@[simp] lemma deg_cons (i : Letter d) (w) : r.deg (i :: w) = r.cost i + r.deg w := by
  simp [deg]
@[simp] lemma deg_append (w w') : r.deg (w ++ w') = r.deg w + r.deg w' := by
  simp [deg]

lemma gain_deg (w : List (Letter d)) :
    r.deg w + r.deg (w.map Sum.swap) ≤ -(w.length * r.gain) := /-impl-/ by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [deg_cons, List.map_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [r.gain_cost i]

end Rates

namespace Plan
open scoped EO
variable (P : Plan d)

lemma R_le_L [Cur] (ξ : X d) : P.R ≤ P.L ξ := /-impl-/
  le_brR ..

lemma one_le_L (ξ : ℋ (X d)) : Ev (1 ≤ P.L ξ) := /-impl-/
  P.one_le_R.mono fun h => h.trans (P.R_le_L _)

lemma L_pos (ξ : ℋ (X d)) : Ev (0 < P.L ξ) := /-impl-/
  (P.one_le_L ξ).mono fun h => lt_of_lt_of_le zero_lt_one h

lemma prod_cap [Cur] {ξ : X d} (hξ : 0 < P.L ξ) (w : List (Letter d)) :
    (w.map (P.cap ξ)).prod = P.L ξ ^ P.deg w := /-impl-/ by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ih, Rates.deg_cons, Real.rpow_add hξ]
    rfl

/-! ## Criteria and manipulation of estimates -/

variable {P} {k k' : ℕ∞} {m n : ℝ} {s t : ℋ ℝ}
  {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a b : ℋ (Symb d E)}

-- begin internal

private lemma cap_degree (ξ : ℋ (X d)) (w : List (Letter d)) :
    Ev (s * P.L ξ ^ m * (w.map (P.cap ξ)).prod = s * P.L ξ ^ (m + P.deg w)) := by
  evt [P.L_pos ξ] with h
  rw [P.prod_cap h, Real.rpow_add h, mul_assoc]

-- end internal

lemma S.cAt (ha : P.S m s a k) (n : ℕ) (hn : n ≤ k) :
    Ev (∀ z, CAt n a z) := /-impl-/
  Ev.forall_iff.mpr fun z => (ha.jet z).uc n hn

lemma S.continuous (ha : P.S m s a k) : Ev (Continuous a) := /-impl-/
  (ha.cAt 0 (by simp)).mono fun h =>
    continuous_iff_continuousAt.mpr fun z => (h z).continuousAt

lemma S.diff (ha : P.S m s a k) (h : 1 ≤ k) :
    Ev (Differentiable ℝ a) := /-impl-/
  (ha.cAt 1 (by simpa using h)).mono fun h z => (h z).differentiableAt (by simp)

/-- Derivative bound in order form. -/
lemma S.bound (ha : P.S m s a k) (w : List (Letter d)) (hw : w.length ≤ k)
    (z : ℋ (X d × X d)) :
    P.g.Dom (pds w a z) (s * P.L z.2 ^ (m + P.deg w)) := /-impl-/
  ((ha.jet z).bound w hw).congr_right (cap_degree _ w)

lemma S.val (ha : P.S m s a k) (z : ℋ (X d × X d)) :
    P.g.Dom (a z) (s * P.L z.2 ^ m) := /-impl-/
  (ha.jet z).val

lemma S.of_bound (hper : Ev (∀ ξ, Per fun x => a (x, ξ)))
    (hc : ∀ n : ℕ, n ≤ k → Ev (∀ z, CAt n a z))
    (h : ∀ w : List (Letter d), w.length ≤ k → ∀ z : ℋ (X d × X d),
      P.g.Dom (pds w a z) (s * P.L z.2 ^ (m + P.deg w))) :
    P.S m s a k := /-impl-/ by
  refine ⟨hper, fun z => ⟨fun n hn => (hc n hn).mono fun h => h z, fun w hw _ => ?_⟩⟩
  exact (h w hw z).congr_right ((cap_degree z.2 w).mono fun e => e.symm)

lemma S.congr (ha : P.S m s a k) (h : Ev (a = b)) : P.S m s b k := /-impl-/ by
  constructor
  · evt [ha.per, h] with hp e
    exact e ▸ hp
  · exact fun z => (ha.jet z).congr (h.mono fun e => Filter.EventuallyEq.of_eq e.symm)

lemma S.lower (ha : P.S m s a k) (h : k' ≤ k) : P.S m s a k' := /-impl-/
  ⟨ha.per, fun z => (ha.jet z).lower h⟩

lemma S.of_lower (ha : ∀ n : ℕ, n ≤ k → P.S m s a n) : P.S m s a k := /-impl-/
  ⟨(ha 0 (by simp)).per, fun z => Sym.of_fin fun n hn => (ha n hn).jet z⟩

lemma S.mono_size (ha : P.S m s a k)
    (h : ∀ ξ : ℋ (X d), P.g.Dom (s * P.L ξ ^ m) (t * P.L ξ ^ n)) :
    P.S n t a k := /-impl-/
  ⟨ha.per, fun z => (ha.jet z).mono (h _)⟩

lemma S.mono (ha : P.S m s a k) (hm : m ≤ n) (hs : P.g.Dom s t) :
    P.S n t a k := /-impl-/
  ha.mono_size fun ξ => hs.mul_real (dom_pow_mono (P.one_le_L ξ) hm)

lemma S.order (ha : P.S m s a k) (hm : m ≤ n) : P.S n s a k := /-impl-/
  ha.mono hm Dom.refl

lemma S.amp (ha : P.S m s a k) (hs : P.g.Dom s t) : P.S m t a k := /-impl-/
  ha.mono le_rfl hs

/-- Raising the order by `d` can buy `R^(-d)` in amplitude. -/
lemma S.shift (ha : P.S m s a k) (hm : m ≤ n) :
    P.S n (s * P.R ^ (m - n)) a k := /-impl-/ by
  apply ha.mono_size
  intro ξ
  simp_rw [mul_assoc]
  refine Dom.mul_left ?_ s
  apply Dom.of_le
  evt [P.one_le_R, P.L_pos ξ] with hR hL
  have hR : 0 < P.R := lt_of_lt_of_le zero_lt_one hR
  rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  calc P.L ξ ^ m
    _ = P.L ξ ^ (m - n) * P.L ξ ^ n := by rw [← Real.rpow_add hL, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hR (P.R_le_L _) (sub_nonpos.mpr hm)) (by positivity)

lemma S.atRates (ha : P.S m s a k) {r : Rates d} (h : ∀ i, P.cost i ≤ r.cost i) :
    (P.atRates r).S m s a k := /-impl-/
  ⟨ha.per, fun z => (ha.jet z).cost fun i => dom_pow_mono (P.one_le_L _) (h i)⟩

/-- Transfer from a compatible ordinary calculus. It suffices that if the source gauge is
not ordinary then gauges are identical. -/
lemma S.transfer (ha : P.S m s a k) {Q : Plan d}
    (hg : P.g = ordinary ∨ P.g = Q.g)
    (hR : Q.g.Dom P.R Q.R) (hR' : Q.g.Dom Q.R P.R)
    (h : ∀ i, P.cost i ≤ Q.cost i) : Q.S m s a k := /-impl-/ by
  refine ⟨ha.per, fun z => ?_⟩
  have hp : Q.g.Sym k a z (P.cap z.2) (s * P.L z.2 ^ m) := by
    have h := ha.jet z
    rcases hg with hg | hg <;> rw [hg] at h
    · exact h.of_ordinary
    · exact h
  have hL := Dom.rpow_comparable (dom_L hR z.2) (dom_L hR' z.2)
    (Ev.all (brR_nonneg ..)) (Ev.all (brR_nonneg ..))
  exact (hp.mono ((hL m).mul_left s)).cost fun i =>
    (hL _).trans (dom_pow_mono (Q.one_le_L _) (h i))

/-! ## Derivatives -/

/-- Derivative rule, including rough symbols. -/
lemma S.pds' (ha : P.S m s a k) (w : List (Letter d))
    (h : k' + w.length ≤ k) :
    P.S (m + P.deg w) s (pds w a) k' := /-impl-/ by
  refine ⟨ha.per.mono fun h => per_pds h w, fun z => ((ha.jet z).pds w h).mono ?_⟩
  exact Dom.refl.congr_right (cap_degree _ w)

lemma S.pd' (ha : P.S m s a k) (i : Letter d) (h : k' + 1 ≤ k) :
    P.S (m + P.cost i) s (pd i a) k' := /-impl-/ by
  simpa using! ha.pds' [i] (by simpa using h)

lemma S.pds (ha : P.S m s a) (w : List (Letter d)) :
    P.S (m + P.deg w) s (pds w a) := /-impl-/
  ha.pds' w le_top

lemma S.pd (ha : P.S m s a) (i : Letter d) :
    P.S (m + P.cost i) s (pd i a) := /-impl-/
  ha.pd' i le_top

lemma S.dx (ha : P.S m s a) (i : Fin d) :
    P.S (m + P.δ i) s (dx i a) := /-impl-/
  ha.pd (.inl i)

lemma S.dv (ha : P.S m s a) (i : Fin d) :
    P.S (m - P.ρ i) s (dv i a) := /-impl-/
  ha.pd (.inr i)

lemma S.perm (ha : P.S m s a k) {w v : List (Letter d)} (hp : w.Perm v)
    (hw : w.length ≤ k) : Ev (StableAttractors.pds w a = StableAttractors.pds v a) := /-impl-/
  (ha.cAt _ hw).mono fun h => funext fun z => pds_perm hp (h z)

/-- Inductive test: periodic and differentiable, with the right value bounds;
it suffices to have symbol estimates for the first derivatives. -/
lemma S.of_pd (hper : Ev (∀ ξ, Per fun x => a (x, ξ)))
    (hd : Ev (Differentiable ℝ a))
    (hval : ∀ z : ℋ (X d × X d), P.g.Dom (a z) (s * P.L z.2 ^ m))
    (h : ∀ i, P.S (m + P.cost i) s (StableAttractors.pd i a) k) :
    P.S m s a (k + 1) := /-impl-/ by
  refine ⟨hper, fun z => (Drift.of_pd_succ ?_ (fun i => ?_)).sym (hval z)⟩
  · rintro (_ | n) hn
    · exact hd.mono fun hd => contDiff_iff_contDiffAt.mp (by simpa using hd.continuous) _
    have hn' : (n : ℕ∞) ≤ k := by enat_omega
    evt [hd, ev_all.mpr fun i => (h i).cAt n hn'] with hd hc
    rw [Nat.cast_succ]
    exact cAt_succ_of_pd hd hc z
  · refine ((h i).jet z).mono (Dom.refl.congr_right ?_)
    evt [P.L_pos z.2] with hz
    rw [Real.rpow_add hz, ← mul_assoc]
    rfl

/-! ## Algebra -/

lemma S.zero : P.S m s (0 : ℋ (Symb d E)) k := /-impl-/
  ⟨Ev.all (fun _ => per_const _), fun _ => Sym.zero⟩

lemma S.const' {v : ℋ E} (h : P.g.Dom v s) : P.S 0 s (fun _ => v) k := /-impl-/ by
  refine ⟨Ev.all (fun _ => per_const _), fun z => Sym.const ?_⟩
  simpa using h

lemma S.const (v : E) : P.S 0 1 (fun _ => v) k := /-impl-/
  S.const' (Dom.const v)

lemma S.one [One E] : P.S 0 1 (1 : ℋ (Symb d E)) k := /-impl-/
  S.const 1

lemma S.neg (ha : P.S m s a k) : P.S m s (-a) k := /-impl-/
  ⟨ha.per.mono fun h ξ => (h ξ).neg, fun z => (ha.jet z).neg⟩

lemma S.add (ha : P.S m s a k) (hb : P.S m s b k) : P.S m s (a + b) k := /-impl-/
  ⟨(ha.per.and hb.per).mono fun h ξ => (h.1 ξ).add (h.2 ξ),
    fun z => (ha.jet z).add (hb.jet z)⟩

lemma S.sub (ha : P.S m s a k) (hb : P.S m s b k) : P.S m s (a - b) k := /-impl-/ by
  simp_rw [sub_eq_add_neg]; exact ha.add hb.neg

lemma S.sum {ι : Type} {u : Finset ι} {a : ℋ (ι → Symb d E)}
    (h : ∀ i ∈ u, P.S m s (a i) k) : P.S m s (∑ i ∈ u, a i) k := /-impl-/
  seq_sum_induction (fun x => P.S m s x k) S.add S.zero h

lemma S.map (ha : P.S m s a k) (L : E →L[ℝ] F) :
    P.S m s (fun z => L (a z)) k := /-impl-/
  ⟨ha.per.mono fun h ξ => (h ξ).comp L, fun z => (ha.jet z).clm L⟩

lemma S.bilin (ha : P.S m s a k) {b : ℋ (Symb d F)} (hb : P.S n t b k)
    (L : E →L[ℝ] F →L[ℝ] G) :
    P.S (m + n) (s * t) (fun z => L (a z) (b z)) k := /-impl-/ by
  refine ⟨(ha.per.and hb.per).mono fun h ξ => (h.1 ξ).map₂ (h.2 ξ) (fun x y => L x y),
    fun z => ((ha.jet z).bilinear (hb.jet z) L).mono (Dom.refl.congr_right ?_)⟩
  evt [P.L_pos z.2] with hz
  rw [Real.rpow_add hz, mul_mul_mul_comm]

section
variable {𝕜 : Type} [RCLike 𝕜]

lemma S.smul [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    {c : ℋ (Symb d 𝕜)} (hc : P.S n t c k) (ha : P.S m s a k) :
    P.S (n + m) (t * s) (fun z => c z • a z) k := /-impl-/
  hc.bilin ha (.lsmul ℝ 𝕜)

lemma S.const_smul [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (ha : P.S m s a k) (c : 𝕜) : P.S m s (c • a) k := /-impl-/ by
  simpa using! (S.const c).smul ha

lemma S.const_smul' [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (ha : P.S m s a k) {c : ℋ 𝕜} (h : P.g.Dom c t) :
    P.S m (t * s) (c • a) k := /-impl-/ by
  simpa using! (S.const' h).smul ha

variable {a b : ℋ (Symb d 𝕜)}

lemma S.mul (ha : P.S m s a k) (hb : P.S n t b k) :
    P.S (m + n) (s * t) (a * b) k := /-impl-/
  ha.bilin hb (.mul ℝ 𝕜)

lemma S.conj (ha : P.S m s a k) : P.S m s (fun z => conj (a z)) k := /-impl-/
  ha.map RCLike.conjCLE.toContinuousLinearMap

/-- Reciprocal of a (globally) elliptic scalar symbol. -/
lemma S.inv (ha : P.S m s a k)
    (h : ∀ z : ℋ (X d × X d), P.g.Dom (s * P.L z.2 ^ m) ‖a z‖) :
    P.S (-m) (s⁻¹) (a⁻¹) k := /-impl-/ by
  rcases Ev.or_iff.mp (Ev.all (em (s = 0))) with hs | hs
  · have e : Ev (∀ z, a z = 0) := Ev.forall_iff.mpr fun z => by
      obtain ⟨c, -, hc⟩ := (ha.val z).factor
      evt [hs, hc] with hs hc
      simpa [hs] using hc.2
    apply S.zero.congr
    evt [e] with e
    ext z
    simp [e]
  refine ⟨ha.per.mono fun h ξ => (h ξ).comp (·⁻¹), fun z => ?_⟩
  have hn : Ev (a z ≠ 0) := by
    refine ((h z).ne_of_ne ?_).mono fun h => norm_ne_zero_iff.mp h
    evt [hs, P.L_pos z.2] with hs hz
    exact mul_ne_zero hs (by positivity)
  refine ((ha.jet z).inv (h z) hn).mono (Dom.refl.congr_right ?_)
  evt [P.L_pos z.2] with hz
  rw [mul_inv, Real.rpow_neg hz.le]

end

lemma S.ofReal {a : ℋ (Symb d ℝ)} (ha : P.S m s a k) :
    P.S m s (fun z => (a z : ℂ)) k := /-impl-/
  ha.map Complex.ofRealCLM

lemma S.re {a : ℋ (Symb d)} (ha : P.S m s a k) :
    P.S m s (fun z => (a z).re) k := /-impl-/
  ha.map Complex.reCLM

lemma S.im {a : ℋ (Symb d)} (ha : P.S m s a k) :
    P.S m s (fun z => (a z).im) k := /-impl-/
  ha.map Complex.imCLM

lemma S.rpow {a : ℋ (Symb d ℝ)} (ha : P.S m s a k) (hpos : Ev (∀ z, 0 < a z))
    (h : ∀ z : ℋ (X d × X d), P.g.Dom (s * P.L z.2 ^ m) (a z))
    (r : ℝ) : P.S (m * r) (|s| ^ r) (fun z => a z ^ r) k := /-impl-/ by
  refine ⟨ha.per.mono fun h ξ => (h ξ).comp (· ^ r), fun z => ?_⟩
  have hp := hpos.mono fun h => h z
  refine ((ha.jet z).drift.rpow (h z) hp r).mono ?_
  refine (Dom.rpow_comparable (ha.val z).abs_right (h z).abs_left
    (hp.mono fun h => h.le) (Ev.all (abs_nonneg _)) r).congr_right ?_
  evt [P.L_pos z.2] with h
  have hm : 0 ≤ P.L z.2 ^ m := by positivity
  rw [abs_mul, abs_of_nonneg hm, Real.mul_rpow (abs_nonneg _) hm, Real.rpow_mul h.le]

section matrix

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {a : ℋ (Symb d (Matrix ι κ ℂ))} {b : ℋ (Symb d (Matrix κ ν ℂ))}

lemma S.entry (ha : P.S m s a k) (i : ι) (j : κ) :
    P.S m s (entry a i j) k := /-impl-/
  ha.map (getM i j)

lemma S.entry_pds (ha : P.S m s a k) (w : List (Letter d)) (hw : w.length ≤ k) :
    Ev (∀ i j, PDO.entry (StableAttractors.pds w a) i j = StableAttractors.pds w (PDO.entry a i j)) := /-impl-/ by
  evt [ha.cAt _ hw] with h
  exact fun i j => funext fun z => (pds_clm (getM i j) w (h z)).symm

lemma S.of_entry (h : ∀ i j, P.S m s (PDO.entry a i j) k) : P.S m s a k := /-impl-/ by
  have hall : P.S m s (∑ i, ∑ j, fun z => putM i j (a z i j)) k :=
    S.sum fun i _ => S.sum fun j _ => (h i j).map (putM i j)
  exact hall.congr (Ev.all (funext fun z => by simpa only [Finset.sum_apply] using sum_putM (a z)))

lemma S.conjTranspose (ha : P.S m s a k) :
    P.S m s (fun z => (a z).conjTranspose) k := /-impl-/
  S.of_entry fun i j => (ha.entry j i).conj

lemma S.mat_mul (ha : P.S m s a k) (hb : P.S n t b k) :
    P.S (m + n) (s * t) (fun z => a z * b z) k := /-impl-/
  ha.bilin hb mulM

end matrix

/-! ## Standard frequency multipliers -/
variable (P)

lemma s_freq : P.S 1 1 (fun z => z.2) := /-impl-/ by
  let proj := ContinuousLinearMap.snd ℝ (X d) (X d)
  change P.S 1 1 proj (⊤ + 1)
  apply S.of_pd (Ev.all fun _ => per_const _) (Ev.all proj.differentiable)
  · intro z
    simp only [Real.rpow_one, one_mul]
    exact Dom.of_le (Ev.all ((norm_le_brR _ _).trans (le_abs_self _)))
  · intro i
    have h : 0 ≤ 1 + P.cost i := by linarith [P.cost_lb i]
    exact ((S.const (proj (axis _ i))).order h).congr
      (Ev.all (funext fun z => by rw [pd, proj.fderiv]))

lemma s_coord (i : Fin d) : P.S 1 1 (fun z => z.2 i) := /-impl-/
  P.s_freq.map (.proj i)

/-- Symbol bounds for all powers of `L`. -/
lemma s_weight (m : ℝ) : P.S m 1 (fun z => P.L z.2 ^ m) := /-impl-/ by
  have hR : P.S 1 1 (fun _ => P.R) := by
    refine ⟨Ev.all fun _ => per_const _, fun z => Sym.const ?_⟩
    simp only [Real.rpow_one, one_mul]
    exact Dom.of_le (Ev.all ((abs_le_brR _ _).trans (le_abs_self _)))
  have hsq : P.S 2 1 (fun z => P.L z.2 ^ 2) := by
    have h : P.S 2 1 (∑ i : Fin d, fun z => z.2 i * z.2 i) :=
      S.sum fun i _ => by simpa [one_add_one_eq_two] using! (P.s_coord i).mul (P.s_coord i)
    have h' : P.S 2 1 (fun _ => P.R ^ 2) := by simpa [one_add_one_eq_two, pow_two] using! hR.mul hR
    exact (h'.add h).congr (Ev.all (funext fun z => by
      simp [L, sq_brR, dotProduct, Finset.sum_apply]))
  have hp : Ev (∀ z : X d × X d, 0 < P.L z.2 ^ 2) := Ev.forall_iff.mpr fun z =>
    (P.L_pos z.2).mono fun h => pow_pos h _
  have h := hsq.rpow hp (fun z => by
    simp only [Real.rpow_two, one_mul]; exact Dom.refl) (m / 2)
  rw [show 2 * (m / 2) = m by ring] at h
  simp only [abs_one, Real.one_rpow] at h
  refine h.congr ?_
  apply Ev.all
  intro
  funext z
  have hz : 0 ≤ P.L z.2 := brR_nonneg ..
  rw [← Real.rpow_two, ← Real.rpow_mul hz, show 2 * (m / 2) = m by ring]

/-- Smooth frequency cutoffs have order zero, at any scale. -/
lemma s_cutoff {φ : ℝ → E} (h : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (c : ℋ ℝ) (r : ℝ) : P.S 0 1 (fun z => φ (c * P.L z.2 ^ r)) := /-impl-/ by
  let f : ℋ (Symb d ℝ) := fun z => c * P.L z.2 ^ r
  have hf : P.S r c f := by
    simpa using! (P.s_weight r).const_smul' (c := c) Dom.refl
  refine ⟨Ev.all fun ξ => per_const (φ (c * P.L ξ ^ r)), fun z => ?_⟩
  simp only [Real.rpow_zero, one_mul]
  by_cases hz : Ev (f z ∈ tsupport φ)
  · have hs : P.g.Safe (tsupport φ) (f z) := Safe.of_compact hc hz
    exact ((hf.jet z).mono hs.dom).drift.smooth (fun _ _ => h.contDiffAt) hs
  · apply Sym.zero.congr
    evt [Ev.not_iff.mpr hz, hf.continuous] with hz hc
    exact (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto hc.continuousAt

end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO
