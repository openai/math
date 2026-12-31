module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGenerator
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionProofsEvolution
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.TorusEnergy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGeneratorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsMult
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRGrid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Gronwall

/-!
# Galerkin for para wave and true equation by bounded perturbation

Regularize the para generator by `J G J`, J a radial real frequency
cutoff. Lift level s isometrically to level 1 by Λ^(s−1). The
commutator and true/para remainder are bounded errors uniformly
in the cutoff; the level-1 energy budget then supplies an exponential
bound for all the approximate propagators. Apply the abstract
Galerkin theorem.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq

set_option autoImplicit false

open scoped Price

-- Avoid trying MulLeftMono ℝ etc.

attribute [local gcongr high + 1] mul_le_mul mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right

open Torus Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {a : LinearEq ι} {I : Set ℝ}
variable {m : Mode} {s t r : ℝ} {x : State ι}

public theorem Valid.strong (h : a.Valid m I s) :
    (Y ι).StrongOps I s (s-1) (a.gen m) :=
  ⟨h.op_gen, fun _ hx => h.cont_gen hx.contOn_const⟩

namespace Gal

/-! ## Multiplier operators -/

def op (v : D 3) : State ι → State ι := State.map (v * ·)

lemma op_bound {v : D 3} {M : ℝ} (h : ∀ k, ‖v k‖ ≤ M * wt k ^ (s-t)) :
    (Y ι).Op s (Y ι) t (op v) M :=
  Y.op_map (op_multiplier h) (op_multiplier (by rw [sub_sub_sub_cancel_right]; exact h))

def wtPow (q : ℝ) : D 3 := fun k => ↑(wt k ^ q : ℝ)

theorem lambda_op (s t : ℝ) : (Y ι).Op s (Y ι) t (op (wtPow (s-t))) 1 :=
  op_bound fun k => by simp [wtPow, abs_of_nonneg (Real.rpow_nonneg (wt_pos k).le _)]

theorem iso (hx : (Y ι).Has s x) :
    (Y ι).norm t (op (wtPow (s-t)) x) = (Y ι).norm s x := by
  apply le_antisymm
  · simpa using (lambda_op s t).norm_le hx
  have e : op (wtPow (t-s)) (op (wtPow (s-t)) x) = x := by
    have f (u : D 3) : wtPow (t-s) * (wtPow (s-t) * u) = u := by
      funext k
      simp [wtPow, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (wt_pos k)]
    exact Prod.ext (funext fun i => f _) (funext fun i => f _)
  simpa only [e, one_mul] using (lambda_op t s).norm_le ((lambda_op s t).has hx)

def sym (n : ℕ) : D 3 := fun k => ↑(max (1 - wt k / (n+1)) 0)
def J (n : ℕ) : State ι → State ι := op (sym n)

theorem sym_off (n : ℕ) (k) (h : (n+1 : ℝ) ≤ wt k) : sym n k = 0 := by
  have e := (one_le_div (by positivity)).mpr h
  simp [sym, sub_nonpos.mpr e]

theorem sym_bound (n : ℕ) (k) : ‖sym n k‖ ≤ 1 := by
  rw [sym, Complex.norm_real, Real.norm_of_nonneg (le_max_right ..)]
  exact max_le (sub_le_self _ (by positivity)) zero_le_one

theorem sym_mult (n : ℕ) : MultBd 0 (sym n) 1 := by
  refine ⟨fun k => by simpa using sym_bound n k, ?_⟩
  intro k l _
  have hl : wt l - wt k ≤ wt (k-l) := by
    rw [sub_le_iff_le_add']; simpa using wt_sub k (k-l)
  rw [one_mul, zero_sub, Real.rpow_neg_one, ← div_eq_mul_inv]
  have hp : 0 < (n+1 : ℝ) := by positivity
  rcases le_total (wt l) (n+1) with h | h
  · rw [sym, sym, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_max_sub_max_le_abs ..).trans ?_
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hp]
    gcongr
    refine abs_sub_le_iff.mpr ⟨hl, sub_le_iff_le_add.mpr ?_⟩
    simpa using wt_add (k-l) l
  · rw [sym_off n l h, sub_zero, sym, Complex.norm_real,
      Real.norm_of_nonneg (le_max_right ..)]
    refine max_le (le_trans (b := 1 - wt k / wt l) (by gcongr) ?_) (by positivity)
    rw [one_sub_div (wt_pos l).ne']
    gcongr

theorem J_op (s : ℝ) (n : ℕ) : (Y ι).Op s (Y ι) s (J n) 1 :=
  op_bound fun k => by simpa using sym_bound n k

theorem J_small (s : ℝ) (n : ℕ) :
    (Y ι).Op s (Y ι) (s-1) (fun x => J n x - x) (n+1 : ℝ)⁻¹ := by
  have e : (fun x => J n x - x) = (op (sym n - 1) : State ι → _) :=
    funext fun x => Prod.ext (funext fun i => (sub_one_mul _ (x.1 i)).symm)
      (funext fun i => (sub_one_mul _ (x.2 i)).symm)
  rw [e]
  apply op_bound
  intro k
  rw [sub_sub_cancel, Real.rpow_one, inv_mul_eq_div]
  change ‖sym n k - ↑(1 : ℝ)‖ ≤ _
  rw [sym, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have : 0 ≤ wt k / (n+1) := by positivity
  price only [this]

theorem J_gain (h : s ≤ t) (n : ℕ) : ∃ C, (Y ι).Op s (Y ι) t (J n) C := by
  refine ⟨(n+1 : ℝ) ^ (t-s), op_bound fun k => ?_⟩
  have pos := wt_pos k
  rcases le_total (n+1 : ℝ) (wt k) with h' | h'
  · rw [sym_off n k h', norm_zero]
    positivity
  calc
    _ ≤ 1 := sym_bound n k
    _ = wt k ^ (t-s) * wt k ^ (s-t) := by rw [← Real.rpow_add pos]; simp
    _ ≤ _ := by gcongr

def approx (G : ℝ → State ι → State ι) (n : ℕ) (t : ℝ) :=
  J n ∘ G t ∘ J n

theorem regular {G : ℝ → State ι → State ι} (h : (Y ι).StrongOps I s (s-1) G) (n : ℕ) :
    (Y ι).StrongOps I s s (approx G n) := by
  obtain ⟨_, hG⟩ := h.bounded
  obtain ⟨_, hJ⟩ := J_gain (ι := ι) (sub_le_self s zero_le_one) n
  exact ⟨⟨_, fun _ ht => hJ.comp ((hG ht).comp (J_op s n))⟩,
    fun _ hx => hJ.contOn (h.cont ((J_op s n).has hx))⟩

theorem close {G : ℝ → State ι → State ι} (h : ∀ t, (Y ι).StrongOps I t (t-1) G)
    (s : ℝ) : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ n t, t ∈ I → ∀ ⦃x R⦄, (Y ι).Bd s x R →
        (Y ι).Bd (s-2) (approx G n t x - G t x) (e n * R) := by
  obtain ⟨A, hA⟩ := (h s).bounded
  obtain ⟨B, hB⟩ := (h (s-1)).bounded
  refine ⟨fun n => (A+B)*(n+1 : ℝ)⁻¹, ?_, ?_⟩
  · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (A+B)
  rw [show s-2 = s-1-1 by ring]
  intro n t ht x R hx
  have hj := (J_op s n).bd hx
  have h := ((J_small _ n).bd ((hA ht).bd hj)).add ((hB ht).bd ((J_small _ n).bd hx))
  rw [(hA ht).sub hj.has hx.has, sub_add_sub_cancel] at h
  exact h.mono (le_of_eq (by ring))

/-! ## Energy -/

theorem scalar {K P : ℝ} {f e : ℝ → ℝ} (ho : OrdConnected I)
    (hP : 1 ≤ P) (hK : 1 ≤ K)
    (cmp : ∀ x ∈ I, 0 ≤ f x ∧ e x ≤ P * f x ^ 2 ∧ f x ^ 2 ≤ P * e x)
    (hd : ∀ x ∈ I, ∃ d, HasDerivWithinAt e d I x ∧ |d| ≤ P * 8 * K * f x ^ 2)
    (hr : r ∈ I) (ht : t ∈ I) :
    let A := P * 8 * K * P
    f t ≤ A * Real.exp (A * |t-r|) * f r := by
  intro A
  let E := Real.exp (A * |t-r|)
  have h : P ≤ A := le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hP (by norm_num)) hK)
  have hA := hP.trans h
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have sub := ho.uIcc_subset hr ht
  have he : e t ≤ E * e r := by
    have ne {x} (hx : x ∈ I) : ‖e x‖ = e x :=
      Real.norm_of_nonneg (nonneg_of_mul_nonneg_right
        ((sq_nonneg _).trans (cmp _ hx).2.2) (by positivity))
    rw [← ne hr, ← ne ht]
    refine Ode.gronwall_const_within e (fun x hx => ?_)
    obtain ⟨_, hd', h'⟩ := hd x (sub hx)
    refine ⟨_, hd'.mono sub, h'.trans ?_⟩
    rw [ne (sub hx)]
    unfold A
    rw [mul_assoc _ P]
    exact mul_le_mul_of_nonneg_left (cmp _ (sub hx)).2.2 (by positivity)
  have := (cmp _ hr).1
  apply le_of_sq_le_sq _ (by positivity)
  refine (cmp _ ht).2.2.trans ?_
  calc
    _ ≤ P * (E * (P * f r ^ 2)) :=
      mul_le_mul_of_nonneg_left (he.trans (by gcongr; exact (cmp _ hr).2.1)) (by positivity)
    _ ≤ A * (E * ((A*E) * f r ^ 2)) := by
      gcongr
      exact h.trans (le_mul_of_one_le_right (by positivity) hE)
    _ = (A * E * f r)^2 := by ring

theorem energy {n : ℕ} {G : ℝ → State ι → State ι} {M K : ℝ}
    (E : Energy.TorusBudget ι) (ho : OrdConnected I) (hc : IsCompact I)
    (ha : a.Low I M) (hK : 1 ≤ K) (hg : (Y ι).StrongOps I s s G)
    (herr : ∀ p ∈ I, ∀ x, (Y ι).Has s x →
      let L : State ι → State ι := op (wtPow (s-1))
      (Y ι).norm 1 (L (G p x) - approx (a.gen .raw) n p (L x)) ≤ K * (Y ι).norm s x) :
    let P := E.C * M^5
    (Y ι).Growth I s G (P * 8 * K * P) := by
  intro P
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le E.one (one_le_pow₀ ha.one)
  refine ⟨by positivity, fun u hu r hr t ht => ?_⟩
  let L : State ι → State ι := op (wtPow (s-1))
  have hL : (Y ι).Op s (Y ι) 1 L 1 := lambda_op s 1
  let v := L ∘ u
  let v' p := L (G p (u p))
  have h₀ := hg.apply hu.cont
  have hv (p) (hp : p ∈ I) : (Y ι).Has 1 (v p) := hL.has (hu.cont.has hp)
  have hv' : (Y ι).ContOn 1 v' I := hL.contOn h₀
  have prim : (Y ι).Prim v v' I :=
    hL.prim ho (h₀.intble hc) (fun _ hp => hu.cont.has hp) hu.homogeneous
  let e p := E.q (slice a.wp p) (v p)
  let f p := (Y ι).norm 1 (v p)
  have norm (p) (hp : p ∈ I) : f p = (Y ι).norm s (u p) := iso (hu.cont.has hp)
  have comp (p) (hp : p ∈ I) :
      0 ≤ f p ∧ e p ≤ P * f p ^ 2 ∧ f p ^ 2 ≤ P * e p :=
    ⟨(Y ι).norm_nonneg .., E.compare ha hp (hv p hp)⟩
  rw [← norm _ hr, ← norm _ ht]
  refine scalar ho hP hK comp ?_ hr ht
  intro p hp
  obtain ⟨_, hj⟩ := J_gain (ι := ι) (show (1 : ℝ) ≤ 4 by norm_num) n
  obtain ⟨d, hd, h⟩ := E.deriv ha hp hv (hv'.has hp)
    (prim.deriv hv' ho hp (hv p hp)) (sym_mult n) (fun k => Complex.ofReal_im _)
    (hj.has (hv p hp))
  refine ⟨d, hd, h.trans ?_⟩
  have := (comp p hp).1
  calc
    _ ≤ P * (1+1)^2 * f p * (K * f p + K * f p) := by
      apply mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left this hK) ?_)
        (by positivity)
      rw [norm _ hp]
      exact herr p hp _ (hu.cont.has hp)
    _ = _ := by ring

public lemma para_cost_mono (c : ConeCover 3) (b : ℕ) :
    Monotone (Mode.para c b).cost :=
  fun _ _ h => mul_le_mul_of_nonneg_right (c.cost_mono h) (by positivity)

public lemma cover_cost_le (c : ConeCover 3) (b i : ℕ) :
    c.cost i ≤ (Mode.para c b).cost i :=
  le_mul_of_one_le_right (zero_le_one.trans (c.one_le_cost i)) (one_le_pow₀ (by norm_num))

variable (ι)

theorem comm_error (s : ℝ) :
    ∃ n : ℕ, ∃ K ≥ (1 : ℝ), ∀ (c : ConeCover 3) (b : ℕ) {a : LinearEq ι} {p M},
      Bd 5 (slice a p) M → ∀ x X, (Y ι).Bd s x X →
      let L : State ι → State ι := op (wtPow (s-1))
      let m := Mode.para c b
      (Y ι).Bd 1 (L (a.gen m p x) - a.gen .raw p (L x)) (K * m.cost n ^ n * M * X) := by
  obtain ⟨R, hR, hw⟩ := multBd_wt 3 (s-1)
  obtain ⟨n, C, hC, hc⟩ := op_comm_gen_para ι (s-1) s
  obtain ⟨k, D, hD, hd⟩ := op_rem ι 1 (by norm_num) (by norm_num)
  refine ⟨max n k, C*R+max 1 D, le_add_of_nonneg_of_le (by positivity) (le_max_left ..), ?_⟩
  intro c b a p M ha x X hx L m
  have hLx : (Y ι).Bd 1 (L x) X := by simpa using (lambda_op s 1).bd hx
  have h₁ := (hc ha hw c b).bd hx
  rw [sub_sub_cancel] at h₁
  have h₂ := (hd ha c b).bd (hLx.lower (by norm_num))
  change (Y ι).Bd 1 (L (a.gen m p x) - a.gen m p (L x)) _ at h₁
  have h := h₁.sub h₂
  rw [sub_sub_sub_cancel_right] at h
  have := hx.nonneg
  have := ha.nonneg
  have step {z i} (hz : 1 ≤ z) (hi : i ≤ max n k) (hk : z ≤ m.cost i) :
      z ^ i ≤ m.cost (max n k) ^ max n k :=
    (pow_le_pow_right₀ hz hi).trans
      (pow_le_pow_left₀ (zero_le_one.trans hz) (hk.trans (para_cost_mono c b hi)) _)
  have := c.one_le_cost k
  refine h.mono ?_
  rw [mul_right_comm _ M R, mul_right_comm C _ R, add_mul, add_mul, add_mul]
  gcongr
  · exact step (m.one_le_cost n) (le_max_left ..) le_rfl
  · exact le_max_right ..
  · exact step (c.one_le_cost k) (le_max_right ..) (cover_cost_le c b k)

theorem approx_bound (s : ℝ) :
    ∃ n : ℕ, ∃ C ≥ (1 : ℝ), ∀ (c : ConeCover 3) (b : ℕ) {a : LinearEq ι} {I M},
      OrdConnected I → IsCompact I → a.Low I M →
      let m := Mode.para c b
      ∀ N, (Y ι).Growth I s (approx (a.gen m) N) (C * m.cost n ^ n * M^11) := by
  obtain ⟨n, K, hK, he⟩ := comm_error ι s
  let E := Energy.torusBudget ι
  refine ⟨n, 8 * K * E.C^2,
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hK)
      (one_le_pow₀ E.one), ?_⟩
  intro c b a I M ho hc ha m N
  have hv := (ha.bounds_para ho hc c b s).valid
  have hK' : 1 ≤ K * m.cost n ^ n * M :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (m.one_le_cost n))) ha.one
  refine (energy (n := N) E ho hc ha hK' (regular hv.strong N) ?_).mono
    (le_of_eq (by ring))
  intro p hp x hx L
  have e (y) : L (J N y) = J N (L y) :=
    Prod.ext (funext fun i => mul_left_comm _ _ (y.1 i))
      (funext fun i => mul_left_comm _ _ (y.2 i))
  have d (y z : State ι) : J N y - J N z = J N (y-z) :=
    (Prod.ext (funext fun i => mul_sub ..) (funext fun i => mul_sub ..)).symm
  simp only [approx, Function.comp_apply]
  rw [e, ← e x, d]
  have h := he c b (ha.bd _ hp) _ _ ((J_op _ N).bd hx.bd)
  simpa only [one_mul] using ((J_op _ N).bd h).norm_le

variable {ι} {c : ConeCover 3} {b : ℕ}

theorem galerkin {M : ℝ} (ho : OrdConnected I) (hc : IsCompact I) (ha : a.Low I M) :
    (Y ι).Galerkin I (a.gen (.para c b)) (approx (a.gen (.para c b))) := by
  have H s := (ha.bounds_para ho hc c b s).valid.strong
  refine ⟨ho, hc, ?_, fun s => regular (H s), close H, ?_⟩
  · intro s
    have hle : s-2 ≤ s-1 := by linarith
    obtain ⟨⟨_, hb⟩, h⟩ := H s
    exact ⟨⟨_, fun _ ht => ((Y ι).op_lower hle).comp (hb ht)⟩, fun _ hx => (h hx).lower hle⟩
  intro s
  obtain ⟨_, _, _, h⟩ := approx_bound ι s
  exact ⟨_, h c b ho hc ha⟩

end Gal

theorem Valid.wellPosed_para {c : ConeCover 3} {b : ℕ} (h : a.Valid (.para c b) I s) :
    (Y ι).WellPosed I s (a.gen (.para c b)) := by
  obtain ⟨_, ha⟩ := h.low
  exact (Gal.galerkin h.interval h.compact ha).wellPosed s

variable (ι) in
public theorem grow_para (s : ℝ) :
    ∃ n : ℕ, ∃ C ≥ (1 : ℝ), ∀ (c : ConeCover 3) (b : ℕ) {a : LinearEq ι} {I M},
      OrdConnected I → IsCompact I → a.Low I M →
      let m := Mode.para c b
      (Y ι).Growth I s (a.gen m) (C * m.cost n ^ n * M^11) := by
  obtain ⟨n, C, hC, h⟩ := Gal.approx_bound ι s
  exact ⟨n, C, hC, fun c b _ _ _ ho hc ha => (Gal.galerkin ho hc ha).growth (h c b ho hc ha)⟩

/-! ## Passage to true equation and the global definition of U -/

open HScale
open Real (exp)

public lemma Valid.gap (h : a.Valid .raw I s) (c : ConeCover 3) (b : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃t⦄, t ∈ I →
      (Y ι).Op s (Y ι) s (fun x => a.gen .raw t x - a.gen (.para c b) t x) C := by
  obtain ⟨n, C, hc, e⟩ := op_gen_gain ι s (h.level rfl)
  obtain ⟨M, N, ha⟩ := h
  have := ha.low.one
  have := ha.nonneg
  have := c.one_le_cost n
  refine ⟨_, ?_, fun t ht => (e ha c b _ ht).comp ((Y ι).op_lower (by price))⟩
  positivity

def refCover : ConeCover 3 := grid ∅ 1

public lemma Valid.generator (h : a.Valid m I s) : (Y ι).GoodGen I s (a.gen m) :=
  ⟨_, sub_le_self _ zero_le_one, h.strong⟩

public lemma Valid.wellPosed (h : a.Valid m I s) : (Y ι).WellPosed I s (a.gen m) := by
  cases m with
  | para => exact h.wellPosed_para
  | raw =>
    obtain ⟨V, hv⟩ := (h.para refCover 0 s).wellPosed_para.evolution
    obtain ⟨C, hc, e⟩ := h.gap refCover 0
    exact Perturbation.wellPosed ⟨hv, h.generator, hc, e⟩

public theorem Valid.evol (h : a.Valid m I s) :
    (Y ι).Evolution I s (a.gen m) (a.U m) := by
  obtain ⟨V, hV⟩ := h.wellPosed.evolution
  have eq {r t} (hr : r ∈ I) (ht : t ∈ I) {x} (hx : (Y ι).Has s x) :
      V t r x = a.U m t r x := by
    let u := fun p => V p r x
    have h₁ := h.uIcc hr ht
    have h₂ : (Y ι).Solution (Set.uIcc r t) s (a.gen m) u 0 :=
      (hV.sol hr hx).mono (h.interval.uIcc_subset hr ht)
    have step {p : State ι → Prop} (hp : p (u t)) (un : ∀ y, p y → u t = y) :
        u t = Classical.epsilon p := un _ (Classical.epsilon_spec ⟨_, hp⟩)
    refine step ⟨_, h₁, u, h₂.cont, hV.init hr hx, rfl, h₂.prim⟩ ?_
    rintro _ ⟨j, hj, v, hc, he, rfl, hp⟩
    have hv : (Y ι).Solution _ j _ v 0 := ⟨hc, hp⟩
    have hi : u r = v r := (hV.init hr hx).trans he.symm
    rcases le_total s j with hl | hl
    · exact h₁.wellPosed.unique left_mem_uIcc h₂ (hv.lower hl) hi right_mem_uIcc
    · exact hj.wellPosed.unique left_mem_uIcc (h₂.lower hl) hv hi right_mem_uIcc
  exact ⟨h.wellPosed, fun _ hr _ hx =>
    (hV.sol hr hx).congr h.interval fun _ ht => (eq hr ht hx).symm,
    fun _ hr _ hx => (eq hr hr hx).symm.trans (hV.init hr hx)⟩

abbrev baseline := Mode.para refCover 0

variable (ι)

lemma grow_base (s : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ {a : LinearEq ι} {I M},
      OrdConnected I → IsCompact I → a.Low I M →
      (Y ι).Growth I s (a.gen baseline) (C * M^11) := by
  obtain ⟨n, C, hC, e⟩ := grow_para ι s
  have hb : 1 ≤ baseline.cost n ^ n := one_le_pow₀ (Mode.one_le_cost ..)
  exact ⟨_, one_le_mul_of_one_le_of_one_le hC hb, e refCover 0⟩

/-- Bundle all costs of the weighted perturbation estimate into a single
polynomial rate (first two inequalities for homogeneous perturbation; last
two to handle a forcing term proportional to the trajectory at a lower
regularity, with growth `F` there). -/
lemma rates {A D B : ℝ} (ha : 1 ≤ A) (hD : 0 ≤ D) (hb : 1 ≤ B)
    (k n : ℕ) (h : 12 ≤ n) (hk : 11 + k ≤ n) :
    ∃ C ≥ (1 : ℝ), ∀ {M}, 1 ≤ M →
      let H := A*M^11
      let F := B*M^k
      let L := C*M^n
      H + 4*H*(D*M) ≤ L ∧ 2*H ≤ L ∧ F ≤ L ∧ 2*H*(D*F) ≤ L := by
  obtain ⟨C, h₁, h₂, h₃, h₄⟩ : ∃ C, A + 4*A*D ≤ C ∧ 2*A ≤ C ∧ B ≤ C ∧ 2*A*D*B ≤ C := by
    simp only [← max_le_iff]
    exact ⟨_, le_rfl⟩
  have hC := hb.trans h₃
  refine ⟨C, hC, fun {M} hM => ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (by positivity))
    rw [add_mul, show 4*(A*M^11)*(D*M) = 4*A*D*M^12 by ring]
    gcongr; omega
  · rw [← mul_assoc]; gcongr; omega
  · gcongr; omega
  · rw [show 2*(A*M^11)*(D*(B*M^k)) = 2*A*D*B*M^(11+k) by ring]
    gcongr

public theorem grow_low (s : ℝ) (hl : -1 ≤ s) (hu : s ≤ 6) :
    ∃ C ≥ (1 : ℝ), ∀ {a : LinearEq ι} {I M},
      OrdConnected I → IsCompact I → a.Low I M →
      (Y ι).Growth I s (a.gen .raw) (C * M^12) := by
  obtain ⟨A, ha, ea⟩ := grow_base ι s
  obtain ⟨n, B, hb, eb⟩ := op_rem ι s (by price) hu
  let D := B * refCover.cost n ^ n
  have hD : 0 ≤ D :=
    mul_nonneg hb.le (pow_nonneg (zero_le_one.trans (refCover.one_le_cost n)) _)
  obtain ⟨C, hC, rate⟩ := rates ha hD le_rfl 0 12 le_rfl (by decide)
  refine ⟨C, hC, ?_⟩
  intro a I M ho hi h
  have hM := h.one
  have hw := (h.bounds ho hi .raw hl hu).valid
  have hp : (Y ι).Perturbation I s (a.gen baseline) (a.gen .raw) (a.U baseline) (D*M) := by
    refine ⟨(hw.para _ _ _).evol, hw.generator, by positivity, fun t ht => ?_⟩
    rw [← mul_one (D*M)]
    exact (eb (h.bd _ ht) refCover 0).comp ((Y ι).op_lower (by price))
  exact hp.growth (ea ho hi h) (rate hM).1 (rate hM).2.1

public theorem tame (s : ℝ) (hs : 6 ≤ s) :
    ∃ C ≥ (1 : ℝ), ∀ {a : LinearEq ι} {I M N}, a.Bounds .raw I s M N →
      ∀ {t}, t ∈ I → ∀ {r}, r ∈ I → ∀ {x R P},
      (Y ι).Bd s x R → (Y ι).Bd 5 x P →
      let L := C * M^100
      (Y ι).Bd s (a.U .raw t r x)
        (L * exp (L * |t-r|) * (R + |t-r| * N * P)) := by
  obtain ⟨A, ha, ea⟩ := grow_base ι s
  obtain ⟨B, hb, eb⟩ := grow_low ι 5 (by norm_num) (by norm_num)
  obtain ⟨n, d, hd, eg⟩ := bd_rem ι s hs
  let D := d * refCover.cost n ^ n
  have hD : 0 ≤ D :=
    mul_nonneg hd.le (pow_nonneg (zero_le_one.trans (refCover.one_le_cost n)) _)
  obtain ⟨C, hC, rate⟩ := rates ha hD hb 12 100 (by decide) (by decide)
  refine ⟨C, hC, ?_⟩
  intro a I M N h t ht r hr x R P hx hP L
  have hM := h.low.one
  have hnp : 0 ≤ N * P := mul_nonneg h.nonneg hP.nonneg
  obtain ⟨hl, h₂, hF, h₄⟩ := rate hM
  let F := B*M^12
  have low := eb h.interval h.compact h.low
  have hu := h.valid.evol.sol hr hx.has
  obtain ⟨K, hK, op⟩ := h.valid.gap refCover 0
  have hp' : (Y ι).Perturbation I s (a.gen baseline) (a.gen .raw) (a.U baseline) K :=
    ⟨(h.valid.para _ _ _).evol, h.valid.generator, hK, op⟩
  have hi := h.valid.evol.init hr hx.has
  refine (hp'.base.estimate (ea h.interval h.compact h.low)
    (mul_nonneg hD (zero_le_one.trans hM)) hl hr ht
    ((force_iff _).mp hu) (R := R) (by rw [hi]; exact hx) (hp'.intble hu.cont)
    (N := D*F*(N*P)) (mul_nonneg (mul_nonneg hD low.pos.le) hnp) le_rfl ?_).mono ?_
  · intro p hp
    -- At level 5 use the lower rate F.
    have lo : (Y ι).Bd 5 (a.U .raw p r x) (F * exp (L * |p-r|) * P) := by
      have v := h.valid.of_low .raw (by norm_num : (-1 : ℝ) ≤ 5) (by norm_num)
      refine ((v.evol.op_growth low hp hr).mono ?_).bd hP
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hF (abs_nonneg _))) low.pos.le
    apply (eg (h.low.bd _ hp) (h.high rfl _ hp)
      ((hu.cont.has hp).bd.lower (sub_le_self _ zero_le_one)) lo refCover 0).norm_le.trans
    unfold D L; exact le_of_eq (by ring)
  · rw [mul_right_comm L]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [zero_div, add_zero, mul_add, mul_add L]
    rw [mul_assoc _ N P]
    refine add_le_add (mul_le_mul_of_nonneg_right h₂ hx.nonneg)
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₄ (mul_nonneg (abs_nonneg _) hnp)))
    unfold F; ring

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq
