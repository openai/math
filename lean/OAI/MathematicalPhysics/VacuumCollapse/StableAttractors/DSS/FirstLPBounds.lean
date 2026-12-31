module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobScaleControlAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules

-- internal

/-!
# Annular models and Sobolev estimates for punctured operators

We represent operators by PDO local symbols at each annulus: a `Match` means
the output packet is continuous with the correct Fourier coefficients, and
`Modeled` requires this for inputs of given high regularity. It includes a
symbol estimate of independently specified order. This leads to a single
bound principle for punctured operators and expressions built from them.

* For the punctured quantization, `Match` ensues by synthesis, using the tile
  formula from `Linear`. For compositions we insert an intermediate window
  between χ and χBig, yielding a PDO symbol product. Subtracting the quantized
  pointwise product leaves a model of lower order.
* `Modeled` leads to patchwise norm estimates using PDO boundedness on the probes
  and gauge underspill for uniformity across patches. Use DSS norm machinery to
  sum in the scaling period (or take uniform bounds if there is no periodicity).
* For the pass estimates, apply with ordinary gauge and use an oversized hyperreal
  bound multiplier. Existence of some standard multiplier making the estimates
  true is then immediate by transfer.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS

set_option autoImplicit false

open LPCore -- internal

open scoped Accelerate FastAdditive

open PDO (Symb)
open Torus hiding Has Bd Per hnorm

variable {d : ℕ} {m s t : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {r : Regime} {c : ℋ ℝ} {a : ℋ (Symb d)} {φ : X d → ℝ}
variable {n p q : ℝ} {c' : ℋ ℝ} {b : ℋ (Symb d)}

section

-- begin internal

/-! ### Tools for the offset-1 PDO calculus -/

lemma to_plan (r : Regime) {u : ℋ (D d)} (hu : Ev ((tor d).Has s u)) :
    Ev ((torR d (r.plan (d := d)).R).Has s u) := by
  change Ev ((torR d 1).Has s u)
  rwa [torR_one]

lemma plan_syn (ha : r.plan.S m c a) (hs : Ready d m s) :
    Ev (∀ (u : D d), (tor d).Has s u →
      Summable (PDO.op 0 a u) ∧ ∀ x, syn (PDO.op 0 a u) x =
        ∑' l, wave (lat l) x * a (x, lat l) * u l) := by
  refine Ev.forall_imp.mpr fun u hu => ?_
  have h : m + d/2 < s := (add_comm ..).trans_lt hs.room.2
  have hb : Ev ((torR d 1).Has (s-m) (PDO.op 0 a u)) := ha.op_has 0 (to_plan r hu)
  rw [torR_one] at hb
  evt [hb, ha.syn_op (to_plan r hu) h] with hb e
  exact ⟨hb.tor_summable (lt_sub_iff_add_lt.mpr hs.room.2), fun x => (e x).tsum_eq.symm⟩

lemma plan_sub (ha : r.plan.S m c a) (hb : r.plan.S n c' b) (s : ℝ) :
    Ev (∀ (u : D d), (tor d).Has s u →
      PDO.op 0 (a-b) u = PDO.op 0 a u - PDO.op 0 b u) :=
  Ev.forall_imp.mpr fun _ hu => ha.op_sub_left hb 0 (to_plan r hu)

lemma plan_comp (ha : r.plan.S m c a) (hb : r.plan.S n c' b) (s : ℝ) :
    Ev (∀ (u : D d), (tor d).Has s u →
      PDO.op 0 (PDO.comp 0 a b) u = PDO.op 0 a (PDO.op 0 b u)) :=
  Ev.forall_imp.mpr fun _ hu => ha.op_comp hb 0 (to_plan r hu)

lemma plan_bd (ha : r.plan.S m c a) (t : ℝ) :
    r.g.Op (tor d) t (tor d) (t-m) (PDO.op 0 a) c := by
  rw [← torR_one]
  exact ha.op_bound 0 t

-- end internal

/-! ### Localization -/

/-- Exact pointwise formula for the torus operator in terms of the global operator, assuming
input agreement near one point. The window can be any window (`χ`, `χBig`, ...). -/
public lemma Regime.S.localize (ha : r.S m c a) (hre : Ev (realSym a)) (hw : Window φ)
    (hs : Ready d m s) :
    Ev (∀ (i : ℤ) (f F : X d → E) (L : E →L[ℝ] ℂ), Torus.Has s F →
      ∀ x ∈ cube d, (φ x ≠ 0 → ∀ y, len (y-x) ≤ len x / 1000 → F y = patch i f y) →
      syn (PDO.op 0 (DSS.model φ i a) (fc (L ∘ F))) x = φ x • L (patch i (op a f) x)) := /-impl-/ by
  obtain ⟨_, _, ht⟩ := ha.temper
  refine Ev.forall_iff.mpr fun i => ?_
  evt [ht, hre, plan_syn (ha.model hw i) hs] with ht hre h
  intro f F L hF x hx e
  rw [(h _ (has_fc hF L)).2 x]
  simp only [DSS.model, draw_cube hw _ _ hx]
  by_cases h0 : φ x = 0
  · simp only [h0, zero_smul, mul_zero, zero_mul, tsum_zero]
  have hx0 : x ≠ 0 := by rintro rfl; exact h0 hw.zero
  rw [patch_expansion ht hre hs hF L hx0 i (e h0), Complex.real_smul, ← tsum_mul_left]
  apply tsum_congr
  intro l
  rw [Complex.real_smul]
  ring

-- begin internal

lemma continuous_probe {f : X d → E} (h : ∀ L : E →L[ℝ] ℂ, Continuous (L ∘ f)) :
    Continuous f := by
  let e := (Module.finBasis ℝ E).equivFunL
  refine e.comp_continuous_iff.mp (continuous_pi fun i => ?_)
  exact Complex.continuous_re.comp (h (Complex.ofRealCLM.comp
    ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)))

structure Match (p : Symb d) (F G : X d → E) : Prop where
  cont : Continuous G
  coeff (L : E →L[ℝ] ℂ) : fc (L ∘ G) = PDO.op 0 p (fc (L ∘ F))

omit [FiniteDimensional ℝ E] in
lemma Match.bd {p : Symb d} {F G : X d → E} {t u B C : ℝ}
    (h : Match p F G) (hp : (tor d).Op t (tor d) u (PDO.op 0 p) C)
    (hg : Torus.Per G) (hf : Torus.Bd t F B) :
    Torus.Bd u G (C * B) := by
  refine Torus.bd_of_proj hg h.cont fun L hL => ?_
  change (tor d).Bd _ (fc ((Complex.ofRealCLM.comp L) ∘ G)) _
  rw [h.coeff]
  exact hp.bd (hf.proj_unit hL)

variable (E) in
lemma locates (ha : r.S m c a) (hre : Ev (realSym a)) (hw : Window φ) (hs : Ready d m s) :
    Ev (∀ (i : ℤ) (f F : X d → E), Torus.Has s F →
      (∀ x, φ x ≠ 0 → ∀ y, len (y-x) ≤ len x / 1000 → F y = patch i f y) →
      Match (model φ i a) F (loc φ i (op a f))) := by
  refine Ev.forall_iff.mpr fun i => ?_
  evt [ha.localize (E := E) hre hw hs, plan_syn (ha.model hw i) hs] with h h'
  intro f F hf e
  have eq (L : E →L[ℝ] ℂ) :
      L ∘ loc φ i (op a f) = syn (PDO.op 0 (model φ i a) (fc (L ∘ F))) := by
    funext x
    obtain ⟨l, hl⟩ := (existsUnique_cube x).exists
    rw [Function.comp_apply, ← per_syn _ x l, h i f F L hf _ hl (e _),
      ← per_loc φ i _ x l, hw.loc_apply _ _ hl, map_smul]
  have sm := fun L => (h' _ (has_fc hf L)).1
  exact ⟨continuous_probe fun L => by rw [eq]; exact continuous_syn (sm L),
    fun L => by rw [eq, fc_syn (sm L)]⟩

-- end internal

/-- Global packet identity given single torus representative. -/
public lemma Regime.S.loc (ha : r.S m c a) (hre : Ev (realSym a)) (hw : Window φ)
    (hs : Ready d m s) :
    Ev (∀ (i : ℤ) (f F : X d → E) (L : E →L[ℝ] ℂ), Torus.Has s F →
      (∀ x, φ x ≠ 0 → ∀ y, len (y-x) ≤ len x / 1000 → F y = patch i f y) →
      fc (L ∘ DSS.loc φ i (op a f)) = PDO.op 0 (DSS.model φ i a) (fc (L ∘ F))) := /-impl-/
  (locates E ha hre hw hs).mono fun h i f F L hf e => (h i f F hf e).coeff L

-- begin internal

def Local (s : ℝ) (T : (X d → E) → X d → E) (i : ℤ) (p : Symb d) : Prop :=
  ∀ (k : ℕ) (f : X d → E), Has k s f →
    Match p (loc χBig i f) (loc χ i (T f))

variable {T U : ℋ ((X d → E) → X d → E)}

def Modeled (r : Regime) (s m : ℝ) (c : ℋ ℝ) (T : ℋ ((X d → E) → X d → E)) : Prop :=
  ∃ p : ℋ (ℤ → Symb d), (∀ i : ℋ ℤ, r.plan.S m c (p i)) ∧ Ev (∀ i, Local s T i (p i))

variable (E) in
lemma op_local (ha : r.S m c a) (hr : Ev (realSym a)) (hs : Ready d m s) :
    Ev (∀ i, Local s (op (E := E) a) i (model χ i a)) :=
  (locates E ha hr window_χ hs).mono fun h i _ f hf =>
    h i f _ (hf.loc window_χBig i) (fits.loc i f)

-- end internal

/-- In particular: χ output is computed from χBig input. -/
public lemma Regime.S.loc_χ (ha : r.S m c a) (hre : Ev (realSym a)) (hs : Ready d m s) :
    Ev (∀ (i : ℤ) (k : ℕ) (f : X d → E) (L : E →L[ℝ] ℂ), Has k s f →
      fc (L ∘ DSS.loc χ i (op a f)) =
        PDO.op 0 (DSS.model χ i a) (fc (L ∘ DSS.loc χBig i f))) := /-impl-/
  (op_local E ha hre hs).mono fun h i k f L hf => (h i k f hf).coeff L

-- begin internal

variable (E) in
lemma op_model (ha : r.S m c a) (hr : Ev (realSym a)) (ha' : r.S p c' a)
    (hs : Ready d p s) :
    Modeled r s m c (op (E := E) a) :=
  ⟨(fun i => model χ i a), ha.model window_χ, op_local E ha' hr hs⟩

/-! ### Differences and products of models -/

omit [FiniteDimensional ℝ E] in
lemma local_sub {i : ℋ ℤ} (ha : r.plan.S m c a) (hb : r.plan.S n c' b)
    (hl : Ev (Local s T i a)) (hk : Ev (Local s U i b)) :
    Ev (Local s (T-U) i (a-b)) := by
  evt [hl, hk, plan_sub ha hb s] with hl hk h
  intro k f hf
  rw [Pi.sub_apply, window_χ.loc_sub]
  have ha := hl k f hf
  have hb := hk k f hf
  refine ⟨ha.cont.sub hb.cont, fun L => ?_⟩
  rw [h _ (has_fc (hf.loc window_χBig i) L), ← ha.coeff, ← hb.coeff,
    ← fc_sub (integrable_μ (L.continuous.comp ha.cont))
      (integrable_μ (L.continuous.comp hb.cont))]
  simp only [Function.comp_def, Pi.sub_apply, map_sub]

section
variable {mid : X d → ℝ} (hin : Fits χ mid) (hout : Fits mid χBig)
include hin

-- Compose via localization at an intermediate window:
-- the model for B ensures its own output is regular enough
-- there to apply the model for A.

include hout in
variable (E) in
lemma local_comp
    (ha : r.S p c a) (hb : r.S q c' b) (hr : Ev (realSym a)) (hr' : Ev (realSym b))
    (hs : Ready d q s) (ht : Ready d p (s-q)) (i : ℋ ℤ) :
    Ev (Local s (op (E := E) a ∘ op b) i
      (PDO.comp 0 (model χ i a) (model mid i b))) := by
  have h := hb.model hin.outer i
  obtain ⟨_, _, ho⟩ := plan_bd h s
  evt [locates E ha hr window_χ ht, locates E hb hr' hin.outer hs, ho,
    plan_comp (ha.model window_χ i) h s] with h1 h2 ho e
  intro k f hf
  have hf' := hf.loc window_χBig i
  have H₂ := h2 i f _ hf' (hout.loc i f)
  have H₁ := h1 i (op b f) _ (H₂.bd ho (per_loc _ _ _) hf'.bd).has (hin.loc _ _)
  exact ⟨H₁.cont, fun L => by rw [Function.comp_apply, H₁.coeff, H₂.coeff, e _ (has_fc hf' L)]⟩

/-! ### The order drop -/

omit hin in
lemma draw_shift (φ : X d → ℝ) (i : ℤ) (a : Symb d) (x ξ : X d) (k : Z d) :
    draw φ i a (x + step k, ξ) = draw φ i a (x, ξ) :=
  per_roll _ x k

lemma model_product (i : ℤ) (a b : Symb d) :
    model χ i a * model mid i b - model χ i (a*b) =
      draw χ i (masked a * masked b - masked (a*b)) := by
  refine funext fun ⟨x, ξ⟩ => ?_
  obtain ⟨k, hk⟩ := (existsUnique_cube x).exists
  rw [Pi.sub_apply, Pi.mul_apply]
  unfold model
  simp only [← draw_shift _ _ _ x ξ k, draw_cube window_χ _ _ hk, draw_cube hin.outer _ _ hk]
  rw [Pi.sub_apply, Pi.mul_apply, smul_sub]
  by_cases h : χ (x + step k) = 0
  · simp only [h, zero_smul, zero_mul]
  rw [hin.one h, one_smul, smul_mul_assoc]

-- Multiplicativity failure from masking is smoothing.

omit hin in
lemma mask_product (ha : r.S m c a) (hb : r.S n c' b) (t : ℝ) :
    r.S t (c*c') (masked a * masked b - masked (a*b)) := by
  have h₁ := (ha.masked_sub (t-n)).mul hb.masked
  have h₂ := ha.mul (hb.masked_sub (t-m))
  rw [sub_add_cancel] at h₁
  rw [add_sub_cancel] at h₂
  refine ((h₁.add h₂).sub ((ha.mul hb).masked_sub t)).congr (.all fun z _ => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  ring

lemma model_drop (ha : r.S m c a) (hb : r.S n c' b) (i : ℋ ℤ) :
    r.plan.S (m+n-(r.ρ-r.δ)) (c*c')
      (PDO.comp 0 (model χ i a) (model mid i b) - model χ i (a*b)) := by
  have h := (ha.model window_χ i).compRem (hb.model hin.outer i) 0 1
  simp only [Nat.cast_one, one_mul] at h
  have e := (mask_product ha hb (m+n-(r.ρ-r.δ))).draw window_χ i
  refine (h.add e).congr (.all ?_)
  intro
  rw [← model_product hin, PDO.compRem_succ 0 0, PDO.compRem_zero]
  exact sub_add_sub_cancel ..

end

lemma ready_comp (hs : Ready d q s) (ht : Ready d p (s-q)) : Ready d (p+q) s := by
  rw [Ready, ← le_sub_iff_add_le', max_le_iff]
  unfold Ready at hs ht
  constructor
  · linarith [le_max_left p 0]
  · linarith [le_max_right q 0]

variable {cp cq : ℋ ℝ}

variable (E) in
lemma modeled_comp (ha : r.S m c a) (hb : r.S n c' b)
    (hr : Ev (realSym a)) (hr' : Ev (realSym b))
    (hp : r.S p cp a) (hq : r.S q cq b) (hs : Ready d q s) (ht : Ready d p (s-q)) :
    Modeled r s (m+n-(r.ρ-r.δ)) (c*c') (op (E := E) a ∘ op b - op (a*b)) := by
  have hr₂ := (hr.and hr').mono (fun h => realSym.mul h.1 h.2)
  obtain ⟨mid, hin, hout⟩ := fits_mid (d := d)
  exact ⟨(fun i => PDO.comp 0 (model χ i a) (model mid i b) - model χ i (a*b)),
    model_drop hin ha hb, Ev.forall_iff.mpr fun i =>
      local_sub ((ha.model window_χ i).comp (hb.model hin.outer i) 0)
        ((ha.mul hb).model window_χ i)
        (local_comp E hin hout hp hq hr hr' hs ht i)
        ((op_local E (hp.mul hq) hr₂ (ready_comp hs ht)).mono fun h => h i)⟩

-- end internal

/-- Localization of the composition remainder. -/
public lemma Regime.S.loc_rem (ha : r.S m c a) (hb : r.S n c' b)
    (hr : Ev (realSym a)) (hr' : Ev (realSym b))
    (hs : Ready d n s) (ht : Ready d m (s-n)) (i : ℋ ℤ) :
    ∃ p : ℋ (Symb d),
      r.plan.S (m+n-(r.ρ-r.δ)) (c*c') p ∧
      Ev (∀ (k : ℕ) (f : X d → E) (L : E →L[ℝ] ℂ), Has k s f →
        fc (L ∘ DSS.loc χ i (op a (op b f) - op (a*b) f)) =
          PDO.op 0 p (fc (L ∘ DSS.loc χBig i f))) := /-impl-/ by
  obtain ⟨_, hp, h⟩ := modeled_comp E ha hb hr hr' ha hb hs ht
  exact ⟨_, hp i, h.mono fun h k f L hf => (h i k f hf).coeff L⟩

/-! ### Estimates from models -/

-- begin internal

section
omit [FiniteDimensional ℝ E]

-- Like PassCost below, but not requiring T to preserve periodicity.

structure BoundMap (s t u : ℝ) (T : (X d → E) → X d → E) (C : ℝ) : Prop where
  bd {k} {f : X d → E} {B} : Has k s f → Bd k t f B → Per k (T f) → Bd k u (T f) (C * B)
  ub {k} {f : X d → E} {B} : Has k s f → Ub t f B → Ub u (T f) (C * B)

lemma Modeled.estimate (h : Modeled r s m c T) (t : ℝ) :
    ∃ C : ℋ ℝ, r.g.Dom C c ∧ Ev (BoundMap s t (t-m) T C) := by
  obtain ⟨P, _, hp⟩ := (window_χBig (d := d)).stripNorm_bound E t
  obtain ⟨Q, _, hq⟩ := (window_χBig (d := d)).loc_ub E t
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨K, hK, H⟩ := Gauge.Op.uniform (f := fun i => PDO.op 0 (a i)) (b := fun _ => c)
    (fun i => plan_bd (ha i) t)
  refine ⟨max P Q * (K * |c|), Gauge.Dom.const_mul ?_ _, ?_⟩
  · simpa only [one_mul] using hK.mul_real (Gauge.Dom.refl (a := c)).abs_left
  evt [h, H]
  have hD := mul_nonneg (zero_le_one.trans H.1) (abs_nonneg c)
  rw [mul_comm (max P Q)]
  constructor
  · intro k f B hf ht hper
    have hb (i) := (h i k f hf).bd (H.2 i) (per_loc _ _ _) (ht.has.loc window_χBig i).bd
    apply (bd_of_loc hper hb).mono
    rw [periodNorm_mul, abs_of_nonneg hD, mul_assoc _ (max P Q)]
    exact mul_le_mul_of_nonneg_left ((hp ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left P Q) ht.nonneg)) hD
  · intro k f B hf ht i
    rw [mul_assoc]
    exact (h i k f hf).bd (H.2 i) (per_loc _ _ _) ((hq ht i).mono
      (mul_le_mul_of_nonneg_right (le_max_right P Q) ht.nonneg))

lemma Modeled.bound (h : Modeled r s m c T) {k : ℋ ℕ} {f : ℋ (X d → E)}
    (hf : Ev (Has k s f)) (ht : Ev (Has k t f)) (hp : Ev (Per k (T f))) :
    Ev (Has k (t-m) (T f)) ∧
    r.g.Dom (hnorm k (t-m) (T f)) (c * hnorm k t f) := by
  obtain ⟨C, hc, H⟩ := h.estimate t
  have hb : Ev (Bd k (t-m) (T f) (C * hnorm k t f)) := by
    evt [H, hf, ht, hp]
    exact H.bd hf ht.bd hp
  refine ⟨hb.mono fun h => h.has, (hc.mul_right _).mono_left (hb.mono fun h => ?_)⟩
  rw [Real.norm_of_nonneg (hnorm_nonneg _ _ _)]
  exact h.le.trans (le_abs_self _)

end

-- end internal

variable {k : ℋ ℕ} {f : ℋ (X d → E)}

/-- Sobolev bound. Allows using a second symbol estimate of different order (and amplitude)
for the purposes of absolute convergence. -/
public lemma Regime.S.bound_of (ha : r.S m c a) (hre : Ev (realSym a)) (he : Ev (echoSym k a))
    {p : ℝ} {c' : ℋ ℝ} (ha' : r.S p c' a)
    (hs : Ready d p s) (hf : Ev (Has k s f)) (ht : Ev (Has k t f)) :
    Ev (Has k (t - m) (op a f)) ∧
    r.g.Dom (hnorm k (t - m) (op a f)) (c * hnorm k t f) := /-impl-/
  (op_model E ha hre ha' hs).bound hf ht ((hf.and he).mono fun h => h.1.per.op h.2)

public lemma Regime.S.bound (ha : r.S m c a) (hre : Ev (realSym a)) (he : Ev (echoSym k a))
    (hs : Ready d m s) (hf : Ev (Has k s f)) (ht : Ev (Has k t f)) :
    Ev (Has k (t - m) (op a f)) ∧
    r.g.Dom (hnorm k (t - m) (op a f)) (c * hnorm k t f) := /-impl-/
  ha.bound_of hre he ha hs hf ht

/-- Order drop in composition. Like `bound_of`, can use independent orders p,q
for convergence. -/
public lemma Regime.S.comp_bound {n : ℝ} {d' : ℋ ℝ} {b : ℋ (Symb d)}
    (ha : r.S m c a) (hb : r.S n d' b)
    (hre : Ev (realSym a)) (hre' : Ev (realSym b))
    (he : Ev (echoSym k a)) (he' : Ev (echoSym k b))
    {p q : ℝ} {cp cq : ℋ ℝ} (hp : r.S p cp a) (hq : r.S q cq b)
    (hs : Ready d q s) (hs' : Ready d p (s-q))
    (hf : Ev (Has k s f)) (ht : Ev (Has k t f)) :
    let u := t - (m + n - (r.ρ - r.δ))
    Ev (Has k u (op a (op b f) - op (a*b) f)) ∧
    r.g.Dom (hnorm k u (op a (op b f) - op (a*b) f)) (c * d' * hnorm k t f) := /-impl-/ by
  refine (modeled_comp E ha hb hre hre' hp hq hs hs').bound hf ht ?_
  evt [he, he', hf]
  exact fun x => congrArg₂ (· - ·) ((hf.per.op he').op he x) (hf.per.op (he.mul he') x)

end

/-! ### Pass estimates -/

/-- Cost bound for T from order t to order u, on order-s inputs;
both the global estimate and the uniform one. -/
public structure PassCost (s t u : ℝ) (T : (X d → E) → X d → E) (C : ℝ) : Prop where
  bd {k} {f : X d → E} {B} : Has k s f → Bd k t f B → Bd k u (T f) (C * B)
  ub {k} {f : X d → E} {B} : Has k s f → Ub t f B → Ub u (T f) (C * B)

-- begin internal

omit [FiniteDimensional ℝ E] in
lemma PassCost.congr {T U : (X d → E) → X d → E} {C u : ℝ}
    (h : PassCost s t u T C) (e : ∀ k f, Has k s f → ∀ x, x ≠ 0 → T f x = U f x) :
    PassCost s t u U C where
  bd hs ht := (h.bd hs ht).congr (e _ _ hs)
  ub hs ht := (h.ub hs ht).congr (e _ _ hs)

variable (E) in
lemma op_pass (hs : Ready d 0 s) (t u : ℝ) {C N : ℋ ℝ}
    (hC : ¬ordinary.Dom C 1) (hN : Ev (1 ≤ N))
    (hr : Ev (realSym a)) (he : Ev (∀ k, echoSym k a))
    (hz : (standard ordinary).S 0 (N ^ (-(0:ℝ))) a)
    (ha : (standard ordinary).S (t-u) (N ^ (-(t-u))) a) :
    Ev (PassCost s t u (op (E := E) a) (|C| * N ^ (u-t))) := by
  obtain ⟨D, hd, h⟩ := (op_model E ha hr hz hs).estimate t
  rw [sub_sub_cancel] at h
  evt [h, hd.factor_big hC, hN, he] with h hD hN he
  rw [neg_sub, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hN) _)] at hD
  have hD := (le_abs_self D).trans hD
  exact ⟨fun h1 h2 => (h.bd h1 h2 (h1.per.op (he _))).mono
      (mul_le_mul_of_nonneg_right hD h2.nonneg),
    fun h1 h2 => (h.ub h1 h2).mono (mul_le_mul_of_nonneg_right hD h2.nonneg)⟩

lemma high_eq (hs : Ready d 0 s) (N : ℝ) (hN : 1 ≤ N) (k : ℕ) (f : X d → E) (hf : Has k s f)
    (x : X d) (hx : x ≠ 0) :
    op (1-lowSym N) f x = (f-low N f) x := by
  have h : Temper 0 1 (1 : Symb d) :=
    ⟨fun _ _ => continuousAt_const, fun _ _ => by simp⟩
  rw [h.sub_op (low_temp N hN) hs hf, Pi.sub_apply, op_id hs hf hx]
  rfl

-- end internal

variable (E)

/-- Low-, high- and band-pass estimates, uniform in period, frequency
and inputs (only asking for `s` regularity to define the integrals). -/
public lemma uniform_pass (hs : Ready d 0 s) (t u : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      (t ≤ u → ∀ N : ℝ, 1 ≤ N → PassCost s t u (low (d := d) (E := E) N) (C * N ^ (u-t))) ∧
      (u ≤ t → ∀ N : ℝ, 1 ≤ N →
        PassCost s t u (fun f : X d → E => f-low N f) (C * N ^ (u-t))) ∧
      ∀ j : ℕ, PassCost s t u (dy (d := d) (E := E) j) (C * level j ^ (u-t)) := /-impl-/ by
  let R := standard ordinary
  obtain ⟨C, hC, hpos⟩ := Gauge.Dom.exists_big ordinary
  refine Ev.const_iff.mp (Ev.exists_iff.mpr ⟨|C|, ?_⟩)
  refine (hpos.mono fun h => (zero_lt_one.trans_le h).trans_le (le_abs_self _)).and
    (Ev.and ?_ (Ev.and ?_ ?_))
  · exact Ev.imp_iff.mpr fun h => Ev.forall_imp.mpr fun N hN =>
      op_pass E hs t u hC hN (.all (low_real N)) (.all fun k => low_echo k N)
        (R.low hN le_rfl) (R.low hN (sub_nonpos.mpr (Ev.const_iff.mp h)))
  · refine Ev.imp_iff.mpr fun h => Ev.forall_imp.mpr fun N hN => ?_
    have hr : Ev (realSym (1-lowSym N : Symb d)) :=
      .all (realSym.sub (fun _ _ _ => by simp) (low_real _))
    have hp := op_pass E hs t u hC hN hr (.all fun _ _ _ => rfl)
      (R.high hN le_rfl) (R.high hN (sub_nonneg.mpr (Ev.const_iff.mp h)))
    exact (hp.and hN).mono fun hh => hh.1.congr (high_eq hs N hh.2)
  · exact Ev.forall_iff.mpr fun j =>
      op_pass E hs t u hC (.all (level_one j)) (.all (dy_real j)) (.all fun k => dy_echo k j)
        (R.dy j 0) (R.dy j _)

variable {E} {k : ℕ} {f : X d → E}

public lemma Has.low (hf : Has k s f) (hs : Ready d 0 s) {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    Has k t (DSS.low p f) := /-impl-/ by
  obtain ⟨_, _, h, _⟩ := uniform_pass E hs s (max s t)
  exact ((h (le_max_left _ _) p hp).bd hf hf.bd).has.lower (le_max_right _ _)

public lemma Has.dy (hf : Has k s f) (hs : Ready d 0 s) (j : ℕ) (t : ℝ) :
    Has k t (DSS.dy j f) := /-impl-/ by
  obtain ⟨_, _, _, _, h⟩ := uniform_pass E hs s t
  exact ((h j).bd hf hf.bd).has

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS
