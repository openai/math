module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.FreezeDef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.MomentAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Thin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Chirps on a segment (Rf9.1)

For freezing the measurement row on a short spacetime segment,
we will use Fourier multipliers. In a single mode each row entry
is a pure exponential along the segment (possibly with decay).
Averaging such rows gives a saving in the ℓ² norm, thanks to
dispersion; likewise for their tensor products. This supplies the
geometric/oscillatory part of Rf9.1; `Chirp` and its consequences
can be used independently of the freezing argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Short

set_option autoImplicit false

noncomputable section
open scoped Ultra.Grow

section
open scoped Extensions.Matrix

open Ultra Micro Thin MeasureTheory Filter
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N
local notation "K" => Λ 3
local notation "P" => V 3
local notation "J" => Set.Icc (0 : ℝ) 1

variable [Freq] {I : Type}

@[expose] public section

def mean {D : Type} (a : ℝ → Arr D) : Arr D :=
  fun k => ∫ t in (0 : ℝ)..1, a t k

def rate (n T : ℝ) (f : P → ℂ) (k : K) : ℂ :=
  conj (Complex.I * T * f (n⁻¹ • freq k))

structure Bell (g : Hy (ℝ → ℂ)) (w : Hy ℂ) : Prop where
  deriv : Ev (∀ t, HasDerivAt g (w * g t) t)
  size (t : Hy ℝ) : Ev (t ∈ J) → ‖g t‖ ≲ₛ 1

/-- A pure exponential per entry, bounded on the segment, with
a dispersive slope times a large parameter. Frequencies are near
the main frequency up to subpower. -/
structure Chirp (T : Hy ℝ) (f : Hy (P → ℂ)) (a : Hy (ℝ → FSeq 3 I)) : Prop where
  long : 1 ≺ₛ T
  disp : Dispersive f
  bell (j : Hy (Port I)) : Bell (fun t => a t j) (rate N T f j.1)
  band (j : Hy (Port I)) : Ev (∃ t, a t j ≠ 0) → ‖freq j.1‖ ≐ₛ N

end

variable {g g' : Hy (ℝ → ℂ)} {w w' : Hy ℂ}

omit [Freq] in
public theorem unit_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [hr : GRel R b]
    {g : Hy (ℝ → E)} {A : Hy ℝ}
    (h : ∀ t : Hy ℝ, Ev (t ∈ J) → R ‖g t‖ A) :
    R ‖∫ t in (0 : ℝ)..1, g t‖ A := by
  have s : volume.real (Set.Ioc (0 : ℝ) 1) ≲[b] 1 := by ugrow []
  simpa only [intervalIntegral.integral_of_le zero_le_one, mul_one] using
    setIntegral_bound (.of_forall measure_Ioc_lt_top) s
      (fun t ht => h t (ht.mono fun ht => Set.Ioc_subset_Icc_self ht))

lemma Bell.mul (h : Bell g w) (h' : Bell g' w') :
    Bell (fun t => g t * g' t) (w + w') := by
  refine ⟨?_, fun t ht => by vgrow [h.size t ht, h'.size t ht]⟩
  filter_upwards [h.deriv, h'.deriv] with _ h h'
  intro t
  rw [show (w+w') * (g t * g' t) = w * g t * g' t + g t * (w'*g' t) by ring]
  exact (h t).mul (h' t)

lemma Bell.one : Bell (fun _ => 1) 0 :=
  ⟨.of_forall (by intro _ t; rw [zero_mul]; exact hasDerivAt_const ..), fun _ _ => by vgrow []⟩

lemma Bell.cost (h : Bell g w) :
    ‖∫ t in (0 : ℝ)..1, g t‖ ≲ₛ 1 ∧
      ‖w * ∫ t in (0 : ℝ)..1, g t‖ ≲ₛ 1 := by
  refine ⟨unit_bound h.size, ?_⟩
  have e : Ev (w * (∫ t in (0 : ℝ)..1, g t) = g 1 - g 0) := by
    filter_upwards [h.deriv] with _ hd
    have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((continuous_const.mul hc).intervalIntegrable ..)
  vgrow [e, h.size 0 (.of_forall ⟨le_rfl, zero_le_one⟩),
    h.size 1 (.of_forall ⟨zero_le_one, le_rfl⟩)]

lemma pace : Ev (0 < N) ∧ 1 ≺ₛ N := ⟨Freq.huge.pos, Freq.large⟩

lemma sum_components [Fintype I] {R : Hy ℝ → Hy ℝ → Prop} [hr : GRel R subpow]
    {A : Hy ℝ} {u : Hy (Port I → ℝ)}
    (h : ∀ i, R (∑' k, u (k, i)) A) :
    R (∑' j, u j) A := by
  by_cases hs : Ev (Summable u)
  · have e : Ev (∑' j, u j = ∑ i, ∑' k, u (k,i)) := by
      filter_upwards [hs] with _ hs
      exact ((Equiv.prodComm I K).tsum_eq u).symm.trans
        (hs.prod_symm.tsum_prod.trans (tsum_fintype _))
    exact GRel.pre (by vgrow []) (add_all e fun i => GRel.abs (h i))
  · exact GRel.pre (show _ ≲ₛ 0 by
      vgrow [(ev_not.mpr hs).mono fun h => tsum_eq_zero_of_not_summable h]) GRel.zero

lemma sum_entries [Fintype I] {R : Hy ℝ → Hy ℝ → Prop} [hr : GRel R subpow]
    {A : Hy ℝ} {u : Hy (Port I → ℝ)}
    (h : ∀ j : Hy (Port I), R (u j) A)
    (hs : ∀ j : Hy (Port I), Ev (u j ≠ 0) → ‖freq j.1‖ ≲ₛ N) :
    R (∑' j, u j) (N^3 * A) := by
  refine sum_components fun i => ?_
  exact GRel.pre (by vgrow [])
    (lattice_bound (u := fun k => u (k,i)) (fun k => hs (k,i)) (fun k => GRel.abs (h (k,i))))

variable {f f' : Hy (P → ℂ)} {T T' : Hy ℝ}
variable {a a' : Hy (ℝ → FSeq 3 I)}

def mix (g : ℝ → ℂ) (a : ℝ → FSeq 3 I) (j : Port I) :=
  ‖∫ t in (0 : ℝ)..1, g t * a t j‖ ^ 2

def pivot (w : ℂ) (T : ℝ) := -conj w / (Complex.I * T)

lemma Chirp.mix_small [Fintype I] (h : Chirp T f a) (hg : Bell g w) :
    ∑' j, mix g a j ≺ₛ N^3 := by
  suffices ∑' j, mix g a j ≺₀[subpow] N^3 by vgrow [this, pace]
  refine sum_components fun i => ?_
  suffices hc : Concentrated f (pivot w T)
      (fun k => N⁻¹ • freq k) (fun k => mix g a (k,i)) by vgrow [hc.tsum h.disp]
  constructor
  · intro k
    have b := (hg.mul (h.bell (k,i))).cost.1
    unfold mix
    vgrow [b]
  · intro k hn
    have b : ‖freq k‖ ≐ₛ N := by
      refine h.band (k,i) ?_
      filter_upwards [hn] with _ hn
      by_contra! ht
      exact hn (by simp [mix, ht])
    have hp : Ev (0 < ‖N⁻¹ • freq k‖) := by vgrow [b, pace]
    exact ⟨hp.mono fun h => norm_pos_iff.mp h, by vgrow [b]⟩
  · intro k hk
    have b := (hg.mul (h.bell (k,i))).cost.2
    unfold mix at hk
    have hw : ‖w + rate N T f k‖ ≲ₛ 1 := by vgrow [hk, b]
    have ht : Ev ((T : ℂ) ≠ 0) :=
      (show Ev (T ≠ 0) by vgrow [h.long]).mono fun h => Complex.ofReal_ne_zero.mpr h
    have e : Ev (f (N⁻¹ • freq k) - pivot w T =
        conj (w + rate N T f k) / (Complex.I * T)) := by
      filter_upwards [ht] with _ ht
      rw [pivot, rate, map_add, starRingEnd_self_apply]
      field_simp
      ring
    vgrow [e, hw, h.long, Ev.of_forall Complex.norm_I]

omit [Freq] in
lemma energy {x : Arr I} (hx : FinSupp x) :
    HasSum (fun j => ‖x j‖ ^ 2) (wnorm 1 x ^ 2) := by
  simpa only [Wt.one_apply, one_mul] using (hx.fits 1).energy

variable [Fintype I]

public theorem Chirp.peak (h : Chirp T f a) {t : Hy ℝ} (ht : Ev (t ∈ J))
    (hs : Ev (FinSupp (a t))) :
    wnorm 1 (a t) ≲ₛ bern N := by
  have b : ∑' j, ‖a t j‖ ^ 2 ≲ₛ N^3 * 1 := by
    refine sum_entries (fun j => by vgrow [(h.bell j).size t ht])
      (fun j hj => (h.band j ?_).1)
    filter_upwards [hj] with _ hj
    exact ⟨t, fun h => hj (by simp [h])⟩
  unfold bern
  vgrow [b, hs.mono (fun h => (energy h).tsum_eq), pace]

/-! ## Slopes from the system -/

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

local notation "Z" => V 4

def lin (v : Z) (w : P) : P →ₗ[ℝ] ℝ where
  toFun x := sp v ⬝ᵥ x + v 0 * (w ⬝ᵥ x)
  map_add' x y := by rw [dotProduct_add, dotProduct_add]; ring
  map_smul' r x := by
    simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring

def form (m : M) : P →ₗ[ℝ] P →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => x ⬝ᵥ m *ᵥ y)
    (by intros; rw [add_dotProduct]) (by intros; rw [smul_dotProduct])
    (by intros; rw [Matrix.mulVec_add, dotProduct_add])
    (by intros; rw [Matrix.mulVec_smul, dotProduct_smul])

variable {v : Hy Z}

lemma graph (hv : ‖v‖ ≐ₛ 1)
    {w : Hy P} (hw : ‖w‖ ≲ₛ 1) {m : Hy M} (hm : ‖m‖ ≲ₛ 1)
    (he : ∀ x : Hy P, ‖x‖ ≲ₛ Real.sqrt (form m x x))
    {c : Hy ℂ} (hc : ‖c‖ ≐ₛ v 0)
    (eqn : Ev (∀ x, x ≠ 0 → f x = lin v w x + c * Real.sqrt (form m x x))) :
    Dispersive f := by
  refine ⟨lin v w, form m, c, eqn, ?_, ?_, form_bound hm, ?_, by vgrow [hc, hv], ?_⟩
  · refine ev_forall.mpr fun x => ?_
    by_cases hx : Ev (x = 0)
    · exact hx.mono fun hx => by simp [hx]
    · vgrow [(show Ev (x ≠ 0) from ev_not.mpr hx), he x]
  · intro x
    have h : Ev (‖sp v‖ ≤ ‖v‖) :=
      .of_forall ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        norm_le_pi_norm v i.succ)
    change sp v ⬝ᵥ x + v 0 * (w ⬝ᵥ x) ≲ₛ _
    vgrow [hv, hw, h, dot (sp v) x, dot w x]
  · intro x
    vgrow [he x]
  · refine significant hv.2 hc.2 fun x => ?_
    change sp v ⬝ᵥ x + v 0 * (w ⬝ᵥ x) - _ ≲ₛ _
    simp only [add_sub_cancel_left]
    vgrow [dot w x, hw, hc]

omit [Freq] in
lemma eucl_form (x : P) : eucl x = Real.sqrt (form 1 x x) := by
  change _ = Real.sqrt (x ⬝ᵥ (1 : M) *ᵥ x)
  simp only [Matrix.one_mulVec, eucl, sq, dotProduct]

variable {X : Indices} {s : Hy (Sys I X)}

/-- The complex slope functional, before multiplying by `i`. -/
@[expose] public def slope (s : Sys I X) (t : ℝ) (y : P) (j : X.Cluster) (v : Z)
    (x : P) : ℂ :=
  (sp v ⬝ᵥ x : ℝ) - Complex.I * v 0 * s.eig j t (y,x)

omit [Freq] in
public theorem quadraticLength (hs : Good s) : QuadraticLength s :=
  ⟨fun _ => 1, fun _ => by vgrow [],
    hs.length.mono fun e _ _ => (e _).trans (eucl_form _)⟩

public theorem slope_thin [Later] (hs : Modes s) (hlen : QuadraticLength s)
    (t : Hy ℝ) (y : Hy P) (j : X.Cluster) (hv : ‖v‖ ≐ₛ 1) :
    Dispersive (slope s t y j v) := by
  cases j with
  | inl i =>
    obtain ⟨w, m, h⟩ := hs.dispersion
    refine graph hv ((h.shift.jet (t,y)).val.mono sharp_le)
      ((h.form.jet (t,y)).val.mono sharp_le)
      (fun x => (h.elliptic t y x).mono sharp_le) (c := (v 0 : ℂ) * phaseSign i) ?_ ?_
    · cases i <;> simp only [phaseSign, Bool.false_eq_true, ↓reduceIte] <;> vgrow []
    · filter_upwards [h.phase] with _ h
      intro x hx
      change (sp v ⬝ᵥ x : ℝ) - Complex.I * v 0 * (Complex.I * s.phase i t 0 (y,x)) =
        (sp v ⬝ᵥ x + v 0 * (w t y ⬝ᵥ x) : ℝ) +
          (v 0 : ℂ) * phaseSign i * Real.sqrt (x ⬝ᵥ m t y *ᵥ x)
      rw [show ∀ c r : ℂ, Complex.I * c * (Complex.I * r) = -(c * r) by
        intro c r; linear_combination c * r * Complex.I_sq, h i t y x hx]
      push_cast
      ring
  | inr i =>
    obtain ⟨g, hg, he⟩ := hlen
    refine graph hv (w := 0) (m := g y) (c := Complex.I * v 0 * s.rate i)
      (by vgrow []) ((hg y).mono sharp_le) ?_ ?_ ?_
    · intro x
      have e : Ev (s.length (y,x) = Real.sqrt (form (g y) x x)) :=
        he.mono fun h => h y x
      vgrow [Ev.of_forall (norm_le_eucl x), (hs.length.elliptic (y,x)).mono sharp_le, e]
    · vgrow [Ev.of_forall Complex.norm_I, (hs.rate i).2.1.mono sharp_le, (hs.rate i).2.2.mono sharp_le]
    · filter_upwards [he] with _ e x _
      change (sp v ⬝ᵥ x : ℝ) - Complex.I * v 0 * (-(s.rate i : ℂ) * s.length (y,x)) =
        (sp v ⬝ᵥ x + v 0 * (0 ⬝ᵥ x) : ℝ) +
          Complex.I * v 0 * s.rate i * Real.sqrt (x ⬝ᵥ (g y *ᵥ x))
      rw [e, zero_dotProduct, mul_zero, add_zero]
      ring

omit [Freq] [Fintype I] in
public theorem rate_eq (s : Sys I X) (t : ℝ) (y : P) (j : X.Cluster)
    {n : ℝ} (hn : n ≠ 0) {v : Z} (hv : v ≠ 0) (k : K)
    (he : s.eig j t (y,n⁻¹ • freq k) = n⁻¹ • s.eig j t (y,freq k)) :
    rate n (n * ‖v‖) (slope s t y j (‖v‖⁻¹ • v)) k =
      conj (Complex.I * (sp v ⬝ᵥ freq k : ℝ) + v 0 * s.eig j t (y,freq k)) := by
  rw [rate, slope, he, show sp (‖v‖⁻¹ • v) = ‖v‖⁻¹ • sp v from rfl, Pi.smul_apply,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Complex.real_smul]
  congr 1
  push_cast
  have hr : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  have hN : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  field_simp
  linear_combination -(v 0 : ℂ) * s.eig j t (y,freq k) * Complex.I_sq

/-! ## Finite superpositions -/

end

open Ultra Micro MeasureTheory Filter
open scoped ComplexConjugate

section Clip

variable {I L : Type} {a b : ℝ → Arr I}

public structure Clip (a : ℝ → Arr I) : Prop where
  cont (i : I) : Continuous fun t => a t i
  finite : ∃ s : Finset I, ∀ t, Supported s (a t)

lemma Clip.add (ha : Clip a) (hb : Clip b) : Clip (a+b) := by
  classical
  obtain ⟨s, hs⟩ := ha.finite
  obtain ⟨r, hr⟩ := hb.finite
  refine ⟨fun i => (ha.cont i).add (hb.cont i), s ∪ r, fun t i h => ?_⟩
  change i ∉ s ∪ r at h
  simp only [Finset.mem_union, not_or] at h
  simp only [Pi.add_apply, hs t i h.1, hr t i h.2, add_zero]

lemma Clip.zero : Clip (0 : ℝ → Arr I) :=
  ⟨fun _ => continuous_const, ∅, fun _ _ _ => rfl⟩

lemma outer_supp {s : Finset I} {r : Finset L} {x : Arr I} {y : Arr L}
    (hs : Supported s x) (hr : Supported r y) :
    Supported (s ×ˢ r : Finset (I × L)) (outer x y) := by
  intro i h
  rw [outer_apply, mul_eq_zero]
  by_cases hi : i.1 ∈ s
  · exact .inr (hr _ fun hj => h (Finset.mem_product.mpr ⟨hi, hj⟩))
  · exact .inl (hs _ hi)

public lemma Clip.outer {d : ℝ → Arr L} (ha : Clip a) (hd : Clip d) :
    Clip (fun t => outer (a t) (d t)) := by
  obtain ⟨s, hs⟩ := ha.finite
  obtain ⟨r, hr⟩ := hd.finite
  exact ⟨fun _ => (ha.cont _).mul (hd.cont _), s ×ˢ r, fun t => outer_supp (hs t) (hr t)⟩

public lemma Clip.fin (ha : Clip a) (t : ℝ) : FinSupp (a t) :=
  let ⟨s, hs⟩ := ha.finite
  (hs t).finSupp s.finite_toSet

lemma mean_supp {s : Set I} (h : ∀ t, Supported s (a t)) : Supported s (mean a) :=
  fun i hi => by simp [mean, fun t => h t i hi]

public lemma Clip.mean_fin (ha : Clip a) : FinSupp (mean a) :=
  let ⟨s, hs⟩ := ha.finite
  (mean_supp hs).finSupp s.finite_toSet

lemma mean_add (ha : Clip a) (hb : Clip b) : mean (a+b) = mean a + mean b :=
  funext fun i => intervalIntegral.integral_add
    ((ha.cont i).intervalIntegrable ..) ((hb.cont i).intervalIntegrable ..)

lemma finite_pair {s : Finset I} {x : Arr I} (h : Supported s x) (y : Arr I) :
    pair x y = ∑ i ∈ s, conj (x i) * y i := by
  rw [pair]
  exact hsum_eq_sum _ (fun i hi => by simp [h i hi])

public lemma Clip.cont_pair (ha : Clip a) (x : Arr I) :
    Continuous fun t => pair (a t) x := by
  obtain ⟨s, hs⟩ := ha.finite
  simp only [finite_pair (hs _)]
  exact continuous_finsetSum _ fun i _ => (ha.cont i).star.mul continuous_const

public lemma Clip.pair_mean (ha : Clip a) (x : Arr I) :
    pair (mean a) x = ∫ t in (0 : ℝ)..1, pair (a t) x := by
  obtain ⟨s, hs⟩ := ha.finite
  simp only [finite_pair (hs _), finite_pair (mean_supp hs)]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [intervalIntegral.integral_mul_const, mean]
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_conj]
  · exact fun i _ => ((ha.cont i).star.mul continuous_const).intervalIntegrable ..

public lemma Clip.outer_pair {d : ℝ → Arr L} (ha : Clip a) (hd : Clip d)
    (x : Arr I) (y : Arr L) (t : ℝ) :
    pair (Micro.outer (a t) (d t)) (Micro.outer x y) = pair (a t) x * pair (d t) y := by
  obtain ⟨s, hs⟩ := ha.finite
  obtain ⟨r, hr⟩ := hd.finite
  rw [finite_pair (hs t), finite_pair (hr t), finite_pair (outer_supp (hs t) (hr t)),
    Finset.sum_product, Finset.sum_mul]
  simp only [Finset.mul_sum, outer_apply, map_mul]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

public lemma Clip.outerPow (ha : Clip a) (d : ℕ) : Clip (fun t => outerPow d (a t)) := by
  induction d with
  | zero => exact ha
  | succ d ih => exact ha.outer ih

lemma Clip.modulate (ha : Clip a) {g : ℝ → ℂ} (hg : Continuous g) :
    Clip (fun t => g t • a t) := by
  obtain ⟨s, hs⟩ := ha.finite
  exact ⟨fun i => hg.mul (ha.cont i), s, fun t i hi => by simp [hs t i hi]⟩

end Clip

local notation "N" => Freq.N
local notation "J" => Set.Icc (0 : ℝ) 1

variable [Freq] {I : Type}

/-- A finite superposition, with eventual finite support throughout.
We will apply this to frozen rows with one term per cluster. -/
public inductive Melody : Hy (ℝ → FSeq 3 I) → Prop
  | zero : Melody 0
  | add {a b c : Hy (ℝ → FSeq 3 I)} : Melody a → Melody b → Ev (c = a+b) → Melody c
  | chirp {a : Hy (ℝ → FSeq 3 I)} {T : Hy ℝ} {f : Hy (V 3 → ℂ)} :
    Ev (Clip a) → Chirp T f a → Melody a

variable {a b : Hy (ℝ → FSeq 3 I)}

public lemma Melody.clip (h : Melody a) : Ev (Clip a) := by
  change Melody (@a) at h
  induction h with
  | zero => exact .of_forall Clip.zero
  | chirp hc => exact hc
  | add _ _ e p q =>
    filter_upwards [e,p,q] with _ e p q using e.symm ▸ p.add q

public lemma Melody.congr (h : Melody a) (he : Ev (b = a)) : Melody b :=
  .add h .zero (by simpa using he)

public lemma Melody.sum {L : Type} (s : Finset L) {u : Hy (L → ℝ → FSeq 3 I)}
    (h : ∀ i, Melody (u i)) : Melody (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih => exact .add (h i) ih (.of_forall (Finset.sum_insert hi))

variable [Fintype I]

public lemma Melody.peak (h : Melody a) {t : Hy ℝ} (ht : Ev (t ∈ J)) :
    OBall subpow 1 (a t) (bern N) := by
  change Melody (@a) at h
  induction h with
  | zero => exact RBall.zero
  | add _ _ e p q => exact (RBall.add p q).congr (e.mono fun e => congrFun e.symm t)
  | chirp hc h =>
    have hs := hc.mono fun h => h.fin t
    exact RBall.iff.mpr ⟨hs.mono (fun h => h.fits 1), h.peak ht hs⟩

/-! ## Tensor powers

Keep the averaging gain after taking tensor products by allowing a
modulation in the inductive hypothesis.
-/

variable {w : Hy ℂ} {g : Hy (ℝ → ℂ)} {L : Type} {x y z : Hy (ℝ → Arr L)} {X : Hy ℝ}

lemma Bell.modulate (hg : Bell g w) (hx : Ev (Clip x)) :
    Ev (Clip (fun t => g t • x t)) := by
  filter_upwards [hx, hg.deriv] with _ hx h
  exact hx.modulate (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt)

def Gain (x : Hy (ℝ → Arr L)) (X : Hy ℝ) :=
  ∀ ⦃w : Hy ℂ⦄ ⦃g : Hy (ℝ → ℂ)⦄, Bell g w →
    RBall subpow.Little 1 (mean fun t => g t • x t) X

lemma Gain.unweighted (hx : Gain x X) :
    RBall subpow.Little 1 (mean x) X := by
  simpa only [one_smul] using hx Bell.one

lemma Gain.zero : Gain (0 : Hy (ℝ → Arr L)) X := by
  intro w g _
  refine RBall.zero.congr (.of_forall ?_)
  intro; funext i; simp [mean]

lemma Gain.add (hx : Gain x X) (hy : Gain y X)
    (cx : Ev (Clip x)) (cy : Ev (Clip y)) (e : Ev (z = x+y)) :
    Gain z X := by
  intro w g hg
  refine ((hx hg).add (hy hg)).congr ?_
  filter_upwards [hg.modulate cx, hg.modulate cy, e] with _ p q e
  rw [e, ← mean_add p q]
  simp only [Pi.add_apply, smul_add]
  rfl

lemma Melody.gain (h : Melody a) : Gain a (bern N) := by
  change Melody (@a) at h
  induction h with
  | zero => exact .zero
  | add h₁ h₂ e p q => exact p.add q h₁.clip h₂.clip e
  | @chirp a _ _ hc h =>
    intro w g hg
    let v : Hy (FSeq 3 I) := mean fun t => g t • a t
    have hs : Ev (FinSupp v) := (hg.modulate hc).mono Clip.mean_fin
    refine RBall.iff.mpr ⟨hs.mono (fun h => h.fits 1), .inr ?_⟩
    change wnorm 1 v ≺ₛ _
    have b : ∑' j, ‖v j‖ ^ 2 ≺ₛ N^3 := h.mix_small hg
    unfold bern
    vgrow [b, hs.mono (fun h => (energy h).tsum_eq), pace]

lemma Melody.tensor (h : Melody a) (cx : Ev (Clip x)) (hx : Gain x X) :
    Gain (fun t => outer (a t) (x t)) (bern N * X) := by
  change Melody (@a) at h
  induction h with
  | zero =>
    simp only [Pi.zero_apply, map_zero, LinearMap.zero_apply]
    exact .zero
  | add h₁ h₂ e p q =>
    refine p.add q ((h₁.clip.and cx).mono fun c => c.1.outer c.2)
      ((h₂.clip.and cx).mono fun c => c.1.outer c.2) ?_
    filter_upwards [e] with _ e
    rw [e]; funext t; simp
  | @chirp a _ _ hc h =>
    intro w g hg
    let v : Hy (Arr (Port I × L)) := mean fun t => g t • outer (a t) (x t)
    have hs : Ev (FinSupp v) :=
      (hg.modulate ((hc.and cx).mono fun c => c.1.outer c.2)).mono Clip.mean_fin
    let cost : Hy (Port I → ℝ) := fun j => ∑' k, ‖v (j,k)‖ ^ 2
    have e : Ev (wnorm 1 v ^ 2 = ∑' j, cost j) :=
      hs.mono fun h => (energy h).tsum_eq.symm.trans (energy h).summable.tsum_prod
    refine RBall.iff.mpr ⟨hs.mono (fun h => h.fits 1), ?_⟩
    suffices ∑' j, cost j ≺₀[subpow] N^3 * X^2 by
      change wnorm 1 v ≺₀[subpow] bern N * X
      unfold bern
      vgrow [e, this, pace]
    refine sum_entries ?_ ?_
    · intro j
      have bell := hg.mul (h.bell j)
      let y : Hy (Arr L) := mean fun t => (g t * a t j) • x t
      have sy : Ev (FinSupp y) := (bell.modulate cx).mono Clip.mean_fin
      have p : wnorm 1 y ≺₀[subpow] X := (RBall.iff.mp (hx bell)).2
      have e : Ev (cost j = wnorm 1 y ^ 2) := by
        filter_upwards [sy] with _ s
        rw [← (energy s).tsum_eq]
        simp only [cost, v, y, mean, Pi.smul_apply, outer_apply, smul_eq_mul, mul_assoc]
      vgrow [e,p]
    · intro j hj
      refine (h.band j ?_).1
      filter_upwards [hj] with _ hj
      by_contra! hn
      exact hj (by simp [cost, v, mean, outer_apply, hn])

lemma Melody.powerGain (h : Melody a) (d : ℕ) :
    Gain (fun t => outerPow d (a t)) (bern N ^ (d+1)) := by
  induction d with
  | zero => simp only [zero_add, pow_one]; exact h.gain
  | succ d ih =>
    simp only [pow_succ' _ (d+1)]
    exact h.tensor (h.clip.mono fun c => c.outerPow d) ih

public lemma Melody.one (h : Melody a) :
    RBall subpow.Little 1 (mean a) (bern N) :=
  h.gain.unweighted

public lemma Melody.two (h : Melody a) (h' : Melody b) :
    RBall subpow.Little 1 (mean fun t => outer (a t) (b t)) (N^3) :=
  (h.tensor h'.clip h'.gain).unweighted.trans (by unfold bern; vgrow [pace])

public lemma Melody.more (h : Melody a) (d : ℕ) :
    RBall subpow.Little 1 (mean fun t => outerPow d (a t)) (bern N ^ (d+1)) :=
  (h.powerGain d).unweighted

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Short
