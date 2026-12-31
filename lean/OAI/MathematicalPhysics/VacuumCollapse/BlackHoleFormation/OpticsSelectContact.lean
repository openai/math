module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Peak
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT

/-!
# Contact

We study a gap along an arc of amplitudes. Given a contact and transverse
monotonicity, it's a last contact threshold. If the angular maximum at contact
is nondegenerate, we get stability and quadratic control.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Stability of nondegenerate peaks
-/

section

namespace Peak

section Finite

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma invertible {A : E →L[ℝ] F} (hi : Function.Injective A)
    (h : Module.finrank ℝ E = Module.finrank ℝ F) : A.IsInvertible := by
  have hs : Function.Surjective A.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi
  exact ⟨(LinearEquiv.ofBijective _ ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩

lemma dual_rank : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E := by
  rw [← LinearMap.toContinuousLinearMap.finrank_eq]
  exact Module.finrank_linearMap_self ..

end Finite

variable {f : V 3 → ℝ} {n : V 3}

lemma param_unit (b : Bool) (q : V 2) : rad (sph.param b q) = 1 :=
  rad_eq_one.mpr (sph.param_unit b q)

/-- Positive scaling, shift, and off-sphere extension do not matter. -/
lemma transfer (hP : Peak f n) {g : V 3 → ℝ} {a b : ℝ} (ha : 0 < a)
    (e : ∀ x, rad x = 1 → g x = a * f x + b) : Peak g n where
  unit := hP.unit
  strict m hm ne := by
    rw [e m hm, e n hP.unit]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (hP.strict m hm ne) ha) b
  nondeg := by
    obtain ⟨i, q, eqn, inj⟩ := hP.nondeg
    have eg : g ∘ sph.param i = fun y => (a • (f ∘ sph.param i)) y + b :=
      funext fun y => e _ (param_unit i y)
    have eg' : fderiv ℝ (g ∘ sph.param i) = fderiv ℝ (a • (f ∘ sph.param i)) := by
      rw [eg]
      exact funext fun _ => fderiv_add_const _
    refine ⟨i, q, eqn, ?_⟩
    rw [eg', fderiv_const_smul_field]
    erw [fderiv_const_smul_field (f := fderiv ℝ (f ∘ sph.param i)) (𝕜 := ℝ) a]
    intro x y h
    exact inj (smul_right_injective _ ha.ne' h)

lemma isMaxOn (hP : Peak f n) : IsMaxOn f {x | rad x = 1} n := by
  refine isMaxOn_iff.mpr fun m hm => ?_
  by_cases e : m = n
  · exact e ▸ le_rfl
  exact (hP.strict m hm e).le

lemma crit {i : Bool} {q : V 2} (h : IsMaxOn f {x | rad x = 1} (sph.param i q)) :
    fderiv ℝ (f ∘ sph.param i) q = 0 :=
  IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y => isMaxOn_iff.mp h _ (param_unit i y))

variable {ι : Type*} {l : Filter ι} {g : ι → V 3 → ℝ}

/-- Strictness alone confines all maximizers. -/
lemma confine (hP : Peak f n) (h : TendsCOn 2 l g f {x | rad x = 1})
    {s : Set (V 3)} (hs : s ∈ 𝓝 n) :
    ∀ᶠ i in l, ∀ x ∈ {x | rad x = 1}, g i n ≤ g i x → x ∈ s := by
  refine (isCompact_rad_eq 1).eventually_all (fun x hx => ?_)
  by_cases e : x = n
  · subst x
    exact (tendsto_snd.eventually hs).mono fun _ hz _ => hz
  have tn := ((h _ hP.unit).tendsto_apply tendsto_const_nhds).comp
    (tendsto_fst (g := 𝓝 x))
  exact ((h x hx).tendsto.eventually_lt tn (hP.strict x hx e)).mono
    fun _ hz hz' => (hz.not_ge hz').elim

lemma proj_near (b : Bool) (q : V 2) :
    Tendsto (sph.proj b) (𝓝 (sph.param b q)) (𝓝 q) ∧
    (∀ᶠ x in 𝓝 (sph.param b q), rad x = 1 → sph.param b (sph.proj b x) = x) := by
  have hd : sph.denom b (sph.param b q) ≠ 0 := by
    rw [sph.denom_param]; exact (sph.factor_pos q).ne'
  constructor
  · simpa only [sph.proj_param] using (sph.contDiffAt_proj b 0 hd).continuousAt.tendsto
  · exact ((sph.contDiff_denom b 0).continuous.continuousAt.eventually_ne hd).mono
      fun _ hx hx' => sph.param_proj b (rad_eq_one.mp hx') hx

/-- An approximate critical point (exact criticality in the chart,
approaching the peak) realizes the perturbed peak. -/
lemma persist_critical {b : Bool} {q : V 2}
    (hP : Peak f (sph.param b q)) (hi : Function.Injective
      (fderiv ℝ (fderiv ℝ (f ∘ sph.param b)) q))
    (h : TendsCOn 2 l g f {x | rad x = 1})
    {v : ι → V 2} (tv : Tendsto v l (𝓝 q))
    (hc : ∀ᶠ i in l, fderiv ℝ (g i ∘ sph.param b) (v i) = 0) :
    ∀ᶠ i in l, Peak (g i) (sph.param b (v i)) := by
  have th : TendsCAt 2 l (fun i => g i ∘ sph.param b) (f ∘ sph.param b) q :=
    (sph.contDiff_param b 2).contDiffAt.tendsCAt.andThen (h _ hP.unit)
  have tg := th.fderiv_right (m := 1) le_rfl
  have inv := invertible hi dual_rank.symm
  obtain ⟨s, hs, hinj⟩ := tg.eventually_injOn le_rfl inv
  obtain ⟨proj, sect⟩ := proj_near b q
  have hconf := hP.confine h (sect.and (proj.eventually hs))
  have K := isCompact_rad_eq (n := 3) 1
  filter_upwards [hc, tv.eventually hs,
    (tendsto_id.prodMk tv).eventually (tg.eventually_invertible le_rfl inv),
    hinj, hconf, h.eventually_contDiffOn K le_rfl (by decide)]
    with i hc hv hinv inj conf cont
  have only x (hx : rad x = 1) (hmax : IsMaxOn (g i) {x | rad x = 1} x) :
      x = sph.param b (v i) := by
    obtain ⟨eq, xs⟩ := conf x hx (isMaxOn_iff.mp hmax _ hP.unit)
    rw [← eq hx] at hmax ⊢
    exact congrArg _ (inj xs hv ((crit hmax).trans hc.symm))
  refine ⟨param_unit _ _, ?_, b, _, rfl, hinv.injective⟩
  obtain ⟨x, hx, max⟩ := K.exists_isMaxOn ⟨_, hP.unit⟩ cont.continuousOn
  rw [only x hx max] at max
  intro y hy ne
  by_contra! le
  exact ne (only y hy (isMaxOn_iff.mpr fun _ hz => (isMaxOn_iff.mp max _ hz).trans le))

/-- The Morse maximum persists under C² perturbations. -/
lemma persist (hP : Peak f n) (h : TendsCOn 2 l g f {x | rad x = 1}) :
    ∃ m, Tendsto m l (𝓝 n) ∧ ∀ᶠ i in l, Peak (g i) (m i) := by
  obtain ⟨b, q, rfl, hi⟩ := hP.nondeg
  have th : TendsCAt 2 l (fun i => g i ∘ sph.param b) (f ∘ sph.param b) q :=
    (sph.contDiff_param b 2).contDiffAt.tendsCAt.andThen (h _ hP.unit)
  have tg := th.fderiv_right (m := 1) le_rfl
  obtain ⟨v, v₀, tv, _, hl, vr, _⟩ :=
    tg.exists_inverse le_rfl (invertible hi dual_rank.symm)
  have t := tv.tendsto_apply tendsto_const_nhds
  rw [hl.self_of_nhds] at t
  rw [crit hP.isMaxOn] at t vr
  exact ⟨_, (sph.contDiff_param b 1).continuous.continuousAt.tendsto.comp t,
    hP.persist_critical hi h t ((tendsto_id.prodMk tendsto_const_nhds).eventually vr)⟩

end Peak
end

/-!
## Quadratic bounds at a peak

To compare the value drops at two peaks with the same peak point, perturb
one function by a small negative multiple of the other and use persistence.
One of the two can be a model quadratic.
-/

section
namespace Peak

variable {f g : V 3 → ℝ} {n : V 3}

open SmoothBranching.sph

private lemma hess {p : V 2 → V 3} {x : V 2}
    (hp : ContDiff ℝ (2 : ℕ) p)
    (hi : ∀ v, fderiv ℝ p x v = 0 → v = 0) :
    Function.Injective (fderiv ℝ (fderiv ℝ
      (fun y => -(rad (p y - p x) ^ 2))) x) := by
  rw [injective_iff_map_eq_zero]
  let f y := -(rad (p y - p x) ^ 2)
  have hf : ContDiff ℝ (2 : ℕ) f :=
    (contDiff_sq_rad.comp (hp.sub contDiff_const)).neg
  have hc : ContDiffAt ℝ (2 : ℕ) (fun y => f (x + y)) 0 :=
    (hf.comp (contDiff_const.add contDiff_id)).contDiffAt
  intro v hv
  change fderiv ℝ (fderiv ℝ f) x v = 0 at hv
  have hm := ((hp.differentiable (by simp)) x).hasFDerivAt.lim v
    (tendsto_norm_atTop_atTop.comp tendsto_inv_nhdsGT_zero)
  have he : Taylor.piece 2 (fun y => f (x + y)) v = -(rad (fderiv ℝ p x v) ^ 2) := by
    apply Taylor.piece_eq_of_tendsto_scale hc
    simpa only [f, Function.comp_def, inv_inv, rad_smul, mul_pow, sq_abs,
      inv_pow, smul_eq_mul, mul_neg] using
      (((continuous_rad.tendsto _).comp hm).pow 2).neg
  rw [Taylor.piece_diagonal hc, iteratedFDeriv_comp_add_left, add_zero,
    iteratedFDeriv_two_apply, hv] at he
  apply hi
  simpa using he.symm

lemma quadratic (hn : rad n = 1) : Peak (fun x => -(rad (x - n) ^ 2)) n := by
  refine ⟨hn, fun x _ he => ?_, ?_⟩
  · simpa using pow_pos (rad_pos_iff.mpr (sub_ne_zero.mpr he)) 2
  · let p : Points 2 := ⟨_, rad_eq_one.mp hn⟩
    let i := side p
    let x := proj i n
    have hd : denom i n ≠ 0 := (zero_lt_one.trans_le (denom_side p)).ne'
    have he : param i x = n := param_proj _ p.property hd
    refine ⟨i, x, he, ?_⟩
    rw [← he]
    refine hess (contDiff_param _ _) (fun v hv => ?_)
    have he' : proj i ∘ param (n := 2) i = id := funext (proj_param _)
    have hs := fderiv_comp x
      (contDiffAt_proj i 1 (show denom i (param i x) ≠ 0 from he.symm ▸ hd)).differentiableAt_one
      ((contDiff_param i 1).differentiable one_ne_zero _)
    rw [he', fderiv_id] at hs
    simpa [hv] using DFunLike.congr_fun hs v

lemma dipole (hn : rad n = 1) : Peak (fun x => n ⬝ᵥ x) n := by
  refine (quadratic hn).transfer (a := 1 / 2) (b := 1) (by norm_num) fun x hx => ?_
  rw [rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    rad_eq_one.mp hx, rad_eq_one.mp hn, dotProduct_comm x n]
  ring

lemma compare (hp : Peak f n) (hf : ∀ x, rad x = 1 → ContDiffAt ℝ 2 f x)
    (hq : Peak g n) (hg : ∀ x, rad x = 1 → ContDiffAt ℝ 2 g x) :
    ∀ᶠ L in atTop, ∀ x, rad x = 1 → g n - g x ≤ L * (f n - f x) := by
  let k L x := f x - L⁻¹ * g x
  have t : TendsCOn 2 atTop k f {x | rad x = 1} := by
    intro x hx
    simpa only [zero_mul, sub_zero] using
      (hf x hx).tendsCAt.sub ((tendsCAt_const tendsto_inv_atTop_zero).mul (hg x hx).tendsCAt)
  obtain ⟨b, q, rfl, hi⟩ := hp.nondeg
  have pf := contDiff_param (n := 2) b 2
  have df := ((hf _ hp.unit).comp q pf.contDiffAt).differentiableAt (by decide)
  have dg := ((hg _ hp.unit).comp q pf.contDiffAt).differentiableAt (by decide)
  have crit' L : fderiv ℝ (k L ∘ param b) q = 0 := by
    refine (fderiv_sub df (dg.const_smul L⁻¹)).trans ?_
    rw [fderiv_const_smul_field, crit hp.isMaxOn, Pi.smul_apply, crit hq.isMaxOn, smul_zero, sub_self]
  filter_upwards [hp.persist_critical hi t tendsto_const_nhds (.of_forall crit'),
    eventually_gt_atTop 0] with L peak pos x hx
  apply (inv_mul_le_iff₀ pos).mp
  have v := isMaxOn_iff.mp peak.isMaxOn x hx
  dsimp only [k] at v
  linarith only [v]

lemma quad (hp : Peak f n) (hf : ∀ x, rad x = 1 → ContDiffAt ℝ 2 f x) :
    ∀ᶠ L in atTop, ∀ x, rad x = 1 →
      f n - f x ≤ L * rad (x - n) ^ 2 ∧ rad (x - n) ^ 2 ≤ L * (f n - f x) := by
  have q := quadratic hp.unit
  have cd : ContDiff ℝ 2 (fun x => -(rad (x - n) ^ 2)) :=
    (contDiff_sq_rad.comp (contDiff_id.sub contDiff_const)).neg
  filter_upwards [q.compare (fun _ _ => cd.contDiffAt) hp hf,
      hp.compare hf q (fun _ _ => cd.contDiffAt)] with L a b x hx
  simpa using And.intro (a x hx) (b x hx)

end Peak
end

/-!
## Contact on a single arc

An arc records the horizon-minus-edge gap and the address map along a single segment.
-/

section
namespace Optics.Select

abbrev spanB := Icc (-1 : ℝ) 1
abbrev innerB := Ioo (-1 : ℝ) 1
abbrev shell := {n : V 3 | rad n = 1}

lemma center_mem : 0 ∈ innerB := by constructor <;> norm_num

structure Arc where
  gap : ℝ → V 3 → ℝ
  addr : ℝ → V 3 → V 3

namespace Arc

variable (a : Arc)

open Function

abbrev band := spanB ×ˢ shell
lemma compact : IsCompact band := isCompact_Icc.prod (isCompact_rad_eq 1)

/-- Inward gap-crossing speed. -/
def speed (z : ℝ × V 3) := -(fderiv ℝ (uncurry a.gap) z (1, 0))

structure Descending : Prop where
  cd (z) : z ∈ band → ContDiffAt ℝ 1 (uncurry a.gap) z
  pos (z) : z ∈ band → 0 < a.speed z

structure Contact (b : ℝ) (n : V 3) : Prop where
  mem : b ∈ innerB
  touch : a.gap b n = 0
  peak : Peak (a.gap b) n
  smooth (x) : rad x = 1 → ContDiffAt ℝ 2 (a.gap b) x

def stop := Classical.epsilon (uncurry a.Contact)

def C := a.stop.1
def point := a.stop.2
def mark := a.addr a.C a.point

structure Good : Prop extends a.Descending, a.Contact a.C a.point

variable {a} {b c : ℝ} {n m : V 3}

lemma Descending.deriv (d : a.Descending) (hb : b ∈ spanB) (hn : n ∈ shell) :
    HasDerivAt (fun x => a.gap x n) (- a.speed (b, n)) b := by
  have diff := (d.cd (b, n) ⟨hb, hn⟩).differentiableAt one_ne_zero
  rw [speed, neg_neg]
  exact diff.hasFDerivAt.comp_hasDerivAt (f := fun x => (x, n)) b
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) b n).hasDerivAt

lemma Descending.slope (d : a.Descending) :
    ∃ m > 0, ∃ M > 0, ∀ b ∈ spanB, ∀ c ∈ spanB, b ≤ c → ∀ n, rad n = 1 →
      a.gap b n - a.gap c n ∈ Icc (m * (c - b)) (M * (c - b)) := by
  have cont : ContinuousOn a.speed band := fun z hz =>
    (((d.cd z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).neg.continuousWithinAt
  have ne : band.Nonempty := ⟨(0, sph.param true 0), Ioo_subset_Icc_self center_mem, Peak.param_unit true 0⟩
  obtain ⟨i, hi, lo⟩ := compact.exists_isMinOn ne cont
  obtain ⟨j, hj, up⟩ := compact.exists_isMaxOn ne cont
  refine ⟨_, d.pos i hi, _, d.pos j hj, fun b hb c hc le n hn => ?_⟩
  rcases le.eq_or_lt with rfl|lt
  · simp
  have sub : Icc b c ⊆ spanB := Icc_subset_Icc hb.1 hc.2
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope (fun x => - a.gap x n)
    (fun x => a.speed (x, n)) lt
    (fun _ hx => (d.deriv (sub hx) hn).continuousAt.neg.continuousWithinAt)
    (fun _ hx => by simpa only [neg_neg] using! (d.deriv (sub (Ioo_subset_Icc_self hx)) hn).neg)
  rw [neg_sub_neg, eq_div_iff (sub_ne_zero.mpr lt.ne')] at eq
  have v : (x, n) ∈ band := ⟨sub (Ioo_subset_Icc_self hx), hn⟩
  rw [← eq]
  exact ⟨mul_le_mul_of_nonneg_right (isMinOn_iff.mp lo _ v) (sub_nonneg.mpr lt.le),
    mul_le_mul_of_nonneg_right (isMaxOn_iff.mp up _ v) (sub_nonneg.mpr lt.le)⟩

lemma Descending.anti (d : a.Descending) (hb : b ∈ spanB) (hc : c ∈ spanB)
    (lt : b < c) (hn : rad n = 1) : a.gap c n < a.gap b n := by
  obtain ⟨_, pos, _, _, bd⟩ := d.slope
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos pos (sub_pos.mpr lt))
    (bd b hb c hc lt.le n hn).1)

namespace Contact

variable (h : a.Contact b n)
include h

lemma span : b ∈ spanB := Ioo_subset_Icc_self h.mem
lemma unit : rad n = 1 := h.peak.unit

variable (d : a.Descending)
include d

lemma before (hc : c ∈ spanB) (lt : c < b) : 0 < a.gap c n := by
  rw [← h.touch]
  exact d.anti hc h.span lt h.unit

lemma after (hc : c ∈ spanB) (le : b ≤ c) (hm : rad m = 1)
    (ne : b < c ∨ m ≠ n) : a.gap c m < 0 := by
  rw [← h.touch]
  rcases le.eq_or_lt with rfl|lt
  · exact h.peak.strict m hm (ne.resolve_left (lt_irrefl _))
  · exact lt_of_lt_of_le (d.anti h.span hc lt hm) (isMaxOn_iff.mp h.peak.isMaxOn m hm)

lemma realize : a.Good ∧ a.stop = (b, n) := by
  have q : a.Contact a.C a.point :=
    Classical.epsilon_spec (p := uncurry a.Contact) ⟨(b, n), h⟩
  refine ⟨⟨d, q⟩, ?_⟩
  rcases lt_or_ge a.C b with lt|le
  · exact ((q.after d h.span lt.le h.unit (.inl lt)).ne h.touch).elim
  have ne : ¬ (b < a.C ∨ a.point ≠ n) :=
    fun or => (h.after d q.span le q.unit or).ne q.touch
  push Not at ne
  exact Prod.ext (le_antisymm ne.1 le) ne.2

end Contact
end Arc
end Optics.Select
end

/-!
## Two-sided control including address distortion
-/

namespace Optics.Select

namespace Arc

/-- Small Lipschitz perturbation of the direction as address. -/
def Mild (a : Arc) : Prop :=
  ∃ k < (1:ℝ) / 2, ∀ z ∈ band, ∀ w ∈ band,
    dist (a.addr z.1 z.2 - z.2) (a.addr w.1 w.2 - w.2) ≤ k * dist z w

lemma Mild.effect {a : Arc} (h : a.Mild) {b c : ℝ} (hb : b ∈ spanB) (hc : c ∈ spanB)
    (le : c ≤ b) {x y} (hx : x ∈ shell) (hy : y ∈ shell) :
    |dist (a.addr b x) (a.addr c y) - dist x y| ≤ 1 / 2 * ((b - c) + dist x y) := by
  obtain ⟨k, lt, v⟩ := h
  have e := (v (b, x) ⟨hb, hx⟩ (c, y) ⟨hc, hy⟩).trans
    (mul_le_mul_of_nonneg_right lt.le dist_nonneg)
  dsimp only at e
  rw [Prod.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr le),
    dist_eq_norm, sub_sub_sub_comm] at e
  have m := max_le (le_add_of_nonneg_right (dist_nonneg (x := x) (y := y)))
    (le_add_of_nonneg_left (sub_nonneg.mpr le))
  nth_rw 1 [dist_eq_norm, dist_eq_norm]
  exact (abs_norm_sub_norm_le ..).trans (e.trans (mul_le_mul_of_nonneg_left m (by norm_num)))

lemma Mild.addr_inv {a : Arc} (h : a.Mild) (b) (hb : b ∈ spanB)
    (x) (hx : x ∈ shell) (y) (hy : y ∈ shell) :
    dist x y ≤ 2 * dist (a.addr b x) (a.addr b y) := by
  linarith only [(abs_le.mp (h.effect hb hb le_rfl hx hy)).1]

private lemma distort {e d r D : ℝ} (he : 0 ≤ e) (he2 : e ≤ 2)
    (hd : 0 ≤ d) (hD : 0 ≤ D)
    (lo : d ≤ r) (up : r ≤ 2 * d) (le : |D - d| ≤ 1 / 2 * (e + d)) :
    e + D ^ 2 ≤ 32 * (e + r ^ 2) ∧ e + r ^ 2 ≤ 32 * (e + D ^ 2) := by
  have aux (x y : ℝ) (hx : 0 ≤ x) (v : x ≤ 4 * y + 2 * e) :
      e + x ^ 2 ≤ 32 * (e + y ^ 2) := by
    linarith only [he, mul_le_mul_of_nonneg_right he2 he,
      pow_le_pow_left₀ hx v 2, sq_nonneg (4 * y - 2 * e)]
  exact ⟨aux _ _ hD (by linarith only [he, hd, lo, (abs_le.mp le).2]),
    aux _ _ (hd.trans lo) (by linarith only [up, (abs_le.mp le).1])⟩

lemma Good.bounds {a : Arc} (h : a.Good) (mild : a.Mild) :
    ∃ L > 0, ∀ b ∈ spanB, a.C ≤ b → ∀ n, rad n = 1 →
    let r := b - a.C + dist (a.addr b n) a.mark ^ 2
    (- a.gap b n) ≤ L * r ∧ r ≤ L * (- a.gap b n) := by
  obtain ⟨m, hm, M, hM, slope⟩ := h.slope
  obtain ⟨K, quad, km, kM⟩ := ((h.peak.quad h.smooth).and
    ((eventually_ge_atTop m⁻¹).and (eventually_ge_atTop M))).exists
  have hK := hM.trans_le kM
  refine ⟨K * 32, mul_pos hK (by norm_num), fun b hb le n hn => ?_⟩
  obtain ⟨s₁, s₂⟩ := slope _ h.span _ hb le n hn
  obtain ⟨q₁, q₂⟩ := quad n hn
  have up : rad (n - a.point) ≤ 2 * dist n a.point := by
    rw [dist_eq_norm]
    refine (rad_le _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Real.sqrt_le_iff.mpr (by norm_num)
  have nn := sub_nonneg.mpr le
  obtain ⟨d₁, d₂⟩ := distort nn (by linarith only [hb.2, h.span.1])
    dist_nonneg dist_nonneg (by rw [dist_eq_norm]; exact norm_le_rad _) up
    (mild.effect hb h.span le hn h.unit)
  have sum : a.gap a.C n - a.gap b n +
      (a.gap a.C a.point - a.gap a.C n) = -a.gap b n := by
    rw [h.touch]; abel
  constructor
  · rw [mul_assoc, ← sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left d₂ hK.le)
    rw [mul_add]
    exact add_le_add (s₂.trans (mul_le_mul_of_nonneg_right kM nn)) q₁
  · rw [mul_comm K, mul_assoc, ← sum]
    refine d₁.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [mul_add]
    exact add_le_add (((le_inv_mul_iff₀ hm).mpr s₁).trans
      (mul_le_mul_of_nonneg_right km ((mul_nonneg hm.le nn).trans s₁))) q₂

private lemma small_lip {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (hk : IsCompact K)
    {l : Filter ι} {f : ι → E → F} (tf : TendsCOn 1 l f (fun _ => 0) K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, ∀ p ∈ K ×ˢ K, dist (f i p.1) (f i p.2) ≤ ε * dist p.1 p.2 := by
  apply (hk.prod hk).eventually_all
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have t₁ : Tendsto (fun z => z.2.1) (l ×ˢ 𝓝 (x, y)) (𝓝 x) :=
    continuous_fst.continuousAt.tendsto.comp tendsto_snd
  have t₂ : Tendsto (fun z => z.2.2) (l ×ˢ 𝓝 (x, y)) (𝓝 y) :=
    continuous_snd.continuousAt.tendsto.comp tendsto_snd
  by_cases e : x = y
  · subst y
    obtain ⟨r, hr, ev⟩ := (tf x hx).approximatesLinear he
    have b := Metric.closedBall_mem_nhds x hr
    filter_upwards [tendsto_fst.eventually ev, t₁.eventually b, t₂.eventually b] with _ v h₁ h₂
    simpa only [fderiv_const_apply, zero_apply, sub_zero, dist_eq_norm]
      using v _ h₂ _ h₁
  have t := ((tf x hx).tendsto.comp (tendsto_fst.prodMk t₁)).dist
    ((tf y hy).tendsto.comp (tendsto_fst.prodMk t₂))
  rw [dist_self] at t
  exact (t.eventually_lt ((t₁.dist t₂).const_mul ε) (mul_pos he (dist_pos.mpr e))).mono
    fun _ h => h.le

lemma Mild.persist {ι : Type*} {l : Filter ι} {f : ι → Arc} {a : Arc} (h : a.Mild)
    (t : TendsCOn 1 l (fun i => Function.uncurry (f i).addr) (Function.uncurry a.addr) band) :
    ∀ᶠ i in l, (f i).Mild := by
  obtain ⟨k, hk, bd⟩ := h
  obtain ⟨b, kb, lt⟩ := exists_between hk
  have tv : TendsCOn 1 l (fun i z => (f i).addr z.1 z.2 - a.addr z.1 z.2) (fun _ => 0) band := by
    intro z hz
    simpa only [sub_self] using! (t z hz).sub (t z hz).contDiffAt.tendsCAt
  filter_upwards [small_lip compact tv (sub_pos.mpr kb)] with i v
  refine ⟨b, lt, fun z hz w hw => ?_⟩
  have le := add_le_add (v (z, w) ⟨hz, hw⟩) (bd z hz w hw)
  rw [← add_mul, sub_add_cancel] at le
  refine le_of_eq_of_le ?_ ((dist_add_add_le ..).trans le)
  simp only [← add_sub_assoc, sub_add_cancel]

end Arc
end Optics.Select

/-!
## Stability and smooth dependence

Consider a family of arcs (one per steering parameter y), and further an
approximation filter of such families. Near a given y we want smooth dependence of
contact (and convergence in such dependence) in this setting:

* C¹ convergence of gap in amplitude, steering and angular variables jointly;
* the same including for first angular derivatives;
* in the limit, contact at one Morse peak, and transverse monotonicity on
  the whole interval.

An important variation is when that last assumption of a Morse peak doesn't
hold for the limiting gap itself, but does hold for a renormalization by some
positive scale (and after subtracting constants). Then we do not identify the
limit angle via the unscaled gap. Instead, using unscaled values and renormalized
angular derivatives gives an implicit system with a nonsingular limiting Jacobian.

### Function convergence on panels
-/

namespace Optics.Select

variable {N : ℕ}

abbrev Panel (N : ℕ) := (ℝ × V N) × V 3

variable {ι : Type*} {l : Filter ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def PanelTends (k : ℕ∞ω) (l : Filter ι)
    (f : ι → Panel N → E) (f₀ : Panel N → E) (y : V N) : Prop :=
  ∀ b ∈ spanB, ∀ n ∈ shell, TendsCAt k l f f₀ ((b, y), n)

lemma PanelTends.slice {k : ℕ∞ω} {f : ι → Panel N → E} {f₀ : Panel N → E}
    {y} (h : PanelTends k l f f₀ y) :
    TendsCOn k (l ×ˢ 𝓝 y) (fun i z => f i.1 ((z.1, i.2), z.2))
      (fun z => f₀ ((z.1, y), z.2)) Arc.band :=
  fun _ hz =>
    ((tendsCAt_fst.prodMk (tendsCAt_const tendsto_snd)).prodMk tendsCAt_snd).andThen
      ((h _ hz.1 _ hz.2).reindex tendsto_fst)

/-- We can take an approximant as the limit if its index belongs to every eventual set. -/
lemma rebase {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ι → E → G} {f₀ : E → G} {x : E}
    (h : TendsCAt 1 l f f₀ x) {i₀ : ι} (hp : pure i₀ ≤ l) :
    TendsCAt 1 l f (f i₀) x := by
  have le : pure (i₀, x) ≤ l ×ˢ 𝓝 x := by
    rw [← prod_pure_pure]
    exact prod_mono hp (pure_le_nhds x)
  refine ⟨le (h.eventually_contDiffAt le_rfl (by decide)), h.eventually_contDiffAt, fun k hk => ?_⟩
  have t := h.tendsto_jet k hk
  have e : iteratedFDeriv ℝ k (f i₀) x = iteratedFDeriv ℝ k f₀ x :=
    tendsto_nhds_unique ((tendsto_pure_pure _ _).mono_right (pure_le_nhds _)) (t.mono_left le)
  rw [e]
  exact t

namespace Arc

lemma Descending.persist {a : Arc} (d : a.Descending) {A : ι → Arc}
    (t : TendsCOn 1 l (fun i => Function.uncurry (A i).gap) (Function.uncurry a.gap) band) :
    ∀ᶠ i in l, (A i).Descending := by
  have pos : ∀ᶠ i in l, ∀ z ∈ band, 0 < (A i).speed z :=
    compact.eventually_all fun z hz =>
      (((t z hz).fderiv_right (m := 0) le_rfl).clm_apply tendsCAt_fixed).tendsto.neg.eventually
        (lt_mem_nhds (d.pos _ hz))
  filter_upwards [pos, (t.eventually_contDiffAt compact le_rfl (by decide)).all_of_nhdsSet]
    with _ pos cd using ⟨cd, pos⟩

abbrev Field (N : ℕ) := Panel N → ℝ

def gapField (A : V N → Arc) : Field N :=
  fun z => (A z.1.2).gap z.1.1 z.2

def grad (P : Field N) (z : Panel N) :=
  fderiv ℝ (fun m => P (z.1, m)) z.2

/-- Joint C¹ convergence also of angular derivatives. -/
structure Fine (l : Filter ι) (P : ι → Field N) (P₀ : Field N) (y : V N) : Prop where
  value : PanelTends 1 l P P₀ y
  gradient : PanelTends 1 l (fun i => grad (P i)) (grad P₀) y

namespace Fine

variable {P : ι → Field N} {P₀ : Field N} {y : V N}

lemma of_two (t : PanelTends 2 l P P₀ y) : Fine l P P₀ y :=
  ⟨fun _ b _ n => (t _ b _ n).of_le (by decide),
   fun _ b _ n => (t _ b _ n).fderiv2 le_rfl⟩

lemma angular (f : Fine l P P₀ y) {b} (hb : b ∈ spanB)
    {c : ι × V N → ℝ} (tc : Tendsto c (l ×ˢ 𝓝 y) (𝓝 b)) :
    TendsCOn 2 (l ×ˢ 𝓝 y) (fun z m => P z.1 ((c z, z.2), m))
      (fun m => P₀ ((b, y), m)) shell := by
  intro m hm
  have s := (tendsCAt_const (n := 1) (x := m) (tc.prodMk_nhds tendsto_snd)).prodMk tendsCAt_id
  have v := s.andThen ((f.value b hb m hm).reindex tendsto_fst)
  exact TendsCAt.succ (N := 1) v.tendsto (v.eventually_differentiableAt le_rfl)
    (v.eventually_differentiableAt₀ le_rfl)
    (s.andThen ((f.gradient b hb m hm).reindex tendsto_fst))

end Fine

/-! ### The implicit system -/

def chartGrad (P : Field N) (s : Bool) (b : ℝ) (y : V N) :=
  fderiv ℝ (fun q => P ((b, y), sph.param s q))

def system (A : V N → Arc) (P : Field N) (s : Bool) (z : V N × ℝ × V 2) :=
  ((A z.1).gap z.2.1 (sph.param s z.2.2), chartGrad P s z.2.1 z.1 z.2.2)

private lemma chartGrad_eq {P : Field N} {s b y q}
    (d : DifferentiableAt ℝ P ((b, y), sph.param s q)) :
    chartGrad P s b y q =
      (grad P ((b, y), sph.param s q)).comp (fderiv ℝ (sph.param s) q) :=
  fderiv_comp q (d.comp _ (differentiableAt_const _ |>.prodMk differentiableAt_id))
    ((sph.contDiff_param s 1).contDiffAt.differentiableAt one_ne_zero)

variable {A : ι → V N → Arc} {A₀ : V N → Arc}
    {P : ι → Field N} {P₀ : Field N} {y : V N}

private lemma system_tends
    (t : PanelTends 1 l (fun i => gapField (A i)) (gapField A₀) y)
    (f : Fine l P P₀ y)
    {b} (hb : b ∈ spanB) (s q) :
    TendsCAt 1 l (fun i => system (A i) (P i) s) (system A₀ P₀ s) (y, b, q) := by
  have u := Peak.param_unit s q
  have param := sph.contDiff_param (n := 2) s 2
  have tq := (tendsCAt_snd (p := (y, b, q)) (l := l) (n := 1)).snd
  have lift := (tendsCAt_snd.fst.prodMk tendsCAt_fst).prodMk
    (tq.post (param.contDiffAt.of_le (by decide)))
  refine (lift.andThen (t b hb _ u)).prodMk ?_
  have g := (lift.andThen (f.gradient b hb _ u)).clm_comp
    (tq.post (param.contDiffAt.fderiv_right le_rfl))
  refine g.congr ?_ ?_
  · exact ((tendsto_fst.prodMk lift.tendsto).eventually
      ((f.value b hb _ u).eventually_differentiableAt le_rfl)).mono fun _ d => (chartGrad_eq d).symm
  · exact (lift.contDiffAt.continuousAt.eventually
      ((f.value b hb _ u).eventually_differentiableAt₀ le_rfl)).mono fun _ d => (chartGrad_eq d).symm

private lemma regular_block [FiniteDimensional ℝ E]
    {g : ℝ × E → ℝ} {r : ℝ × E → E →L[ℝ] ℝ} {b : ℝ} {q : E}
    (d : DifferentiableAt ℝ (fun z => (g z, r z)) (b, q))
    (ne : deriv (fun c => g (c, q)) b ≠ 0)
    (zero : fderiv ℝ (fun v => g (b, v)) q = 0)
    (inj : Function.Injective (fderiv ℝ (fun v => r (b, v)) q)) :
    (fderiv ℝ (fun z => (g z, r z)) (b, q)).IsInvertible := by
  have dg : DifferentiableAt ℝ g (b, q) := d.fst
  have dr : DifferentiableAt ℝ r (b, q) := d.snd
  rw [fderiv_slice2 dg] at zero
  rw [fderiv_slice2 dr] at inj
  rw [deriv, fderiv_slice1 dg] at ne
  rw [dg.fderiv_prodMk dr]
  refine Peak.invertible ((injective_iff_map_eq_zero _).mpr ?_) ?_
  · rintro ⟨c, v⟩ h
    have gx : fderiv ℝ g (b, q) (c, v) = 0 := congrArg Prod.fst h
    have gv : fderiv ℝ g (b, q) (0, v) = 0 := DFunLike.congr_fun zero v
    rw [show (c, v) = c • ((1, 0) : ℝ × E) + (0, v) by simp, map_add, gv, add_zero, map_smul] at gx
    have eq : c = 0 := (smul_eq_zero.mp gx).resolve_right ne
    subst c
    refine Prod.ext rfl (inj ?_)
    rw [Prod.snd_zero, map_zero]
    exact congrArg Prod.snd h
  · rw [Module.finrank_prod, Module.finrank_prod, Peak.dual_rank]

/-! ### Persistence -/

/-- At the limit contact, the profile (renormalized gap) has a nondegenerate
maximum at `n`, and the gap itself touches there. On approximants we have
a similar contact, with its location converging through one steering
derivative. We record the limiting equations in a sphere chart. -/
theorem response
    (t : PanelTends 1 l (fun i => gapField (A i)) (gapField A₀) y)
    (f : Fine l P P₀ y)
    (link : ∀ᶠ i in l, ∀ w c, ∃ τ > 0, ∃ k : ℝ,
      (A i w).gap c = fun m => τ * P i ((c, w), m) + k)
    (d : (A₀ y).Descending)
    {b : ℝ} (hb : b ∈ innerB) {n : V 3}
    (peak : Peak (fun m => P₀ ((b, y), m)) n)
    (max : IsMaxOn ((A₀ y).gap b) shell n)
    (touch : (A₀ y).gap b n = 0) :
    (∀ᶠ z in l ×ˢ 𝓝 y, (A z.1 z.2).Good) ∧
    ∃ (s : Bool) (r : V N → ℝ × V 2),
      (r y).1 = b ∧ sph.param s (r y).2 = n ∧
      Function.Injective (fderiv ℝ (chartGrad P₀ s b y) (r y).2) ∧
      ContDiffAt ℝ 1 r y ∧ (∀ᶠ w in 𝓝 y, system A₀ P₀ s (w, r w) = 0) ∧
      TendsCAt 1 l (fun i w => (A i w).stop) (fun w => ((r w).1, sph.param s (r w).2)) y := by
  obtain ⟨s, q, rfl, inj⟩ := peak.nondeg
  have mem := Ioo_subset_Icc_self hb
  have ts := system_tends t f mem s q
  have reg : (fderiv ℝ (fun v => system A₀ P₀ s (y, v)) (b, q)).IsInvertible := by
    unfold system
    dsimp only
    refine regular_block ?_ ?_ (Peak.crit max) inj
    · exact (ts.contDiffAt.differentiableAt one_ne_zero).comp (b, q)
        (differentiableAt_const _ |>.prodMk differentiableAt_id)
    · rw [(d.deriv mem peak.unit).deriv]
      exact neg_ne_zero.mpr (d.pos (b, sph.param s q) ⟨mem, peak.unit⟩).ne'
  obtain ⟨rs, r, tr, e, zero, z₀, -⟩ := ts.exists_implicit le_rfl
    (Prod.ext touch (Peak.crit peak.isMaxOn)) reg
  have lim := tr.tendsto
  rw [e, nhds_prod_eq] at lim
  have tp := f.angular mem lim.fst
  have persist := peak.persist_critical inj tp lim.snd (zero.mono fun _ z => congrArg Prod.snd z)
  have cd := tp.eventually_contDiffAt (isCompact_rad_eq 1) le_rfl (by decide)
  have lands : ∀ᶠ z in l ×ˢ 𝓝 y,
      (A z.1 z.2).Good ∧ (A z.1 z.2).stop =
        ((rs z.1 z.2).1, sph.param s (rs z.1 z.2).2) := by
    have desc := d.persist (A := fun z : ι × V N => A z.1 z.2) t.slice
    filter_upwards [lim.fst.eventually (isOpen_Ioo.mem_nhds hb),
      persist, cd.all_of_nhdsSet, zero, desc, tendsto_fst.eventually link]
      with z amp peak cd eq desc h
    obtain ⟨τ, pos, k, val⟩ := h z.2 (rs z.1 z.2).1
    refine Contact.realize ⟨amp, congrArg Prod.fst eq, ?_, ?_⟩ desc
    · rw [val]
      exact peak.transfer pos (fun _ _ => rfl)
    · rw [val]
      exact fun x hx => (contDiffAt_const.mul (cd x hx)).add contDiffAt_const
  refine ⟨lands.mono fun _ h => h.1, s, r, by rw [e], by rw [e], by rw [e]; exact inj,
    tr.contDiffAt, z₀, ?_⟩
  exact (tr.fst.prodMk (tr.snd.post (sph.contDiff_param s 1).contDiffAt)).congr
    (lands.mono fun _ h => h.2.symm) .rfl

/-- Perturbing an arc family without renormalizing the gap. -/
theorem Good.stable {i₀ : ι} (g : (A i₀ y).Good) (hp : pure i₀ ≤ l)
    (t : Fine l (fun i => gapField (A i)) (gapField (A i₀)) y) :
    (∀ᶠ z in l ×ˢ 𝓝 y, (A z.1 z.2).Good) ∧
      TendsCAt 1 l (fun i w => (A i w).stop) (fun w => (A i₀ w).stop) y := by
  obtain ⟨ev, _, _, _, _, _, _, _, v⟩ := response t.value t
    (.of_forall fun i _ _ => ⟨1, zero_lt_one, 0, by simp [gapField]⟩)
    g.toDescending g.mem g.peak g.peak.isMaxOn g.touch
  exact ⟨ev, rebase v hp⟩

end Arc
end Optics.Select

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
