module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map.Atlas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Tame calculus for gauge iteration

We use two estimates on a step:

* high Sobolev bound, linear in the high norm of the input (under a fixed low bound);
* Lipschitz estimate at low order.

Here we build a calculus to prove both simultaneously.

The setup (`Gear`) allows arbitrary families indexed by `ι`. For each index
there is a time slab and two fields to compare. We track (`Driven`):

* a bounded norm, and a higher norm allowed to grow linearly in a parameter `r ≥ 1`;
* similarly on differences, with an extra cost factor `δ ≥ 0` worked into both bounds.

We can handle smooth pointwise operations, derivatives, gaining operators
on past-zero fields and sampling of smooth families at a moved point.

The iteration calculation is in `Tick` and its namespace. It leads to
`growth` (by testing pairs with equal fields), `difference` (by testing
arbitrary pairs but only at low order). In both estimates the output
charged is the time derivative of the new iterate, crucial for contraction.
The two uses of smoothing in the step explain why this strong gain holds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith
open Set MeasureTheory RM
open scoped ContDiff FastInstances FastInstances.Normed

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Some cost lemmas -/

section
variable {k : ℕ} {a b : ℝ} {f g : ESU → E}

lemma cost_add (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g) :
    cost k a b (f + g) ≤ cost k a b f + cost k a b g :=
  (dgood hf).dNorm_add (dgood hg)

lemma cost_triangle (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g) :
    cost k a b f ≤ cost k a b (f - g) + cost k a b g :=
  calc
    _ = cost k a b (f - g + g) := by rw [sub_add_cancel]
    _ ≤ _ := cost_add (hf.sub hg) hg

lemma cost_lift :
    cost (k+1) a b f ≤ (frameWords (k+1)).card *
      (cost k a b f + ∑ j : Fin 4, cost k a b (Ederiv j f)) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro w hw
  induction w using List.reverseRecOn with
  | nil =>
    exact le_add_of_le_of_nonneg (dNorm_bound (Nat.zero_le _))
      (Finset.sum_nonneg fun _ _ => cost_nonneg)
  | append_singleton w j _ =>
    have hw' : w.length ≤ k := by simpa [mem_frameWords] using hw
    rw [Ederivs, frDs_snoc]
    apply le_add_of_nonneg_of_le cost_nonneg
    apply le_trans _ (Finset.single_le_sum (fun _ _ => cost_nonneg) (Finset.mem_univ j))
    exact dNorm_bound hw'

lemma cost_deriv (j : Fin 4) : cost k a b (Ederiv j f) ≤ cost (k+1) a b f :=
  dNorm_eds (is := [j]) le_rfl

lemma cost_of_sup {C b'} (hC : 0 ≤ C) (hb : b ≤ b')
    (h : DSup k f (iSlab (Icc a b)) C) :
    cost k a b f ≤
      ((frameWords k).card * cost 0 a b' (fun _ => (1 : ℝ))) * C := by
  rw [mul_assoc, mul_comm (cost _ _ _ _), ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro w hw
  let u := C • (fun _ : ESU => (1 : ℝ))
  have hu : Cm ESU ∞ u := cm_const
  apply le_trans (b := cost 0 a b u)
  · rw [cost, dNorm_zero]
    refine ltwo_mono ((dgood (k := 0) hu).mem) ?_
    filter_upwards [ae_restrict_mem (SlabLaw.ms_half measurableSet_Icc)] with p hp
    simpa [u, abs_of_nonneg hC] using h w (mem_frameWords.mp hw) p hp
  · apply (cost_mono hu le_rfl hb).trans
    rw [cost_smul, Real.norm_of_nonneg hC]

end

/-! ## Families and rates -/

structure Gear (ι : Type) where
  t : ι → ℝ
  pos : ∀ i, 0 ≤ t i
  bounded : ∃ T, ∀ i, t i ≤ T
  δ : ι → ℝ
  nn : ∀ i, 0 ≤ δ i

def Pays (r u : ι → ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ i, u i ≤ C * r i

namespace Pays

variable {r u v : ι → ℝ}

lemma of_le (h : ∀ i, u i ≤ r i) : Pays r u :=
  ⟨1, zero_le_one, fun i => by rw [one_mul]; exact h i⟩

lemma of_zero (h : ∀ i, u i ≤ 0) : Pays r u :=
  ⟨0, le_rfl, fun i => by rw [zero_mul]; exact h i⟩

lemma mono (hu : Pays r u) (h : ∀ i, v i ≤ u i) : Pays r v :=
  hu.imp fun _ hh => ⟨hh.1, fun i => (h i).trans (hh.2 i)⟩

lemma add (hu : Pays r u) (hv : Pays r v) : Pays r (fun i => u i + v i) := by
  obtain ⟨C, hC, c⟩ := hu
  obtain ⟨D, hD, d⟩ := hv
  exact ⟨C+D, add_nonneg hC hD, fun i => by rw [add_mul]; exact add_le_add (c i) (d i)⟩

lemma scale {a} (hu : Pays r u) (ha : 0 ≤ a) : Pays r (fun i => a * u i) := by
  obtain ⟨C, hC, c⟩ := hu
  exact ⟨_, mul_nonneg ha hC, fun i => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (c i) ha⟩

lemma of_bound (hr : ∀ i, 1 ≤ r i) {C : ℝ} (h : ∀ i, u i ≤ C) : Pays r u :=
  ⟨max C 0, le_max_right .., fun i => (h i).trans ((le_max_left ..).trans
    (le_mul_of_one_le_right (le_max_right ..) (hr i)))⟩

lemma weight {g : Gear ι} (hu : Pays r u) {a} (ha : 0 ≤ a) :
    Pays (g.δ * r) (fun i => (a * g.δ i) * u i) := by
  obtain ⟨C, hC, c⟩ := hu
  exact ⟨_, mul_nonneg ha hC, fun i => by
    rw [Pi.mul_apply, mul_mul_mul_comm a C]
    exact mul_le_mul_of_nonneg_left (c i) (mul_nonneg ha (g.nn _))⟩

lemma sum {J : Type} {v : J → ι → ℝ} (h : ∀ j, Pays r (v j)) (s : Finset J) :
    Pays r (fun i => ∑ j ∈ s, v j i) := by
  choose C hC c using h
  refine ⟨_, Finset.sum_nonneg (s := s) (fun j _ => hC j), fun i => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun _ _ => c _ _

end Pays

namespace Gear

def H (g : Gear ι) (k : ℕ) (i) := cost (E := E) k (-1) (g.t i)

lemma length (g : Gear ι) (i) : -1 + 1 / 4 ≤ g.t i := by rarith [g.pos i]

abbrev Pair (ι E : Type) := Bool → ι → ESU → E

def gap (u : Pair ι E) := u true - u false

/-- Pair of fields controlled in a Sobolev norm at a given rate, and difference
controlled with additional factor δ. -/
structure Load (g : Gear ι) (k : ℕ) (r : ι → ℝ) (u : Pair ι E) : Prop where
  cm (b i) : Cm ESU ∞ (u b i)
  self (b) : Pays r (fun i => g.H k i (u b i))
  diff : Pays (g.δ * r) (fun i => g.H k i (gap u i))

variable {g : Gear ι} {k l : ℕ} {r : ι → ℝ} {u v : Pair ι E}

lemma Load.mono (hu : g.Load k r u) (hl : l ≤ k) : g.Load l r u :=
  ⟨hu.cm, fun b => (hu.self b).mono (fun _ => cost_order hl),
    hu.diff.mono (fun _ => cost_order hl)⟩

lemma Load.congr (hu : g.Load k r u) (cv : ∀ b i, Cm ESU ∞ (v b i))
    (e : ∀ b i, EqOn (u b i) (v b i) (panel (g.t i))) : g.Load k r v :=
  ⟨cv, fun b => (hu.self b).mono (fun i => (cost_congr (e b i)).ge),
   hu.diff.mono (fun i => (cost_congr (f := gap u i) (g := gap v i)
     (fun _ hp => congrArg₂ (· - ·) (e _ _ hp) (e _ _ hp))).ge)⟩

lemma Load.gap_cm (hu : g.Load k r u) (i) : Cm ESU ∞ (gap u i) :=
  (hu.cm _ _).sub (hu.cm _ _)

lemma Load.gap_deriv (hu : g.Load k r u) (j i) :
    gap (fun b i => Ederiv j (u b i)) i = Ederiv j (gap u i) :=
  funext fun _ => (frD_sub ESU.frame ((hu.cm _ _ _).of_le (by decide))
    ((hu.cm _ _ _).of_le (by decide)) j).symm

lemma Load.deriv (hu : g.Load (k+1) r u) (j) : g.Load k r (fun b i => Ederiv j (u b i)) :=
  ⟨fun _ _ => (hu.cm _ _).Ederiv _,
   fun b => (hu.self b).mono (fun _ => cost_deriv _),
   hu.diff.mono (fun i => by rw [hu.gap_deriv]; exact cost_deriv _)⟩

private lemma pay_lift {v : ι → ESU → E} (h : Pays r (fun i => g.H k i (v i)))
    (hd : ∀ j, Pays r (fun i => g.H k i (Ederiv j (v i)))) :
    Pays r (fun i => g.H (k+1) i (v i)) :=
  ((h.add (Pays.sum hd Finset.univ)).scale (Nat.cast_nonneg _)).mono (fun _ => cost_lift)

lemma Load.lift (hu : g.Load k r u) (hd : ∀ j, g.Load k r (fun b i => Ederiv j (u b i))) :
    g.Load (k+1) r u :=
  ⟨hu.cm, fun b => pay_lift (hu.self b) (fun j => (hd j).self b),
   pay_lift hu.diff (fun j => (hd j).diff.mono (fun i => by rw [hu.gap_deriv]))⟩

lemma Load.zero : g.Load k r (0 : Pair ι E) :=
  ⟨fun _ _ => cm_const, fun _ => Pays.of_zero (fun _ => cost_zero.le),
    Pays.of_zero (fun _ => by
      simp [gap, H, cost_zero])⟩

lemma Load.add (hu : g.Load k r u) (hv : g.Load k r v) : g.Load k r (u+v) := by
  refine ⟨fun b i => (hu.cm b i).add (hv.cm b i),
    fun b => ((hu.self b).add (hv.self b)).mono (fun _ => cost_add (hu.cm _ _) (hv.cm _ _)),
    (hu.diff.add hv.diff).mono (fun i => ?_)⟩
  rw [show gap (u+v) i = gap u i + gap v i from add_sub_add_comm ..]
  exact cost_add (hu.gap_cm i) (hv.gap_cm i)

lemma Load.clm (hu : g.Load k r u) (L : E →L[ℝ] F) :
    g.Load k r (fun b i p => L (u b i p)) := by
  refine ⟨fun b i => (hu.cm b i).postcomp L.contDiff,
    fun b => ((hu.self b).scale (norm_nonneg L)).mono (fun _ =>
      (dgood (hu.cm _ _)).dNorm_clm L),
    (hu.diff.scale (norm_nonneg L)).mono (fun i => ?_)⟩
  rw [show gap (fun b i p => L (u b i p)) i = fun p => L (gap u i p)
    from funext fun _ => (L.map_sub ..).symm]
  exact (dgood (hu.gap_cm i)).dNorm_clm L

lemma Load.prod (hu : g.Load k r u) {w : Pair ι F} (hw : g.Load k r w) :
    g.Load k r (fun b i p => (u b i p, w b i p)) := by
  convert (hu.clm (.inl ℝ E F)).add (hw.clm (.inr ℝ E F)) using 1
  funext b i p
  exact Prod.ext (add_zero _).symm (zero_add _).symm

lemma Load.sum {J : Type} {w : J → Pair ι E} (hw : ∀ j, g.Load k r (w j)) (s : Finset J) :
    g.Load k r (fun b i p => ∑ j ∈ s, w j b i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | insert j s h ih =>
    simp_rw [Finset.sum_insert h]
    exact (hw j).add ih

lemma Load.pi {J : Type} [Fintype J] {w : Pair ι (J → E)}
    (hw : ∀ j, g.Load k r (fun b i p => w b i p j)) : g.Load k r w := by
  classical
  convert sum (fun j => (hw j).clm (.single ℝ (fun _ : J => E) j)) Finset.univ using 1
  funext b i p
  exact (Finset.univ_sum_single (w b i p)).symm

/-! ## Pointwise control -/

structure Peak (g : Gear ι) (u : Pair ι E) : Prop where
  bound (b) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ p ∈ panel (g.t i), ‖u b i p‖ ≤ C
  diff : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ p ∈ panel (g.t i), ‖gap u i p‖ ≤ C * g.δ i

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Peak.prod (hu : g.Peak u) {w : Pair ι F} (hw : g.Peak w) :
    g.Peak (fun b i p => (u b i p, w b i p)) := by
  constructor
  · intro b
    obtain ⟨C, hC, c⟩ := hu.bound b
    obtain ⟨D, hD, d⟩ := hw.bound b
    exact ⟨_, hC.trans (le_max_left ..), fun i p hp => max_le_max (c i p hp) (d i p hp)⟩
  · obtain ⟨C, hC, c⟩ := hu.diff
    obtain ⟨D, hD, d⟩ := hw.diff
    refine ⟨max C D, hC.trans (le_max_left ..), fun i p hp => ?_⟩
    rw [max_mul_of_nonneg _ _ (g.nn _)]
    exact max_le_max (c i p hp) (d i p hp)

def Within (g : Gear ι) (u : Pair ι E) (K : Set E) :=
  ∀ b i, MapsTo (u b i) (panel (g.t i)) K

lemma Peak.compact [FiniteDimensional ℝ E] (hu : g.Peak u) :
    ∃ K, IsCompact K ∧ g.Within u K := by
  choose C hC c using hu.bound
  refine ⟨_, isCompact_closedBall (0 : E) (max (C false) (C true)), fun b i p hp => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  cases b
  · exact (c _ _ _ hp).trans (le_max_left ..)
  · exact (c _ _ _ hp).trans (le_max_right ..)

lemma Load.peak [FiniteDimensional ℝ E] [LocalPWAPI] (hu : g.Load 3 1 u) : g.Peak u := by
  obtain ⟨B, hB, b⟩ := cost_sup (E := E) 0
  constructor
  · intro j
    obtain ⟨C, hC, c⟩ := hu.self j
    refine ⟨_, mul_nonneg hB hC, fun i p hp => ?_⟩
    apply (b (g.length i) (hu.cm j i) [] le_rfl p hp).trans
    exact mul_le_mul_of_nonneg_left (by simpa [H] using c i) hB
  · obtain ⟨C, hC, c⟩ := hu.diff
    refine ⟨_, mul_nonneg hB hC, fun i p hp => ?_⟩
    apply (b (g.length i) (hu.gap_cm i) [] le_rfl p hp).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [H] using c i) hB

lemma Peak.start (hu : g.Peak u) (cu : ∀ b i, Cm ESU ∞ (u b i))
    (hr : ∀ i, 1 ≤ r i) : g.Load 0 r u := by
  obtain ⟨T, hT⟩ := g.bounded
  refine ⟨cu, fun b => ?_, ?_⟩
  · obtain ⟨C, hC, c⟩ := hu.bound b
    refine Pays.of_bound hr (fun i => cost_of_sup hC (hT i) ?_)
    intro w hw
    obtain rfl : w = [] := by simpa using hw
    exact c i
  · obtain ⟨C, hC, c⟩ := hu.diff
    have h : Pays r (fun _ => (1 : ℝ)) := Pays.of_le hr
    have h0 : 0 ≤ (frameWords 0).card * cost 0 (-1) T (fun _ => (1 : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) cost_nonneg
    refine ((h.weight hC).scale h0).mono (fun i => ?_)
    rw [mul_one]
    refine cost_of_sup (mul_nonneg hC (g.nn i)) (hT i) ?_
    intro w hw
    obtain rfl : w = [] := by simpa using hw
    exact c i

/-! ## Smooth pointwise maps -/

private lemma pay_fixed (g : Gear ι) (hr : ∀ i, 1 ≤ r i) {f : ESU → E}
    (hf : Cm ESU ∞ f) (k) : Pays r (fun i => g.H k i f) := by
  obtain ⟨T, hT⟩ := g.bounded
  exact Pays.of_bound hr (fun i => cost_mono hf le_rfl (hT i))

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [LocalPWAPI]

lemma Load.follow {z : Pair ι F}
    (hu : g.Load k r u) (pk : g.Peak u) (hr : ∀ i, 1 ≤ r i)
    {K} (hK : IsCompact K) (hm : g.Within u K)
    {φ : E → F} (hφ : ∀ x ∈ K, ContDiffAt ℝ ∞ φ x)
    (cz : ∀ b i, Cm ESU ∞ (z b i))
    (e : ∀ b i, EqOn (z b i) (φ ∘ u b i) (panel (g.t i))) :
    g.Load k r z := by
  obtain ⟨C, hC, c⟩ := dNorm_comp_sub (k := k) hK
    (fun x hx => (hφ x hx).of_le (WithTop.coe_le_coe.mpr le_top))
  have cm (b i) : ∀ p ∈ panel (g.t i), CmAt ESU k (u b i) p :=
    fun _ _ => (hu.cm _ _ _).of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨cz, fun b => ?_, ?_⟩
  · cases isEmpty_or_nonempty ι
    · exact Pays.of_le (isEmptyElim ·)
    rename_i h
    obtain ⟨j⟩ := h

    have : K.Nonempty := ⟨_, hm b j (show (0,1) ∈ panel (g.t j) from
      ⟨⟨by norm_num, g.pos j⟩, show (0 : ℝ) ≤ 1 from zero_le_one⟩)⟩
    obtain ⟨x, hx⟩ := this
    obtain ⟨D, hD, d⟩ := pk.bound b
    have h₁ := (hu.self b).add (pay_fixed g hr (cm_const (y := x)) k)
    have h₂ : Pays r (fun i => g.H k i (u b i - fun _ => x)) :=
      h₁.mono (fun _ => cost_sub (hu.cm _ _) cm_const)
    have h₃ := (h₂.add (h₁.scale (add_nonneg hD (norm_nonneg x)))).scale hC.le
    have h₄ : Pays r (fun i => g.H k i (z b i - fun _ => φ x)) := h₃.mono (fun i =>
      le_trans (cost_congr (g := φ ∘ u b i - fun _ => φ x)
        (fun _ hp => congrArg (· - _) (e b i hp))).le
        (c (g.length i) (cm b i) (fun _ _ => cmAt_const) (hm b i) (fun _ _ => hx)
          (fun _ hp => (norm_sub_le ..).trans (add_le_add_left (d i _ hp) _))))
    exact (h₄.add (pay_fixed g hr cm_const k)).mono (fun _ => cost_triangle (cz _ _) cm_const)
  · obtain ⟨A, hA, a⟩ := pk.diff
    refine ((hu.diff.add (((hu.self true).add (hu.self false)).weight hA)).scale hC.le).mono
      (fun i => le_trans ?_ (c (g.length i) (cm true i) (cm false i)
        (hm true i) (hm false i) (a i)))
    exact (cost_congr (fun _ hp => congrArg₂ (· - ·) (e true i hp) (e false i hp))).le

lemma Load.comp (hu : g.Load k r u) (pk : g.Peak u) (hr : ∀ i, 1 ≤ r i)
    {φ : E → F} (hφ : ContDiff ℝ ∞ φ) :
    g.Load k r (fun b i p => φ (u b i p)) := by
  obtain ⟨K, hK, hm⟩ := pk.compact
  exact hu.follow pk hr hK hm (fun _ _ => hφ.contDiffAt)
    (fun b i => (hu.cm b i).postcomp hφ) (fun _ _ _ _ => rfl)

end

/-! ## Gaining operators -/

private lemma pay_gain {v : ι → ESU → E} (h : Pays r (fun i => g.H k i (v i)))
    {T : (ESU → E) → ESU → F} (ht : HalfGain T)
    (cv : ∀ i, Cm ESU ∞ (v i)) (hz : ∀ i, EqOn (v i) 0 (through 0)) :
    Pays r (fun i => g.H (k+1) i (T (v i))) := by
  obtain ⟨B, hB⟩ := g.bounded
  obtain ⟨C, hC, c⟩ := ht.span_zero k (B+1)
  exact (h.scale hC.le).mono (fun i =>
    c ((by norm_num : (-1 : ℝ) ≤ 0).trans (g.pos i)) (by rarith [hB i]) (cv i)
      ((hz i).mono (through_mono (by norm_num))))

lemma Load.gain (hu : g.Load k r u) {T : (ESU → E) → ESU → F} (ht : HalfGain T)
    (hz : ∀ b i, EqOn (u b i) 0 (through 0)) :
    g.Load (k+1) r (fun b i => T (u b i)) := by
  refine ⟨fun _ _ => ht.cm (hu.cm _ _),
    fun b => pay_gain (hu.self b) ht (hu.cm b) (hz b), ?_⟩
  have z : ∀ i, EqOn (gap u i) 0 (through 0) :=
    fun _ _ hp => sub_eq_zero.mpr ((hz _ _ hp).trans (hz _ _ hp).symm)
  refine (pay_gain hu.diff ht hu.gap_cm z).mono (fun i => ?_)
  rw [show gap (fun b i => T (u b i)) i = T (gap u i) from (ht.sub ..).symm]

lemma Load.fixed (g : Gear ι) (hr : ∀ i, 1 ≤ r i) {f : ESU → E} (hf : Cm ESU ∞ f) :
    g.Load k r (fun _ _ => f) :=
  ⟨fun _ _ => hf, fun _ => pay_fixed g hr hf k,
    Pays.of_zero (fun _ => by simp [gap, H, cost_zero])⟩

/-! ## Two levels -/

/-- Low norm bounded; another norm costs at most rate r. -/
structure Driven (g : Gear ι) (l k : ℕ) (r : ι → ℝ) (u : Pair ι E) : Prop where
  rate : ∀ i, 1 ≤ r i
  low : g.Load (3+l) 1 u
  high : g.Load (k+l) r u

namespace Driven

lemma cm (hu : g.Driven l k r u) : ∀ b i, Cm ESU ∞ (u b i) := hu.low.cm

lemma congr (hu : g.Driven l k r u) (cv : ∀ b i, Cm ESU ∞ (v b i))
    (e : ∀ b i, EqOn (u b i) (v b i) (through (g.t i))) : g.Driven l k r v := by
  have e' : ∀ b i, EqOn (u b i) (v b i) (panel (g.t i)) :=
    fun _ _ _ hp => e _ _ ⟨hp.1.2, hp.2⟩
  exact ⟨hu.rate, hu.low.congr cv e', hu.high.congr cv e'⟩

lemma fixed (g : Gear ι) (hr : ∀ i, 1 ≤ r i) {f : ESU → E} (hf : Cm ESU ∞ f) :
    g.Driven l k r (fun _ _ => f) :=
  ⟨hr, .fixed g (fun _ => le_rfl) hf, .fixed g hr hf⟩

lemma base (hu : g.Driven l k r u) : g.Driven 0 k r u :=
  ⟨hu.rate, hu.low.mono (Nat.le_add_right ..), hu.high.mono (Nat.le_add_right ..)⟩

lemma prod (hu : g.Driven l k r u) {w : Pair ι F} (hw : g.Driven l k r w) :
    g.Driven l k r (fun b i p => (u b i p, w b i p)) :=
  ⟨hu.rate, hu.low.prod hw.low, hu.high.prod hw.high⟩

lemma deriv (hu : g.Driven (l+1) k r u) (j) :
    g.Driven l k r (fun b i => Ederiv j (u b i)) :=
  ⟨hu.rate, hu.low.deriv _, hu.high.deriv _⟩

lemma row (hu : g.Driven (l+1) k r u) :
    g.Driven l k r (fun b i => Ed (u b i)) :=
  ⟨hu.rate, .pi hu.low.deriv, .pi hu.high.deriv⟩

lemma jet (hu : g.Driven 1 k r u) :
    g.Driven 0 k r (fun b i p => (u b i p, Ed (u b i) p)) :=
  hu.base.prod hu.row

lemma gain (hu : g.Driven l k r u)
    {T : (ESU → E) → ESU → F} (ht : HalfGain T)
    (hz : ∀ b i, EqOn (u b i) 0 (through 0)) :
    g.Driven (l+1) k r (fun b i => T (u b i)) :=
  ⟨hu.rate, hu.low.gain ht hz, hu.high.gain ht hz⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [LocalPWAPI]

lemma peak (hu : g.Driven l k r u) : g.Peak u :=
  hu.base.low.peak

lemma comp (hu : g.Driven l k r u) {φ : E → F} (hφ : ContDiff ℝ ∞ φ) :
    g.Driven l k r (fun b i p => φ (u b i p)) :=
  ⟨hu.rate, hu.low.comp hu.peak (fun _ => le_rfl) hφ, hu.high.comp hu.peak hu.rate hφ⟩

lemma sub (hu : g.Driven l k r u) (hv : g.Driven l k r v) : g.Driven l k r (u-v) :=
  (hu.prod hv).comp (contDiff_fst.sub contDiff_snd)

lemma follow {z : Pair ι F} (hu : g.Driven l k r u)
    {K} (hK : IsCompact K) (hm : g.Within u K)
    {φ : E → F} (hφ : ∀ x ∈ K, ContDiffAt ℝ ∞ φ x)
    (cz : ∀ b i, Cm ESU ∞ (z b i))
    (e : ∀ b i, EqOn (z b i) (φ ∘ u b i) (panel (g.t i))) :
    g.Driven l k r z :=
  ⟨hu.rate,
    hu.low.follow hu.peak (fun _ => le_rfl) hK hm hφ cz e,
    hu.high.follow hu.peak hu.rate hK hm hφ cz e⟩

end Driven

/-! ## Sampling a family

We use a compact family of smooth fields as fixed input. Sampling
takes place within the through-time domain of the family.
For the growth estimate we test the same change twice. The Lipschitz
estimate is needed for a *fixed* source, letting us also use bounds
off domain for that one source.
-/

open CEFE Adapter
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

variable {X : Type} [TopologicalSpace X] [Kinematics]

def sample (x : ι → X) (σ : Pair ι TAlg) (f : X → ESU → E) : Pair ι E :=
  fun b i => f (x i) ∘ moved (σ b i)

structure Positioned (g : Gear ι) (R : ℝ) (x : ι → X) (σ : Pair ι TAlg)
    (J : Pair ι (Mat 4 4)) : Prop where
  pk : g.Peak σ
  either : σ true = σ false ∨ ∃ x₀, ∀ i, x i = x₀
  mem (b i) : MapsTo (moved (σ b i)) (panel (g.t i)) (through R)
  cd (b i) : Cd ESU ESU ∞ (moved (σ b i))
  jac (b i) : EqOn (frJac ESU ESU ESU.frame ESU.coframe (moved (σ b i)))
    (J b i) (panel (g.t i))

namespace Positioned

variable [CompactSpace X] [ChangeAPI] {R : ℝ} {x : ι → X} {σ : Pair ι TAlg}
  {J : Pair ι (Mat 4 4)} (h : g.Positioned R x σ J) {f : X → ESU → E}
include h

lemma region :
    ∃ K : Set (X × ESU), IsCompact K ∧ K ⊆ rangeTop (fun _ => R) ∧
      ∀ b i p, p ∈ panel (g.t i) → (x i, moved (σ b i) p) ∈ K := by
  obtain ⟨B, hB, mB⟩ := h.pk.compact
  obtain ⟨T, hT⟩ := g.bounded
  have hr : IsClosed (through R) :=
    (isClosed_le continuous_fst continuous_const).inter SlabLaw.closed_half
  have hc := (hB.prod (show IsCompact (panel T) from SlabLaw.compact_half isCompact_Icc)).image
    via_cont
  refine ⟨_, isCompact_univ.prod (hc.inter_right hr), fun _ hp => hp.2.2, fun b i p hp =>
    ⟨trivial, ?_, h.mem b i hp⟩⟩
  exact ⟨(σ b i p, p), ⟨mB b i hp, ⟨hp.1.1, hp.1.2.trans (hT _)⟩, hp.2⟩, rfl⟩

lemma range_values (hf : Joint (rangeTop (fun _ => R)) f) :
    ∃ K, IsCompact K ∧ g.Within (sample x σ f) K ∧
      ∀ y ∈ K, ∃ p : X × ESU, p.2 ∈ through R ∧ f p.1 p.2 = y := by
  obtain ⟨K, hK, hm, hs⟩ := h.region
  refine ⟨_, hK.image_of_continuousOn (hf.value.mono hm),
    fun b i _ hp => ⟨_, hs b i _ hp, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨_, hm hp, rfl⟩

lemma peak (hf : Joint (rangeTop (fun _ => R)) f) : g.Peak (sample x σ f) := by
  constructor
  · obtain ⟨K, hK, hm, _⟩ := h.range_values hf
    obtain ⟨C, c⟩ := hK.exists_bound_of_continuousOn continuousOn_id
    exact fun b => ⟨_, le_max_right .., fun i p hp =>
      (c _ (hm b i hp)).trans (le_max_left ..)⟩
  · rcases h.either with he | ⟨x₀, he⟩
    · exact ⟨0, le_rfl, fun i p hp => by simp [gap, sample, he]⟩
    obtain ⟨B, hB, mB⟩ := h.pk.compact
    obtain ⟨D, hD, d⟩ := h.pk.diff
    obtain ⟨T, hT⟩ := g.bounded
    obtain ⟨C, hC, c⟩ := via_lip (hf.cm x₀)
      (show IsCompact (panel T) from SlabLaw.compact_half isCompact_Icc) hB
    refine ⟨_, mul_nonneg hC hD, fun i p hp => ?_⟩
    change ‖f (x i) _ - f (x i) _‖ ≤ _
    rw [he, mul_assoc]
    exact (c p ⟨⟨hp.1.1, hp.1.2.trans (hT _)⟩, hp.2⟩ _ (mB true _ hp) _
      (mB false _ hp)).trans (mul_le_mul_of_nonneg_left (d i p hp) hC)

variable [FiniteDimensional ℝ E] [LocalPWAPI]

lemma load (hf : Joint (rangeTop (fun _ => R)) f)
    (hr : ∀ i, 1 ≤ r i) (pk : g.Peak J) (hj : g.Load k r J)
    {d} (hd : d ≤ k+1) : g.Load d r (sample x σ f) := by
  induction d generalizing E with
  | zero => exact (h.peak hf).start (fun b i => (hf.cm _).comp (h.cd b i)) hr
  | succ d ih =>
    have hdk := Nat.le_of_succ_le_succ hd
    have hdk' : d ≤ k+1 := Nat.le_succ_of_le hdk
    have u := ih hf hdk'
    refine u.lift (fun j => ?_)
    have a := ((hj.mono hdk).prod (ih hf.row hdk')).comp
      (pk.prod (h.peak hf.row)) hr (act_smooth j)
    exact a.congr (fun b i => (u.cm b i).Ederiv _)
      (fun b i _ hp => (act_derivative (hf.cm _) (h.cd b i) (h.jac b i hp) j).symm)

lemma driven (hf : Joint (rangeTop (fun _ => R)) f) (hj : g.Driven 0 k r J) :
    g.Driven 1 k r (sample x σ f) :=
  ⟨hj.rate, h.load hf (fun _ => le_rfl) hj.peak hj.low le_rfl,
    h.load hf hj.rate hj.peak hj.high le_rfl⟩

end Positioned
end Gear

/-! ## Estimates for a step -/

open Gear Adapter CEFE
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

lemma Gear.Driven.add {g : Gear ι} {l k r} {u v : Pair ι E}
    (hu : g.Driven l k r u) (hv : g.Driven l k r v) : g.Driven l k r (u+v) :=
  ⟨hu.rate, hu.low.add hv.low, hu.high.add hv.high⟩

section
variable [LocalPWAPI]

lemma Gear.Driven.split {g : Gear ι} {l k r} {u : Pair ι Phase}
    (hu : g.Driven l k r u) : g.Driven l k r (fun b i => toSplit (u b i)) :=
  (fixed g hu.rate I₀_cm).prod
    (((fixed g hu.rate (cm_const (y := ESU.A₀))).add (hu.comp contDiff_fst)).prod
      ((hu.comp contDiff_snd.snd.snd).prod (hu.comp contDiff_snd.snd.fst)))

variable [SplitAPI]

omit [LocalPWAPI] in
lemma conn_dev {f p : ESU → Phase} (hf : Cm ESU ∞ f) (hp : Cm ESU ∞ p) (q) :
    connDiff (conn (f - p)) q =
      recConn (toSplit f q) (residual f q) - connDiff (conn p) q := by
  change connDiff (conn f - conn p) q = _
  rw [connDiff_sub ((cm_conn hf q).of_le (by decide)) ((cm_conn hp q).of_le (by decide))]
  rw [← connDiff_eq ((hf q).of_le (by decide))]
  rfl

variable [Primitive] [Recovery] [StagePt]

lemma Gear.Driven.target {g : Gear ι} {k r} {u : Pair ι Phase}
    (hu : g.Driven 0 k r u) (hp : Cm ESU ∞ pump)
    (he : g.Driven 0 k r (fun b i => residual (u b i)))
    (hz : ∀ b i, EqOn (u b i) pump (through 0)) :
    g.Driven 1 k r (fun b i => verticalTarget (u b i)) := by
  have h : g.Driven 0 k r (fun b i => connDiff (conn (u b i - pump))) :=
    (((hu.split.prod he).comp smooth_recConn).sub
      (fixed g hu.rate (connDiff_cm (cm_conn hp)))).congr
      (fun b i => connDiff_cm (cm_conn ((hu.cm b i).sub hp)))
      (fun b i _ _ => (conn_dev (hu.cm b i) hp _).symm)
  refine (fixed g hu.rate (cm_conn hp)).add (h.gain gain_halfA₂ (fun b i q hq => ?_))
  rw [conn_dev (hu.cm b i) hp, ← connDiff_eq ((hu.cm b i q).of_le (by decide))]
  exact sub_eq_zero.mpr (connDiff_congr (cm_conn (hu.cm b i)) (cm_conn hp)
    (slab_thick _) (fun _ hm => congrArg Phase.a (hz b i hm)) hq)

end

section
variable [Primitive] [StagePt] [Kinematics]
variable {X : Type} [TopologicalSpace X]

abbrev Walk (ι : Type) := Bool → ι → Path

def walkS (y : Walk ι) (b i) := (y b i).s

def walkC (y : Walk ι) (b i) := (y b i).c

structure Tick (R : ℝ) (f : X → ESU → Phase) (x : ι → X)
    (g : Gear ι) (k : ℕ) (r : ι → ℝ) (y z : Walk ι) : Prop where
  bg : Ambient
  src (a) : Source R (f a)
  joint : Joint (rangeTop (fun _ => R)) f
  early (i) : g.t i < R
  step (b i) : Step R (f (x i)) (g.t i) (y b i) (z b i)
  either : walkS y true = walkS y false ∨ ∃ a, ∀ i, x i = a
  s : g.Driven 1 k r (walkS y)
  c : g.Driven 0 k r (walkC y)

namespace Tick
variable {R : ℝ} {f : X → ESU → Phase} {x : ι → X}
  {g : Gear ι} {k : ℕ} {r : ι → ℝ} {y z : Walk ι}

def slope (y : Walk ι) (b i) := connDiff₀ (walkS y b i)

def jac (y : Walk ι) (b i p) := jacWarp (walkS y b i p) (slope y b i p)

def mix (f : X → ESU → Phase) (x : ι → X) (y z : Walk ι) (b i) :=
  gauging (walkS y b i) (walkC z b i) (f (x i))

variable (h : Tick R f x g k r y z)
include h

lemma self (b i) : Case R (f (x i)) (g.t i) (y b i) :=
  ⟨h.bg, h.src _, ⟨g.pos _, h.early _⟩, (h.step b i).input⟩

lemma mixed (b i) :
    Case R (f (x i)) (g.t i) (pair (walkS y b i) (walkC z b i)) :=
  { h.self b i with
    arg := (h.self b i).arg.replace (h.step b i).output.cm_c (h.step b i).output.zero_c
      (h.step b i).output.trace }

variable [LocalPWAPI]

lemma d_slope : g.Driven 0 k r (slope y) :=
  h.s.jet.comp Expr.connRow_smooth

variable [ChangeAPI]

lemma d_jac : g.Driven 0 k r (jac y) :=
  (h.s.base.prod h.d_slope).comp smooth_jacWarp

lemma positioned : g.Positioned R x (walkS y) (jac y) where
  pk := h.s.peak
  either := h.either
  mem b i := fun _ hp => (h.step b i).input.mem ⟨hp.1.2, hp.2⟩
  cd b i := fun _ => cdAt_moved le_rfl (h.s.cm b i _)
  jac b i := fun _ hp => jac_moved ((h.s.cm b i _).of_le (by decide))
    ((h.step b i).input.small _ ⟨hp.1.2, hp.2⟩)

variable [CompactSpace X]

lemma d_sample [FiniteDimensional ℝ E] {v : X → ESU → E}
    (hv : Joint (rangeTop (fun _ => R)) v) :
    g.Driven 1 k r (sample x (walkS y) v) :=
  h.positioned.driven hv h.d_jac

lemma d_raw :
    g.Driven 0 k r (fun b i => changeRaw (walkS y b i) (toRaw (f (x i)))) :=
  (h.s.base.prod (h.d_slope.prod (h.d_sample h.joint.to_raw).base)).comp smooth_warp

variable [SplitAPI] [RawAPI] [Recovery]

/-- First gain, from the input split curvature; no cost on derivatives of c. -/
lemma next_c : g.Driven 1 k r (walkC z) := by
  have bk (b i) : Book R (g.t i) (mix f x y y b i) := (h.self b i).empty
  have a := (h.c.prod h.d_raw).comp smooth_splitHigh
  have p : g.Driven 0 k r (fun _ _ => high pump) := .fixed g h.c.rate (high_cm h.bg.smooth)
  have q : g.Driven 0 k r (fun b i => high (mix f x y y b i - pump)) := by
    refine (a.sub p).congr (fun b i => high_cm ((bk b i).smooth.sub h.bg.smooth)) ?_
    intro b i w _
    rw [high_sub (bk b i).smooth h.bg.smooth]
    exact congrArg (· - _) (gauging_high ..).symm
  exact (q.gain gain_halfC₂
    (fun b i => high_before (bk b i).smooth h.bg.smooth (bk b i).before)).congr
    (fun b i => (h.step b i).output.cm_c)
    (fun b i => by simpa only [mix, walkC, walkS, capNext] using (h.step b i).cap.symm)

lemma d_mix : g.Driven 0 k r (mix f x y z) :=
  (h.next_c.base.prod ((h.next_c.jet.comp Expr.highRow_smooth).prod h.d_raw)).comp
    smooth_resplitAt

lemma d_res : g.Driven 0 k r (fun b i => residual (mix f x y z b i)) := by
  have u := h.d_sample
    ((h.joint.phase_c.prod h.joint.phase_resid).comp smooth_toRawError)
  have v := (h.s.base.prod (h.d_slope.prod u.base)).comp smooth_errorWarp
  refine ((h.next_c.base.prod v).comp smooth_toPhaseError).congr
    (fun b i => residual_cm (h.d_mix.cm b i)) ?_
  intro b i p hp
  let a := (h.self b i).arg
  exact (residual_gauging (h.s.cm b i) (h.next_c.cm b i)
    (h.src (x i)).smooth (a.small _ hp) (a.dense hp)).symm

/-- Second gain, using the resplit with improved c. -/
lemma d_target : g.Driven 1 k r (fun b i => verticalTarget (mix f x y z b i)) :=
  h.d_mix.target h.bg.smooth h.d_res (fun b i => (h.mixed b i).empty.before)

lemma d_force : g.Driven 1 k r (fun b i p =>
    verticalTarget (mix f x y z b i) p 0 + insertJ (ESU.I₀ p) (walkC z b i p 0)) :=
  (h.d_target.comp (contDiff_apply ℝ TAlg 0)).add
    (((Gear.Driven.fixed g h.s.rate (toRaw_cm h.bg.smooth)).prod h.next_c).comp cm_insert)

/-- The velocity prescription therefore preserves the gain. -/
lemma next_s : g.Driven 1 k r (fun b i => Ederiv 0 (walkS z b i)) := by
  have a := h.joint.to_raw.comp smooth_diff
  obtain ⟨K, hK, mK, e⟩ := h.positioned.range_values a
  obtain ⟨L, hL, mL⟩ := h.s.peak.compact
  obtain ⟨D, hD, mD⟩ := h.d_force.peak.compact
  refine (h.s.prod ((h.d_sample a).prod h.d_force)).follow (hL.prod (hK.prod hD))
    (fun b i _ hp => ⟨mL b i hp, mK b i hp, mD b i hp⟩)
    (fun v hv => smooth_drive ?_)
    (fun b i => (h.step b i).output.cm.Ederiv _)
    (fun b i p hp => by
      simpa only [velocity, pair_s, pair_c, mix, sample, Function.comp_apply, walkS, walkC] using
        (h.step b i).dt (show p ∈ through (g.t i) from ⟨hp.1.2, hp.2⟩))
  obtain ⟨⟨u,p⟩, hp, he⟩ := e _ hv.2.1
  rw [← he, cofr_diff, toRaw_cof]
  exact (h.src u).det _ hp

end Tick

end

/-! ## Estimates in a single norm -/

def bill (k : ℕ) (t : ℝ) (y : Path) :=
  cost (k+1) (-1) t y.s + cost k (-1) t y.c

def pathDt (y : Path) := pair (Ederiv 0 y.s) (Ederiv 0 y.c)

variable {k : ℕ} {t R : ℝ} {y z : Path}

lemma Change.joint_cm (h : Change t y.s y.c) : Cm ESU ∞ y :=
  h.cm.prodMk h.cm_c

lemma Change.joint_zero (h : Change t y.s y.c) : EqOn y 0 (through 0) :=
  fun _ hp => Prod.ext (h.zero hp) (h.zero_c hp)

lemma s_cm (hy : Cm ESU ∞ y) : Cm ESU ∞ y.s := hy.fst

lemma c_cm (hy : Cm ESU ∞ y) : Cm ESU ∞ y.c := hy.snd

lemma s_le_bill : cost (k+1) (-1) t y.s ≤ bill k t y :=
  le_add_of_nonneg_right cost_nonneg

lemma c_le_bill : cost k (-1) t y.c ≤ bill k t y :=
  le_add_of_nonneg_left cost_nonneg

lemma bill_nonneg : 0 ≤ bill k t y := add_nonneg cost_nonneg cost_nonneg

lemma bill_congr (h : EqOn y z (through t)) : bill k t y = bill k t z := by
  have e : EqOn y z (iSlab (Icc (-1) t)) := fun _ hp => h ⟨hp.1.2, hp.2⟩
  exact congrArg₂ (· + ·) (cost_congr (fun _ hp => congrArg Prod.fst (e hp)))
    (cost_congr (fun _ hp => congrArg Prod.snd (e hp)))

lemma bill_zero : bill k t 0 = 0 :=
  (congrArg₂ (· + ·) cost_zero cost_zero).trans (add_zero _)

lemma bill_neg : bill k t (-y) = bill k t y :=
  congrArg₂ (· + ·) cost_neg cost_neg

lemma bill_symm : bill k t (y-z) = bill k t (z-y) :=
  (congrArg (bill k t) (neg_sub z y).symm).trans bill_neg

lemma bill_add (hy : Cm ESU ∞ y) (hz : Cm ESU ∞ z) :
    bill k t (y+z) ≤ bill k t y + bill k t z :=
  (add_le_add (cost_add (s_cm hy) (s_cm hz)) (cost_add (c_cm hy) (c_cm hz))).trans
    (add_add_add_comm ..).le

lemma bill_mono (hy : Cm ESU ∞ y) {a} (ha : a ≤ t) :
    bill k a y ≤ bill k t y :=
  add_le_add (cost_mono (s_cm hy) le_rfl ha) (cost_mono (c_cm hy) le_rfl ha)

lemma bill_triangle {w} (hy : Cm ESU ∞ y) (hw : Cm ESU ∞ w) (hz : Cm ESU ∞ z) :
    bill k t (y-z) ≤ bill k t (y-w) + bill k t (w-z) := by
  calc
    _ = bill k t ((y-w)+(w-z)) := by rw [sub_add_sub_cancel]
    _ ≤ _ := bill_add (hy.sub hw) (hw.sub hz)

lemma pathDt_sub (hy : Cm ESU ∞ y) (hz : Cm ESU ∞ z) :
    pathDt (y-z) = pathDt y - pathDt z := by
  funext p
  refine Prod.ext (frD_sub ESU.frame ((s_cm hy p).of_le (by decide))
    ((s_cm hz p).of_le (by decide)) 0) (frD_sub ESU.frame ((c_cm hy p).of_le (by decide))
    ((c_cm hz p).of_le (by decide)) 0)

lemma bill_sup [LocalPWAPI] (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t}, 0 ≤ t → ∀ {y : Path}, Cm ESU ∞ y →
      DSup k y (panel t) (C * bill (k+3) t y) := by
  obtain ⟨B, hB, b⟩ := cost_sup (E := TAlg) k
  obtain ⟨D, hD, d⟩ := cost_sup (E := Frm LorAlg) k
  refine ⟨max B D, hB.trans (le_max_left ..), fun {t} ht {y} hy w hw p hp => ?_⟩
  have hl : -1 + 1 / 4 ≤ t := by rarith [ht]
  have e : Ederivs w y p = (Ederivs w y.s p, Ederivs w y.c p) :=
    ESU.isDFrame.frDs_prodMk w ((s_cm hy p).of_le (WithTop.coe_le_coe.mpr le_top))
      ((c_cm hy p).of_le (WithTop.coe_le_coe.mpr le_top))
  rw [e]
  apply max_le
  · exact (b hl (s_cm hy) w hw p hp).trans (mul_le_mul (le_max_left ..)
      ((cost_order (Nat.le_succ _)).trans s_le_bill) cost_nonneg (hB.trans (le_max_left ..)))
  · exact (d hl (c_cm hy) w hw p hp).trans (mul_le_mul (le_max_right ..)
      c_le_bill cost_nonneg (hD.trans (le_max_right ..)))

lemma bill_vanish [LocalPWAPI] (ht : 0 ≤ t) (hy : Cm ESU ∞ y)
    (h : bill 3 t y ≤ 0) (hz : EqOn y 0 (through 0)) : EqOn y 0 (through t) := by
  obtain ⟨C, hC, c⟩ := bill_sup 0
  intro p hp
  rcases le_total p.1 0 with hp' | hp'
  · exact hz ⟨hp', hp.2⟩
  · have hm : p ∈ panel t := ⟨⟨le_trans (by norm_num) hp', hp.1⟩, hp.2⟩
    exact norm_le_zero_iff.mp ((c ht hy [] le_rfl p hm).trans
      (mul_nonpos_of_nonneg_of_nonpos hC h))

variable {X : Type} [TopologicalSpace X]

lemma bill_continuous {v : X → Path} (h : Joint univ v) (k t) :
    Continuous (fun x => bill k t (v x)) :=
  (cost_continuous (h.fst.mono (subset_univ _)) _).add
    (cost_continuous (h.snd.mono (subset_univ _)) _)

/-! ## Consequences in classical form -/

private structure Duty (g : Gear ι) (k : ℕ) (r : ι → ℝ) (y : Walk ι) : Prop where
  self (b) : Pays r (fun i => bill k (g.t i) (y b i))
  diff : Pays (g.δ * r) (fun i => bill k (g.t i) (gap y i))

variable [Primitive] [StagePt] [Kinematics] [ChangeAPI] [RawAPI] [SplitAPI] [Recovery]
  [LocalPWAPI]

private lemma pay_step [CompactSpace X]
    (bg : Ambient) {f : X → ESU → Phase}
    (src : ∀ a, Source R (f a)) (hf : Joint (rangeTop (fun _ => R)) f)
    {g : Gear ι} (ht : ∀ i, g.t i < R) {x : ι → X} {y z : Walk ι}
    (step : ∀ b i, Step R (f (x i)) (g.t i) (y b i) (z b i))
    (he : y true = y false ∨ ∃ a, ∀ i, x i = a)
    {r} (hr : ∀ i, 1 ≤ r i)
    (l : Duty g 3 1 y) (u : Duty g k r y) :
    Duty g k r (fun b i => pathDt (z b i)) := by
  have ds {k r} (h : Duty g k r y) : g.Load (k+1) r (walkS y) :=
    ⟨fun b i => (step b i).input.cm,
      fun b => (h.self b).mono (fun _ => s_le_bill),
      h.diff.mono (fun i => s_le_bill (y := gap y i))⟩
  have dc {k r} (h : Duty g k r y) : g.Load k r (walkC y) :=
    ⟨fun b i => (step b i).input.cm_c,
      fun b => (h.self b).mono (fun _ => c_le_bill),
      h.diff.mono (fun i => c_le_bill (y := gap y i))⟩
  have t : Tick R f x g k r y z :=
    ⟨bg, src, hf, ht, step, he.imp_left (fun e => by unfold walkS; rw [e]),
      ⟨hr, ds l, ds u⟩, ⟨hr, dc l, dc u⟩⟩
  have a := t.next_s.high
  have b := (t.next_c.deriv 0).high
  exact ⟨fun j => (a.self j).add (b.self j), a.diff.add b.diff⟩

set_option genSizeOf false in
set_option genInjectivity false in
private structure Trial (R : ℝ) (f : X → ESU → Phase) (B : ℝ) where
  t : ℝ
  x : X
  y : Path
  z : Path
  time : t ∈ Ico 0 R
  step : Step R (f x) t y z
  low : bill 3 t y ≤ B

/-- Growth estimate for one step. -/
lemma growth [CompactSpace X]
    (bg : Ambient) {f : X → ESU → Phase}
    (src : ∀ a, Source R (f a)) (hf : Joint (rangeTop (fun _ => R)) f)
    (B : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x t y z}, t ∈ Ico 0 R → Step R (f x) t y z →
      bill 3 t y ≤ B →
      bill k t (pathDt z) ≤ C * (1 + bill k t y) := by
  let I := Trial R f B
  let g : Gear I :=
    ⟨Trial.t, fun i => i.time.1, ⟨_, fun i => i.time.2.le⟩, 0, fun _ => le_rfl⟩
  let y : Walk I := fun _ => Trial.y
  let z : Walk I := fun _ => Trial.z
  let r (i : I) := 1 + bill k i.t i.y
  have mk {r k} (h : Pays r (fun i : I => bill k i.t i.y)) :
      Duty g k r y :=
    ⟨fun _ => h, Pays.of_zero (fun i => by
      rw [show gap y i = 0 from sub_self _, bill_zero])⟩

  have l : Duty g 3 1 y := mk (Pays.of_bound (fun _ => le_rfl) Trial.low)
  have u : Duty g k r y := mk (Pays.of_le (fun _ => le_add_of_nonneg_left zero_le_one))
  have h := pay_step bg src hf (x := Trial.x) (z := z) (fun i => i.time.2)
    (fun _ i => i.step) (.inl rfl) (fun _ => le_add_of_nonneg_right bill_nonneg) l u
  obtain ⟨C, hC, c⟩ := h.self true
  exact ⟨C, hC, fun ht s b => c ⟨_, _, _, _, ht, s, b⟩⟩

set_option genSizeOf false in
set_option genInjectivity false in
private structure Matchup (R : ℝ) (f : ESU → Phase) (B : ℝ) where
  t : ℝ
  y : Bool → Path
  z : Bool → Path
  time : t ∈ Ico 0 R
  step (b) : Step R f t (y b) (z b)
  low (b) : bill 3 t (y b) ≤ B

/-- Lipschitz estimate at low order. -/
lemma difference (bg : Ambient) {f} (src : Source R f) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t y z y' z'}, t ∈ Ico 0 R →
      Step R f t y z → Step R f t y' z' →
      bill 3 t y ≤ B → bill 3 t y' ≤ B →
      bill 3 t (pathDt (z-z')) ≤ C * bill 3 t (y-y') := by
  let I := Matchup R f B
  let y : Walk I := fun b i => i.y b
  let z : Walk I := fun b i => i.z b

  let g : Gear I :=
    ⟨Matchup.t, fun i => i.time.1, ⟨_, fun i => i.time.2.le⟩,
      fun i => bill 3 i.t (gap y i), fun _ => bill_nonneg⟩
  have l : Duty g 3 1 y :=
    ⟨fun b => Pays.of_bound (fun _ => le_rfl) (fun i => i.low b),
      by rw [mul_one]; exact Pays.of_le (fun _ => le_rfl)⟩
  have h := pay_step bg (X := Unit) (fun _ => src) (Along.fixed src.smooth)
    (x := fun _ => ()) (z := z) (fun i => i.time.2) (fun b i => i.step b)
    (.inr ⟨(), fun _ => rfl⟩) (r := 1) (fun _ => le_rfl) l l
  have d := h.diff
  rw [mul_one] at d
  obtain ⟨C, hC, c⟩ := d
  refine ⟨C, hC, fun {t y z y' z'} ht s s' b b' => ?_⟩
  rw [pathDt_sub s.output.joint_cm s'.output.joint_cm]
  exact c ⟨t, fun j => if j then y else y', fun j => if j then z else z', ht,
    by rintro (_|_); exact s'; exact s, by rintro (_|_); exact b'; exact b⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map
