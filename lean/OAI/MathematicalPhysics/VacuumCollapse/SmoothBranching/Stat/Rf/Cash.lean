module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.VertexAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Raw prices of the vertices: reduction to cash

We use a simple representation ('cash'): a finite sum of terms
given by products of scalar spatial fields. Taking spatial derivatives
as well, this representation allows both supremum/L² estimates and
rapid frequency localization with mismatch. It also solves the cubic
split pricing problem, using Parseval to factor across the split
and invoking cubature.

We use this for raw estimates and again in the local normal form
(pricing errors in a spatial composition).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Cash

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Micro Ultra Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section

/-! ## Scalar charges -/

abbrev Fld := V 3 → ℂ

variable {M S A B : Hy ℝ} {f g : Hy Fld} {b : Budget}

/-- One derivative at scale M, sup. -/
structure Wide (b : Budget) (M : Hy ℝ) (f : Hy Fld) (A : Hy ℝ) : Prop where
  nice : NicePer f
  val (x : Hy (V 3)) : ‖f x‖ ≲[b] A
  d (i : Fin 3) (x : Hy (V 3)) : ‖pd i f x‖ ≲[b] M * A

/-- One derivative at scale M, L². -/
structure Tall (b : Budget) (M : Hy ℝ) (f : Hy Fld) (A : Hy ℝ) : Prop where
  nice : NicePer f
  val : OBall b (sob 0) (analyze f) A
  d (i : Fin 3) : OBall b (sob 0) (analyze (pd i f)) (M * A)

theorem Wide.trans (h : Wide b M f A) (hA : A ≲[b] B) : Wide b M f B :=
  ⟨h.nice, fun x => (h.val x).trans hA, fun i x => (h.d i x).trans (.mul .rfl hA)⟩

theorem Tall.trans (h : Tall b M f A) (hA : A ≲[b] B) : Tall b M f B :=
  ⟨h.nice, h.val.trans hA, fun i => (h.d i).trans (.mul .rfl hA)⟩

theorem nice_mul (hf : NicePer f) (hg : NicePer g) : NicePer (f * g) :=
  hf.bilinear hg (ContinuousLinearMap.mul ℝ ℂ)

theorem nice_c1 (hf : NicePer f) : Ev (ContDiff ℝ 1 f) := by
  simpa using hf.smooth 1

private theorem sup_l2 (hf : NicePer f) (hg : NicePer g)
    (ha : ∀ x : Hy (V 3), ‖f x‖ ≲[b] A)
    (hb : OBall b (sob 0) (analyze g) B) :
    OBall b (sob 0) (analyze (f * g)) (A * B) := by
  simp only [sob_zero] at hb ⊢
  refine ((rBd_mulOp_sup hf.continuous ha).ap hb).congr ?_
  filter_upwards [hf.continuous, hg.continuous] with _ hf hg
  exact mulOp_analyze (memLp_tvol hf _) (memLp_tvol hg _)

theorem Wide.mul_tall (hf : Wide b M f A) (hg : Tall b M g B) : Tall b M (f * g) (A * B) := by
  refine ⟨nice_mul hf.nice hg.nice, sup_l2 hf.nice hg.nice hf.val hg.val, fun i => ?_⟩
  have h := sup_l2 (hf.nice.pd i) hg.nice (hf.d i) hg.val
  have g' := sup_l2 hf.nice (hg.nice.pd i) hf.val (hg.d i)
  refine ((h.trans ?_).add (g'.trans ?_)).congr ?_
  · ugrow []
  · ugrow []
  · filter_upwards [nice_c1 hf.nice, nice_c1 hg.nice] with _ hf hg
    rw [← map_add]
    exact congrArg _ (funext fun _ =>
      (pd_mul (hf.differentiable one_ne_zero _) (hg.differentiable one_ne_zero _)).symm)

theorem Tall.first (hf : Tall b M f A) (hm : Ev (1 ≤ M)) :
    OBall b (sob 1) (analyze f) (M * A) := by
  have h := (hf.val.trans (s := M * A) (by ugrow [hm])).tor_analyze hf.nice.per hf.nice.continuous
  simpa only [zero_add] using (h.tor_pd_up (nice_c1 hf.nice) (fun i =>
    (hf.d i).tor_analyze (hf.nice.pd i).per (hf.nice.pd i).continuous)).tor_analyze

theorem Tall.of_first (hf : NicePer f)
    (h : OBall b (sob 0) (analyze f) A)
    (h' : OBall b (sob 1) (analyze f) (M * A)) :
    Tall b M f A :=
  ⟨hf, h, fun i => by simpa only [sub_self] using
    ((h'.tor_analyze hf.per hf.continuous).tor_pd_down (nice_c1 hf) i).tor_analyze⟩

/-! ### Waves as carriers -/

/-- Scalar field localized at a single frequency (sharp width). -/
structure Carrier (j : Hy (Λ 3)) (f : Hy Fld) (A : Hy ℝ) : Prop where
  nice : NicePer f
  entry (k : Hy (Λ 3)) (d : ℝ) :
    brk (freq (k - j)) ^ d * ‖analyze f k‖ ≲[sharp] A

namespace Carrier

variable {j k l : Hy (Λ 3)}

theorem trans (h : Carrier j f A) (ha : A ≲[sharp] B) :
    Carrier j f B :=
  ⟨h.nice, fun k d => (h.entry k d).trans ha⟩

theorem smul (h : Carrier j f A) (z : Hy ℂ) :
    Carrier j (z • f) (‖z‖ * A) := by
  refine ⟨nice_mul (f := fun _ => z)
    ⟨.of_forall (fun _ _ => rfl), fun _ => .of_forall contDiff_const⟩ h.nice, fun k d => ?_⟩
  simp only [map_smul, Pi.smul_apply, norm_smul]
  ugrow [h.entry k d]

theorem demod (h : Carrier j f A) :
    RPer sharp.Bound (fun x => osc (-j) x * f x) A := by
  have hn : NicePer (fun x => osc (-j) x * f x) :=
    nice_mul (f := osc (-j)) ⟨.of_forall (tper_osc _), fun _ => .of_forall (contDiff_osc _)⟩ h.nice
  have hd : RArr sharp.Bound (analyze fun x => osc (-j) x * f x) A :=
    rArr_iff_coord.mpr fun d k => by
      simpa only [sob_apply, analyze_osc_mul, sub_neg_eq_add, add_sub_cancel_right]
        using h.entry (k + j) d
  exact hd.synth.congr hn.synth_analyze

theorem mul (hf : Carrier j f A) (hg : Carrier k g B) :
    Carrier (j + k) (f * g) (A * B) := by
  have h : RPer sharp.Bound (fun x => osc (-(j + k)) x * (f * g) x) (A * B) := by
    refine (hf.demod.bilinear hg.demod (ContinuousLinearMap.mul ℝ ℂ)).congr ?_
    exact .of_forall (funext fun _ => by rw [neg_add, osc_add]; exact mul_mul_mul_comm ..)
  refine ⟨nice_mul hf.nice hg.nice, fun l d => ?_⟩
  simpa only [sob_apply, analyze_osc_mul, sub_neg_eq_add, sub_add_cancel] using
    rArr_iff_coord.mp h.analyze d (l - (j + k))

end Carrier

def weight (M : ℝ) (j : Λ 3) : ℝ := 1 + brk (freq j) / M

variable {j k l : Hy (Λ 3)}

theorem weight_one (hm : Ev (1 ≤ M)) (j : Hy (Λ 3)) :
    Ev (1 ≤ weight M j) :=
  hm.mono fun h => le_add_of_nonneg_right (div_nonneg (brk_pos _).le (zero_le_one.trans h))

def Near (M : Hy ℝ) (j : Hy (Λ 3)) : Prop := brk (freq j) ≲[sharp] M

theorem Near.add (hj : Near M j) (hk : Near M k) : Near M (j + k) :=
  .trans (.of_le (.of_forall (brk_pos _).le)
    (.of_forall (by intro; rw [freq_add]; exact brk_add_le ..))) (Budget.Bound.add hj hk)

private theorem weight_shift (hm : Ev (1 ≤ M)) (hk : Near M k) :
    weight M j ≲[sharp] weight M l * brk (freq (j - k - l)) := by
  have h₁ : Ev (0 < brk (freq j)) := .of_forall (brk_pos _)
  have h₂ : Ev (0 < brk (freq l)) := .of_forall (brk_pos _)
  have h₃ : Ev (1 ≤ brk (freq (j - k - l))) := .of_forall (one_le_brk _)
  have e : Ev (brk (freq j) ≤ brk (freq (j - k - l)) + brk (freq l) + brk (freq k)) :=
    .of_forall (by
      intro
      simp only [freq_sub]
      have brk_sub_bound (x y : V 3) : brk x ≤ brk (x - y) + brk y := by
        simpa using brk_add_le (x - y) y
      exact (brk_sub_bound _ _).trans (add_le_add_left (brk_sub_bound _ _) _))
  unfold Near at hk
  unfold weight
  ugrow [hm, h₁, h₂, h₃, hk, e]

private theorem weight_bot (hm : Ev (1 ≤ M)) : weight M 0 ≲[sharp] 1 := by
  simp only [weight, freq_zero, brk_zero]
  ugrow [hm]

private theorem weight_shift_bot (hm : Ev (1 ≤ M)) (hk : Near M k) :
    weight M j ≲[sharp] brk (freq (j - k)) := by
  have h := weight_shift (l := 0) (j := j) hm hk
  simp only [sub_zero] at h
  ugrow [h, weight_bot hm]

theorem Carrier.weighted (hf : Carrier k f 1) (hm : Ev (1 ≤ M)) (hk : Near M k)
    (j : Hy (Λ 3)) (d : ℝ) :
    weight M j * ‖analyze f j‖ ≲[sharp] 1 / brk (freq (j - k)) ^ d := by
  have h := hf.entry j (d + 1)
  simp only [Real.rpow_add (brk_pos _), Real.rpow_one] at h
  have hp : Ev (0 < brk (freq (j - k)) ^ d) := .of_forall (Real.rpow_pos_of_pos (brk_pos _) _)
  ugrow [hp, h, weight_shift_bot (j := j) hm hk]

/-! ## Cash -/

variable {I : Type}

def redeem (v : Port I → Fld) (f : Fld) : FSeq 3 I :=
  fun i => analyze (f * v i) 0

/-- Output charge, carrying a cost S at scale M. -/
structure Bill (M : Hy ℝ) (v : Hy (Port I → Fld)) (S : Hy ℝ) : Prop where
  carrier (i : Hy (Port I)) : Carrier (-i.1) (v i) (weight M i.1 * S)
  pay {b : Budget} (hb : sharp ≤ b) {f : Hy Fld} {A : Hy ℝ} :
    Tall b M f A → OBall b 1 (redeem v f) (S * A)

/-- Unit-value input charge at scale M. -/
structure Coin (M : Hy ℝ) (a : Hy (FSeq 3 I → Fld)) : Prop where
  carrier (i : Hy (Port I)) : Carrier i.1 (a (unit i)) 1
  wide {b : Budget} {u : Hy (FSeq 3 I)} {A : Hy ℝ} :
    sharp ≤ b → Peak b u A → Wide b M (a u) A
  tall {b : Budget} {u : Hy (FSeq 3 I)} {A : Hy ℝ} :
    sharp ≤ b → OBall b 1 u A → Tall b M (a u) A

namespace Bill

variable {v : Hy (Port I → Fld)}

theorem trans (hv : Bill M v S) {T : Hy ℝ} (h : S ≲[sharp] T) : Bill M v T where
  carrier i := (hv.carrier i).trans (.mul .rfl h)
  pay hb _ _ hf := (hv.pay hb hf).trans (.mul (h.mono hb) .rfl)

theorem redeem_smul (z : ℂ) (v : Port I → Fld) (f) : redeem (z • v) f = z • redeem v f := by
  funext i
  simp [redeem]

theorem smul (hv : Bill M v S) (z : Hy ℂ) : Bill M (z • v) (‖z‖ * S) where
  carrier i := ((hv.carrier i).smul z).trans (by ugrow [])
  pay hb _ _ hf := by
    simp only [redeem_smul]
    exact ((hv.pay hb hf).smul .rfl).trans (by ugrow [])

/-- Right half of split. -/
theorem right (hv : Bill M v S) (hf : Carrier k f 1)
    (hm : Ev (1 ≤ M)) (hk : Near M k) (i : Hy (Port I)) (l : Hy (Λ 3)) (d : ℝ) :
    ‖analyze (f * v i) (-l)‖ ≲[sharp] weight M l * S / brk (freq (i.1 - k - l)) ^ d := by
  have h := (hf.mul (hv.carrier i)).entry (-l) (d + 1)
  have e (k l j : Λ 3) : -l - (k + -j) = j - k - l := by abel
  simp only [e, one_mul, Real.rpow_add (brk_pos _), Real.rpow_one] at h
  have hp : Ev (0 < brk (freq (i.1 - k - l))) := .of_forall (brk_pos _)
  have hpd : Ev (0 < brk (freq (i.1 - k - l)) ^ d) := hp.mono fun h => Real.rpow_pos_of_pos h _
  ugrow [h, hp, hpd, weight_shift (j := i.1) (l := l) hm hk]

theorem entry (hv : Bill M v S) (hf : Carrier k f 1)
    (hm : Ev (1 ≤ M)) (hk : Near M k) (i : Hy (Port I)) (d : ℝ) :
    ‖redeem v f i‖ ≲[sharp] S / brk (freq (i.1 - k)) ^ d := by
  have h := hv.right hf hm hk i 0 d
  simp only [neg_zero, sub_zero] at h
  unfold redeem
  ugrow [h, weight_bot hm]

end Bill

abbrev Tender (Y : Type) := Hy (Y → Fld) → Prop

/-- A finite-sum cash representation. `P` specifies allowed factors. -/
def Paid {Y : Type} (P : Tender Y) (M : Hy ℝ) (H : Hy (Y → FSeq 3 I)) (S : Hy ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (v : J → Hy (Port I → Fld)) (a : J → Hy (Y → Fld)),
    (∀ j, Bill M (v j) S) ∧ (∀ j, P (a j)) ∧
    Ev (∀ y, H y = ∑ j, redeem (v j) (a j y))

def tenderProd {Y Z : Type} (P : Tender Y) (Q : Tender Z) : Tender (Y × Z) :=
  fun a => ∃ x : Hy (Y → Fld), ∃ y : Hy (Z → Fld), P x ∧ Q y ∧ Ev (∀ p, a p = x p.1 * y p.2)

local infixr:70 " ⊗ " => tenderProd

/-- Binary cash representation. -/
abbrev Pair (M : Hy ℝ) (H : Hy (FSeq 3 I → FSeq 3 I → FSeq 3 I)) (S : Hy ℝ) : Prop :=
  Paid (Coin M ⊗ Coin M) M (fun p => H p.1 p.2) S

/-- Ternary cash representation. -/
abbrev Triple (M : Hy ℝ) (H : Hy (FSeq 3 I → FSeq 3 I → FSeq 3 I → FSeq 3 I)) (S : Hy ℝ) : Prop :=
  Paid (Coin M ⊗ Coin M ⊗ Coin M) M (fun p => H p.1 p.2.1 p.2.2) S

namespace Paid

variable {Y Z : Type} {P : Tender Y} {Q : Tender Z} {H H' : Hy (Y → FSeq 3 I)}

theorem congr (h : Paid P M H S) (e : Ev (∀ y, H y = H' y)) :
    Paid P M H' S :=
  let ⟨_, _, _, _, hv, ha, he⟩ := h
  ⟨_, _, _, _, hv, ha, (he.and e).mono fun h y => (h.2 y).symm.trans (h.1 y)⟩

theorem trans (h : Paid P M H S) (hS : S ≲[sharp] A) : Paid P M H A :=
  let ⟨_, _, _, _, hv, ha, he⟩ := h
  ⟨_, _, _, _, fun j => (hv j).trans hS, ha, he⟩

theorem add (h : Paid P M H S) (h' : Paid P M H' S) : Paid P M (fun y => H y + H' y) S := by
  obtain ⟨J, _, v, a, hv, ha, he⟩ := h
  obtain ⟨J', _, v', a', hv', ha', he'⟩ := h'
  refine ⟨J ⊕ J', inferInstance, Sum.elim v v', Sum.elim a a', ?_, ?_, ?_⟩
  · rintro (j | j)
    · exact hv j
    · exact hv' j
  · rintro (j | j)
    · exact ha j
    · exact ha' j
  · filter_upwards [he, he'] with _ he he' y
    rw [he, he', Fintype.sum_sum_type]
    rfl

theorem smul (h : Paid P M H S) (c : ℂ) : Paid P M (fun y => c • H y) S := by
  obtain ⟨J, _, v, a, hv, ha, he⟩ := h
  refine ⟨J, inferInstance, (fun j => c • v j), a,
    (fun j => ((hv j).smul c).trans (.mul_left (.const _) .rfl)), ha, ?_⟩
  filter_upwards [he] with _ he y
  simp only [he, Bill.redeem_smul, Finset.smul_sum]

theorem pull (h : Paid P M H S) (p : Z → Y)
    (hp : ∀ a : Hy (Y → Fld), P a → Q (fun z => a (p z))) :
    Paid Q M (fun z => H (p z)) S :=
  let ⟨J, _, v, a, hv, ha, he⟩ := h
  ⟨J, _, v, fun j => (fun z => a j (p z)), hv, fun j => hp _ (ha j), he.mono fun h z => h (p z)⟩

theorem pay (h : Paid P M H S) (hb : sharp ≤ b) (y : Hy Y)
    (hg : ∀ a : Hy (Y → Fld), P a → Tall b M (a y) A) :
    OBall b 1 (H y) (S * A) := by
  obtain ⟨J, _, v, a, hv, ha, he⟩ := h
  exact (RBall.sum (fun j _ => (hv j).pay hb (hg _ (ha j)))).congr
    (he.mono fun h => (h y).symm)

private theorem sum_bd {J : Type} {z : Hy (J → ℂ)}
    (h : ∀ j : J, ‖z j‖ ≲[b] A) (s : Finset J) : ‖∑ j ∈ s, z j‖ ≲[b] A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, norm_zero]; exact .zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
      ((h j).add ih)

theorem mismatch (h : Paid P M H S) (hm : Ev (1 ≤ M)) (hk : Near M k)
    (y : Hy Y) (hg : ∀ a : Hy (Y → Fld), P a → Carrier k (a y) 1)
    (i : Hy (Port I)) (d : ℝ) :
    ‖H y i‖ ≲[sharp] S / brk (freq (i.1 - k)) ^ d := by
  obtain ⟨J, _, v, a, hv, ha, he⟩ := h
  have e : Ev (‖H y i‖ = ‖∑ j, redeem (v j) (a j y) i‖) :=
    he.mono fun h => by beta_reduce at h; rw [h, Finset.sum_apply]
  exact .trans (.of_ev_eq e)
    (sum_bd (fun j => (hv j).entry (hg _ (ha j)) hm hk i d) _)

end Paid

variable {F : Hy (FSeq 3 I → FSeq 3 I → FSeq 3 I)}
  {G : Hy (FSeq 3 I → FSeq 3 I → FSeq 3 I → FSeq 3 I)}

theorem Tall.congr (h : Tall b M f A) (e : Ev (f = g)) : Tall b M g A :=
  ⟨h.nice.congr e, h.val.congr (e.mono fun h => by rw [h]),
    fun i => (h.d i).congr (e.mono fun h => by rw [h])⟩

theorem Carrier.congr (h : Carrier j f A) (e : Ev (f = g)) : Carrier j g A :=
  ⟨h.nice.congr e, fun k d =>
    .trans (.of_ev_eq (e.mono fun h => by rw [h])) (h.entry k d)⟩

theorem Pair.swap (h : Pair M F S) : Pair M (fun v u => F u v) S := by
  refine h.pull Prod.swap ?_
  rintro a ⟨x, y, hx, hy, e⟩
  exact ⟨y, x, hy, hx, e.mono fun g p => (g p.swap).trans (mul_comm ..)⟩

theorem Triple.swap₁₂ (h : Triple M G S) : Triple M (fun v u w => G u v w) S := by
  refine h.pull (fun p : FSeq 3 I × FSeq 3 I × FSeq 3 I => (p.2.1, p.1, p.2.2)) ?_
  rintro a ⟨x, g, hx, ⟨y, z, hy, hz, e⟩, e'⟩
  refine ⟨y, (fun p => x p.1 * z p.2), hy, ⟨x, z, hx, hz, .of_forall (fun _ => rfl)⟩, ?_⟩
  filter_upwards [e, e'] with _ e e' p
  simp only [e', e]
  rw [mul_left_comm]

theorem Triple.swap₂₃ (h : Triple M G S) : Triple M (fun u w v => G u v w) S := by
  refine h.pull (fun p : FSeq 3 I × FSeq 3 I × FSeq 3 I => (p.1, p.2.2, p.2.1)) ?_
  rintro a ⟨x, g, hx, ⟨y, z, hy, hz, e⟩, e'⟩
  refine ⟨x, (fun p => z p.1 * y p.2), hx, ⟨z, y, hz, hy, .of_forall (fun _ => rfl)⟩, ?_⟩
  filter_upwards [e, e'] with _ e e' p
  simp only [e', e]
  rw [mul_comm (y _)]

variable {u v w : Hy (FSeq 3 I)} {C : Hy ℝ}

theorem Pair.bound (h : Pair M F S) (hb : sharp ≤ b)
    (hu : Peak b u A) (hv : OBall b 1 v B) :
    OBall b 1 (F u v) (S * A * B) := by
  simp only [mul_assoc]
  refine h.pay hb (u, v) ?_
  rintro a ⟨x, y, hx, hy, e⟩
  exact ((hx.wide hb hu).mul_tall (hy.tall hb hv)).congr (e.mono fun e => (e (u, v)).symm)

theorem Triple.bound (h : Triple M G S) (hb : sharp ≤ b)
    (hu : Peak b u A) (hv : Peak b v B) (hw : OBall b 1 w C) :
    OBall b 1 (G u v w) (S * A * B * C) := by
  simp only [mul_assoc]
  refine h.pay hb (u, v, w) ?_
  rintro a ⟨x, g, hx, ⟨y, z, hy, hz, e⟩, e'⟩
  refine ((hx.wide hb hu).mul_tall
    ((hy.wide hb hv).mul_tall (hz.tall hb hw))).congr ?_
  filter_upwards [e, e'] with _ e e'
  beta_reduce at *
  rw [e', e]

theorem Carrier.mul_one (hf : Carrier j f 1) (hg : Carrier k g 1) :
    Carrier (j + k) (f * g) 1 := by
  simpa only [_root_.mul_one] using hf.mul hg

variable {a b' c : Hy (Port I)}

private theorem freq_quad (j k l : Λ 3) :
    freq j - freq k - freq l = freq (j - (k + l)) := by
  rw [freq_sub, freq_add, ← sub_sub]

theorem Pair.entry (h : Pair M F S) (hm : Ev (1 ≤ M))
    (ha : Near M a.1) (hb : Near M b'.1) (i : Hy (Port I)) (d : ℝ) :
    ‖F (unit a) (unit b') i‖ ≲[sharp] S / brk (freq i.1 - freq a.1 - freq b'.1) ^ d := by
  simp only [freq_quad]
  refine h.mismatch hm (ha.add hb) (unit a, unit b') ?_ i d
  rintro t ⟨x, y, hx, hy, e⟩
  exact ((hx.carrier a).mul_one (hy.carrier b')).congr
    (e.mono fun e => (e (_, _)).symm)

theorem Triple.entry (h : Triple M G S) (hm : Ev (1 ≤ M))
    (ha : Near M a.1) (hb : Near M b'.1) (hc : Near M c.1) (i : Hy (Port I)) (d : ℝ) :
    ‖G (unit a) (unit b') (unit c) i‖ ≲[sharp]
      S / brk (freq i.1 - freq a.1 - freq b'.1 - freq c.1) ^ d := by
  simp only [sub_sub, add_assoc, ← freq_sub]
  refine h.mismatch hm (ha.add (hb.add hc)) (unit a, unit b', unit c) ?_ i d
  rintro t ⟨x, g, hx, ⟨y, z, hy, hz, e⟩, e'⟩
  refine ((hx.carrier a).mul_one ((hy.carrier b').mul_one (hz.carrier c))).congr ?_
  filter_upwards [e, e'] with _ e e'
  beta_reduce at *
  rw [e', e]

variable {T : Hy (FVertex I I I)} {p q r o : Hy ℝ}

theorem Pair.peak (h : Pair M (fun u v => fire T u v) S) (hb : sharp ≤ b) :
    PeakPrice b T S where
  left _ _ _ _ hu hv := h.bound hb hu hv
  right _ _ _ _ hu hv := (h.swap.bound hb hv hu).trans (.of_ev_eq (.of_forall (mul_right_comm ..)))

theorem Pair.mask [VertexAPI] [Finite I] (h : Pair M (fun u v => fire T u v) S)
    (hp : Ev (0 ≤ p)) (hq : Ev (0 ≤ q)) (ho : Ev (0 ≤ o))
    (hm : Ev (1 ≤ M)) (hp' : p ≲[sharp] M) (hq' : q ≲[sharp] M) (hb : BoxAt p q o T) :
    MaskPrice sharp p q o T S := by
  obtain ⟨_, _, _, h₁, h₂, h₃, hb⟩ := hb
  refine RangeAt.mask hp hq ho h₁ h₂ h₃ hb fun a b c ha hb _ => ?_
  have e := h.entry hm (a := a) (b' := b) ((h₁.bound ha).trans hp') ((h₂.bound hb).trans hq') c 4
  simpa only [fire_unit, mat, Real.rpow_ofNat] using e

/-! ## Splitting a triple

Pair the first two fields against the remaining two. Parseval gives
an exact factorization with the required shift decay on each side.
The tag (a finite type) is for the finite sum witness.
-/

namespace Split

private theorem hasSum_prod {K J : Type} [Fintype J] {f : K × J → ℂ} {a : J → ℂ}
    (h : ∀ j, HasSum (fun k => f (k, j)) (a j)) : HasSum f (∑ j, a j) := by
  classical
  have r (j : J) : HasSum (fun p : K × J => if p.2 = j then f p else 0) (a j) := by
    have hi : Function.Injective (fun k : K => (k, j)) := fun _ _ => congrArg Prod.fst
    refine (hi.hasSum_iff ?_).mp ?_
    · rintro ⟨k, i⟩ hn
      exact ite_eq_right (fun e => hn ⟨k, Prod.ext rfl e.symm⟩)
    · simpa [Function.comp_def] using h j
  simpa using hasSum_sum (s := Finset.univ) (fun i _ => r i)

/-- Obtain finite representation grouped as two factors and one, for the mode entries. -/
private theorem repr (h : Triple M G S) :
    ∃ (J : Type) (_ : Fintype J) (v : J → Hy (Port I → Fld))
      (x : J → Hy (Port I → Port I → Fld)) (y : J → Hy (Port I → Fld)),
      (∀ j, Bill M (v j) S) ∧
      (∀ j (a b : Hy (Port I)), Carrier (a.1 + b.1) (x j a b) 1) ∧
      (∀ j (c : Hy (Port I)), Carrier c.1 (y j c) 1) ∧
      Ev (∀ a b c, G (unit a) (unit b) (unit c) = ∑ j, redeem (v j) (x j a b * y j c)) := by
  obtain ⟨J, _, v, t, hv, ht, he⟩ := h
  have h (j : J) :
      ∃ (x : Hy (Port I → Port I → Fld)) (y : Hy (Port I → Fld)),
        (∀ a b : Hy (Port I), Carrier (a.1 + b.1) (x a b) 1) ∧
        (∀ c : Hy (Port I), Carrier c.1 (y c) 1) ∧
        Ev (∀ a b c, t j (unit a, unit b, unit c) = x a b * y c) := by
    obtain ⟨x, g, hx, ⟨y, z, hy, hz, e⟩, e'⟩ := ht j
    refine ⟨fun a b => x (unit a) * y (unit b), fun c => z (unit c),
      fun a b => (hx.carrier a).mul_one (hy.carrier b), hz.carrier, ?_⟩
    filter_upwards [e, e'] with _ e e' a b c
    beta_reduce at *
    rw [e', e]
    exact (mul_assoc ..).symm
  choose x y hx hy e using h
  refine ⟨J, inferInstance, v, x, y, hv, hx, hy, ?_⟩
  filter_upwards [he, eventually_all.mpr e] with _ he e a b c
  simpa only [e] using he (unit a, unit b, unit c)

def left (M : ℝ) (f : Fld) (l : Λ 3) :=
  (weight M l : ℂ) * analyze f l

def right (M : ℝ) (v g : Fld) (l : Λ 3) :=
  analyze (g * v) (-l) / weight M l

theorem left_est (hf : Carrier (j + k) f 1) (hm : Ev (1 ≤ M)) (hn : Near M (j + k)) :
    ‖left M f l‖ ≲[sharp] 1 / brk (freq l - freq j - freq k) ^ 4 := by
  simp only [left, norm_mul, Complex.norm_real, Real.norm_eq_abs, freq_quad]
  have e := hf.weighted hm hn l 4
  simp only [Real.rpow_ofNat] at e
  ugrow [e]

theorem right_est {v : Hy (Port I → Fld)} (hv : Bill M v S)
    (hg : Carrier k g 1) (hm : Ev (1 ≤ M)) (hn : Near M k) (i : Hy (Port I)) :
    ‖right M (v i) g l‖ ≲[sharp] S / brk (freq i.1 - freq l - freq k) ^ 4 := by
  have e := hv.right hg hm hn i l 4
  simp only [Real.rpow_ofNat, freq_sub] at e
  simp only [right, norm_div, Complex.norm_real, Real.norm_eq_abs]
  simp only [sub_right_comm] at e ⊢
  ugrow [e, weight_one hm l]

theorem parseval {M : ℝ} (hm : 1 ≤ M) {f g v : Fld}
    (hf : Continuous f) (hgv : Continuous (g * v)) :
    HasSum (fun l => left M f l * right M v g l) (analyze (f * g * v) 0) := by
  rw [mul_assoc, mul_comm f]
  have e : (fun l => left M f l * right M v g l) =
      fun l => analyze (g * v) (0 - l) * analyze f l := by
    funext l
    have hw : 0 < weight M l := add_pos one_pos (div_pos (brk_pos _) (zero_lt_one.trans_le hm))
    rw [zero_sub, left, right]
    have hw' : (weight M l : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    field_simp
  rw [e]
  exact hasSum_analyze_mul (memLp_tvol hgv _) (memLp_tvol hf _) 0

private theorem select {J : Type} [Fintype J] (j : Hy J) : ∃ i : J, Ev (j = i) := by
  by_contra! hn
  have e : Ev (∀ i, j ≠ i) := eventually_all.mpr fun i => ev_not.mpr (hn i)
  obtain ⟨_, h⟩ := e.exists_point
  exact h _ rfl

end Split

open Split in
theorem Triple.split [VertexAPI] [Finite I] {F : Hy (CubeOp (Port I))}
    (h : Triple M (fun u v w => F u v w) S) (hm : Ev (1 ≤ M))
    (hp : Ev (0 ≤ p)) (hq : Ev (0 ≤ q)) (hr : Ev (0 ≤ r)) (ho : Ev (0 ≤ o))
    (hp' : p ≲[sharp] M) (hq' : q ≲[sharp] M) (hr' : r ≲[sharp] M) (hf : CubeAt p q r o F) :
    SplitPrice p q r o (fun u v w => F u v w) S := by
  obtain ⟨J, _, v, x, y, hv, hx, hy, he⟩ := Split.repr h
  refine CubeAt.split (J := J) hp hq hr ho hf
    (fun z a b => left M (x z.2 a b) z.1)
    (fun i z c => right M (v z.2 i) (y z.2 c) z.1) ?_ ?_ ?_
  · refine ev_forall.mpr fun a => ev_forall.mpr fun b => ev_forall.mpr fun c =>
      ev_forall.mpr fun i => ?_
    filter_upwards [he, hm, eventually_all.mpr (fun j => (hx j a b).nice.continuous),
      eventually_all.mpr (fun j =>
        (nice_mul (hy j c).nice ((hv j).carrier i).nice).continuous)]
      with _ he hm h₁ h₂
    beta_reduce at *
    rw [he, Finset.sum_apply]
    unfold redeem
    refine Split.hasSum_prod ?_
    intro j
    exact Split.parseval (f := x j a b) (g := y j c) (v := v j i) hm (h₁ j) (h₂ j)
  · intro a b z ha hb
    obtain ⟨j, hj⟩ := select z.2
    refine .trans (.of_ev_eq ?_) (left_est (hx j a b) hm
      (Near.add (ha.trans hp') (hb.trans hq')))
    exact hj.mono fun e => by rw [e]
  · intro i c z hc
    obtain ⟨j, hj⟩ := select z.2
    refine .trans (.of_ev_eq ?_) (right_est (hv j) (hy j c) hm (hc.trans hr') i)
    exact hj.mono fun e => by rw [e]

end

section

/-! ## Fourier operators as charges -/

local infixr:70 " ⊗ " => tenderProd

variable {I J : Type} {M S : Hy ℝ} {A : Hy (FOp 3 J I)} {m : ℝ}

/-- Field representing row tested against a Fourier input. -/
def row (A : FOp 3 J I) (j : J) (i : Port I) : Fld :=
  star (synth (pr j (adj A (unit i))))

theorem nice_pr {u : Hy (FSeq 3 I)} (h : NiceSeq u) (i : I) : NiceArr (pr i u) :=
  fun s => (h s).mono fun h => h.pr i

theorem nice_wave (ha : OrdOp sharp m A) (j : Hy (Port J)) :
    NiceSeq (A (unit j)) :=
  fun s => (ha.bd s).maps.mono fun h => h.ap ((FinSupp.unit _).fits _)

/-- Exact representation by row for scalar smooth input. -/
theorem redeem_row (ha : OrdOp sharp m A)
    {f : Hy Fld} (hf : NicePer f) (j : J) :
    Ev (redeem (row A j) f = A (inj j (analyze f))) := by
  refine (show Ev (∀ i, redeem (row A j) f i = A (inj j (analyze f)) i)
    from ev_forall.mpr ?_).mono fun h => funext h
  intro i
  have hr := nice_pr (nice_wave ha.adj i) j
  filter_upwards [(ha.bd 0).maps, hf.analyze (0 + m), hf.continuous, hr.synth.continuous,
    hr.analyze_synth] with _ h hf hfc hg he
  beta_reduce at *
  have heq := (h.comp (bd_inj (sob _) j).maps).apply_eq hf i
  have e : adj (A ∘ₗ inj j) (unit i) = pr j (adj A (unit i)) := by
    funext _; rw [adj_apply, LinearMap.comp_apply, inj_unit, pr_apply, adj_apply]
  rw [LinearMap.comp_apply, e, ← he,
    pair_analyze (memLp_tvol hg _) (memLp_tvol hfc _)] at heq
  rw [heq, redeem, row, mul_comm, analyze_eq]
  · simp
  · exact integrable_tvol (hg.star.mul hfc)

theorem Carrier.conj {f : Hy Fld} {k : Hy (Λ 3)} (hf : Carrier k f S) :
    Carrier (-k) (star f) S where
  nice := hf.nice.map Complex.conjCLE.toContinuousLinearMap
  entry l d := by
    simp only [← flipConj_analyze, flipConj_apply, Complex.norm_conj]
    simpa only [show ∀ a b : Λ 3, -a - b = -(a - -b) from fun _ _ => by abel,
      freq_neg, brk_neg] using hf.entry (-l) d

theorem carrier_wave [Fintype I] [Fintype J] [QTAPI]
    (ha : StdOp sharp m A) (j : Hy (Port J)) (i : I)
    (hs : Ev (A (unit j) ≠ 0) → vsob m j ≲[sharp] S) :
    Carrier j.1 (synth (pr i (A (unit j)))) S := by
  have hn := nice_pr (nice_wave ha.ord j) i
  refine ⟨hn.synth, fun k d => .trans (.of_ev_eq
    (hn.analyze_synth.mono fun h => by rw [h, pr_apply, mul_comm])) ?_⟩
  by_cases he : Ev (A (unit j) = 0)
  · exact .trans (.of_ev_eq (he.mono fun h => by rw [h, Pi.zero_apply, norm_zero, zero_mul]))
      .zero
  · exact (ha.mat_decay (k, i) j d).trans (hs (ev_not.mpr he))

/-- An operator suitable for use on output. -/
def Printer (M : Hy ℝ) (A : Hy (FOp 3 J I)) (S : Hy ℝ) : Prop :=
  (∃ m : ℝ, OrdOp sharp m A) ∧ ∀ j, Bill M (row A j) S

theorem printer_of_std [Fintype I] [Fintype J] [QTAPI]
    (ha : StdOp sharp m A)
    (hs : ∀ i : Hy (Port I), Ev (adj A (unit i) ≠ 0) →
      vsob m i ≲[sharp] weight M i.1 * S)
    (hm : Ev (1 ≤ M))
    (hap : ∀ ⦃b : Budget⦄, sharp ≤ b →
      ∀ ⦃u : Hy (FSeq 3 J)⦄ ⦃c : Hy ℝ⦄, OBall b (vsob 0) u c →
      OBall b (vsob 1) u (M * c) → OBall b 1 (A u) (S * c)) :
    Printer M A S :=
  ⟨⟨_, ha.ord⟩, fun j =>
    ⟨fun i => (carrier_wave ha.adj i j (hs i)).conj, fun hb _ _ hf =>
      (hap hb (hf.val.inj j) ((hf.first hm).inj j)).congr
        ((redeem_row ha.ord hf.nice j).mono Eq.symm)⟩⟩

/-! ## Mints -/

/-- Vector field each component of which is drawn from P (up to scaling). -/
def Mint {Y : Type} (P : Tender Y) (u : Hy (Y → V 3 → Arr I)) (S : Hy ℝ) : Prop :=
  ∀ i, ∃ a : Hy (Y → Fld), P a ∧
    (∀ y : Hy Y, NicePer (a y)) ∧ Ev (∀ y x, u y x i = (S : ℂ) * a y x)

namespace Mint

variable {Y Z : Type} {P : Tender Y} {Q : Tender Z}
  {u : Hy (Y → V 3 → Arr J)} {v : Hy (Z → V 3 → Arr I)} {T : Hy ℝ}

theorem box (hu : Mint P u S) (hv : Mint Q v T) :
    Mint (P ⊗ Q) (fun p => fieldBox (u p.1) (v p.2)) (S * T) := by
  rintro ⟨j, i⟩
  obtain ⟨a, ha, na, ea⟩ := hu j
  obtain ⟨b, hb, nb, eb⟩ := hv i
  refine ⟨(fun p => a p.1 * b p.2), ⟨a, b, ha, hb, .of_forall (fun _ => rfl)⟩,
    fun p => nice_mul (na p.1) (nb p.2), ?_⟩
  filter_upwards [ea, eb] with _ ea eb p x
  change u p.1 x j * v p.2 x i = _
  rw [ea, eb, Complex.ofReal_mul]
  exact mul_mul_mul_comm ..

theorem cont [Fintype J] (hu : Mint P u S) (y : Hy Y) : Ev (Continuous (u y)) := by
  simp only [continuous_pi_iff]
  refine eventually_all.mpr (fun j => ?_)
  obtain ⟨a, _, na, ea⟩ := hu j
  filter_upwards [ea, (na y).continuous] with _ ea na
  simp only [ea]
  exact continuous_const.mul na

theorem pay [Fintype J] (hu : Mint P u T) (ha : Printer M A S) :
    Paid P M (fun y => A (vanalyze (u y))) (T * S) := by
  choose a h n e using hu
  refine ⟨J, inferInstance, fun j => (T : ℂ) • row A j, a,
    fun j => ((ha.2 j).smul (Complex.ofReal T)).trans (by
      simp only [Complex.norm_real, Real.norm_eq_abs]; ugrow []),
    h, ev_forall.mpr fun y => ?_⟩
  obtain ⟨m, hm⟩ := ha.1
  filter_upwards [eventually_all.mpr e,
    eventually_all.mpr (fun j => redeem_row hm (n j y) j)] with _ e r
  beta_reduce at *
  rw [← sum_inj_pr (vanalyze (u y)), map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : (fun x => u y x j) = (T : ℂ) • a j y := funext (e j y)
  rw [Bill.redeem_smul, r, pr_vanalyze, he, map_smul, map_smul, map_smul]

theorem pay_through {K : Type} [Fintype J] [Fintype K] (hu : Mint P u T)
    {c : Hy (V 3 → Matrix K J ℂ)} (hc : Ev (Continuous c))
    {D : Hy (FOp 3 K I)} (hd : Printer M (D ∘ₗ vmulOp c) S) :
    Paid P M (fun y => D (vanalyze (fun x => c x *ᵥ u y x))) (T * S) := by
  refine (hu.pay hd).congr (ev_forall.mpr fun y => ?_)
  filter_upwards [hc, hu.cont y] with _ hc hu
  exact congrArg D (vmulOp_vanalyze (matLp hc _) (memLp_tvol hu _))

end Mint

/-- An operator suitable for use on input. -/
abbrev Forge (M : Hy ℝ) (A : Hy (FOp 3 I J)) (S : Hy ℝ) : Prop :=
  Mint (Coin M) (fun u => vsynth (A u)) S

variable {K L R : Type} [Fintype J] [Fintype K] [Fintype R]
  {B : Hy (FOp 3 I K)} {C : Hy (FOp 3 I L)} {D : Hy (FOp 3 R I)}
  {a b c : Hy ℝ}

theorem pair_atom {A : Hy (FOp 3 I J)} {v : Hy (V 3 → Matrix R (J × K) ℂ)}
    (ha : Forge M A a) (hb : Forge M B b) (hv : Ev (Continuous v))
    (hd : Printer M (D ∘ₗ vmulOp v) S) :
    Pair M (fun u w => atom₂ A B v D u w) (a * b * S) := by
  simp only [atom₂_apply]
  exact (ha.box hb).pay_through hv hd

theorem triple_atom [Fintype L]
    {A : Hy (FOp 3 I J)} {v : Hy (V 3 → Matrix R (J × K × L) ℂ)}
    (ha : Forge M A a) (hb : Forge M B b) (hc : Forge M C c) (hv : Ev (Continuous v))
    (hd : Printer M (D ∘ₗ vmulOp v) S) :
    Triple M (fun u x w => atom₃ A B C v D u x w) (a * (b * c) * S) := by
  simp only [atom₃_apply]
  exact (ha.box (hb.box hc)).pay_through hv hd

end

/-! ## Annuli of sharp width -/

structure Sleeve (w p : Hy ℝ) : Prop where
  one : Ev (1 ≤ p)
  one_width : Ev (1 ≤ w)
  width : w ≲[sharp] 1

variable {w p M : Hy ℝ}

theorem sleeve_band {I : Type} {A : Hy (FOp 3 I I)} (h : Band w p A) : Sleeve w p :=
  ⟨h.one_le, h.one_le_width, h.width⟩

variable {I J : Type} {A : Hy (FOp 3 I J)} {u : Hy (FSeq 3 I)}
  {b : Budget} {S : Hy ℝ} {m : ℝ}

namespace Sleeve

theorem pos (s : Sleeve w p) : Ev (0 < p) := s.one.mono (lt_of_lt_of_le zero_lt_one)

theorem same (s : Sleeve w p) {i : Hy (Port I)} (hi : Ev (i ∈ ann w p)) :
    brk (freq i.1) ≐[sharp] p := by
  have h₁ : Ev (p / w ≤ brk (freq i.1)) := hi.mono fun g => g.1
  have h₂ : Ev (brk (freq i.1) ≤ w * p) := hi.mono fun g => g.2
  ugrow [s.pos, s.one_width, s.width, h₁, h₂]

theorem power (s : Sleeve w p) {i : Hy (Port I)} (hi : Ev (i ∈ ann w p)) (m : ℝ) :
    brk (freq i.1) ^ m ≐[sharp] p ^ m :=
  rpow_same (s.same hi) (.of_forall (brk_pos _)) s.pos m

theorem unit_cost (s : Sleeve w p) (hs : Ev (InSupp (ann w p) A))
    (i : Hy (Port I)) (hi : Ev (A (unit i) ≠ 0)) (m : ℝ) :
    vsob m i ≲[sharp] p ^ m :=
  (s.power ((hs.and hi).mono fun h => by
    by_contra hn
    exact h.2 (funext fun j => h.1.mat_eq_zero j hn)) m).1

theorem shift (s : Sleeve w p) (hb : sharp ≤ b)
    (hu : OBall b (vsob m) u S) (hs : Ev (Supported (ann w p) u)) (m' : ℝ) :
    OBall b (vsob m') u (p ^ (m' - m) * S) :=
  hu.shift_vsob hs fun _ hi => (s.power hi _).1.mono hb

theorem input (s : Sleeve w p) (ha : OrdOp sharp m A)
    (hs : Ev (InSupp (ann w p) A))
    (hb : sharp ≤ b) (hu : OBall b (vsob 0) u S) (d : ℝ) :
    OBall b (vsob d) (A u) (p ^ (d + m) * S) := by
  have h := s.shift hb (hu.proj (ann w p)) (.of_forall (supported_projOp _ _)) (d + m)
  simpa only [sub_zero, one_mul] using
    (((ha.mono_budget hb).bd d).ap h).congr (hs.mono fun h => h.proj u)

theorem output (s : Sleeve w p) (ha : OrdOp sharp m A)
    (hs : Ev (OutSupp (ann w p) A))
    (hb : sharp ≤ b) (hu : OBall b (vsob 0) u S) :
    OBall b 1 (A u) (p ^ m * S) := by
  have h := (ha.mono_budget hb).bd (-m)
  simp only [neg_add_cancel] at h
  simpa only [one_mul, zero_sub, neg_neg, vsob_zero] using
    s.shift hb (h.ap hu) (hs.mono fun h => h.write u) 0

end Sleeve

theorem nice_input [Fintype I] (ha : OrdOp sharp m A)
    (hs : Ev (InSupp (ann w p) A)) (u : Hy (FSeq 3 I)) :
    NiceSeq (A u) := fun d => by
  filter_upwards [(ha.bd d).maps, hs] with _ ha hs
  rw [← hs.proj u]
  exact ha.ap (((supported_projOp _ _).finSupp (finite_ann ..)).fits _)

/-! ## Printing at output -/

section

variable [Fintype I] [Fintype J] [QTAPI]

theorem Sleeve.printer (s : Sleeve w p) (ha : StdOp sharp m A)
    (hs : Ev (OutSupp (ann w p) A)) (hm : Ev (1 ≤ M)) :
    Printer M A (p ^ m) :=
  printer_of_std ha (fun i hi => by
    ugrow [s.unit_cost (hs.mono fun h => h.adjoint) i hi m, weight_one hm i.1])
    hm (fun _ hb _ _ hu _ => s.output ha.ord hs hb hu)

theorem printer_zero (ha : StdOp sharp 0 A) (hm : Ev (1 ≤ M)) :
    Printer M A 1 := by
  refine printer_of_std ha (fun i _ => ?_) hm ?_
  · simp only [vsob_apply, sob_apply, Real.rpow_zero]
    ugrow [weight_one hm i.1]
  · intro b hb u c hu _
    have h := (ha.ord.mono_budget hb).bd 0
    simp only [zero_add] at h
    simpa only [vsob_zero] using h.ap hu

theorem printer_one (ha : StdOp sharp 1 A) (hm : Ev (1 ≤ M)) :
    Printer M A M := by
  refine printer_of_std ha (fun i _ => ?_) hm ?_
  · simp only [vsob_apply, sob_apply, Real.rpow_one, weight]
    ugrow [hm, show Ev (0 < brk (freq i.1)) from .of_forall (brk_pos _)]
  · intro b hb u c _ hu
    have h := (ha.ord.mono_budget hb).bd 0
    simp only [zero_add] at h
    simpa only [vsob_zero, one_mul] using h.ap hu

end

/-! ## Forging from localized standard operators -/

/-- Kernel estimate for operators reading in a sleeve. Only this is missing
for forging inputs. -/
def PeakLaw : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {w p : Hy ℝ} (_ : Sleeve w p)
    {A : Hy (FOp 3 I J)} {m}, StdOp sharp m A → Ev (InSupp (ann w p) A) →
    ∀ {b}, sharp ≤ b → ∀ {u : Hy (FSeq 3 I)} {S : Hy ℝ}, Peak b u S →
    ∀ (x : Hy (V 3)) (j : Hy J), ‖vsynth (A u) x j‖ ≲[b] p ^ m * S

variable [Fintype I] [Fintype J] [QTAPI]

omit [QTAPI] in
private theorem nice_smul {f : Hy Fld} (hf : NicePer f) (z : Hy ℂ) :
    NicePer (z • f) :=
  nice_mul (f := fun _ => z)
    ⟨.of_forall (fun _ _ => rfl), fun _ => .of_forall contDiff_const⟩ hf

theorem Sleeve.forge (law : PeakLaw) (s : Sleeve w p) (ha : StdOp sharp m A)
    (hs : Ev (InSupp (ann w p) A)) (hpm : p ≲[sharp] M) :
    Forge M A (p ^ m) := by
  intro j
  have hp := s.pos
  have hpow : Ev (0 < p ^ m) := hp.mono fun h => Real.rpow_pos_of_pos h m
  have hn (u : Hy (FSeq 3 I)) := nice_pr (nice_input ha.ord hs u) j
  refine ⟨fun u => Complex.ofReal ((p ^ m)⁻¹) • synth (pr j (A u)), ?_,
    fun u => nice_smul (hn u).synth _, ?_⟩
  case refine_2 =>
    filter_upwards [hpow] with _ hp u x
    have he : Complex.ofReal (p ^ m) ≠ 0 := by exact_mod_cast hp.ne'
    rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_inv, mul_inv_cancel_left₀ he]
    exact vsynth_apply ..
  constructor
  · intro i
    refine ((carrier_wave ha i j (fun hi => s.unit_cost hs i hi m)).smul _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs]
    ugrow [hpow]
  · intro b u S hb hu
    refine ⟨nice_smul (hn u).synth _, fun x => ?_, fun i x => ?_⟩
    · simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, ← vsynth_apply]
      ugrow [law s ha hs hb hu x j, hpow]
    · simp only [Complex.coe_smul, pd_const_smul, norm_smul, Real.norm_eq_abs]
      have h := law s ((StdOp.diff i).comp ha) (hs.mono fun h => h.comp _) hb hu x j
      simp only [LinearMap.comp_apply, vsynth_apply] at h
      have he : Ev (pd i (synth (pr j (A u))) = synth (pr j (vdiffOp i (A u)))) :=
        (hn u).pd_synth i
      refine .trans (.of_ev_eq (he.mono fun h => by rw [h])) ?_
      ugrow [h, hp, hpow, hpm.mono hb]
  · intro b u S hb hu
    have hd (d : ℝ) :
        OBall b (sob d) (analyze (Complex.ofReal ((p ^ m)⁻¹) • synth (pr j (A u))))
          (p ^ d * S) := by
      have h := s.input ha.ord hs hb (u := u) (S := S) (by simpa only [vsob_zero]) d
      have hz : ‖Complex.ofReal ((p ^ m)⁻¹)‖ ≲[b] (p ^ m)⁻¹ := by
        simp only [Complex.norm_real, Real.norm_eq_abs]; ugrow []
      refine (((h.pr j).smul hz).congr ?_).trans ?_
      · filter_upwards [(hn u).analyze_synth] with _ he
        rw [map_smul, he]
      · ugrow [hp]
    refine Tall.of_first (nice_smul (hn u).synth _) ?_ ?_
    · simpa only [Real.rpow_zero, one_mul] using hd 0
    · exact (hd 1).trans (by simpa only [Real.rpow_one] using (hpm.mono hb).mul (.refl S))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Cash
