module

public import OAI.Analysis.AsymptoticField.Signature.Sig.Schedule
public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.Signature.Sig.DiscPanel
import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.ISum
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve

/-!
# Raw field boxes: panels, fixed points and averaging

Operations on the panels of `Sig.DiscPanel`: products and families
(thus also uniform convergence across parameters); the panel
of point evaluations, with `BoxOn` just a `Panel.Box`.

* `Panel.Box.strict_of_gain` to show `Strict`
* `Panel.plot_fp` for fixed-point dependence on parameters

Also: stability of local boxes under averages and integrals.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Signature.Sig

open Filter Set
open scoped Topology

variable [Scale]

section
variable {E F : Type} [AddCommGroup E] [Module 𝓡 E] [AddCommGroup F] [Module 𝓡 F]

namespace Panel

variable {P : Panel E} {B : E → Prop} {r s : ℝ}

section Prod

variable {Q : Panel F}

def prod (P : Panel E) (Q : Panel F) : Panel (E × F) where
  index := P.index ⊕ Q.index
  screen := Sum.elim (fun i => (P.screen i).comp (LinearMap.fst ..))
    (fun i => (Q.screen i).comp (LinearMap.snd ..))
  limit u := (P.limit (fun n => (u n).1), Q.limit (fun n => (u n).2))
  spec := by
    rintro (i | i) u
    · exact P.spec i (fun n => (u n).1)
    · exact Q.spec i (fun n => (u n).2)

@[simp] theorem prod_same {x y : E × F} :
    (P.prod Q).same x y ↔ P.same x.1 y.1 ∧ Q.same x.2 y.2 :=
  Sum.forall

@[simp] theorem prod_small {x : E × F} :
    (P.prod Q).small r x ↔ P.small r x.1 ∧ Q.small r x.2 :=
  Sum.forall

@[simp] theorem prod_plot {f : 𝓡 → E × F} :
    (P.prod Q).plot f ↔ P.plot (fun z => (f z).1) ∧ Q.plot (fun z => (f z).2) :=
  Sum.forall

@[simp] theorem prod_unif {u : ℕ → E × F} {x : E × F} :
    (P.prod Q).unif u x ↔ P.unif (fun n => (u n).1) x.1 ∧ Q.unif (fun n => (u n).2) x.2 := by
  simp only [unif, prod_small, Prod.fst_sub, Prod.snd_sub, eventually_and, forall_and]

theorem Bound.prod (h : P.Bound B r) {C} (g : Q.Bound C s) :
    (P.prod Q).Bound (fun x => B x.1 ∧ C x.2) (max r s) :=
  fun _ hx => prod_small.mpr
    ⟨(h hx.1).mono (le_max_left ..), (g hx.2).mono (le_max_right ..)⟩

theorem Box.prod (h : P.Box B) {C} (g : Q.Box C) :
    (P.prod Q).Box (fun x => B x.1 ∧ C x.2) where
  zero := ⟨h.zero, g.zero⟩
  add _ _ hx hy := ⟨h.add hx.1 hy.1, g.add hx.2 hy.2⟩
  smul _ _ ha hx := ⟨h.smul ha hx.1, g.smul ha hx.2⟩
  bound := by
    obtain ⟨_, h⟩ := h.bound
    obtain ⟨_, g⟩ := g.bound
    exact ⟨_, h.prod g⟩
  closed _ _ hu l :=
    ⟨h.closed (fun n => (hu n).1) (prod_unif.mp l).1,
     g.closed (fun n => (hu n).2) (prod_unif.mp l).2⟩

end Prod

section Family

variable {T : Type} {I : Set T} {Q : T → Panel E}

def family (I : Set T) (Q : T → Panel E) : Panel (T → E) where
  index := (t : I) × (Q t).index
  screen c := ((Q c.1).screen c.2).comp (LinearMap.proj c.1.val)
  limit u t := (Q t).limit (fun n => u n t)
  spec c u := (Q c.1).spec c.2 (fun n => u n c.1)

@[simp] theorem family_same {x y : T → E} :
    (family I Q).same x y ↔ ∀ t ∈ I, (Q t).same (x t) (y t) :=
  Sigma.forall.trans Subtype.forall

@[simp] theorem family_small {x : T → E} :
    (family I Q).small r x ↔ ∀ t ∈ I, (Q t).small r (x t) :=
  Sigma.forall.trans Subtype.forall

@[simp] theorem family_plot {f : 𝓡 → T → E} :
    (family I Q).plot f ↔ ∀ t ∈ I, (Q t).plot (fun z => f z t) :=
  Sigma.forall.trans Subtype.forall

theorem unif.eval {u : ℕ → T → E} {x}
    (h : (family I Q).unif u x) {t} (ht : t ∈ I) :
    (Q t).unif (fun n => u n t) (x t) :=
  fun ε he => (h ε he).mono fun _ hn => family_small.mp hn t ht

variable {D : T → E → Prop}

theorem bound_family (b : ∀ t ∈ I, (Q t).Bound (D t) r) :
    (family I Q).Bound (fun x => ∀ t ∈ I, D t (x t)) r :=
  fun _ hx => family_small.mpr fun t ht => b t ht (hx t ht)

theorem box_family (h : ∀ t ∈ I, (Q t).Box (D t)) (b : ∀ t ∈ I, (Q t).Bound (D t) r) :
    (family I Q).Box (fun x => ∀ t ∈ I, D t (x t)) where
  zero t ht := (h t ht).zero
  add _ _ hx hy t ht := (h t ht).add (hx t ht) (hy t ht)
  smul _ _ ha hx t ht := (h t ht).smul ha (hx t ht)
  bound := ⟨_, bound_family b⟩
  closed _ _ hu l t ht := (h t ht).closed (fun n => hu n t ht) (l.eval ht)

theorem Box.family (h : P.Box B) (I : Set T) :
    (Panel.family I (fun _ => P)).Box (fun x => ∀ t ∈ I, B (x t)) := by
  obtain ⟨_, b⟩ := h.bound
  exact box_family (fun _ _ => h) (fun _ _ => b)

end Family

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [IsUltrametricDist Y] [CompleteSpace Y]

variable {X : Type} {S : Set X}

def field (S : Set X) (Y : Type) [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [IsUltrametricDist Y] [CompleteSpace Y] : Panel (X → Y) where
  index := S
  screen x := { Y := Y, read := LinearMap.proj x.val }
  limit u x := limUnder atTop (fun n => u n x)
  spec _ _ := rfl

@[simp] theorem field_same {u v : X → Y} :
    (field S Y).same u v ↔ EqOn u v S :=
  Subtype.forall

@[simp] theorem field_small {u : X → Y} :
    (field S Y).small r u ↔ ∀ x ∈ S, ‖u x‖ ≤ r :=
  Subtype.forall

@[simp] theorem field_plot {f : 𝓡 → X → Y} :
    (field S Y).plot f ↔ Plot S f :=
  Subtype.forall

@[simp] theorem field_unif {u : ℕ → X → Y} {x} :
    (field S Y).unif u x ↔ TendstoUniformlyOn u x atTop S := by
  simp only [Metric.tendstoUniformlyOn_iff, unif, field_small, Pi.sub_apply, ← dist_eq_norm]
  constructor
  · intro h ε he
    exact (h _ (half_pos he)).mono fun _ hn _ ha =>
      (dist_comm ..).trans_lt ((hn _ ha).trans_lt (half_lt_self he))
  · intro h ε he
    exact (h ε he).mono fun _ hn _ ha => (dist_comm ..).trans_le (hn _ ha).le

@[simp] theorem field_bound {B} :
    (field S Y).Bound B r ↔ BoxBound S B r := by
  simp only [Bound, field_small, BoxBound]

@[simp] theorem field_box {B} :
    (field S Y).Box B ↔ BoxOn S B := by
  constructor
  · exact fun h => ⟨h.zero, h.add, h.smul,
      (exists_congr fun _ => field_bound).mp h.bound,
      fun _ _ hu l => h.closed hu (field_unif.mpr l)⟩
  · exact fun h => ⟨h.zero, h.add, h.smul,
      (exists_congr fun _ => field_bound).mpr h.bound,
      fun _ _ hu l => h.closed hu (field_unif.mp l)⟩

theorem _root_.OAI.Analysis.AsymptoticField.Signature.Sig.BoxOn.panel {B : (X → Y) → Prop}
    (h : BoxOn S B) : (field S Y).Box B := field_box.mpr h

end Panel

variable {P : Panel E} {B : E → Prop} {D : F → Prop}
variable {r c : ℝ} {x : E}

namespace Panel

theorem box_ball {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [IsUltrametricDist Y] [CompleteSpace Y] :
    (single Y).Box (fun x => ‖x‖ ≤ 1) := by
  apply box_single
  have e : {x : Y | ‖x‖ ≤ 1} = Metric.closedBall 0 1 := by ext; simp
  exact e.symm ▸ IsBox.closedBall zero_le_one

end Panel

theorem within_ball {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {x : Y} (h : ‖x‖ ≤ r) : Within (fun x => ‖x‖ ≤ 1) r x := by
  have hr := (norm_nonneg _).trans h
  refine ⟨hr, fun a ha => ?_⟩
  rw [norm_smul, norm_inv, inv_mul_le_iff₀ (hr.trans_lt ha), mul_one]
  exact h.trans ha.le

theorem Within.prod (h : Within B r x) {z} (g : Within D r z) :
    Within (fun p => B p.1 ∧ D p.2) r (x, z) :=
  ⟨h.nonneg, fun _ ha => ⟨h.scale ha, g.scale ha⟩⟩

/-! ## Fixed points -/

namespace Panel

variable {f : E → E}

theorem Box.strict_of_gain (b : P.Box B) (h : P.Rig P B f) {δ} (g : Gain δ)
    (hx : B x) (small : ∀ ⦃y⦄, B y → B (δ⁻¹ • (f y - x))) :
    P.Strict B ‖δ‖ f :=
  b.strict h g.small hx fun _ hy => b.within_of_scale g.ne (small hy)

theorem plot_fp {B : 𝓡 → E → Prop} {f : 𝓡 → E → E}
    (h : ∀ z, ‖z‖ < 1 → P.Strict (B z) c (f z))
    (p : ∀ ⦃u⦄, (∀ z, ‖z‖ < 1 → B z (u z)) → P.plot u → P.plot (fun z => f z (u z))) :
    P.plot (fun z => P.fp (f z)) := by
  have iter (n : ℕ) : P.plot (fun z => (f z)^[n] 0) := by
    induction n with
    | zero => exact P.plot_const 0
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact p (fun z hz => (h z hz).iterate_mem (h z hz).box.zero n) ih
  intro i
  exact Disc.of_tendsto (fun n => iter n i) (fun z hz => (h z hz).unif.tendsto i)

/-- Uniform convergence of iterates across a family of problems with the
same bounds, even with panels varying. -/
theorem unif_fp_family {T : Type} {I : Set T} {Q : T → Panel E} {B : T → E → Prop}
    {f : T → E → E} (h : ∀ t ∈ I, (Q t).Strict (B t) c (f t))
    {C} (b : ∀ t ∈ I, (Q t).Bound (B t) C) :
    (family I Q).unif (fun n t => (f t)^[n] 0) (fun t => (Q t).fp (f t)) := by
  intro ε he
  simp only [family_small, Pi.sub_apply]
  rcases I.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · simp
  exact (((h t ht).tendsto_rate C).eventually (gt_mem_nhds he)).mono fun _ hn t ht =>
    (h t ht).close (h t ht).box.zero (b t ht) hn

end Panel

end

/-!
## Averaging in a local box

The continuous averaging axiom implies stability under hyperfinite
averaging. Spread each term over an interval, multiplying by the derivative
of a smooth step; at most one term is active at any instant.
-/

variable {X Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
variable [ModelVectorSpace Y Y₀]

theorem unit_mul_mem {t : 𝓡} (ht : t ∈ Icc 0 1) (r : 𝓡) : t * r ∈ uIcc 0 r := by
  rw [← segment_eq_uIcc]
  exact ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1,
    sub_add_cancel .., by rw [smul_zero, zero_add, smul_eq_mul]⟩

variable {S : Set X} {B : (X → Y) → Prop} {v : 𝓡 → X → Y} {r s : 𝓡}

theorem LocalBox.avg_intervalIntegral (h : LocalBox S B)
    (hv : ∀ t ∈ uIcc 0 r, B ((s * r) • v t))
    (n : NearlyInternalOn (fun p => v p.1 p.2) (uIcc 0 r ×ˢ S)) :
    B (s • (fun x => intervalIntegral 0 r (fun t => v t x))) := by
  have n' := n.compLeft (NearlyInternalOn.id.mul (NearlyInternalOn.const r))
    (fun _ ht => unit_mul_mem ht r)
  refine h.congr (h.avg (fun _ ht => hv _ (unit_mul_mem ht r))
    ((NearlyInternalOn.const _).smul n')) ?_
  intro x hx
  have nx := n.holdRight hx
  have nx' : NearlyInternalOn (fun t => v (t * r) x) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact n'.holdRight hx
  dsimp only [Pi.smul_apply]
  rw [intervalIntegral_smul nx', intervalIntegral_unit nx]
  simp only [sub_zero, zero_add, mul_smul]

private theorem speed_unique {t i : 𝓡} (hi : i ∈ cInt) (ne : i ≠ cfloor t) :
    stepDot (t - i) = 0 :=
  stepDot_silent fun h => ne (cfloor_eq_of_Ico hi
    ⟨sub_nonneg.mp h.1.le, sub_lt_iff_lt_add'.mp h.2⟩).symm

private theorem speed_intervalIntegral {i} (hi : i ∈ irange 0 (r - 1)) (y : Y) :
    intervalIntegral 0 r (fun t => stepDot (t - i) • y) = y := by
  rw [intervalIntegral_eq_sub (F := fun t => cstep (t - i) • y) (by fun_prop)]
  · rw [cstep_zero_of_nonpos (sub_nonpos.mpr hi.2.1),
      cstep_one_of_one_le (le_sub_comm.mp hi.2.2), zero_smul, one_smul, sub_zero]
  · intro t _
    exact (((hasDerivAt_cstep _).comp_sub_const).smul_const y).hasDerivWithinAt

/-- Spread a hyperfinite sum over the interval `[0,r]`, with the term at `i`
assigned to the unit interval beginning at `i`. -/
@[no_expose] def spreadISum (r t : 𝓡) (f : 𝓡 → Y) : Y :=
  isum 0 (r - 1) (fun i => stepDot (t - i) • f i)

theorem spreadISum_cases (r t : 𝓡) :
    (∀ f : 𝓡 → Y, spreadISum r t f = 0) ∨
      ∃ i ∈ irange 0 (r - 1), ∃ c : 𝓡, ‖c‖ ≤ 1 ∧
        ∀ f : 𝓡 → Y, spreadISum r t f = c • f i := by
  by_cases ht : cfloor t ∈ irange 0 (r - 1)
  · refine .inr ⟨_, ht, _, (jetNorm_stepDot (t - cfloor t)).norm, fun f => ?_⟩
    exact isum_eq_single ht fun i hi ne => by rw [speed_unique hi.1 ne, zero_smul]
  · left
    intro f
    refine (isum_congr (fun i hi => ?_)).trans (isum_zero 0 (r - 1))
    rw [speed_unique hi.1 (fun eq => ht (eq ▸ hi)), zero_smul]

theorem ni_spreadISum {T : Set 𝓡}
    (n : NearlyInternalOn (fun p => v p.1 p.2) (irange 0 (r - 1) ×ˢ S)) :
    NearlyInternalOn (fun p => spreadISum r p.1 (fun i => v i p.2)) (T ×ˢ S) :=
  NearlyInternalOn.isum
    ((regular_stepDot.ni.after (NearlyInternalOn.id.fst.fst.sub NearlyInternalOn.id.snd)).smul
    (n.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.snd) fun _ hp => ⟨hp.2, hp.1.2⟩))

theorem intervalIntegral_spreadISum {f : 𝓡 → Y} (hf : NearlyInternalOn f (irange 0 (r - 1))) :
    intervalIntegral 0 r (fun t => spreadISum r t f) = isum 0 (r - 1) f := by
  unfold spreadISum
  rw [intervalIntegral_isum]
  · exact isum_congr (fun i hi => speed_intervalIntegral hi _)
  · exact (regular_stepDot.ni.after (NearlyInternalOn.id.fst.sub NearlyInternalOn.id.snd)).smul
      hf.liftRight

theorem LocalBox.avg_isum (h : LocalBox S B)
    (hv : ∀ i ∈ irange 0 (r - 1), B ((s * r) • v i))
    (n : NearlyInternalOn (fun p => v p.1 p.2) (irange 0 (r - 1) ×ˢ S)) :
    B (s • (fun x => isum 0 (r - 1) (fun i => v i x))) := by
  let g t x := spreadISum r t (fun i => v i x)
  have hg (t) : B ((s * r) • g t) := by
    rcases spreadISum_cases (Y := Y) r t with he | ⟨i, hi, c, hc, he⟩
    · rw [show g t = 0 from funext fun _ => he _, smul_zero]
      exact h.zero
    · rw [show g t = c • v i from funext fun _ => he _, smul_comm]
      exact h.smul hc (hv _ hi)
  refine h.congr (h.avg_intervalIntegral (fun t _ => hg t) (ni_spreadISum n)) ?_
  intro x hx
  simp only [Pi.smul_apply, g]
  rw [intervalIntegral_spreadISum (n.holdRight hx)]

end Signature.Sig

end

end OAI.Analysis.AsymptoticField
