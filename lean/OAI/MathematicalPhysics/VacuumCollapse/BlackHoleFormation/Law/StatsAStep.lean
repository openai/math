module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StatsAExit

/-!
# Finite-law simulation in one step
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

set_option autoImplicit false

/-!
## Centered

Decomposition of a centered finite barycenter into two-point ones.
-/

section

open Finset

public lemma centered_cone {ι : Type} [Fintype ι] (p v : ι → ℝ)
    (pp : ∀ i, 0 < p i) (mean : ∑ i, p i * v i = 0)
    (P : ((ι → ℝ) → ℝ) → Prop)
    (zero : P (fun _ => 0))
    (add : ∀ {F G}, P F → P G → P (fun f => F f + G f))
    (single : ∀ i, v i = 0 → ∀ a : ℝ, 0 < a → P (fun f => a * f i))
    (pair : ∀ i j, v i < 0 → 0 < v j → ∀ a : ℝ, 0 < a →
      P (fun f => a * (v j * f i - v i * f j))) :
    P (fun f => ∑ i, p i * f i) := by
  classical
  have sumP (s : Finset ι) (F : ι → (ι → ℝ) → ℝ) (h : ∀ i ∈ s, P (F i)) :
      P (fun f => ∑ i ∈ s, F i f) := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert i s hi ih =>
      simp_rw [sum_insert hi]
      exact add (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))
  let Z := univ.filter fun i => v i = 0
  let U := univ.filter fun i => ¬ v i = 0
  let A := U.filter fun i => v i < 0
  let B := U.filter fun i => ¬ v i < 0
  have neg i (hi : i ∈ A) := (mem_filter.mp hi).2
  have pos i (hi : i ∈ B) : 0 < v i :=
    lt_of_le_of_ne (not_lt.mp (mem_filter.mp hi).2)
      (Ne.symm (mem_filter.mp (mem_filter.mp hi).1).2)

  have split (f : ι → ℝ) : ∑ i, p i * f i = ∑ i ∈ Z, p i * f i +
      (∑ i ∈ A, p i * f i + ∑ i ∈ B, p i * f i) := by
    unfold A B U Z
    rw [sum_filter_add_sum_filter_not, sum_filter_add_sum_filter_not]
  simp_rw [split]
  apply add (sumP Z (fun i f => p i * f i)
    (fun i hi => single i (mem_filter.mp hi).2 _ (pp _)))
  have z : ∑ i ∈ Z, p i * v i = 0 :=
    sum_eq_zero fun i hi => by rw [(mem_filter.mp hi).2, mul_zero]
  rw [split, z, zero_add] at mean
  let C := ∑ i ∈ B, p i * v i
  have nc : ∑ i ∈ A, p i * v i = -C := eq_neg_of_add_eq_zero_left mean
  by_cases hc : 0 < C
  swap
  · have eb : B = ∅ := not_nonempty_iff_eq_empty.mp fun h =>
      hc (sum_pos (fun i hi => mul_pos (pp i) (pos i hi)) h)
    have ea : A = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      intro h
      have : ∑ i ∈ A, p i * v i < 0 :=
        sum_neg (fun i hi => mul_neg_of_pos_of_neg (pp i) (neg i hi)) h
      rw [nc, neg_lt_zero] at this
      exact hc this
    simpa [ea, eb]

  let F i j (f : ι → ℝ) := (p i * p j / C) * (v j * f i - v i * f j)
  have hp := sumP A (fun i f => ∑ j ∈ B, F i j f) fun i hi =>
    sumP B (F i) fun j hj =>
      pair i j (neg i hi) (pos j hj) _ (div_pos (mul_pos (pp i) (pp j)) hc)
  have e (f : ι → ℝ) : ∑ i ∈ A, ∑ j ∈ B, F i j f =
      ∑ i ∈ A, p i * f i + ∑ i ∈ B, p i * f i := by
    have e₁ i j : F i j f * C =
        (p i * f i) * (p j * v j) - (p i * v i) * (p j * f j) := by
      unfold F
      field_simp
    apply mul_right_cancel₀ hc.ne'
    simp_rw [sum_mul, e₁, sum_sub_distrib, ← sum_mul_sum, nc]
    unfold C
    ring
  simpa only [e] using hp

end

/-!
## Tape

Convex splitting on an auxiliary uniform random tape.
-/

section

namespace Tape
open Set

@[expose] public def U : Measure ℝ := volume.restrict (Ioc 0 1)

public instance : IsProbabilityMeasure U := ⟨by simp [U]⟩

public lemma mem : ∀ᵐ x ∂U, x ∈ Ioc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

public lemma insert_law (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal c • U.map (fun x => a + c*x) =
      volume.restrict (Ioc a (a+c)) := by
  let g (x) := a + c*x
  have law : volume.map g = ENNReal.ofReal c⁻¹ • volume := by
    change volume.map ((a + ·) ∘ (c * ·)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left hc.ne',
      Measure.map_smul _ (by fun_prop), map_add_left_eq_self, abs_of_pos (inv_pos.mpr hc)]
  have pre : g ⁻¹' Ioc a (a+c) = Ioc 0 1 := by
    have mono : StrictMono g := fun _ _ h =>
      add_lt_add_right (mul_lt_mul_of_pos_left h hc) _
    ext x
    have : g x ∈ Ioc (g 0) (g 1) ↔ x ∈ Ioc 0 1 := by
      rw [mem_Ioc, mono.lt_iff_lt, mono.le_iff_le, mem_Ioc]
    simpa [g] using this
  change ENNReal.ofReal c • U.map g = _
  rw [U, ← pre, ← Measure.restrict_map (by unfold g; fun_prop) measurableSet_Ioc,
    law, Measure.restrict_smul, smul_smul, ← ENNReal.ofReal_mul hc.le,
    mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_smul]

variable {Ω : Type} [MeasurableSpace Ω]

def inj (a c : ℝ) : ℝ × Ω → ℝ × Ω := Prod.map (fun x => a + c*x) id

lemma mi (a c : ℝ) : Measurable (inj a c : ℝ × Ω → _) :=
  ((measurable_const.add (measurable_const.mul measurable_fst)).prodMk measurable_snd)

variable (P : Measure Ω) [IsProbabilityMeasure P]

lemma split {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (e : p + q = 1) :
    U.prod P = ENNReal.ofReal p • (U.prod P).map (inj 0 p) +
      ENNReal.ofReal q • (U.prod P).map (inj p q) := by
  have part (a : ℝ) {c : ℝ} (hc : 0 < c) :
      ENNReal.ofReal c • (U.prod P).map (inj a c) =
        (volume.restrict (Ioc a (a+c))).prod P := by
    rw [inj, ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
      ← Measure.prod_smul_left, insert_law a hc]
  have d : Disjoint (Ioc 0 p) (Ioc p 1) :=
    disjoint_left.mpr fun _ hx hy => not_lt.mpr hx.2 hy.1
  have le : p ≤ 1 := e ▸ le_add_of_nonneg_right hq.le
  rw [part 0 hp, part p hq, e, zero_add, ← Measure.add_prod,
    ← Measure.restrict_union d measurableSet_Ioc, Ioc_union_Ioc_eq_Ioc hp.le le]
  rfl

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

public structure Blend (P : Measure Ω) (p q : ℝ) (f g h : Ω → A) : Prop where
  pp : 0 < p
  qp : 0 < q
  mf : Measurable f
  mg : Measurable g
  mh : Measurable h
  eqn : P.map h = ENNReal.ofReal p • P.map f + ENNReal.ofReal q • P.map g

public lemma exists_blend {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (e : p + q = 1)
    {f g : ℝ × Ω → A} (mf : Measurable f) (mg : Measurable g) :
    ∃ h : ℝ × Ω → A, Measurable h ∧
      Blend (U.prod P) p q (fun z => (z.2, f z)) (fun z => (z.2, g z)) (fun z => (z.2, h z)) := by
  let h (z : ℝ × Ω) := if z.1 ≤ p then f (z.1/p, z.2) else g ((z.1-p)/q, z.2)
  have mh : Measurable h := by
    apply Measurable.ite (measurableSet_le measurable_fst measurable_const) <;> fun_prop
  refine ⟨h, mh, hp, hq, measurable_snd.prodMk mf, measurable_snd.prodMk mg,
    measurable_snd.prodMk mh, ?_⟩
  have u : ∀ᵐ z ∂U.prod P, z.1 ∈ Ioc (0:ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae mem
  have h₁ : (fun z => (z.2, h z)) ∘ inj 0 p =ᵐ[U.prod P] fun z => (z.2, f z) := by
    filter_upwards [u] with z hz
    have hle : p * z.1 ≤ p := mul_le_of_le_one_right hp.le hz.2
    simp [inj, h, hle, mul_div_cancel_left₀ _ hp.ne']
  have h₂ : (fun z => (z.2, h z)) ∘ inj p q =ᵐ[U.prod P] fun z => (z.2, g z) := by
    filter_upwards [u] with z hz
    have hgt : ¬ p + q*z.1 ≤ p := not_le.mpr (lt_add_of_pos_right _ (mul_pos hq hz.1))
    simp [inj, h, hgt, mul_div_cancel_left₀ _ hq.ne']
  nth_rw 1 [split P hp hq e]
  rw [Measure.map_add _ _ (measurable_snd.prodMk mh),
    Measure.map_smul _ (measurable_snd.prodMk mh).aemeasurable,
    Measure.map_smul _ (measurable_snd.prodMk mh).aemeasurable,
    Measure.map_map (measurable_snd.prodMk mh) (mi ..),
    Measure.map_map (measurable_snd.prodMk mh) (mi ..),
    Measure.map_congr h₁, Measure.map_congr h₂]

namespace Blend

variable {P} {p q : ℝ} {f g h : Ω → A}

public lemma ae [StandardBorelSpace Ω] [StandardBorelSpace A]
    (b : Blend P p q f g h) (G : A → Prop)
    (hf : ∀ᵐ ω ∂P, G (f ω)) (hg : ∀ᵐ ω ∂P, G (g ω)) :
    ∀ᵐ ω ∂P, G (h ω) := by
  apply ae_of_ae_map b.mh.aemeasurable
  rw [b.eqn, ae_add_measure_iff, ae_iff, ae_iff, Measure.smul_apply, Measure.smul_apply,
    ae_iff.mp (ae_forward b.mf hf), ae_iff.mp (ae_forward b.mg hg)]
  simp

omit [IsProbabilityMeasure P]

public lemma integral (b : Blend P p q f g h)
    (F : A → ℝ) (mF : Measurable F)
    (hi : Integrable (fun ω => F (h ω)) P) :
    ∫ ω, F (h ω) ∂P = p * ∫ ω, F (f ω) ∂P + q * ∫ ω, F (g ω) ∂P := by
  have : Integrable F (P.map h) :=
    (integrable_map_measure mF.aestronglyMeasurable b.mh.aemeasurable).mpr hi
  rw [b.eqn, integrable_add_measure] at this
  rw [← integral_map b.mh.aemeasurable mF.aestronglyMeasurable, b.eqn,
    integral_add_measure this.1 this.2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal b.pp.le, ENNReal.toReal_ofReal b.qp.le,
    integral_map b.mf.aemeasurable mF.aestronglyMeasurable,
    integral_map b.mg.aemeasurable mF.aestronglyMeasurable]
  rfl

lemma measure (b : Blend P p q f g h) {S} (m : MeasurableSet S) :
    P (h ⁻¹' S) = ENNReal.ofReal p * P (f ⁻¹' S) + ENNReal.ofReal q * P (g ⁻¹' S) := by
  rw [← Measure.map_apply b.mh m, b.eqn, Measure.add_apply, Measure.smul_apply,
    Measure.smul_apply, Measure.map_apply b.mf m, Measure.map_apply b.mg m]
  rfl

public lemma fresh {C : Type} [MeasurableSpace C] {Q : Measure C}
    (b : Blend P p q f g h)
    (X : A → B) (Y : A → C) (mx : Measurable X) (my : Measurable Y)
    (hf : Fresh P (X ∘ f) (Y ∘ f) Q) (hg : Fresh P (X ∘ g) (Y ∘ g) Q) :
    Fresh P (X ∘ h) (Y ∘ h) Q := by
  refine ⟨mx.comp b.mh, my.comp b.mh, ?_⟩
  intro S T mS mT
  change P (h ⁻¹' (X ⁻¹' S ∩ Y ⁻¹' T)) = P (h ⁻¹' (X ⁻¹' S)) * Q T
  rw [b.measure ((mx mS).inter (my mT)), b.measure (mx mS),
    add_mul, mul_assoc, mul_assoc]
  exact congrArg₂ (· + ·) (congrArg (_ * ·) (hf.rect mS mT))
    (congrArg (_ * ·) (hg.rect mS mT))

end Blend

public lemma fresh_with_tape {Q : Measure B} [SFinite Q] {X : Ω → A} {Y : Ω → B}
    (h : Fresh P X Y Q) :
    Fresh (U.prod P) (X ∘ Prod.snd) (fun z => (z.1, Y z.2)) (U.prod Q) := by
  have mx : Measurable (X ∘ Prod.snd : ℝ × Ω → _) := h.fst.comp measurable_snd
  have my : Measurable fun z : ℝ × Ω => (z.1, Y z.2) :=
    measurable_fst.prodMk (h.snd.comp measurable_snd)
  refine ⟨mx, my, ?_⟩
  intro S T mS mT
  have e : U.prod P ((X ∘ Prod.snd) ⁻¹' S) = P (X ⁻¹' S) := by
    rw [Measure.prod_apply (mx mS)]
    change (∫⁻ _ : ℝ, P (X ⁻¹' S) ∂U) = _
    simp
  rw [e, Measure.prod_apply ((mx mS).inter (my mT)), Measure.prod_apply mT,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left mT)]
  exact lintegral_congr fun x => h.rect mS (mT.preimage (measurable_prodMk_left (x := x)))

end Tape

end

/-!
## Step

One-step embedding of a finite centered law in the Wiener path. The
simulation also produces a fresh random tape, for use by the next step.
-/

namespace Embedding
open Wiener

@[expose] public section

abbrev Base := ℝ × WPath

def seed := Tape.U.prod W

instance : IsProbabilityMeasure seed := by unfold seed; infer_instance

lemma toPath : MeasurePreserving Prod.snd seed W := measurePreserving_snd

lemma toTape : MeasurePreserving Prod.fst seed Tape.U := measurePreserving_fst

/-- Step output: (chosen label, time on Wiener path), and new seed. -/
abbrev Step (ι : Type) := Base → (ι × ℝ≥0) × Base

namespace Step

variable {ι : Type}

def pick (s : Step ι) (z : Base) := (s z).1.1
def time (s : Step ι) (z : Base) := (s z).1.2
def next (s : Step ι) (z : Base) := (s z).2
def avg (s : Step ι) (f : ι → ℝ) : ℝ := ∫ z, f (s.pick z) ∂seed

end Step

end

variable {ι : Type} [MeasurableSpace ι]

public structure Sound (D : WPath → ℝ) (v : ι → ℝ) (s : Step ι) : Prop where
  fresh : Fresh seed (fun z => (s.pick z, s.time z)) s.next seed
  path : ∀ᵐ z ∂seed, z.2 (s.time z) = v (s.pick z) ∧
    (s.next z).2 = WPath.shift (s.time z) z.2 ∧
    (s.time z : ℝ)^2 ≤ D z.2

public structure Valid (D : WPath → ℝ) (v : ι → ℝ) (s : Step ι) : Prop
    extends Sound D v s where
  moment : ∫ z, (v (s.pick z))^2 - s.time z ∂seed = 0

variable {D : WPath → ℝ} {v : ι → ℝ} {s : Step ι}

namespace Sound

public lemma meas (h : Sound D v s) : Measurable s := h.fresh.fst.prodMk h.fresh.snd

public lemma mpick (h : Sound D v s) : Measurable s.pick := h.fresh.fst.fst

public lemma mtime (h : Sound D v s) : Measurable s.time := h.fresh.fst.snd

public lemma itime (h : Sound D v s) (iD : Integrable D W) :
    Integrable (fun z => (s.time z : ℝ)) seed := by
  apply ((integrable_const 1).add
    ((toPath.integrable_comp iD.1).mpr iD)).mono' (by have := h.mtime; fun_prop)
  filter_upwards [h.path] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
  change _ ≤ 1 + D z.2
  linarith only [hz.2.2, sq_nonneg ((s.time z : ℝ)-1/2)]

end Sound

variable [Fintype ι] [MeasurableSingletonClass ι]

public lemma Sound.ipick (h : Sound D v s) (f : ι → ℝ) :
    Integrable (fun z => f (s.pick z)) seed := by
  obtain ⟨M, b⟩ := Finite.exists_le (fun i => ‖f i‖)
  exact .of_bound ((measurable_of_countable f).comp h.mpick).aestronglyMeasurable M
    (Eventually.of_forall fun _ => b _)

lemma mix {t : Step ι} (hs : Valid D v s) (ht : Valid D v t)
    (iD : Integrable D W) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (e : p+q=1) :
    ∃ u, Valid D v u ∧ ∀ f, u.avg f = p*s.avg f + q*t.avg f := by
  obtain ⟨u, -, b⟩ := Tape.exists_blend W hp hq e hs.meas ht.meas
  change Step ι at u
  have hu : Sound D v u :=
    ⟨b.fresh (fun x => x.2.1) (fun x => x.2.2)
        (by fun_prop) (by fun_prop) hs.fresh ht.fresh,
      b.ae (fun x => x.1 x.2.1.2 = v x.2.1.1 ∧
        x.2.2.2 = WPath.shift x.2.1.2 x.1 ∧
        (x.2.1.2 : ℝ)^2 ≤ D x.1) hs.path ht.path⟩
  refine ⟨u, ⟨hu, ?_⟩, fun f =>
    b.integral (fun x => f x.2.1.1)
      ((measurable_of_countable f).comp (by fun_prop)) (hu.ipick f)⟩

  have mv := measurable_of_countable v
  calc
    _ = p * ∫ z, (v (s.pick z))^2 - s.time z ∂seed +
        q * ∫ z, (v (t.pick z))^2 - t.time z ∂seed :=
      b.integral (fun x => (v x.2.1.1)^2 - x.2.1.2) (by fun_prop)
        ((hu.ipick fun i => (v i)^2).sub (hu.itime iD))
    _ = 0 := by rw [hs.moment, ht.moment, mul_zero, mul_zero, add_zero]

/-- Positive multiples of the laws (on labels) for which we can
simulate one step, plus zero. The mixing lemma gives closure under
addition. -/
def Cone (D : WPath → ℝ) (v : ι → ℝ) (F : (ι → ℝ) → ℝ) : Prop :=
  F = (fun _ => 0) ∨
    ∃ s, Valid D v s ∧ ∃ c : ℝ, 0 < c ∧ ∀ f, F f = c * s.avg f

lemma add (iD : Integrable D W) {F G} (hF : Cone D v F) (hG : Cone D v G) :
    Cone D v (fun f => F f + G f) := by
  rcases hF with rfl|hF
  · simpa only [zero_add]
  rcases hG with rfl|hG
  · simpa only [add_zero] using (show Cone D v F from .inr hF)
  obtain ⟨s, hs, a, ha, ef⟩ := hF
  obtain ⟨t, ht, b, hb, eg⟩ := hG
  have pos := add_pos ha hb
  obtain ⟨u, hu, eu⟩ := mix hs ht iD (div_pos ha pos) (div_pos hb pos)
    (by rw [← add_div, div_self pos.ne'])
  refine .inr ⟨u, hu, _, pos, fun f => ?_⟩
  change F f + G f = _
  rw [ef, eg, eu]
  field_simp

omit [Fintype ι] [MeasurableSingletonClass ι] in
lemma single (nn : ∀ᵐ w ∂W, 0 ≤ D w) (i : ι) (hi : v i = 0) (a : ℝ) (ha : 0 < a) :
    Cone D v (fun f => a * f i) := by
  let s : Step ι := fun z => ((i,0),z)
  refine .inr ⟨s, ⟨⟨?_, ?_⟩, ?_⟩, a, ha, ?_⟩
  · change Fresh seed (fun _ => (i,(0:ℝ≥0))) id seed
    refine ⟨measurable_const, measurable_id, ?_⟩
    intro S T _ _
    by_cases h : (i,(0:ℝ≥0)) ∈ S <;> simp [Set.preimage, h]
  · filter_upwards [toPath.quasiMeasurePreserving.ae (isW.zero.and nn)] with z h
    exact ⟨h.1.trans hi.symm, (WPath.shift_zero h.1).symm,
      by simpa [Step.time, s] using h.2⟩
  · simp [Step.pick, Step.time, s, hi]
  · simp [Step.avg, Step.pick, s]

lemma pair {K} (he : Exit.Embeds K D) (vb : ∀ i, |v i| ≤ K)
    (i j : ι) (hi : v i < 0) (hj : 0 < v j) (a : ℝ) (ha : 0 < a) :
    Cone D v (fun f => a * (v j * f i - v i * f j)) := by
  obtain ⟨τ, -, hr, hp, mean, moment⟩ := he
    (abs_le.mp (vb i)).1 (abs_le.mp (vb j)).2 hi hj
  let pick (x : ℝ) := if x = v i then i else j
  have mp : Measurable pick :=
    Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  let s : Step ι := fun z =>
    ((pick (z.2 (τ z.2)), τ z.2), z.1, WPath.shift (τ z.2) z.2)
  have hs : Sound D v s := by
    constructor
    · exact Tape.fresh_with_tape W
        (Fresh.left hr ((mp.comp measurable_snd).prodMk measurable_fst))
    · filter_upwards [toPath.quasiMeasurePreserving.ae hp] with z h
      refine ⟨?_, rfl, h.2⟩
      change z.2 (τ z.2) = v (pick _)
      unfold pick
      split
      · assumption
      · exact h.1.resolve_left (by assumption)
  have dpos := sub_pos.mpr (hi.trans hj)
  refine .inr ⟨s, ⟨hs, ?_⟩, a * (v j - v i), mul_pos ha dpos, ?_⟩

  · calc
      _ = ∫ z, (z.2 (τ z.2))^2 - τ z.2 ∂seed :=
        integral_congr_ae (hs.path.mono fun z h => by rw [← h.1]; rfl)
      _ = 0 := by
        rw [seed, integral_fun_snd (fun w => (w (τ w))^2 - τ w), moment, smul_zero]
  · intro f
    have mv : ∫ z, v (s.pick z) ∂seed = 0 := by
      calc
        _ = ∫ z, z.2 (τ z.2) ∂seed := integral_congr_ae (hs.path.mono fun _ h => h.1.symm)
        _ = 0 := by rw [seed, integral_fun_snd (fun w : WPath => w (τ w)), mean, smul_zero]
    have e : (v j - v i) * s.avg f = v j * f i - v i * f j := by
      rw [Step.avg, ← integral_const_mul]
      have alg z : (v j - v i) * f (s.pick z) =
          (v j * f i - v i * f j) + (f j - f i) * v (s.pick z) := by
        simp only [Step.pick, s, pick]
        split <;> ring
      simp_rw [alg]
      rw [integral_add (integrable_const _) ((hs.ipick v).const_mul _),
        integral_const_mul, mv]
      simp
    rw [mul_assoc a, e]

public theorem simulate (K : ℝ) : ∃ D, Integrable D W ∧ (∀ᵐ w ∂W, 0 ≤ D w) ∧
    ∀ {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
      (p v : J → ℝ), (∀ i, 0 < p i) → (∑ i, p i = 1) → (∀ i, |v i| ≤ K) →
      (∑ i, p i * v i = 0) →
      ∃ s, Valid D v s ∧ ∀ f, s.avg f = ∑ i, p i * f i := by
  obtain ⟨D, iD, nn, he⟩ := Exit.embed K
  refine ⟨D, iD, nn, ?_⟩
  intro J _ _ _ p v pp ps vb mean
  rcases centered_cone p v pp mean (Cone D v) (.inl rfl) (add iD)
      (single nn) (pair he vb) with h|⟨s, hs, c, -, e⟩
  · have := congrFun h (fun _ => 1)
    simp [ps] at this
  · have ec : 1 = c := by simpa [Step.avg, ps] using e (fun _ => 1)
    exact ⟨s, hs, fun f => by simpa only [← ec, one_mul] using (e f).symm⟩

end Embedding

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
