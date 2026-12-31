module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Products and densities of measures in the zoom calculus

Pair any two measures in order (outer, inner). No integrability hypothesis
is needed for the iterated-integral identity in this order. The product
of finite measures is finite. Likewise for locally finite. Also a
product with a scalar density (of nonnegative sign, for finiteness).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra

section Products

variable {α β R S : Type}

section Measure
variable [Zoom]

def MeasureZ.prod (μ : MeasureZ α) (ν : MeasureZ β) : MeasureZ (α × β) where
  set := μ.set ×ˢ ν.set
  eval := {
    toFun := fun f => ∫ᶻ x, (∫ᶻ y, f (x, y) ∂ν) ∂μ
    map_add' := by
      intro f g
      simp only [Pi.add_apply, integralZ_add]
    map_smul' := by
      intro c f
      simp only [Pi.smul_apply, integralZ_smul, RingHom.id_apply]
  }
  congr h := integralZ_congr fun _ hx => integralZ_congr fun _ hy => h ⟨hx, hy⟩

variable (μ : MeasureZ α) (ν : MeasureZ β)

theorem MeasureZ.prod_set : (μ.prod ν).set = μ.set ×ˢ ν.set := rfl

theorem integralZ_prod {C : Type} [AddCommGroup C] [Module K C]
    [Prices C] [Arcs C] [Cart C] (f : α × β → C) :
    integralZ (μ.prod ν) f = ∫ᶻ x, (∫ᶻ y, f (x, y) ∂ν) ∂μ := by
  apply Cart.coord.injective
  funext i
  simp only [Cart.coord_integralZ]
  rfl

theorem MeasureZ.prod_mass : (μ.prod ν).mass = μ.mass * ν.mass :=
  integralZ_const μ ν.mass

end Measure

namespace Rule

def prod (p : Rule R) (q : Rule S) : Rule (R × S) where
  Index := p.Index × q.Index
  indices := p.indices ×ˢ q.indices
  x k := (p.x k.1, q.x k.2)
  weight k := p.weight k.1 * q.weight k.2

variable (p : Rule R) (q : Rule S)

theorem prod_set : (p.prod q).set = p.set ×ˢ q.set := by
  ext x
  constructor
  · rintro ⟨⟨i,j⟩, h, rfl⟩
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp h
    exact ⟨⟨_, hi, rfl⟩, ⟨_, hj, rfl⟩⟩
  · rintro ⟨⟨i, hi, ri⟩, ⟨j, hj, rj⟩⟩
    exact ⟨(i,j), Finset.mem_product.mpr ⟨hi, hj⟩, Prod.ext ri rj⟩

theorem prod_mass : (p.prod q).mass = p.mass * q.mass := by
  simp only [mass, prod, Finset.sum_product, Finset.sum_mul_sum]

theorem eval_prod {C : Type} [AddCommMonoid C] [Module ℝ C] (f : R × S → C) :
    (p.prod q).eval f = p.eval (fun x => q.eval (fun y => f (x, y))) := by
  simp only [eval, prod, Finset.sum_product, Finset.smul_sum, mul_smul]

theorem Signed.prod {p : Rule R} {q : Rule S} (hp : p.Signed) (hq : q.Signed) :
    (p.prod q).Signed := by
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · left
    intro k h
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp h
    exact mul_nonneg (hp _ hi) (hq _ hj)
  · right
    intro k h
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp h
    exact mul_nonpos_of_nonneg_of_nonpos (hp _ hi) (hq _ hj)
  · right
    intro k h
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp h
    exact mul_nonpos_of_nonpos_of_nonneg (hp _ hi) (hq _ hj)
  · left
    intro k h
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp h
    exact mul_nonneg_of_nonpos_of_nonpos (hp _ hi) (hq _ hj)

end Rule

variable [Zoom] [Reps α R] [Reps β S]
variable {μ : MeasureZ α} {ν : MeasureZ β}
variable {p : Hy (Rule R)} {q : Hy (Rule S)}

theorem Rule.Valid.prod {s : Set α} {t : Set β} (hp : Rule.Valid s p) (hq : Rule.Valid t q) :
    Rule.Valid (s ×ˢ t) (Rule.prod p q) where
  signed := (hp.signed.and hq.signed).mono fun h => h.1.prod h.2
  nodes := by
    intro x hx
    simp only [Rule.prod_set] at hx
    obtain ⟨a, ha, ra⟩ := hp.nodes (x := x.1) (hx.mono fun h => h.1)
    obtain ⟨b, hb, rb⟩ := hq.nodes (x := x.2) (hx.mono fun h => h.2)
    exact ⟨(a,b), ⟨ha,hb⟩, ra, rb⟩
  mass := by
    simp only [Rule.prod_mass]
    exact hp.mass.mul hq.mass

theorem Samples.prod (hp : Samples μ p) (hq : Samples ν q) :
    Samples (μ.prod ν) (Rule.prod p q) where
  valid := hp.valid.prod hq.valid
  reads_k := by
    intro f g hf
    simp only [integralZ_prod, Rule.eval_prod]
    apply hp.reads_k
    intro x hx X rx
    apply hq.reads_k
    intro y hy Y ry
    exact hf (a := (x, y)) (x := (X, Y)) ⟨hx, hy⟩ ⟨rx, ry⟩

instance [GenericTheory] [μ.Finite] [ν.Finite] : (μ.prod ν).Finite where
  compact_set := μ.compact_set.prod ν.compact_set
  exists_samples := by
    obtain ⟨_, hp⟩ := μ.exists_samples
    obtain ⟨_, hq⟩ := ν.exists_samples
    exact ⟨_, hp.prod hq⟩

variable [GenericTheory]

theorem IntegrableZ.prod_right {C T : Type} [Zero C] [Reps C T] {f : α × β → C}
    (hf : IntegrableZ f (μ.prod ν)) {x} (hx : x ∈ μ.set) :
    IntegrableZ (fun y => f (x, y)) ν where
  lifts := hf.lifts.comp (.pair (.const _) .id) fun _ hy => ⟨hx, hy⟩
  support := by
    obtain ⟨_, ht, hts, h⟩ := hf.support
    refine ⟨_, ht.snd, Set.image_subset_iff.mpr (fun _ hz => (hts hz).2), ?_⟩
    exact fun y hy hn => ⟨_, h _ ⟨hx, hy⟩ hn, rfl⟩

theorem IntegrableZ.prod_integral {C T : Type} [AddCommGroup C] [Module K C]
    [Prices C] [Arcs C] [Cart C] [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]
    [ν.Local] {f : α × β → C} (hf : IntegrableZ f (μ.prod ν)) :
    IntegrableZ (fun x => ∫ᶻ y, f (x, y) ∂ν) μ :=
  integrableZ_integralZ hf.lifts hf.support

instance [μ.Local] [ν.Local] : (μ.prod ν).Local where
  crop := by
    intro s hs hs'
    obtain ⟨m, hm⟩ := μ.crop hs.fst (Set.image_subset_iff.mpr fun _ hx => (hs' hx).1)
    obtain ⟨n, hn⟩ := ν.crop hs.snd (Set.image_subset_iff.mpr fun _ hx => (hs' hx).2)
    have := hm.finite
    have := hn.finite
    refine ⟨m.prod n, inferInstance, Set.prod_mono hm.subset hn.subset,
      fun _ hz => ⟨hm.contains ⟨_, hz, rfl⟩, hn.contains ⟨_, hz, rfl⟩⟩, ?_⟩
    intro f hf h
    have hi : IntegrableZ f (μ.prod ν) := ⟨hf, s, hs, hs', h⟩
    rw [integralZ_prod, integralZ_prod]
    refine (hm.integral_k hi.prod_integral.lifts ?_).trans ?_
    · intro x hx hnz
      by_contra hn
      apply hnz
      refine (integralZ_congr ?_).trans (integralZ_zero ν)
      intro y hy
      exact not_ne_iff.mp fun hne => hn ⟨_, h _ ⟨hx, hy⟩ hne, rfl⟩
    · apply integralZ_congr
      intro x hx
      exact hn.integral_k (hi.prod_right (hm.subset hx)).lifts
        fun y hy hne => ⟨_, h _ ⟨hm.subset hx, hy⟩ hne, rfl⟩

instance [ν.Local] [μ.Pos] [ν.Pos] : (μ.prod ν).Pos where
  nonneg hf h := by
    rw [integralZ_prod]
    exact MeasureZ.Pos.nonneg hf.prod_integral fun _ hx =>
      MeasureZ.Pos.nonneg (hf.prod_right hx) fun _ hy => h _ ⟨hx, hy⟩

end Products

/-! ## Product with a density -/

variable {α R : Type}

section
variable [Zoom]

def MeasureZ.withDensity (μ : MeasureZ α) (w : α → K) : MeasureZ α where
  set := μ.set
  eval := {
    toFun := fun f => ∫ᶻ x, w x * f x ∂μ
    map_add' := by
      intro f g
      simp only [Pi.add_apply, mul_add, integralZ_add]
    map_smul' := by
      intro c f
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
        integralZ_const_mul, RingHom.id_apply]
  }
  congr h := integralZ_congr fun _ hx => congrArg (_ * ·) (h hx)

variable (μ : MeasureZ α) (w : α → K)

theorem MeasureZ.withDensity_set : (μ.withDensity w).set = μ.set := rfl

theorem integralZ_withDensity {C : Type} [AddCommGroup C] [Module K C]
    [Prices C] [Arcs C] [Cart C] (f : α → C) :
    integralZ (μ.withDensity w) f = ∫ᶻ x, w x • f x ∂μ := by
  apply Cart.coord.injective
  funext i
  simp only [Cart.coord_integralZ, map_smul]
  rfl

theorem MeasureZ.withDensity_mass : (μ.withDensity w).mass = integralZ μ w := by
  simp only [MeasureZ.mass, integralZ_withDensity, smul_eq_mul, mul_one]

end

namespace Rule

def withDensity (p : Rule R) (w : R → ℝ) : Rule R :=
  { p with weight := fun i => p.weight i * w (p.x i) }

theorem Signed.withDensity {p : Rule R} (hp : p.Signed) {w : R → ℝ} (hw : ∀ x, 0 ≤ w x) :
    (p.withDensity w).Signed :=
  hp.imp
    (fun h i hi => mul_nonneg (h i hi) (hw _))
    (fun h i hi => mul_nonpos_of_nonpos_of_nonneg (h i hi) (hw _))

variable (p : Rule R) (w : R → ℝ)

theorem eval_withDensity {C : Type} [AddCommMonoid C] [Module ℝ C] (f : R → C) :
    (p.withDensity w).eval f = p.eval (fun x => w x • f x) := by
  simp only [eval, withDensity, mul_smul]

theorem withDensity_mass : (p.withDensity w).mass = p.eval w := rfl

end Rule

variable [Zoom] [Reps α R] {μ : MeasureZ α} {w : α → K}

theorem Samples.withDensity {p : Hy (Rule R)} {W : Hy (R → ℝ)} (hp : Samples μ p)
    (hw : ModelsOn w W μ.set) (hn : Ev (∀ x, 0 ≤ W x)) :
    Samples (μ.withDensity w) (Rule.withDensity p W) where
  valid := {
    signed := (hp.valid.signed.and hn).mono fun h => h.1.withDensity h.2
    nodes := hp.valid.nodes
    mass := (hp.reads_k hw).moderate
  }
  reads_k := by
    intro f g hf
    simp only [integralZ_withDensity, Rule.eval_withDensity]
    exact hp.reads_k fun _ hx _ rx => (hw hx rx).mul (hf hx rx)

namespace MeasureZ

theorem finite_withDensity [μ.Finite] (hw : LiftsOn w μ.set) (hn : ∀ x ∈ μ.set, 0 ≤ w x) :
    (μ.withDensity w).Finite where
  compact_set := μ.compact_set
  exists_samples := by
    obtain ⟨W, hW⟩ := hw
    have hw' : ModelsOn w (fun x => |W x|) μ.set := by
      intro x hx X rx
      rw [← abs_of_nonneg (hn x hx)]
      exact (hW hx rx).abs
    obtain ⟨_, hp⟩ := μ.exists_samples
    exact ⟨_, hp.withDensity hw' (.of_forall fun _ => abs_nonneg _)⟩

theorem local_withDensity [μ.Local] (hw : LiftsOn w μ.set) (hn : ∀ x ∈ μ.set, 0 ≤ w x) :
    (μ.withDensity w).Local where
  crop := by
    intro s hs hs'
    obtain ⟨ν, hv⟩ := μ.crop hs hs'
    have := hv.finite
    refine ⟨ν.withDensity w, finite_withDensity (hw.mono hv.subset)
      (fun x hx => hn x (hv.subset hx)), hv.subset, hv.contains, ?_⟩
    intro f hf h
    exact hv.integral_k (hw.mul hf) fun x hx hne => h x hx (right_ne_zero_of_mul hne)

theorem pos_withDensity [μ.Pos] (hw : LiftsOn w μ.set) (hn : ∀ x ∈ μ.set, 0 ≤ w x) :
    (μ.withDensity w).Pos where
  nonneg hf h := by
    rw [integralZ_withDensity]
    refine Pos.nonneg ⟨hw.mul hf.lifts, ?_⟩ (fun x hx => mul_nonneg (hn x hx) (h x hx))
    obtain ⟨s, hs, hs', hsupp⟩ := hf.support
    exact ⟨s, hs, hs', fun x hx hne => hsupp x hx (right_ne_zero_of_mul hne)⟩

end MeasureZ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
