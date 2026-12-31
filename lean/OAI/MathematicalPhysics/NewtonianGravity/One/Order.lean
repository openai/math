module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Growth.Attributes

@[expose] public section
noncomputable section
open Filter Asymptotics Topology
namespace OAI.MathematicalPhysics.NewtonianGravity.One

variable {ι κ : Type*} {l : Filter ι} {a b : ι → ℝ}
variable {E F G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [SeminormedAddCommGroup G]
variable {f f' f₃ : ι → E} {g : ι → F} {u : ι → G}

theorem two_le_scaleBar (x : ℝ) : 2 ≤ scaleBar x := le_max_right _ _

theorem abs_le_scaleBar (x : ℝ) : |x| ≤ scaleBar x := le_max_left _ _

theorem scaleBar_pow_pos (x : ℝ) (n : ℕ) : 0 < scaleBar x ^ n :=
  pow_pos (scaleBar_pos x) n

theorem exists_le_scaleBar_pow (c : ℝ) : ∃ n : ℕ, ∀ x, c ≤ scaleBar x ^ n :=
  let ⟨n, hn⟩ := pow_unbounded_of_one_lt c one_lt_two
  ⟨n, fun x => hn.le.trans (pow_le_pow_left₀ zero_le_two (two_le_scaleBar x) n)⟩

theorem moderate_iff : Moderate l a f ↔ ∃ n : ℕ, ∀ᶠ i in l, ‖f i‖ ≤ scaleBar (a i) ^ n := by
  simp only [Moderate, ModLe, norm_one, mul_one]

theorem tiny_iff : Tiny l a f ↔ ∀ n : ℕ, ∀ᶠ i in l, ‖f i‖ ≤ (scaleBar (a i) ^ n)⁻¹ := by
  simp only [Tiny, ModLt, norm_one, mul_one]

section Reindexing
variable {p : κ → ι} {k : Filter κ}

@[growth_comp] theorem ModLe.comp_tendsto (h : ModLe l a f g) (hp : Tendsto p k l) :
    ModLe k (a ∘ p) (f ∘ p) (g ∘ p) :=
  h.imp fun _ hn => hp.eventually hn

@[growth_comp] theorem ModLt.comp_tendsto (h : ModLt l a f g) (hp : Tendsto p k l) :
    ModLt k (a ∘ p) (f ∘ p) (g ∘ p) :=
  fun n => hp.eventually (h n)

@[growth_comp] theorem ModBoth.comp_tendsto (h : ModBoth l a f g) (hp : Tendsto p k l) :
    ModBoth k (a ∘ p) (f ∘ p) (g ∘ p) :=
  ⟨h.1.comp_tendsto hp, h.2.comp_tendsto hp⟩

@[growth_comp] theorem Moderate.comp_tendsto (h : Moderate l a f) (hp : Tendsto p k l) :
    Moderate k (a ∘ p) (f ∘ p) :=
  ModLe.comp_tendsto h hp

@[growth_comp] theorem Tiny.comp_tendsto (h : Tiny l a f) (hp : Tendsto p k l) :
    Tiny k (a ∘ p) (f ∘ p) :=
  ModLt.comp_tendsto h hp

@[growth_comp] theorem ModUnit.comp_tendsto (h : ModUnit l a f) (hp : Tendsto p k l) :
    ModUnit k (a ∘ p) (f ∘ p) :=
  ModBoth.comp_tendsto h hp

@[growth_comp] theorem Subscale.comp_tendsto (h : Subscale l a b) (hp : Tendsto p k l) :
    Subscale k (a ∘ p) (b ∘ p) :=
  Moderate.comp_tendsto h hp

@[growth_comp] theorem Separated.comp_tendsto (h : Separated l a b) (hp : Tendsto p k l) :
    Separated k (a ∘ p) (b ∘ p) :=
  Tiny.comp_tendsto (f := fun i => (scaleBar (b i))⁻¹) (p := p) h hp

end Reindexing

/-! ## Comparison and transitivity -/

theorem ModLe.of_bound (h : ∀ᶠ i in l, ‖f i‖ ≤ ‖g i‖) : ModLe l a f g :=
  ⟨0, h.mono fun i hi => by rw [pow_zero, one_mul]; exact hi⟩

theorem ModLe.of_bigO (h : f =O[l] g) : ModLe l a f g := by
  obtain ⟨c, hc⟩ := isBigO_iff.mp h
  obtain ⟨n, hn⟩ := exists_le_scaleBar_pow c
  exact ⟨n, hc.mono fun _ hi => hi.trans (mul_le_mul_of_nonneg_right (hn _) (norm_nonneg _))⟩

theorem ModLe.refl (l : Filter ι) (a : ι → ℝ) (f : ι → E) : ModLe l a f f :=
  .of_bound (Eventually.of_forall fun _ => le_rfl)

theorem modLt_iff : ModLt l a f g ↔
    ∀ n : ℕ, ∀ᶠ i in l, scaleBar (a i) ^ n * ‖f i‖ ≤ ‖g i‖ := by
  simp only [ModLt, le_inv_mul_iff₀ (scaleBar_pow_pos _ _)]

theorem ModLt.bound (h : ModLt l a f g) : ∀ᶠ i in l, ‖f i‖ ≤ ‖g i‖ := by
  simpa only [pow_zero, one_mul] using modLt_iff.mp h 0

theorem ModLt.littleO (h : ModLt l a f g) : f =o[l] g := by
  refine isLittleO_iff.mpr fun c hc => ?_
  obtain ⟨n, hn⟩ := exists_le_scaleBar_pow c⁻¹
  exact (h n).mono fun _ hi => hi.trans
    (mul_le_mul_of_nonneg_right ((inv_le_comm₀ (scaleBar_pow_pos _ _) hc).mpr (hn _))
      (norm_nonneg _))

theorem ModLt.le (h : ModLt l a f g) : ModLe l a f g := .of_bound h.bound

theorem ModLe.trans (h : ModLe l a f g) (h' : ModLe l a g u) : ModLe l a f u := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  refine ⟨m + n, (hm.and hn).mono fun i ⟨hi, hi'⟩ => ?_⟩
  rw [pow_add, mul_assoc]
  exact hi.trans (mul_le_mul_of_nonneg_left hi' (scaleBar_pow_pos _ _).le)

theorem ModLe.trans_lt (h : ModLe l a f g) (h' : ModLt l a g u) : ModLt l a f u := by
  obtain ⟨m, hm⟩ := h
  refine modLt_iff.mpr fun n => (hm.and (modLt_iff.mp h' (n + m))).mono fun i ⟨hi, hi'⟩ => ?_
  rw [pow_add, mul_assoc] at hi'
  exact (mul_le_mul_of_nonneg_left hi (scaleBar_pow_pos _ n).le).trans hi'

theorem ModLt.trans_le (h : ModLt l a f g) (h' : ModLe l a g u) : ModLt l a f u := by
  obtain ⟨m, hm⟩ := h'
  refine modLt_iff.mpr fun n => ((modLt_iff.mp h (m + n)).and hm).mono fun i ⟨hi, hi'⟩ => ?_
  rw [pow_add, mul_assoc] at hi
  exact le_of_mul_le_mul_left (hi.trans hi') (scaleBar_pow_pos _ m)

theorem ModLt.trans (h : ModLt l a f g) (h' : ModLt l a g u) : ModLt l a f u :=
  h.trans_le h'.le

theorem ModBoth.trans (h : ModBoth l a f g) (h' : ModBoth l a g u) : ModBoth l a f u :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem ModBoth.symm (h : ModBoth l a f g) : ModBoth l a g f := ⟨h.2, h.1⟩

theorem ModBoth.of_norm_eq (h : ∀ᶠ i in l, ‖f i‖ = ‖g i‖) : ModBoth l a f g :=
  ⟨.of_bound (h.mono fun _ => Eq.le), .of_bound (h.mono fun _ => Eq.ge)⟩

theorem ModBoth.of_eventuallyEq (h : f =ᶠ[l] f') : ModBoth l a f f' :=
  .of_norm_eq (h.mono fun _ hi => congrArg _ hi)

theorem ModLe.congr_left (h : ModLe l a f g) (h' : f =ᶠ[l] f') : ModLe l a f' g :=
  (ModBoth.of_eventuallyEq h').2.trans h

theorem ModLe.neg (h : ModLe l a f g) : ModLe l a (fun i => - f i) g :=
  (ModLe.of_bound (.of_forall fun _ => (norm_neg _).le)).trans h

/-! ## Operations with moderate and tiny quantities -/

theorem Moderate.le (h : Moderate l a f) : ModLe l a f (fun _ => (1 : ℝ)) := h

theorem Tiny.lt (h : Tiny l a f) : ModLt l a f (fun _ => (1 : ℝ)) := h

theorem Moderate.of_bounded (c : ℝ) (h : ∀ᶠ i in l, ‖f i‖ ≤ c) : Moderate l a f :=
  let ⟨n, hn⟩ := exists_le_scaleBar_pow c
  moderate_iff.mpr ⟨n, h.mono fun _ hi => hi.trans (hn _)⟩

theorem Moderate.const (x : E) : Moderate l a (fun _ => x) :=
  .of_bounded _ (Eventually.of_forall fun _ => le_rfl)

theorem moderate_scaleBar : Moderate l a (fun i => scaleBar (a i)) :=
  moderate_iff.mpr ⟨1, Eventually.of_forall fun _ => by
    rw [Real.norm_eq_abs, abs_of_pos (scaleBar_pos _), pow_one]⟩

theorem Moderate.self : Moderate l a a :=
  moderate_iff.mpr ⟨1, Eventually.of_forall fun _ => by rw [pow_one]; exact abs_le_scaleBar _⟩

theorem Tiny.tendsto (h : Tiny l a f) : Tendsto f l (𝓝 0) :=
  (isLittleO_one_iff ℝ).mp h.lt.littleO

theorem Tiny.moderate (h : Tiny l a f) : Moderate l a f := h.lt.le

theorem ModUnit.moderate (h : ModUnit l a f) : Moderate l a f := h.1

theorem Moderate.of_modLe (h : Moderate l a g) (h' : ModLe l a f g) : Moderate l a f :=
  h'.trans h

theorem Moderate.of_bound (h : Moderate l a g) (h' : ∀ᶠ i in l, ‖f i‖ ≤ ‖g i‖) :
    Moderate l a f :=
  h.of_modLe (.of_bound h')

theorem Moderate.of_le (h : Moderate l a b) (h' : ∀ᶠ i in l, ‖f i‖ ≤ b i) :
    Moderate l a f :=
  h.of_bound (h'.mono fun _ hi => hi.trans (le_abs_self _))

theorem Moderate.congr (h : Moderate l a f) (h' : f =ᶠ[l] f') : Moderate l a f' :=
  h.le.congr_left h'

theorem Moderate.norm (h : Moderate l a f) : Moderate l a (fun i => ‖f i‖) :=
  h.of_bound (Eventually.of_forall fun _ => (norm_norm _).le)

theorem Moderate.neg (h : Moderate l a f) : Moderate l a (fun i => - f i) :=
  h.le.neg

theorem Tiny.of_modLe (h : Tiny l a g) (h' : ModLe l a f g) : Tiny l a f :=
  h'.trans_lt h

theorem Tiny.of_bound (h : Tiny l a g) (h' : ∀ᶠ i in l, ‖f i‖ ≤ ‖g i‖) :
    Tiny l a f :=
  h.of_modLe (.of_bound h')

theorem Tiny.of_le (h : Tiny l a b) (h' : ∀ᶠ i in l, ‖f i‖ ≤ b i) :
    Tiny l a f :=
  h.of_bound (h'.mono fun _ hi => hi.trans (le_abs_self _))

theorem Tiny.congr (h : Tiny l a f) (h' : f =ᶠ[l] f') : Tiny l a f' :=
  h.of_modLe (ModBoth.of_eventuallyEq h').2

theorem Tiny.norm (h : Tiny l a f) : Tiny l a (fun i => ‖f i‖) :=
  h.of_bound (Eventually.of_forall fun _ => (norm_norm _).le)

theorem Tiny.neg (h : Tiny l a f) : Tiny l a (fun i => - f i) :=
  h.of_bound (Eventually.of_forall fun _ => (norm_neg _).le)

/-- Often useful to establish comparisons by constructing moderate factors for the estimate.
No positivity or nonvanishing assumption required. -/
theorem ModLe.of_le_mul (hb : Moderate l a b)
    (h : ∀ᶠ i in l, ‖f i‖ ≤ b i * ‖g i‖) : ModLe l a f g :=
  let ⟨n, hn⟩ := moderate_iff.mp hb
  ⟨n, (h.and hn).mono fun _ ⟨hi, hb⟩ => hi.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans hb) (norm_nonneg _))⟩

theorem ModLt.of_le_mul (hb : Tiny l a b)
    (h : ∀ᶠ i in l, ‖f i‖ ≤ b i * ‖g i‖) : ModLt l a f g :=
  fun n => (h.and (tiny_iff.mp hb n)).mono fun _ ⟨hi, hb⟩ => hi.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans hb) (norm_nonneg _))

/-! ## Products, sums and displacements -/

theorem ModLe.prod (hf : ModLe l a f u) (hg : ModLe l a g u) :
    ModLe l a (fun i => (f i, g i)) u := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨max m n, (hm.and hn).mono fun i ⟨hi, hj⟩ => ?_⟩
  have h (k : ℕ) (hk : k ≤ max m n) := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_scaleBar (a i)) hk) (norm_nonneg (u i))
  exact max_le (hi.trans (h m (le_max_left ..))) (hj.trans (h n (le_max_right ..)))

theorem ModLt.prod (hf : ModLt l a f u) (hg : ModLt l a g u) :
    ModLt l a (fun i => (f i, g i)) u :=
  fun n => ((hf n).and (hg n)).mono fun _ ⟨hi, hj⟩ => max_le hi hj

private theorem add_modLe_prod : ModLe l a (fun i => f i + f' i) (fun i => (f i, f' i)) :=
  .of_le_mul (.const 2) (Eventually.of_forall fun _ => (norm_add_le _ _).trans
    ((add_le_add (le_max_left ..) (le_max_right ..)).trans_eq (two_mul _).symm))

theorem ModLe.add (hf : ModLe l a f g) (hf' : ModLe l a f' g) :
    ModLe l a (fun i => f i + f' i) g :=
  add_modLe_prod.trans (hf.prod hf')

theorem ModLt.add (hf : ModLt l a f g) (hf' : ModLt l a f' g) :
    ModLt l a (fun i => f i + f' i) g :=
  add_modLe_prod.trans_lt (hf.prod hf')

@[elab_without_expected_type]
theorem ModLe.fst {p : ι → E × F} (h : ModLe l a p u) :
    ModLe l a (fun i => (p i).1) u :=
  (ModLe.of_bound (.of_forall fun _ => le_max_left ..)).trans h

@[elab_without_expected_type]
theorem ModLe.snd {p : ι → E × F} (h : ModLe l a p u) :
    ModLe l a (fun i => (p i).2) u :=
  (ModLe.of_bound (.of_forall fun _ => le_max_right ..)).trans h

theorem Moderate.prod (hf : Moderate l a f) (hg : Moderate l a g) :
    Moderate l a (fun i => (f i, g i)) :=
  ModLe.prod hf hg

theorem Moderate.fst {p : ι → E × F} (h : Moderate l a p) :
    Moderate l a (fun i => (p i).1) :=
  h.le.fst

theorem Moderate.snd {p : ι → E × F} (h : Moderate l a p) :
    Moderate l a (fun i => (p i).2) :=
  h.le.snd

theorem Tiny.prod (hf : Tiny l a f) (hg : Tiny l a g) :
    Tiny l a (fun i => (f i, g i)) :=
  ModLt.prod hf hg

theorem Tiny.fst {p : ι → E × F} (h : Tiny l a p) :
    Tiny l a (fun i => (p i).1) :=
  h.of_bound (Eventually.of_forall fun _ => le_max_left ..)

theorem Tiny.snd {p : ι → E × F} (h : Tiny l a p) :
    Tiny l a (fun i => (p i).2) :=
  h.of_bound (Eventually.of_forall fun _ => le_max_right ..)

theorem Tiny.zero : Tiny l a (fun _ => (0 : E)) :=
  tiny_iff.mpr fun _ => Eventually.of_forall fun _ =>
    (norm_zero).trans_le (inv_pos.mpr (scaleBar_pow_pos _ _)).le

theorem ModLt.zero : ModLt l a (fun _ => (0 : E)) g :=
  .of_le_mul .zero (Eventually.of_forall fun _ => by rw [zero_mul, norm_zero])

theorem ModLe.zero : ModLe l a (fun _ => (0 : E)) g := ModLt.zero.le

theorem ModLe.sub (hx : ModLe l a f g) (hy : ModLe l a f' g) :
    ModLe l a (fun i => f i - f' i) g := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem ModLe.trans_sub (hx : ModLe l a (fun i => f i - f' i) g)
    (hy : ModLe l a (fun i => f' i - f₃ i) g) :
    ModLe l a (fun i => f i - f₃ i) g := by
  simpa only [sub_add_sub_cancel] using hx.add hy

@[elab_without_expected_type]
theorem ModLe.sub_zero (h : ModLe l a f g) : ModLe l a (fun i => f i - 0) g := by simpa

theorem ModLe.symm_sub (h : ModLe l a (fun i => f i - f' i) g) :
    ModLe l a (fun i => f' i - f i) g := by
  simpa only [neg_sub] using h.neg

theorem ModLe.move (h : ModLe l a f g) (d : ModLe l a (fun i => f' i - f i) g) :
    ModLe l a f' g := by
  simpa only [sub_add_cancel] using d.add h

theorem Moderate.add (hf : Moderate l a f) (hg : Moderate l a f') :
    Moderate l a (fun i => f i + f' i) :=
  ModLe.add hf hg

theorem Moderate.sub (hf : Moderate l a f) (hg : Moderate l a f') :
    Moderate l a (fun i => f i - f' i) :=
  hf.le.sub hg.le

theorem Moderate.sum {s : Finset κ} {h : ι → κ → E}
    (hs : ∀ j ∈ s, Moderate l a (fun i => h i j)) :
    Moderate l a (fun i => ∑ j ∈ s, h i j) := by
  simpa only [Finset.sum_fn] using
    Finset.sum_induction (fun j i => h i j) (Moderate l a) (fun _ _ => Moderate.add)
      (Moderate.const 0) hs

theorem Tiny.add (hf : Tiny l a f) (hg : Tiny l a f') :
    Tiny l a (fun i => f i + f' i) :=
  ModLt.add hf hg

theorem Tiny.sub (hf : Tiny l a f) (hg : Tiny l a f') :
    Tiny l a (fun i => f i - f' i) :=
  (hf.add hg.neg).congr (Eventually.of_forall fun _ => (sub_eq_add_neg ..).symm)

theorem Tiny.sum {s : Finset κ} {h : ι → κ → E}
    (hs : ∀ j ∈ s, Tiny l a (fun i => h i j)) :
    Tiny l a (fun i => ∑ j ∈ s, h i j) := by
  simpa only [Finset.sum_fn] using
    Finset.sum_induction (fun j i => h i j) (Tiny l a) (fun _ _ => Tiny.add) Tiny.zero hs

theorem Tiny.symm (h : Tiny l a (fun i => f i - f' i)) :
    Tiny l a (fun i => f' i - f i) :=
  h.neg.congr (Eventually.of_forall fun _ => neg_sub ..)

theorem Tiny.trans {f'' : ι → E} (h : Tiny l a (fun i => f i - f' i))
    (h' : Tiny l a (fun i => f' i - f'' i)) : Tiny l a (fun i => f i - f'' i) :=
  (h.add h').congr (Eventually.of_forall fun _ => sub_add_sub_cancel ..)

section
variable [Fintype κ] {H : κ → Type*} [∀ j, SeminormedAddCommGroup (H j)]
  {p : ι → ∀ j, H j}

private theorem pi_le (z : ∀ j, H j) : ‖z‖ ≤ ∑ j, ‖z j‖ :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr fun _ =>
    Finset.single_le_sum (f := fun j => ‖z j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)

theorem Moderate.pi (h : ∀ j, Moderate l a (fun i => p i j)) : Moderate l a p :=
  (Moderate.sum (h := fun i j => ‖p i j‖) (fun j _ => (h j).norm)).of_le
    (Eventually.of_forall fun i => pi_le (p i))

theorem Moderate.apply (h : Moderate l a p) (j : κ) : Moderate l a (fun i => p i j) :=
  h.of_bound (Eventually.of_forall fun i => norm_le_pi_norm (p i) j)

theorem Tiny.pi (h : ∀ j, Tiny l a (fun i => p i j)) : Tiny l a p :=
  (Tiny.sum (h := fun i j => ‖p i j‖) (fun j _ => (h j).norm)).of_le
    (Eventually.of_forall fun i => pi_le (p i))

theorem Tiny.apply (h : Tiny l a p) (j : κ) : Tiny l a (fun i => p i j) :=
  h.of_bound (Eventually.of_forall fun i => norm_le_pi_norm (p i) j)

end

/-! ## Multiplication, linear maps, units -/

theorem Moderate.of_product (hf : Moderate l a f) (hg : Moderate l a g)
    (h : ∀ᶠ i in l, ‖u i‖ ≤ ‖f i‖ * ‖g i‖) : Moderate l a u :=
  hg.of_modLe (.of_le_mul hf.norm h)

theorem Tiny.of_product (hf : Tiny l a f) (hg : Moderate l a g)
    (h : ∀ᶠ i in l, ‖u i‖ ≤ ‖f i‖ * ‖g i‖) : Tiny l a u :=
  (ModLt.of_le_mul hf.norm h).trans_le hg.le

theorem Moderate.of_product_tiny (hf : Moderate l a f) (hg : Tiny l a g)
    (h : ∀ᶠ i in l, ‖u i‖ ≤ ‖f i‖ * ‖g i‖) : Tiny l a u :=
  hg.of_modLe (.of_le_mul hf.norm h)

theorem Moderate.mul {R : Type*} [NonUnitalSeminormedRing R] {p q : ι → R}
    (hp : Moderate l a p) (hq : Moderate l a q) : Moderate l a (fun i => p i * q i) :=
  hp.of_product hq (Eventually.of_forall fun _ => norm_mul_le _ _)

theorem Tiny.mul {R : Type*} [NonUnitalSeminormedRing R] {p q : ι → R}
    (hp : Tiny l a p) (hq : Moderate l a q) : Tiny l a (fun i => p i * q i) :=
  hp.of_product hq (Eventually.of_forall fun _ => norm_mul_le _ _)

theorem Moderate.mul_tiny {R : Type*} [NonUnitalSeminormedRing R] {p q : ι → R}
    (hp : Moderate l a p) (hq : Tiny l a q) : Tiny l a (fun i => p i * q i) :=
  hp.of_product_tiny hq (Eventually.of_forall fun _ => norm_mul_le _ _)

theorem Moderate.smul [SMulZeroClass E F] [IsBoundedSMul E F]
    (hf : Moderate l a f) (hg : Moderate l a g) : Moderate l a (fun i => f i • g i) :=
  hf.of_product hg (Eventually.of_forall fun _ => norm_smul_le _ _)

theorem Tiny.smul [SMulZeroClass E F] [IsBoundedSMul E F]
    (hf : Tiny l a f) (hg : Moderate l a g) : Tiny l a (fun i => f i • g i) :=
  hf.of_product hg (Eventually.of_forall fun _ => norm_smul_le _ _)

theorem Moderate.smul_tiny [SMulZeroClass E F] [IsBoundedSMul E F]
    (hf : Moderate l a f) (hg : Tiny l a g) : Tiny l a (fun i => f i • g i) :=
  hf.of_product_tiny hg (Eventually.of_forall fun _ => norm_smul_le _ _)

theorem Moderate.pow {R : Type*} [SeminormedRing R] {p : ι → R}
    (hp : Moderate l a p) (n : ℕ) : Moderate l a (fun i => p i ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hp

section
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {p : ι → E →L[ℝ] F} {q : ι → F →L[ℝ] G}

theorem Moderate.clm_apply (hp : Moderate l a p) (hf : Moderate l a f) :
    Moderate l a (fun i => p i (f i)) :=
  hp.of_product hf (Eventually.of_forall fun i => (p i).le_opNorm _)

theorem Tiny.clm_apply (hp : Tiny l a p) (hf : Moderate l a f) :
    Tiny l a (fun i => p i (f i)) :=
  hp.of_product hf (Eventually.of_forall fun i => (p i).le_opNorm _)

theorem Moderate.clm_apply_tiny (hp : Moderate l a p) (hf : Tiny l a f) :
    Tiny l a (fun i => p i (f i)) :=
  hp.of_product_tiny hf (Eventually.of_forall fun i => (p i).le_opNorm _)

theorem Moderate.clm_comp (hq : Moderate l a q) (hp : Moderate l a p) :
    Moderate l a (fun i => (q i).comp (p i)) :=
  hq.of_product hp (Eventually.of_forall fun i => (q i).opNorm_comp_le _)

theorem Tiny.clm_comp (hq : Tiny l a q) (hp : Moderate l a p) :
    Tiny l a (fun i => (q i).comp (p i)) :=
  hq.of_product hp (Eventually.of_forall fun i => (q i).opNorm_comp_le _)

theorem Moderate.clm_comp_tiny (hq : Moderate l a q) (hp : Tiny l a p) :
    Tiny l a (fun i => (q i).comp (p i)) :=
  hq.of_product_tiny hp (Eventually.of_forall fun i => (q i).opNorm_comp_le _)

end

section
variable {r s : ι → ℝ}

theorem ModLe.product (hf : ModLe l a f r) (hg : ModLe l a g s)
    (h : ∀ᶠ i in l, ‖u i‖ ≤ ‖f i‖ * ‖g i‖) :
    ModLe l a u (fun i => r i * s i) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨m + n, ((hm.and hn).and h).mono fun i ⟨⟨hi, hj⟩, hk⟩ => ?_⟩
  rw [pow_add, norm_mul, mul_mul_mul_comm]
  exact hk.trans (mul_le_mul hi hj (norm_nonneg _) ((norm_nonneg _).trans hi))

theorem ModLe.mul {R : Type*} [NonUnitalSeminormedRing R] {p q : ι → R}
    (hp : ModLe l a p r) (hq : ModLe l a q s) :
    ModLe l a (fun i => p i * q i) (fun i => r i * s i) :=
  hp.product hq (Eventually.of_forall fun _ => norm_mul_le ..)

theorem ModLe.smul [SMulZeroClass E F] [IsBoundedSMul E F]
    (hf : ModLe l a f r) (hg : ModLe l a g s) :
    ModLe l a (fun i => f i • g i) (fun i => r i * s i) :=
  hf.product hg (Eventually.of_forall fun _ => norm_smul_le ..)

theorem modLe_lower_iff : ModLe l a (fun _ => (1 : ℝ)) f ↔
    ∃ n : ℕ, ∀ᶠ i in l, (scaleBar (a i) ^ n)⁻¹ ≤ ‖f i‖ := by
  simp only [ModLe, norm_one, inv_le_iff_one_le_mul₀' (scaleBar_pow_pos _ _)]

theorem ModUnit.lower (h : ModUnit l a f) :
    ∃ n : ℕ, ∀ᶠ i in l, (scaleBar (a i) ^ n)⁻¹ ≤ ‖f i‖ :=
  modLe_lower_iff.mp h.2

theorem ModUnit.ne_zero (h : ModUnit l a f) : ∀ᶠ i in l, f i ≠ 0 :=
  let ⟨n, hn⟩ := h.lower
  hn.mono fun i hi e => ((inv_pos.mpr (scaleBar_pow_pos (a i) n)).trans_le hi).ne'
    ((congrArg norm e).trans norm_zero)

theorem ModUnit.moderate_inv (h : ModUnit l a r) :
    Moderate l a (fun i => (r i)⁻¹) := by
  obtain ⟨n, hn⟩ := h.lower
  refine moderate_iff.mpr ⟨n, hn.mono fun i hi => ?_⟩
  rw [norm_inv]
  have hp := scaleBar_pow_pos (a i) n
  exact (inv_le_comm₀ ((inv_pos.mpr hp).trans_le hi) hp).mpr hi

end

/-! ## Changing scale -/

theorem Moderate.bar (h : Moderate l a b) :
    Moderate l a (fun i => scaleBar (b i)) :=
  (h.prod (.const (2 : ℝ))).of_bound (Eventually.of_forall fun _ => by
    rw [Real.norm_eq_abs, abs_of_pos (scaleBar_pos _), Prod.norm_def, Real.norm_eq_abs]
    exact max_le_max le_rfl (le_abs_self _))

theorem Subscale.bar (h : Subscale l a b) : Moderate l b (fun i => scaleBar (a i)) :=
  Moderate.bar h

theorem ModLe.scale (h : ModLe l a f g) (hab : Subscale l a b) : ModLe l b f g :=
  let ⟨n, hn⟩ := h
  .of_le_mul (hab.bar.pow n) hn

theorem ModLt.scale (h : ModLt l b f g) (hab : Subscale l a b) : ModLt l a f g := by
  refine modLt_iff.mpr fun m => ?_
  obtain ⟨n, hn⟩ := moderate_iff.mp (hab.bar.pow m)
  exact (hn.and (modLt_iff.mp h n)).mono fun _ ⟨hi, hj⟩ =>
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hi) (norm_nonneg _)).trans hj

theorem Moderate.scale (h : Moderate l a f) (hab : Subscale l a b) : Moderate l b f :=
  ModLe.scale h hab

theorem Tiny.scale (h : Tiny l b f) (hab : Subscale l a b) : Tiny l a f :=
  ModLt.scale h hab

theorem ModBoth.scale (h : ModBoth l a f g) (hab : Subscale l a b) : ModBoth l b f g :=
  ⟨h.1.scale hab, h.2.scale hab⟩

theorem ModUnit.scale (h : ModUnit l a f) (hab : Subscale l a b) : ModUnit l b f :=
  ModBoth.scale h hab

theorem Subscale.refl (l : Filter ι) (a : ι → ℝ) : Subscale l a a := Moderate.self

theorem Subscale.trans {c : ι → ℝ} (h : Subscale l a b) (h' : Subscale l b c) :
    Subscale l a c :=
  Moderate.scale h h'

theorem separated_iff : Separated l a b ↔
    ∀ n : ℕ, ∀ᶠ i in l, scaleBar (a i) ^ n ≤ scaleBar (b i) := by
  simp only [Separated, tiny_iff, norm_inv, Real.norm_eq_abs, abs_of_pos (scaleBar_pos _),
    inv_le_inv₀ (scaleBar_pos _) (scaleBar_pow_pos _ _)]

theorem Separated.subscale (h : Separated l a b) : Subscale l a b :=
  moderate_scaleBar.of_le ((separated_iff.mp h 1).mono fun _ hi =>
    (abs_le_scaleBar _).trans ((pow_one _).symm.trans_le hi))

theorem Separated.trans {c : ι → ℝ} (h : Separated l a b) (h' : Separated l b c) :
    Separated l a c :=
  Tiny.scale h' h.subscale

/-! ## Tube filter -/

section
open Metric
variable {X : Type*} [PseudoMetricSpace X] {x : ι → X}

@[growth_filter] theorem micro_fst : Tendsto Prod.fst (micro l a x) l :=
  tendsto_def.mpr fun _ hs => ⟨0, Eventually.mono hs fun _ hi _ _ => hi⟩

theorem tiny_micro_dist :
    Tiny (micro l a x) (fun p => a p.1) (fun p => dist p.2 (x p.1)) :=
  tiny_iff.mpr fun n => ⟨n, Eventually.of_forall fun _ _ hy =>
    (abs_of_nonneg dist_nonneg).trans_le (mem_closedBall.mp hy)⟩

theorem tendsto_micro_dist {k : Filter κ} {p : κ → ι × X} :
    Tendsto p k (micro l a x) ↔ Tendsto (fun i => (p i).1) k l ∧
      Tiny k (fun i => a (p i).1) (fun i => dist (p i).2 (x (p i).1)) := by
  refine ⟨fun h => ⟨micro_fst.comp h, tiny_micro_dist.comp_tendsto h⟩, ?_⟩
  rintro ⟨h, h'⟩ s ⟨n, hn⟩
  exact ((h.eventually hn).and (tiny_iff.mp h' n)).mono fun i ⟨h₁, h₂⟩ =>
    h₁ (p i).2 (mem_closedBall.mpr ((le_abs_self _).trans h₂))

theorem tendsto_micro_self : Tendsto (fun i => (i, x i)) l (micro l a x) :=
  tendsto_micro_dist.mpr ⟨tendsto_id, Tiny.zero.congr
    (Eventually.of_forall fun _ => (dist_self _).symm)⟩

theorem tendsto_micro_map {k : Filter κ} {p : κ → ι} (hp : Tendsto p k l) :
    Tendsto (fun q => (p q.1, q.2)) (micro k (a ∘ p) (x ∘ p)) (micro l a x) :=
  tendsto_micro_dist.mpr ⟨hp.comp micro_fst, tiny_micro_dist⟩

theorem micro_scale (hab : Subscale l a b) : micro l b x ≤ micro l a x :=
  tendsto_id'.mp (tendsto_micro_dist.mpr ⟨micro_fst,
    tiny_micro_dist.scale (hab.comp_tendsto micro_fst)⟩)

/-- The tube filter includes a topological buffer in the fiber variable. -/
theorem eventually_micro_nhds {P : ι × X → Prop} (h : ∀ᶠ p in micro l a x, P p) :
    ∀ᶠ p in micro l a x, ∀ᶠ y in 𝓝 p.2, P (p.1, y) := by
  obtain ⟨n, hn⟩ := eventually_micro.mp h
  refine ⟨n + 1, hn.mono fun i hi y hy => ?_⟩
  have hu : (scaleBar (a i) ^ (n + 1))⁻¹ < (scaleBar (a i) ^ n)⁻¹ :=
    inv_strictAnti₀ (scaleBar_pow_pos _ _) (pow_lt_pow_right₀
      (one_lt_two.trans_le (two_le_scaleBar _)) (Nat.lt_succ_self n))
  exact mem_of_superset (closedBall_mem_nhds_of_mem
    ((mem_closedBall.mp hy).trans_lt hu)) (fun z => hi z)

/-- Eventually, the micro property holds on a neighborhood of each center. -/
theorem eventually_micro_center {P : ι × X → Prop}
    (h : ∀ᶠ r in micro l a x, P r) :
    ∀ᶠ i in l, ∀ᶠ y in 𝓝 (x i), P (i, y) :=
  tendsto_micro_self.eventually (eventually_micro_nhds h)

end

theorem tendsto_micro {k : Filter κ} {p : κ → ι × E} :
    Tendsto p k (micro l a f) ↔ Tendsto (fun i => (p i).1) k l ∧
      Tiny k (fun i => a (p i).1) (fun i => (p i).2 - f (p i).1) := by
  simp only [tendsto_micro_dist, tiny_iff, dist_eq_norm, norm_norm]

theorem tiny_micro : Tiny (micro l a f) (fun p => a p.1) (fun p => p.2 - f p.1) :=
  (tendsto_micro.mp tendsto_id).2

theorem micro_eq (h : Tiny l a (fun i => f' i - f i)) : micro l a f' = micro l a f := by
  have one {x y : ι → E} (h : Tiny l a (fun i => x i - y i)) : micro l a x ≤ micro l a y :=
    tendsto_id'.mp (tendsto_micro.mpr
      ⟨micro_fst, tiny_micro.trans (h.comp_tendsto micro_fst)⟩)
  exact le_antisymm (one h) (one h.symm)

theorem Tiny.along_micro (h : Tiny l a (fun i => f' i - f i)) :
    Tendsto (fun i => (i, f' i)) l (micro l a f) :=
  tendsto_micro.mpr ⟨tendsto_id, h⟩

theorem tendsto_micro_micro :
    Tendsto (fun p => (p.1.1, p.2))
      (micro (micro l a f) (fun p => a p.1) Prod.snd) (micro l a f) := by
  let k := micro (micro l a f) (fun p => a p.1) Prod.snd
  have h : Tendsto Prod.fst k (micro l a f) := micro_fst
  apply tendsto_micro.mpr
  constructor
  · exact (micro_fst.comp h : Tendsto (Prod.fst ∘ Prod.fst) k l)
  · have ht := (tiny_micro (f := f)).comp_tendsto h
    exact tiny_micro.trans ht

theorem Moderate.micro_snd (h : Moderate l a f) :
    Moderate (micro l a f) (fun p => a p.1) Prod.snd :=
  (tiny_micro.moderate.add (h.comp_tendsto micro_fst)).congr
    (Eventually.of_forall fun _ => sub_add_cancel ..)

end OAI.MathematicalPhysics.NewtonianGravity.One
