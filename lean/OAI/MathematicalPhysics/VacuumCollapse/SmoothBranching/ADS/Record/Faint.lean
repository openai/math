module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# Faint errors

Helpers for through-neighborhood convergence. Basic algebra,
the currying rule (errors vanish in an inner limit, uniformly through
neighborhoods for each degree), and passage through smooth nonlinearities
for secants along a family of directions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open Set _root_.Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {ι κ X Y E F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m n : ℕ} {l : Filter ι} {k : Filter κ} {x : X}
  {u v : ι → X → E} {u₀ v₀ : X → E}

omit [NormedSpace ℝ X] in
private lemma thick {A : ι × X → Prop} (h : ∀ᶠ z in l ×ˢ 𝓝 x, A z) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in l ×ˢ 𝓝 y, A z := by
  obtain ⟨s, hs, t, ht, sub⟩ := mem_prod_iff.mp h
  exact (eventually_mem_nhds_iff.mpr ht).mono fun _ hy =>
    mem_prod_iff.mpr ⟨s, hs, t, hy, sub⟩

lemma Faint.atPoint (h : Faint m l u x) : TendsCAt m l u 0 x :=
  Filter.Eventually.self_of_nhds h

lemma Faint.of_le (h : Faint m l u x) (le : n ≤ m) : Faint n l u x :=
  Filter.Eventually.mono h fun _ hy => hy.of_le (by exact_mod_cast le)

lemma Faint.congr (h : Faint m l u x) (eq : ∀ᶠ z in l ×ˢ 𝓝 x, u z.1 z.2 = v z.1 z.2) :
    Faint m l v x :=
  ((thick eq).and h).mono fun _ a => a.2.congr a.1 .rfl

lemma Rises.atPoint (h : Rises m l u u₀ x) : TendsCAt m l u u₀ x :=
  Filter.Eventually.self_of_nhds h

lemma Rises.of_le (h : Rises m l u u₀ x) (le : n ≤ m) : Rises n l u u₀ x :=
  Filter.Eventually.mono h fun _ hy => hy.of_le (by exact_mod_cast le)

lemma Rises.cd (h : Rises m l u u₀ x) : ContDiffAt ℝ m u₀ x :=
  h.atPoint.contDiffAt

lemma Rises.congr (h : Rises m l u u₀ x)
    (eq : ∀ᶠ z in l ×ˢ 𝓝 x, u z.1 z.2 = v z.1 z.2) (e₀ : u₀ =ᶠ[𝓝 x] v₀) :
    Rises m l v v₀ x :=
  (((thick eq).and e₀.eventuallyEq_nhds).and h).mono
    fun _ a => a.2.congr a.1.1 a.1.2

lemma Faint.rises (h : Faint m l u x) : Rises m l u 0 x := h

lemma Rises.fixed (cd : ContDiffAt ℝ m u₀ x) : Rises m l (fun _ => u₀) u₀ x :=
  (cd.eventually (by simp)).mono
    fun _ hy => hy.tendsCAt

lemma Faint.zero : Faint m l (0 : ι → X → E) x := Rises.fixed contDiffAt_const

lemma Rises.add (h : Rises m l u u₀ x) (g : Rises m l v v₀ x) :
    Rises m l (u + v) (u₀ + v₀) x :=
  (Filter.Eventually.and h g).mono fun _ a => a.1.add a.2

lemma Faint.add (h : Faint m l u x) (g : Faint m l v x) :
    Faint m l (u + v) x :=
  (Filter.Eventually.and h g).mono fun _ a =>
    (a.1.add a.2).congr (.of_forall fun _ => rfl) (.of_forall fun _ => zero_add _)

lemma Rises.sub (h : Rises m l u u₀ x) (g : Rises m l v v₀ x) :
    Rises m l (u - v) (u₀ - v₀) x :=
  (Filter.Eventually.and h g).mono fun _ a => a.1.sub a.2

lemma Faint.sub (h : Faint m l u x) (g : Faint m l v x) :
    Faint m l (u - v) x :=
  (Filter.Eventually.and h g).mono fun _ a =>
    (a.1.sub a.2).congr (.of_forall fun _ => rfl) (.of_forall fun _ => sub_self _)

lemma Rises.prodMk {w : ι → X → F} {w₀ : X → F}
    (h : Rises m l u u₀ x) (g : Rises m l w w₀ x) :
    Rises m l (fun i y => (u i y, w i y)) (fun y => (u₀ y, w₀ y)) x :=
  (Filter.Eventually.and h g).mono fun _ a => a.1.prodMk a.2

lemma Faint.prodMk {w : ι → X → F} (h : Faint m l u x) (g : Faint m l w x) :
    Faint m l (fun i y => (u i y, w i y)) x :=
  (Filter.Eventually.and h g).mono fun _ a =>
    a.1.prodMk a.2

lemma Rises.reindex (h : Rises m l u u₀ x) {a : κ → ι} (t : Tendsto a k l) :
    Rises m k (u ∘ a) u₀ x :=
  Filter.Eventually.mono h fun _ hy => hy.reindex t

lemma Faint.reindex (h : Faint m l u x) {a : κ → ι} (t : Tendsto a k l) :
    Faint m k (u ∘ a) x :=
  Filter.Eventually.mono h fun _ hy => hy.reindex t

lemma Rises.const {c : ι → E} {c₀ : E} (t : Tendsto c l (𝓝 c₀)) :
    Rises m l (fun i _ => c i) (fun _ => c₀) x :=
  .of_forall fun _ => tendsCAt_const t

protected lemma Rises.id : Rises m l (fun _ => id) id x := .fixed contDiffAt_id

lemma Rises.andThen (h : Rises m l u u₀ x)
    {g : ι → E → F} {f : E → F} (hg : Rises m l g f (u₀ x)) :
    Rises m l (fun i y => g i (u i y)) (fun y => f (u₀ y)) x :=
  (Filter.Eventually.and h (h.cd.continuousAt.eventually hg)).mono
    fun _ a => a.1.andThen a.2

lemma Rises.post (h : Rises m l u u₀ x) {f : E → F} (cd : ContDiffAt ℝ m f (u₀ x)) :
    Rises m l (fun i y => f (u i y)) (fun y => f (u₀ y)) x :=
  h.andThen (.fixed cd)

section
variable {f : Y → X} {z : Y}

lemma Faint.comp (h : Faint m l u (f z)) (cd : ContDiffAt ℝ m f z) :
    Faint m l (fun i y => u i (f y)) z :=
  ((cd.eventually (by simp)).and (cd.continuousAt.eventually h)).mono
    fun _ a => a.1.tendsCAt.andThen a.2

lemma Rises.comp (h : Rises m l u u₀ (f z)) (cd : ContDiffAt ℝ m f z) :
    Rises m l (fun i y => u i (f y)) (fun y => u₀ (f y)) z :=
  (Rises.fixed cd).andThen h

end

lemma Faint.post (h : Faint m l u x) {f : X → E → F}
    (cd : ContDiffAt ℝ m (Function.uncurry f) (x, 0))
    (z : ∀ᶠ y in 𝓝 x, f y 0 = 0) :
    Faint m l (fun i y => f y (u i y)) x := by
  have e := (continuousAt_id.prodMk continuousAt_const).eventually
    (cd.eventually (by simp))
  unfold Faint
  filter_upwards [h, e, eventually_eventually_nhds.mpr z] with y t c eq
  exact ((contDiffAt_id.tendsCAt.prodMk t).andThen c.tendsCAt).congr
    (.of_forall fun _ => rfl) eq

lemma Rises.diff_faint (h : Rises m l u u₀ x) (g : Rises m l v u₀ x) :
    Faint m l (u - v) x := by
  have d := h.sub g
  rw [sub_self] at d
  exact d

lemma Rises.of_faint (h : Rises m l u u₀ x) (d : Faint m l (v - u) x) :
    Rises m l v u₀ x := by
  have t := d.rises.add h
  rwa [zero_add, sub_add_cancel] at t

lemma Rises.smul {c : ι → X → ℝ} {c₀ : X → ℝ}
    (t : Rises m l c c₀ x) (h : Rises m l u u₀ x) :
    Rises m l (fun i y => c i y • u i y) (fun y => c₀ y • u₀ y) x :=
  (Filter.Eventually.and t h).mono fun _ a => a.1.smul a.2

protected lemma Rises.fderiv (h : Rises (m+1) l u u₀ x) :
    Rises m l (fun i => fderiv ℝ (u i)) (fderiv ℝ u₀) x :=
  Filter.Eventually.mono h fun _ a => a.fderiv_right (by simp)

protected lemma Faint.fderiv (h : Faint (m+1) l u x) :
    Faint m l (fun i => fderiv ℝ (u i)) x :=
  Filter.Eventually.mono h fun _ a =>
    (a.fderiv_right (by simp)).congr (.of_forall fun _ => rfl)
      (.of_forall fun _ => by simp)

lemma Rises.sec [CompleteSpace F] {c : ι → ℝ} {b : X → E}
    (h : Rises m l u u₀ x) (g : Rises m l v u₀ x)
    (s : Rises m l (fun i y => c i • (v i y - u i y)) b x)
    {f : E → F} (cd : ContDiffAt ℝ (m+1) f (u₀ x)) :
    Rises m l (fun i y => c i • (f (v i y) - f (u i y)))
      (fun y => _root_.fderiv ℝ f (u₀ y) (b y)) x := by
  unfold Rises
  filter_upwards [h, g, s, h.cd.continuousAt.eventually
    (Rises.fixed (l := l) cd)] with y h1 h2 h3 c
  exact h1.smul_sub_post h2 h3 c (by simp) (by simp)

lemma Faint.sec [CompleteSpace F] {c : ι → ℝ}
    (s : Faint m l (fun i y => c i • (v i y - u i y)) x)
    (h : Rises m l u u₀ x) (g : Rises m l v u₀ x)
    {f : E → F} (cd : ContDiffAt ℝ (m+1) f (u₀ x)) :
    Faint m l (fun i y => c i • (f (v i y) - f (u i y))) x :=
  (h.sec g s.rises cd).congr (.of_forall fun _ => rfl) (.of_forall fun _ => map_zero _)

/-! ## Two filters -/

lemma outer_tendsto : Tendsto Prod.fst (l.curry k) l :=
  fun _ s => eventually_curry_iff.mpr
    ((eventually_mem_set.mpr s).mono fun _ a => .of_forall fun _ => a)

lemma inner_tendsto : Tendsto Prod.snd (l.curry k) k :=
  fun _ s => eventually_curry_iff.mpr (.of_forall fun _ => s)

variable [LocallyCompactSpace X]

lemma faint_curry_zero {w : ι × κ → X → E}
    (h : ∀ᶠ z in l ×ˢ 𝓝 x, TendsCAt m k (fun j => w (z.1, j)) 0 z.2) :
    Faint m (l.curry k) w x := by
  obtain ⟨s, hs, t, ht, sub⟩ := mem_prod_iff.mp h
  obtain ⟨K, compact, xk, subK⟩ :=
    exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr ht)
  unfold Faint
  filter_upwards [isOpen_interior.eventually_mem xk] with y hy
  have bound {D : Set ℝ} (d : D ∈ 𝓝 (0 : ℝ)) :
      ∀ᶠ z in (l.curry k) ×ˢ 𝓝 y, ContDiffAt ℝ m (w z.1) z.2 ∧
        jnorm m (w z.1) z.2 ∈ D := by
    have c : ∀ᶠ ij in l.curry k, ∀ p ∈ K, ContDiffAt ℝ m (w ij) p ∧ jnorm m (w ij) p ∈ D := by
      rw [eventually_curry_iff]
      filter_upwards [hs] with i hi
      refine compact.eventually_all fun p hp => ?_
      have tp := sub (a:=(i, p)) ⟨hi, interior_subset (subK hp)⟩
      change TendsCAt m k (fun j => w (i, j)) 0 p at tp
      have q := tp.tendsto_jnorm_sub le_rfl
      simp only [sub_zero] at q
      exact (tp.eventually_contDiffAt le_rfl (by simp)).and (q.eventually d)
    filter_upwards [tendsto_fst.eventually c,
      tendsto_snd.eventually (isOpen_interior.eventually_mem hy)] with z a b
    exact a _ (interior_subset b)
  exact TendsCAt.of_tendsto_jnorm
    ((bound univ_mem).mono fun _ a => a.1)
    (fun _ d => (bound d).mono fun _ a => a.2)

lemma Faint.curry {w : ι × κ → X → E} (outer : Faint m l u x)
    (inner : ∀ᶠ z in l ×ˢ 𝓝 x, TendsCAt m k (fun j => w (z.1, j)) (u z.1) z.2) :
    Faint m (l.curry k) w x := by
  have d : Faint m (l.curry k) (w - u ∘ Prod.fst) x :=
    faint_curry_zero (inner.mono fun _ h => (h.sub h.contDiffAt.tendsCAt).congr
      (.of_forall fun _ => rfl) (.of_forall fun _ => sub_self _))
  rw [←sub_add_cancel w (u ∘ Prod.fst)]
  exact d.add (outer.reindex outer_tendsto)

/-- Perturbations with small multiplier in inner limit are faint, for directions
smooth through neighborhoods uniform in outer index and depending on order. -/
lemma faint_steps {t : κ → ℝ} (tt : Tendsto t k (𝓝 0))
    (h : ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ m (u z.1) z.2) :
    Faint m (l.curry k) (fun ij y => t ij.2 • u ij.1 y) x :=
  faint_curry_zero (Filter.Eventually.mono h fun _ cd =>
    ((tendsCAt_const tt).smul cd.tendsCAt).congr (.of_forall fun _ => rfl)
      (.of_forall fun _ => zero_smul ..))

/-- Linearize a smooth function for such perturbations (using a base point
that drifts in the inner limit). We don't require bounds on the perturbation
directions as the outer index varies. -/
lemma faint_linearize [CompleteSpace F]
    {t : κ → ℝ} (tt : Tendsto t k (𝓝[≠] 0))
    {b : κ → X → E} {p : X → E}
    (base : Rises m k b p x)
    (h : ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ m (u z.1) z.2)
    {f : E → F} (cd : ContDiffAt ℝ (m+1) f (p x)) :
    Faint m (l.curry k) (fun ij y =>
      (t ij.2)⁻¹ • (f (b ij.2 y + t ij.2 • u ij.1 y) - f (b ij.2 y)) -
        fderiv ℝ f (p y) (u ij.1 y)) x := by
  refine faint_curry_zero ?_
  have rf := base.cd.continuousAt.eventually (Rises.fixed (l := k) cd)
  filter_upwards [h, tendsto_snd.eventually base, tendsto_snd.eventually rf] with z c b₁ f₁
  have b₂ : TendsCAt m k (fun j y => b j y + t j • u z.1 y) p z.2 :=
    (b₁.add ((tendsCAt_const (tt.mono_right nhdsWithin_le_nhds)).smul
      c.tendsCAt)).congr (.of_forall fun _ => rfl)
        (.of_forall fun _ => by simp only [zero_smul, add_zero])
  have sec : TendsCAt m k (fun j y => (t j)⁻¹ • (b j y + t j • u z.1 y - b j y))
      (u z.1) z.2 := by
    refine c.tendsCAt.congr ?_ .rfl
    have nz : ∀ᶠ j in k, t j ≠ 0 := tt.eventually self_mem_nhdsWithin
    filter_upwards [tendsto_fst.eventually nz] with w hw
    rw [add_sub_cancel_left, inv_smul_smul₀ hw]
  have q := b₁.smul_sub_post b₂ sec f₁ (by simp) (by simp)
  exact (q.sub q.contDiffAt.tendsCAt).congr (.of_forall fun _ => rfl)
    (.of_forall fun _ => sub_self _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
