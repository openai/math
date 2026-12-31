module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin.Inflate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Extracting in closed linear relations

Proof of the grammar and feedback parts of `ButterflyTheory`: mixed
coefficients are reproducible by universal linear combinations of
samples, so they also solve the linear equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc Raw

variable [Zoom] {σ : Type} [Finite σ]

/-! ## A useful interchange: coefficient of an integral -/

public theorem mixed_integral [ArcTheory] [IntegrationTheory]
    {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Local] [μ.Exhaust]
    {b : ℝ} {f : (σ → K) → X → KC}
    (hf : ∀ x ∈ μ.set, Hol (fun z => f z x) (disc b 0))
    (hi : ∀ z ∈ disc b 0, IntegrableZ (f z) μ)
    (S : Finset σ) :
    mixed S (fun z => integralZ μ (f z)) =
      ∫ᶻ x, mixed S (fun z => f z x) ∂μ := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | insert j S hj ih =>
    have hw : WideZ (disc b (0 : σ → K)) := .disc ..
    have he : (fun z => difZ (fun y => integralZ μ (f y)) z (unit j)) =ᶠ[nhdsZ 0]
        (fun z => ∫ᶻ x, difZ (fun y => f y x) z (unit j) ∂μ) := by
      filter_upwards [disc_mem_nhdsZ b] with z hz
      exact (hasDifZ_integralZ_hol hf hi (hw.near hz) _).difZ
    rw [mixed_insert ⟨_, hol_integralZ hf hi⟩ hj, mixed_congr he]
    refine (ih (f := fun z x => difZ (fun y => f y x) z (unit j))
      (fun x hx => (hf x hx).hol_difZ_const hw _)
      (fun _ hz => integrableZ_difZ_hol hf hi (hw.near hz) _)).trans ?_
    exact integralZ_congr (fun x hx => (mixed_insert ⟨_, hf x hx⟩ hj).symm)

variable {i : Type} [Finite i]

public theorem mixed_mean [ArcTheory] [IntegrationTheory]
    {X : Type} {b : ℝ} {f : (σ → K) → Clock i × X → KC} (x : X)
    (hf : ∀ θ, Hol (fun z => f z (θ, x)) (disc b 0))
    (hi : ∀ z ∈ disc b 0, Lifts (fun θ => f z (θ, x)))
    (S : Finset σ) :
    mixed S (fun z => Clock.mean (f z) x) =
      Clock.mean (fun u => mixed S (fun z => f z u)) x :=
  mixed_integral (f := fun z θ => f z (θ, x)) (fun θ _ => hf θ)
    (fun z hz => ((hi z hz).mono (Set.subset_univ _)).integrableZ) S

/-! ## The effective density -/

theorem eff_read (o : Output i) (a x m n) :
    o.eff a x m n = Clock.mean (fun z => o.F a z m n) x :=
  (Clock.mean_map (fun _ => Matrix.entryLinearMap K KC m n) (o.F a) x).symm

section
variable [Axis.Theory] [ArcTheory] [IntegrationTheory] [BoilerTheory] [HullTheory] [ElemTheory]

theorem eff {h : Hearth i} {f : Furnace i} {l : Load} (hl : h.Lit f l)
    {k : Fuel i} (hk : h.Paid f l k)
    {v : σ → Fuel i} (hv : ∀ j, h.Wild (v j))
    (S : Finset σ) (a x m n) :
    (f.response l k v S).eff a x m n =
      variation (fun k => (f.solve l k).eff a x m n) k v S := by
  obtain ⟨b, hb⟩ := (hl.scale_all hv).exists
  simp only [eff_read, Furnace.response, Matrix.of_apply, variation_eq_mixed]
  symm
  refine mixed_mean (b := b) (f := fun z y => (f.solve l (affine k v z)).F a y m n) x ?_ ?_ S
  · intro θ
    exact hol_scaled hl ((plume_F hl m n).spark (Set.mem_univ (a, θ, x))) hk hb
  · intro z hz
    have t := hl.ticket (hl.paid_disc hk hb hz)
    have h := (hl.full.width (t.graded.F m n)).lifts
    exact (LiftsOn.pair (.const a) (.pair .id (.const x))).post h

end

/-! ## A common stencil -/

variable {h : Hearth i} {f : Furnace i} {l : Load}
variable {k : Fuel i} {v : σ → Fuel i} {S : Finset σ}

/-- A common finite combination of samples works for any paid Spark.
We use a loose price-zero threshold on its oscillation. -/
structure Batch (h : Hearth i) (f : Furnace i) (l : Load)
    (k : Fuel i) (v : σ → Fuel i) (S : Finset σ) (p : ℝ) where
  idx : Type
  [fin : Fintype idx]
  c : idx → KC
  x : idx → Fuel i
  paid (m) : h.Paid f l (x m)
  works (r : Fuel i → KC) :
    Spark h f l r → (∀ x, h.Paid f l x → Price 0 (r x - r k)) →
    Price p ((∑ m, c m * r (x m)) - variation r k v S)

attribute [local instance] Batch.fin

section
variable [Axis.Theory] [ArcTheory] [HullTheory] [ElemTheory]

theorem batch (hl : h.Lit f l) (hk : h.Paid f l k) (hv : ∀ j, h.Wild (v j))
    (S : Finset σ) (p : ℝ) :
    Nonempty (Batch h f l k v S p) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨Unit, fun _ => 1, fun _ => k, fun _ => hk, fun _ _ _ => by
      simp only [Fintype.sum_unique, one_mul, variation_empty, sub_self]
      exact .zero⟩
  obtain ⟨b, hb⟩ := (hl.scale_all hv).exists
  obtain ⟨d, hz, hd⟩ := reproduce b 0 p S
  refine ⟨d.idx ⊕ d.idx, Sum.elim (fun m => d.c m) (fun m => -(d.c m : KC)),
    Sum.elim (fun m => affine k v (d.z m)) (fun _ => k),
    (fun | .inl m => hl.paid_disc hk hb (hz m) | .inr _ => hk), ?_⟩
  intro r hr hp
  have hh := hol_scaled hl hr hk hb
  have h₁ := hd _ (hh.sub (.const (r k))) (fun _ h => hp _ (hl.paid_disc hk hb h))
  rw [mixed_sub ⟨_, hh⟩ (.const _), mixed_const hS, sub_zero, ← variation_eq_mixed] at h₁
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simpa only [Stencil.eval, Algebra.smul_def, KC.algebraMap_apply, mul_add, mul_neg,
    Sum.elim_inl,
    Sum.elim_inr, neg_mul, sub_eq_add_neg] using h₁

end

omit [Finite σ] in
theorem close [BoilerTheory] (hl : h.Lit f l) (hk : h.Paid f l k)
    {x} (hx : h.Paid f l x) :
    (f.solve l x).Close f.oracle.Ω 0 (f.solve l k) := by
  have hv := hl.fits_sub_paid hx hk
  exact (hl.stability hx hk
    (hv.fst.pair (hv.snd.mono (le_add_of_nonneg_right hl.valid.pos.le)))).mono
    (by linarith only [hl.valid.floor_large l, hl.valid.pos])

/-! ## Feedback -/

section

omit [Finite σ] in
theorem Batch.matrix {p : ℝ} (d : Batch h f l k v S p)
    (r : Fuel i → Air → MP i)
    (hr : ∀ a z m n, Spark h f l (fun x => r x a z m n))
    (hp : ∀ x, h.Paid f l x → Price 0 (r x - r k))
    {q : Air → MP i}
    (he : ∀ a z m n, variation (fun x => r x a z m n) k v S = q a z m n) :
    Price p ((∑ j, d.c j • r (d.x j)) - q) := by
  intro a z m n
  simp only [Pi.sub_apply, Finset.sum_apply, Matrix.sub_apply, Matrix.sum_apply,
    Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← he]
  exact d.works (fun x => r x a z m n) (hr a z m n)
    (fun x hx => (((hp x hx).apply a).apply z).entry m n)

omit [Finite i] in
theorem seed_slot [ArcTheory] (a z m n) :
    variation (fun x => x.2 a z m n) k v S = (slot k v S).2 a z m n := by
  let L : Fuel i →ₗ[K] KC :=
    { toFun := fun x => x.2 a z m n
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  change variation (fun x => L x) k v S = L (slot k v S)
  rw [variation_eq_mixed]
  simp_rw [affine_map]
  rw [mixed_affine, slot_map k v S (map_zero L)]

variable [BoilerTheory] (hl : h.Lit f l)
include hl

theorem sum_feedback {A : Type} (t : Finset A) {s y F : A → Air → MP i}
    (ha : ∀ j, h.Feedback f (s j) (y j) (F j)) :
    h.Feedback f (∑ j ∈ t, s j) (∑ j ∈ t, y j) (∑ j ∈ t, F j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact hl.zero_feedback
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact hl.add_feedback (ha j) ih

open Filter

omit hl [Zoom] [BoilerTheory] in
theorem via_price {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] {x : ℕ → A} {y}
    (hx : ∀ n : ℕ, Price (n : ℝ) (x n - y)) : Convs x y :=
  fun p => (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop p)).mono
    fun n hn => (hx n).mono hn

variable [Axis.Theory] [ArcTheory] [HullTheory] [ElemTheory]

theorem feedback (hk : h.Paid f l k) (hv : ∀ j, h.Wild (v j)) (S : Finset σ) :
    h.Feedback f (slot k v S).2 (f.response l k v S).y (f.response l k v S).F := by
  let d (n : ℕ) := Classical.choice (batch hl hk hv S n)
  refine hl.limit_feedback hk.metric (fun n =>
      sum_feedback hl Finset.univ (fun j =>
        hl.smul_feedback (hl.ticket ((d n).paid j)).feedback ((d n).c j)))
    (via_price ?_) (via_price ?_) (via_price ?_)
  · intro n
    refine (d n).matrix Prod.snd
      (fun a z _ _ => (plume_seed ..).spark (Set.mem_univ (a, z))) ?_ (fun _ _ _ _ => seed_slot ..)
    exact fun _ hx => (hx.price.sub hk.price).mono
      (add_nonneg (hl.valid.floor_pos l).le hl.valid.pos.le)
  · intro n
    exact (d n).matrix (fun x => (f.solve l x).y)
      (fun a z m n => (plume_y hl m n).spark (Set.mem_univ (a, z)))
      (fun _ hx => (close hl hk hx).y) (fun _ _ _ _ => rfl)
  · intro n
    exact (d n).matrix (fun x => (f.solve l x).F)
      (fun a z m n => (plume_F hl m n).spark (Set.mem_univ (a, z)))
      (fun _ hx => (close hl hk hx).F) (fun _ _ _ _ => rfl)
end

/-! ## Optical grammar and effective grammar -/

section
open Lucid
variable {X : Type} [Prices X]
variable {U : Unit → Set X} {P : (Unit → X → KC) → Prop}

omit [Prices X] in
theorem shade_smul
    (hp : ∀ {g}, P g → ∀ c : KC, P (c • g))
    {g} (hg : Shade U P g) (c : KC) :
    Shade U P (c • g) := by
  obtain ⟨q, hq⟩ := exists_price c
  constructor
  · obtain ⟨p, hb⟩ := hg.bound
    exact ⟨q + p, fun b x hx => hq.mul (hb b x hx)⟩
  · intro p
    obtain ⟨g', h, e⟩ := hg.approx (p - q)
    refine ⟨c • g', hp h c, ?_⟩
    simp only [Pi.smul_apply, ← smul_sub]
    exact fun b x hx => (hq.mul (e b x hx)).mono (by linarith only)

variable {B : Type} [Reps X B]

theorem shade_sum (hp : Hull.Stable P) {A : Type} (s : Finset A)
    {g : A → Unit → X → KC}
    (hg : ∀ j, Shade U P (g j)) :
    Shade U P (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Shade.of_mem hp.zero (p := 0) (fun _ => .zero)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hg j).add ih (fun _ _ => hp.add)

end

variable [Axis.Theory] [ArcTheory] [HullTheory] [ElemTheory]

theorem nice (hl : h.Lit f l) (hk : h.Paid f l k) (hv : ∀ j, h.Wild (v j))
    (r : Fuel i → Air → OP i)
    (hr : Plume h f l f.deck (fun x z => r x z.1 z.2))
    (ha : ∀ x, h.Paid f l x → h.Nice f (r x))
    (hc : ∀ x, h.Paid f l x → ∀ z ∈ f.deck, Price 0 (r x z.1 z.2 - r k z.1 z.2))
    (S : Finset σ) :
    h.Nice f (fun a z => variation (fun x => r x a z) k v S) := by
  refine Lucid.Shade.closed ?_
  intro p
  obtain ⟨d⟩ := batch hl hk hv S p
  refine ⟨∑ j, d.c j • (fun (_ : Unit) (z : View i) => r (d.x j) z.1 z.2), ?_, ?_⟩
  · exact shade_sum Hull.stable _ (fun j =>
      shade_smul (fun hg c => Hull.smul c hg) (ha _ (d.paid j)) (d.c j))
  · intro _ z hz
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (d.works (fun x => r x z.1 z.2) (hr.spark hz)
      (fun x hx => hc x hx z hz)).sub_symm

theorem sensor (hl : h.Lit f l) (hk : h.Paid f l k) (hv : ∀ j, h.Wild (v j))
    (r : Fuel i → Site i → KC)
    (hr : ∀ z, Spark h f l (fun x => r x z))
    (ha : ∀ x, h.Paid f l x → h.space (r x))
    (hc : ∀ x, h.Paid f l x → ∀ z, Price 0 (r x z - r k z))
    {g} (he : ∀ z, g z = variation (fun x => r x z) k v S) :
    h.space g := by
  refine hl.full.stable.approx (f := fun _ => g) ?_
  intro _ p _
  obtain ⟨d⟩ := batch hl hk hv S p
  refine ⟨∑ j, d.c j • (fun _ => r (d.x j)), ?_, ?_⟩
  · exact hl.full.stable.sum
      (fun j _ => hl.full.stable.smul _ (ha _ (d.paid j)))
  · intro _ _ z _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [he]
    exact d.works (fun x => r x z) (hr z) (fun _ hx => hc _ hx z)

variable [BoilerTheory] [IntegrationTheory]

theorem met_eff (hl : h.Lit f l) (hk : h.Paid f l k) (hv : ∀ j, h.Wild (v j))
    (S : Finset σ) :
    h.Met (f.response l k v S).eff := by
  exact fun m n => sensor hl hk hv
    (fun x z => (f.solve l x).eff z.1 z.2.2 m n)
    (fun z => (plume_eff hl m n).spark (Set.mem_univ z))
    (fun x hx => (hl.ticket hx).graded.eff m n)
    (fun x hx z => (((close hl hk hx).eff.apply z.1).apply z.2.2).entry m n)
    (fun z => eff hl hk hv S ..)

/-! ## Putting this together -/

public theorem burn (hl : h.Lit f l) (hk : h.Paid f l k) (hv : ∀ j, h.Wild (v j))
    (S : Finset σ) :
    Burn h f l k v S := by
  have hb := feedback hl hk hv S
  refine ⟨⟨hb.wave, hb.has, met_eff hl hk hv S, ?_, ?_, ?_, ?_⟩, hb, eff hl hk hv S⟩
  · exact nice hl hk hv (fun x => (f.solve l x).H) (plume_H hl)
      (fun _ hx => (hl.ticket hx).graded.H)
      (fun _ hx z hz => (close hl hk hx).H z.1 z.2 hz) S
  · exact nice hl hk hv (fun x a => inert ((f.solve l x).J a)) (plume_J hl)
      (fun _ hx => (hl.ticket hx).graded.J)
      (fun _ hx z hz => (close hl hk hx).J z.1 z.2.2 hz) S
  · exact fun ℓ => nice hl hk hv (fun x => (f.solve l x).G ℓ) (plume_G hl ℓ)
      (fun _ hx => (hl.ticket hx).graded.G ℓ)
      (fun _ hx z hz => (close hl hk hx).G ℓ z.1 z.2 hz) S
  · exact fun ℓ => nice hl hk hv (fun x a => inert ((f.solve l x).V ℓ a)) (plume_V hl ℓ)
      (fun _ hx => (hl.ticket hx).graded.V ℓ)
      (fun _ hx z hz => (close hl hk hx).V ℓ z.1 z.2.2 hz) S

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin
