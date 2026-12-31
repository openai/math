module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Clerk
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Redeem

/-!
# Combining demand with supply

We are given billing maps. Valid issues get billed successfully;
billing kills the mistakes (faint signals). Thus the billing of
a valid issue family descends to the indexing module.

After billing, even with shaving, we have a recovery estimate,
uniform in all valid issue families.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Filter
open TP Studio Scale

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open scoped ENNReal

theorem paid_loss (Δ : Type) [Fintype Δ] {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ Fintype.card (Δ × Bool) * ENNReal.ofReal r ≤ ENNReal.ofReal ε := by
  let c : ℝ := Fintype.card (Δ × Bool)
  have hc : 0 < c+1 := by dsimp [c]; positivity
  refine ⟨ε/(c+1),div_pos he hc,?_⟩
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc,div_le_iff₀ hc,mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le


theorem loss_step (Δ : Type) [Fintype Δ] {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ Fintype.card (Δ × Bool) * ENNReal.ofReal r ≤ ε := by
  obtain ⟨b,hb,h⟩ := exists_between he
  have ht := (h.trans_le le_top).ne
  obtain ⟨r,hr,l⟩ := paid_loss Δ (ENNReal.toReal_pos hb.ne' ht)
  rw [ENNReal.ofReal_toReal ht] at l
  exact ⟨r,hr,l.trans h.le⟩

section

variable {E : Point} {W X Y Z V : Type}
  [AddCommGroup W] [Module E.R W]
  [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
  [AddCommGroup Z] [Module E.R Z] [AddCommGroup V] [Module E.R V]
  {Δ : Type} [Fintype Δ]

theorem pay_down {q : Y →ₗ[E.R] W} (surj : Function.Surjective q)
    (f : Y →ₗ[E.R] X) (h : q.ker ≤ f.ker) :
    ∃ b : W →ₗ[E.R] X, ∀ y, b (q y) = f y := by
  refine ⟨(q.ker.liftQ f h).comp (q.quotKerEquivOfSurjective surj).symm.toLinearMap, ?_⟩
  intro y
  simp

variable {S : Type} [AddCommGroup S] [Module E.R S]

omit [Fintype Δ] in
theorem descent {q : Y →ₗ[E.R] W} (surj : Function.Surjective q)
    (σ : Δ → Bool → Y →ₗ[E.R] S) (bill : S →ₗ[E.R] X)
    (mist : ∀ i j y, q y = 0 → bill (σ i j y) = 0) :
    ∃ b : W →ₗ[E.R] Δ → Bool → X, ∀ y, b (q y) = fun i j => bill (σ i j y) :=
  pay_down surj (LinearMap.pi fun i => LinearMap.pi fun j => bill.comp (σ i j))
    (fun y h => funext fun i => funext fun j => mist i j y h)

variable {U : Type} [AddCommGroup U] [Module E.R U]

theorem pay {ε : ℝ≥0∞} {valid : S → Prop} {intake : S →ₗ[E.R] Z}
    {σ : Δ → Bool → Y →ₗ[E.R] S} {q : Y →ₗ[E.R] U} {read : U →ₗ[E.R] X}
    {unit : W →ₗ[E.R] U}
    (surj : Function.Surjective q)
    (v : ∀ i j y, q y ∈ unit.range → valid (σ i j y))
    (hear : ∀ y, (∀ i j, intake (σ i j y) = 0) → read (q y) = 0)
    {bill : S →ₗ[E.R] V} (cost : Offers E valid intake bill ε)
    {α : U →ₗ[E.R] Δ → Bool → V}
    (ha : ∀ y, α (q y) = fun i j => bill (σ i j y)) :
    E.length ((α.comp unit).ker.map (read.comp unit)) ≤ Fintype.card (Δ × Bool) * ε := by
  let M := (unit.range ⊓ α.ker).comap q
  let f := (read.comp q).comp M.subtype
  have incl : (α.comp unit).ker.map (read.comp unit) ≤ f.range := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨y,hy⟩ := surj (unit w)
    have h : q y ∈ (unit.range ⊓ α.ker : Submodule E.R U) := hy ▸ ⟨⟨w,rfl⟩,hw⟩
    exact ⟨⟨y,h⟩,congrArg read hy⟩
  let s (a : Δ × Bool) := (σ a.1 a.2).comp M.subtype
  let g (a : Δ × Bool) := intake.comp (s a)
  have hg (a) : bitRate E (g a) ≤ ε := by
    refine cost (s a) (fun y => v _ _ _ y.property.1) ?_
    intro y
    have hy : α (q y.val) = 0 := y.property.2
    exact congrFun (congrFun ((ha _).symm.trans hy) a.1) a.2
  refine (E.length_mono incl).trans ?_
  refine (multicast E g f (fun y h =>
    hear _ (fun i j => h (i,j)))).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => hg a)

end

/-- Loss propagation. The starting depth threshold only depends on the
propagation step, not on the reading δ. -/
private lemma exact_of_double {ι : Type} (cost : NNReal → ι → ℝ≥0∞)
    (small : ∀ δ (ε : ℝ≥0∞), 0 < ε → ∀ᶠ D in atTop, cost D δ ≤ ε)
    (step : ∀ᶠ D in atTop, ∀ δ, cost D δ ≤ cost (2 * D) δ) :
    ∀ᶠ D in atTop, ∀ δ, cost D δ = 0 := by
  obtain ⟨d,step⟩ := eventually_atTop.mp step
  filter_upwards [eventually_ge_atTop d, eventually_gt_atTop 0] with D hD hpos
  intro δ
  apply le_antisymm _ bot_le
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  have hit : Tendsto (fun n : ℕ => 2 ^ n * D) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hpos
  have rises (n : ℕ) : cost D δ ≤ cost (2 ^ n * D) δ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      have ge : D ≤ 2 ^ n * D := le_mul_of_one_le_left bot_le (one_le_pow₀ one_le_two)
      exact ih.trans (step _ (hD.trans ge) _)
  obtain ⟨n,hn⟩ := (hit.eventually (small δ ε hε)).exists
  exact (rises n).trans hn

private lemma comparison_of_estimate {E : Point} {Δ : Type}
    {A B : NNReal → Type}
    [∀ D, AddCommGroup (A D)] [∀ D, Module E.R (A D)]
    [∀ D, AddCommGroup (B D)] [∀ D, Module E.R (B D)]
    {W : Type} [AddCommGroup W] [Module E.R W]
    {ι : Type} {X : ι → Type} [∀ d, AddCommGroup (X d)] [∀ d, Module E.R (X d)]
    {read : ∀ d, W →ₗ[E.R] X d} {goal : ∀ D, Submodule E.R (A D)}
    {shave : ∀ D, A D →ₗ[E.R] B D}
    {down : ∀ D D', D ≤ D' → A D' →ₗ[E.R] A D}
    (α : ∀ D, W →ₗ[E.R] Δ → Bool → A D)
    (post : ∀ᶠ D in atTop, ∀ w i j, α D w i j ∈ goal D)
    (compat : ∀ D D' h w i j, down D D' h (α D' w i j) = α D w i j)
    (small : ∀ δ (ε : ℝ≥0∞), 0 < ε → ∀ᶠ D in atTop,
      E.length (((amp Δ (shave D)).comp (α D)).ker.map (read δ)) ≤ ε) :
    Compares E Δ read goal shave down α := by
  refine ⟨post,compat,small,fun sharp => ?_⟩
  let ker D := ((amp Δ (shave D)).comp (α D)).ker
  refine exact_of_double (fun D δ => E.length ((ker D).map (read δ))) small ?_
  have dbl : Tendsto (fun D : NNReal => 2 * D) atTop atTop :=
    tendsto_atTop_mono (fun D => by rw [two_mul]; exact le_self_add) tendsto_id
  filter_upwards [sharp,dbl.eventually post] with D step h
  have sub : ker D ≤ ker (2 * D) := by
    intro w hw
    change (fun i j => shave D (α D w i j)) = 0 at hw
    change (fun i j => shave _ (α (2 * D) w i j)) = 0
    funext i j
    refine step _ (h w i j) ?_
    rw [compat]
    exact congrFun (congrFun hw i) j
  exact fun δ => E.length_mono (Submodule.map_mono sub)

/-- We don't need propagation for a coarser reading in order
to have it for the finer one. -/
lemma Compares.refine {E : Point} {Δ : Type}
    {A B C : NNReal → Type}
    [∀ D, AddCommGroup (A D)] [∀ D, Module E.R (A D)]
    [∀ D, AddCommGroup (B D)] [∀ D, Module E.R (B D)]
    [∀ D, AddCommGroup (C D)] [∀ D, Module E.R (C D)]
    {W : Type} [AddCommGroup W] [Module E.R W]
    {ι : Type} {X : ι → Type} [∀ d, AddCommGroup (X d)] [∀ d, Module E.R (X d)]
    {read : ∀ d, W →ₗ[E.R] X d} {goal : ∀ D, Submodule E.R (A D)}
    {shave : ∀ D, A D →ₗ[E.R] B D}
    {down : ∀ D D', D ≤ D' → A D' →ₗ[E.R] A D}
    {α : ∀ D, W →ₗ[E.R] Δ → Bool → A D}
    (survey : ∀ D, B D →ₗ[E.R] C D)
    (h : Compares E Δ read goal (fun D => (survey D).comp (shave D)) down α) :
    Compares E Δ read goal shave down α := by
  refine comparison_of_estimate _ h.1 h.2.1 ?_
  intro δ ε he
  filter_upwards [h.2.2.1 δ ε he] with D small
  refine (E.length_mono (Submodule.map_mono ?_)).trans small
  intro x hx
  rw [LinearMap.mem_ker] at *
  change amp Δ (survey D) (((amp Δ (shave D)).comp (α D)) x) = 0
  rw [hx,map_zero]


namespace Gazette

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Point} {p : ℕ}
  (g : Gazette K E p) (T : Zoom E)
  {I : Type} [Fintype I]
  {A B : NNReal → Type}
  [∀ D, AddCommGroup (A D)] [∀ D, Module T.target.R (A D)]
  [∀ D, AddCommGroup (B D)] [∀ D, Module T.target.R (B D)]

variable {g T} {J : Finset ℕ} {z : ℕ} {v : g.Medium I} {t : g.Medium MonoT}

variable {Δ U Y W : Type} [Finite Δ]
  [AddCommGroup U] [Module T.target.R U] [AddCommGroup Y] [Module T.target.R Y]
  [AddCommGroup W] [Module T.target.R W]
  {ι : Type} {X : ι → Type} [∀ d, AddCommGroup (X d)] [∀ d, Module T.target.R (X d)]
  {read : ∀ δ, U →ₗ[T.target.R] X δ}
  {q : Y →ₗ[T.target.R] U} {unit : W →ₗ[T.target.R] U} {pick : ι → ℕ}
  {σ : Δ → Bool → Y →ₗ[T.target.R] g.Issue T I}

theorem compares {goal : ∀ D, Submodule T.target.R (A D)}
    {shave : ∀ D, A D →ₗ[T.target.R] B D}
    {down : ∀ D D', D ≤ D' → A D' →ₗ[T.target.R] A D}
    (bill : ∀ D, g.Issue T I →ₗ[T.target.R] A D)
    (compat : ∀ D D' h σ, down D D' h (bill D' σ) = bill D σ)
    (supply : ∀ δ, g.Supplies T J (pick δ) z v t fun D => (shave D).comp (bill D))
    (α : ∀ D, U →ₗ[T.target.R] Δ → Bool → A D)
    (surj : Function.Surjective q)
    (ok : ∀ i j y, q y ∈ unit.range → g.Valid T J z v t (σ i j y))
    (recover : ∀ δ (e : ℝ), 0 < e → ∀ᶠ d in atTop,
      ∀ y, (∀ i j, g.intake T (pick δ) d e (σ i j y) = 0) → read δ (q y) = 0)
    (eq : ∀ D y, α D (q y) = fun i j => bill D (σ i j y))
    (post : ∀ᶠ D in atTop, ∀ w i j, α D (unit w) i j ∈ goal D) :
    Compares T.target Δ (fun δ => (read δ).comp unit) goal shave down
      (fun D => (α D).comp unit) := by
  refine comparison_of_estimate _ post ?_ ?_
  · intro D D' h w i j
    obtain ⟨y,hy⟩ := surj (unit w)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← hy,eq,eq]
    exact compat ..
  intro δ ε hε
  let := Fintype.ofFinite Δ
  obtain ⟨r,hr,l⟩ := loss_step Δ hε
  obtain ⟨e,he,cost⟩ := supply δ r hr
  obtain ⟨d,hear,costD⟩ := ((recover δ e he).and cost).exists
  filter_upwards [costD] with D cost
  refine le_trans ?_ l
  apply pay (α := (amp Δ (shave D)).comp (α D)) surj ok hear cost
  intro y
  rw [LinearMap.comp_apply,eq]
  rfl

end Gazette

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
