module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin.Burn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin.Rider

/-!
# Mixed coefficients in optical averaging

Proof of the optical part of `ButterflyTheory`. At a bare center with
zero seeds the mixed coefficients, through the cap, are shown to satisfy
the formal optical equations exactly.

* We move through the equations at squarefree indices by a
  regularity-and-agreement relation.
* For errors we get exact vanishing, by increasing price on shrinking
  the knob disc.

We also assemble the theory here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open ZoomCalc Avg Set

variable [Zoom] {σ i X : Type}

/-! ## Agreement through the cap -/

structure Ray (d : ℕ) (b : ℝ) (U : Set X)
    (f : Aux σ → X → KC) (F : Series σ (X → KC)) : Prop where
  hol (x) : x ∈ U → Hol (fun z => f z x) (disc b 0)
  coeff (x) : x ∈ U → ∀ S : Finset σ, S.card ≤ d →
    mixed S (fun z => f z x) = F (MI.mark S) x

structure Bright (d : ℕ) (b w : ℝ) {R : Type} [Sub X] [Prices X] [Arcs X] [Reps X R]
    (U : Set X) (f : Aux σ → X → KC) (F : Series σ (X → KC)) : Prop extends Ray d b U f F where
  well (z) : z ∈ disc b 0 → Well w U (f z)

variable [Finite σ] [ArcTheory] {d : ℕ} {b w : ℝ}

section Algebra

variable {U : Set X} {f g : Aux σ → X → KC} {F G : Series σ (X → KC)}

namespace Ray

theorem add (hf : Ray d b U f F) (hg : Ray d b U g G) :
    Ray d b U (fun z => f z + g z) (F + G) where
  hol x hx := (hf.hol x hx).add (hg.hol x hx)
  coeff x hx S hS :=
    (mixed_add ⟨_, hf.hol x hx⟩ ⟨_, hg.hol x hx⟩ S).trans
      (congrArg₂ _ (hf.coeff x hx S hS) (hg.coeff x hx S hS))

theorem sub (hf : Ray d b U f F) (hg : Ray d b U g G) :
    Ray d b U (fun z => f z - g z) (F - G) where
  hol x hx := (hf.hol x hx).sub (hg.hol x hx)
  coeff x hx S hS :=
    (mixed_sub ⟨_, hf.hol x hx⟩ ⟨_, hg.hol x hx⟩ S).trans
      (congrArg₂ _ (hf.coeff x hx S hS) (hg.coeff x hx S hS))

theorem mul (hf : Ray d b U f F) (hg : Ray d b U g G) :
    Ray d b U (fun z => f z * g z) (F * G) where
  hol x hx := (hf.hol x hx).mul (hg.hol x hx)
  coeff x hx S hS := by
    classical
    refine (mixed_mul ⟨_, hf.hol x hx⟩ ⟨_, hg.hol x hx⟩ S).trans ?_
    rw [Series.mul_mark, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    exact congrArg₂ _
      (hf.coeff x hx T ((Finset.card_le_card (Finset.mem_powerset.mp hT)).trans hS))
      (hg.coeff x hx _ ((Finset.card_le_card Finset.sdiff_subset).trans hS))

theorem sum {ι : Type} {s : Finset ι} {f : Aux σ → ι → X → KC} {F : ι → Series σ (X → KC)}
    (hf : ∀ j ∈ s, Ray d b U (fun z => f z j) (F j)) :
    Ray d b U (fun z => ∑ j ∈ s, f z j) (∑ j ∈ s, F j) where
  hol x hx := by
    simp only [Finset.sum_apply]
    exact Hol.sum (fun j hj => (hf j hj).hol x hx)
  coeff x hx S hS := by
    simp only [Finset.sum_apply, Series.sum_apply]
    rw [mixed_sum (fun j hj => ⟨_, (hf j hj).hol x hx⟩)]
    exact Finset.sum_congr rfl fun j hj => (hf j hj).coeff x hx S hS

theorem left (hf : Ray d b U f F) (k : X → KC) :
    Ray d b U (fun z => k * f z) (F.map (k * ·)) where
  hol x hx := (Hol.const _).mul (hf.hol x hx)
  coeff x hx S hS := (mixed_linear ⟨_, hf.hol x hx⟩ (LinearMap.mulLeft K (k x)) S).trans
    (congrArg _ (hf.coeff x hx S hS))

theorem const (c : X → KC) : Ray d b U (σ := σ) (fun _ => c) (Series.C c) where
  hol x _ := .const _
  coeff x _ S _ := by
    classical
    rcases S.eq_empty_or_nonempty with rfl | h
    · simp
    rw [mixed_const h, Series.C_apply, ite_eq_right]
    · rfl
    · simpa only [← MI.mark_empty, MI.mark_inj] using h.ne_empty

theorem one : Ray d b U (σ := σ) (fun _ => 1) 1 := by
  rw [← map_one Series.C]; exact const _

theorem zero : Ray d b U (σ := σ) (fun _ => 0) 0 := by
  rw [← map_zero Series.C]; exact const _

end Ray

namespace Bright

variable {R : Type} [Sub X] [Prices X] [Arcs X] [Reps X R]

theorem add (hf : Bright d b w U f F) (hg : Bright d b w U g G) :
    Bright d b w U (fun z => f z + g z) (F + G) where
  toRay := hf.toRay.add hg.toRay
  well z hz :=
    ⟨(hf.well z hz).lifts.add (hg.well z hz).lifts,
      fun x hx => ((hf.well z hz).hol x hx).add ((hg.well z hz).hol x hx)⟩

theorem sub (hf : Bright d b w U f F) (hg : Bright d b w U g G) :
    Bright d b w U (fun z => f z - g z) (F - G) where
  toRay := hf.toRay.sub hg.toRay
  well z hz :=
    ⟨(hf.well z hz).lifts.sub (hg.well z hz).lifts,
      fun x hx => ((hf.well z hz).hol x hx).sub ((hg.well z hz).hol x hx)⟩

theorem mul (hf : Bright d b w U f F) (hg : Bright d b w U g G) :
    Bright d b w U (fun z => f z * g z) (F * G) where
  toRay := hf.toRay.mul hg.toRay
  well z hz :=
    ⟨(hf.well z hz).lifts.mul (hg.well z hz).lifts,
      fun x hx => ((hf.well z hz).hol x hx).mul ((hg.well z hz).hol x hx)⟩

theorem zero : Bright d b w U (σ := σ) (fun _ => 0) 0 where
  toRay := .zero
  well _ _ := ⟨.const _, fun _ _ => .const _⟩

theorem sum {ι : Type} {s : Finset ι} {f : Aux σ → ι → X → KC} {F : ι → Series σ (X → KC)}
    (hf : ∀ j ∈ s, Bright d b w U (fun z => f z j) (F j)) :
    Bright d b w U (fun z => ∑ j ∈ s, f z j) (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self ..)).add (ih (fun i hi => hf i (by simp [hi])))

end Bright
end Algebra

/-! ## Spatial operations -/

namespace Bright

section

variable [TransferTheory] [FilterTheory]
variable {R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
variable [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
variable {U : Set X} {f : Aux σ → X → KC} {F : Series σ (X → KC)}

theorem deriv (hw : Wide w U) (hf : Bright d b w U f F) (v : X) :
    Bright d b w U (fun z x => difZ (f z) x v) (F.map (fun g x => difZ g x v)) := by
  have h (x) (hx : x ∈ U) : Hol (Function.uncurry f) (disc b 0 ×ˢ disc w x) :=
    hol_prod (fun z hz => (hf.well z hz).hol x hx)
      (fun y hy => hf.hol y (hw x hx hy))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    have e : (fun z => difZ (f z) x v) =
        (fun z => difZ (Function.uncurry f) (z, x) (0, v)) := by
      funext z
      exact difZ_congr_line (Filter.Eventually.of_forall (by simp))
    rw [e]
    exact ((h x hx).hol_difZ_const (.prod (.disc ..) (.disc ..)) _).comp
      (Hol.pair .id (.const x)) (fun z hz => ⟨hz, by simp⟩)
  · intro x hx S hS
    refine (mixed_difZ ((h x hx).atZ ?_) v S).trans (difZ_congr ?_ _)
    · exact .prod (mem_nhdsZ.mp (disc_mem_nhdsZ _)) (mem_nhdsZ.mp (disc_mem_nhdsZ _))
    · filter_upwards [disc_mem_nhdsZ w] with y hy
      exact hf.coeff y (hw x hx hy) S hS
  · intro z hz
    have hg := hf.well z hz
    have m := hg.lifts.difZ_local (fun x hx => ⟨hw x hx, hg.hol x hx⟩)
    have k : LiftsOn (fun x => (x, v)) U := .pair .id (.const v)
    have m' := m.comp k (fun x hx => ⟨hx, trivial⟩)
    exact ⟨m', fun x hx => (hg.hol x hx).hol_difZ_const (.disc ..) _⟩

end

/-! ## Mean and bracket -/

variable [Finite i] {Ω : Port}

omit [ArcTheory] [Finite σ] [Finite i] in
theorem idle {f : Aux σ → OH} {F} (hf : Bright d b w Ω f F) :
    Bright d b w (over Ω) (fun z => inert (θ := Clock i) (f z)) (F.map inert) where
  hol x hx := hf.hol x.2 hx
  coeff x hx := hf.coeff x.2 hx
  well z hz := {
    lifts := (hf.well z hz).lifts.comp LiftsOn.id.snd (fun _ hx => hx)
    hol := by
      intro x hx
      rw [disc_prod]
      exact ((hf.well z hz).hol x.2 hx).comp Hol.id.snd (fun _ hy => hy.2)
  }

variable {f g : Aux σ → OP i} {F G : Series σ (OP i)}

section

variable [IntegrationTheory]

theorem mean (hw : Wide w Ω) (hf : Bright d b w (over Ω) f F) :
    Bright d b w Ω (fun z => Clock.mean (f z)) (meanS F) := by
  have hi (z) (hz : z ∈ disc b 0) (x) (hx : x ∈ Ω) :
      IntegrableZ (fun θ => f z (θ, x)) unitZ :=
    ((hf.well z hz).lifts.comp (.pair .id (.const x)) (fun _ _ => hx)).integrableZ
  refine ⟨⟨fun x hx => hol_integralZ (fun θ _ => hf.hol (θ, x) hx)
    (fun z hz => hi z hz x hx), ?_⟩, ?_⟩
  · intro x hx S hS
    exact (mixed_integral (μ := unitZ) (f := fun z θ => f z (θ, x))
      (fun θ _ => hf.hol (θ, x) hx) (fun z hz => hi z hz x hx) S).trans
      (integralZ_congr (fun θ _ => hf.coeff (θ, x) hx S hS))
  · intro z hz
    constructor
    · exact liftsOn_boxZ (f := fun x θ => f z (θ, x)) (.const _) (.const _)
        ((hf.well z hz).lifts.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ h => h.1))
    · intro x hx
      refine hol_integralZ (f := fun y θ => f z (θ, y)) ?_
        (fun y hy => hi z hz y (hw x hx hy))
      intro θ _
      have h := (hf.well z hz).hol (θ, x) hx
      rw [disc_prod] at h
      exact h.comp (.pair (.const θ) .id) (fun _ hy => ⟨by simp, hy⟩)

theorem osc (hw : Wide w Ω) (hf : Bright d b w (over Ω) f F) :
    Bright d b w (over Ω) (fun z => Clock.osc (f z)) (oscS F) :=
  hf.sub (hf.mean hw).idle

end

variable [TransferTheory] [FilterTheory]

open OpticK (Phase)

private def slope (v : Phase 4) (k : OP i) : OP i :=
  fun z => difZ k z (0, v)

omit [ArcTheory] [TransferTheory] [FilterTheory] [Finite i] in
private theorem slope_eq (v : Phase 4) (k : OP i) (z) :
    slope v k z = difZ (freeze k z.1) z.2 v :=
  difZ_congr_line (Filter.Eventually.of_forall (fun _ => by cases z; simp [freeze, Prod.add_def,
    Prod.smul_mk]))

theorem bracket (hw : Wide w Ω) (hf : Bright d b w (over Ω) f F)
    (hg : Bright d b w (over Ω) g G) :
    Bright d b w (over Ω) (fun z => br (f z) (g z)) (brS F G) := by
  have hw' : Wide w (over (Θ := Clock i) Ω) := by
    intro x hx y hy
    rw [disc_prod] at hy
    exact hw _ hx hy.2
  let X := fun j => slope (i := i) (Pi.single j 1, 0)
  let P := fun j => slope (i := i) (0, Pi.single j 1)
  have e (k l : OP i) : br k l = ∑ j, (P j k * X j l - X j k * P j l) := by
    funext z
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.mul_apply, P, X, slope_eq]
    rfl
  have e' : brS F G = ∑ j, (F.map (P j) * G.map (X j) - F.map (X j) * G.map (P j)) := by
    refine Series.ext (fun n => ?_)
    simp only [brS, Series.sum_apply, Series.sub_apply, Series.mul_apply, e,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_comm
  rw [e']
  simp only [e]
  apply sum
  intro j _
  exact ((hf.deriv hw' _).mul (hg.deriv hw' _)).sub
    ((hf.deriv hw' _).mul (hg.deriv hw' _))

/-! ## Trace -/

theorem tax (hw : Wide w Ω) {f : Aux σ → OH} {F}
    (hf : Bright d b w Ω f F) (M : Fin 4 → Fin 4 → OH) :
    Ray d b Ω (fun z => Avg.trace M (f z)) (F.map (Avg.trace M)) := by
  let P := fun j (k : OH) x => OpticK.dp k x j
  let c : OH := fun _ => (8 : KC)⁻¹
  let op := fun i j k => M i j * P i (P j k)
  have h (i j) : Ray d b Ω (fun z => op i j (f z)) (F.map (op i j)) :=
    ((hf.deriv hw _).deriv hw _).toRay.left _
  have e (k) : Avg.trace M k = c * ∑ i, ∑ j, op i j k := by
    funext x
    simp only [Pi.mul_apply, Finset.sum_apply]
    rfl
  have e' : F.map (Avg.trace M) =
      (∑ i, ∑ j, F.map (op i j)).map (c * ·) :=
    Series.ext (fun n => by simp only [Series.map_apply, e, Series.sum_apply])
  rw [e']
  simp only [e]
  exact (Ray.sum (fun i _ => Ray.sum (fun j _ => h i j))).left _

end Bright

/-! ## Suppressing errors

If an error has price of order `ℓ+1` on shrinking balls, there can
be no coefficients through `ℓ`.
-/

theorem Ray.suppress {U : Set X} {g : Aux σ → X → KC} {G}
    (hg : Ray d b U g G) {ℓ : ℕ}
    (hp : ∀ c, 0 ≤ c → ∀ z ∈ disc (b + c) 0, Raw.PriceOn U (c * (ℓ + 1)) (g z))
    {S : Finset σ} (hS : S.card ≤ d) (hℓ : S.card ≤ ℓ) :
    EqOn (G (MI.mark S)) 0 U := by
  intro x hx
  rw [← hg.coeff x hx S hS]
  refine zero_of_price (fun p => ?_)
  let c := max 0 (p + S.card * b)
  have h0 : 0 ≤ c := le_max_left ..
  have hc : p + S.card * b ≤ c := le_max_right ..
  have he : c * S.card ≤ c * ℓ := by gcongr
  exact (price_mixed ((hg.hol x hx).mono (disc_anti (le_add_of_nonneg_right h0)))
    (fun z hz => hp c h0 z hz x hx) S).mono (by linarith only [hc, he])

/-! ## Optical equations -/

variable [Finite i]

private def Vs (o : Finset σ → Output i) (a : Air) (ℓ : ℕ) :=
  Series.squarefree fun S => (o S).V ℓ a

private def Js (o : Finset σ → Output i) (a : Air) :=
  Series.squarefree fun S => (o S).J a

variable {h : Hearth i} {f : Furnace i}

local notation "Ω" => f.oracle.Ω
local notation "w₀" => f.oracle.w
local notation "N" => f.cap

variable (h f) in
structure Book (b : ℝ) (a : Air)
    (p : Aux σ → Output i) (o : Finset σ → Output i) : Prop where
  wide : Wide w₀ Ω
  pos : 0 < w₀
  cap (z) : ((p z).pass a).cap = N
  heat (c : ℝ) : 0 ≤ c → ∀ z ∈ disc (b + c) 0, h.Passes f c (100 * w₀) (p z)
  H : Bright N b w₀ (over Ω) (fun z => (p z).H a) (HSeries o a)
  G (ℓ) : Bright N b w₀ (over Ω) (fun z => (p z).G ℓ a) (GSeries o a ℓ)
  V (ℓ) : Bright N b w₀ Ω (fun z => (p z).V ℓ a) (Vs o a ℓ)
  J : Ray N b Ω (fun z => (p z).J a) (Js o a)

namespace Book

variable {a : Air} {p : Aux σ → Output i} {o : Finset σ → Output i}
variable (e : Book h f b a p o)
include e

local notation "P" => fun z => Output.pass (p z) a
local notation "H₀" => fun z => Output.H (p z) a
local notation "Hs" => HSeries o a
local notation "Gs" => GSeries o a
local notation "D" => f.dev a

theorem short {S : Finset σ} (hS : S.card ≤ N) (ℓ : ℕ) (hℓ : S.card ≤ ℓ) :
    EqOn ((o S).G ℓ a) 0 (over Ω) ∧ EqOn ((o S).V ℓ a) 0 Ω := by
  constructor
  · simpa only [GSeries, Series.squarefree_mark] using
      (e.G ℓ).toRay.suppress (fun c hc z hz => (e.heat c hc z hz).lateG a ℓ) hS hℓ
  · simpa only [Vs, Series.squarefree_mark] using
      (e.V ℓ).toRay.suppress (fun c hc z hz => (e.heat c hc z hz).lateV a ℓ) hS hℓ

variable [IntegrationTheory]

theorem mean {S : Finset σ} (hS : S.card ≤ N) (ℓ) :
    EqOn (Clock.mean ((o S).G ℓ a)) 0 Ω := by
  simpa only [meanS, Series.map_apply, GSeries, Series.squarefree_mark] using
    ((e.G ℓ).mean e.wide).toRay.suppress (fun c hc z hz x hx => by
      change Price _ (Clock.mean ((P z).G ℓ) x)
      rw [(((e.heat c hc z hz).claim a).admitG ℓ).hard.mean hx]
      exact .zero) hS hS

variable [TransferTheory] [FilterTheory]

theorem swing (ℓ) :
    Bright N b w₀ (over Ω)
      (fun z => br (Clock.osc (H₀ z)) (diff (P z).G ℓ)) (brS (oscS Hs) (diff Gs ℓ)) := by
  apply (e.H.osc e.wide).bracket e.wide
  cases ℓ with
  | zero => exact e.G _
  | succ ℓ => exact (e.G _).sub (e.G _)

theorem flux_eq {S : Finset σ} (hS : S.card ≤ N) (ℓ) :
    EqOn ((o S).V ℓ a) (flux Hs Gs ℓ (MI.mark S)) Ω := by
  have r : Ray N b Ω (fun z => (P z).flux (H₀ z) ℓ) (flux Hs Gs ℓ) :=
    ((e.swing ℓ).mean e.wide).toRay.left (fun _ => _)
  have er := ((e.V ℓ).toRay.sub r).suppress
    (fun c hc z hz => (((e.heat c hc z hz).claim a).flux ℓ).mono
      (le_add_of_nonneg_right (by have := e.pos; positivity))) hS hS
  intro x hx
  simpa only [Series.sub_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero,
    Vs, Series.squarefree_mark] using er hx

theorem via_flux (ℓ) :
    Bright N b w₀ Ω (fun z => (P z).V ℓ) (flux Hs Gs ℓ) := by
  refine { e.V ℓ with coeff := fun x hx S hS => ((e.V ℓ).coeff x hx S hS).trans ?_ }
  simpa only [Vs, Series.squarefree_mark] using e.flux_eq hS ℓ hx

theorem fault {S : Finset σ} (hS : S.card ≤ N) (ℓ) :
    EqOn ((D).fault Hs Gs ℓ (MI.mark S)) 0 (over Ω) := by
  have r : Ray N b (over Ω) (fun z => (P z).fault D (H₀ z) ℓ) ((D).fault Hs Gs ℓ) := by
    unfold Passage.fault Device.fault
    refine Ray.add (Ray.add ?_ (Ray.sum ?_)) (Ray.left (Ray.add ?_ ?_) _)
    · exact ((e.H.mean e.wide).idle.bracket e.wide (e.G _)).toRay
    · exact fun j _ => ((e.via_flux j).idle.bracket e.wide (e.G _)).toRay
    · by_cases h : ℓ = 0
      · simp only [ite_eq_left h]
        exact (e.H.osc e.wide).toRay
      · simp only [ite_eq_right h]
        exact .zero
    · exact ((e.swing ℓ).osc e.wide).toRay
  exact r.suppress (fun c hc z hz => ((e.heat c hc z hz).claim a).fault ℓ) hS hS

theorem addend :
    Bright N b w₀ Ω (fun z => (P z).addend 1) (gain Hs Gs) := by
  simp only [Passage.addend, one_pow, one_smul, e.cap]
  have g := Bright.sum (s := Finset.range N) (fun ℓ _ => e.via_flux ℓ)
  refine { g with coeff := fun x hx S hS => (g.coeff x hx S hS).trans ?_ }
  simp only [gain, MI.size_mark, Series.sum_apply, Finset.sum_apply]
  refine (Finset.sum_subset (Finset.range_mono hS) ?_).symm
  intro ℓ _ hℓ
  rw [← e.flux_eq hS ℓ hx]
  exact (e.short hS ℓ (by simpa using hℓ)).2 hx

theorem gleam {S : Finset σ} (hS : S.card ≤ N) :
    Gleam Ω D o S a where
  lateG ℓ hℓ := (e.short hS ℓ hℓ).1
  lateV ℓ hℓ := (e.short hS ℓ hℓ).2
  mean := e.mean hS
  flux := e.flux_eq hS
  fault := e.fault hS
  result := by
    have r : Ray N b Ω (fun z =>
        (1 - (P z).tax D) * (Clock.mean (H₀ z) + (P z).addend 1)) ((D).result Hs Gs) :=
      (.mul (.sub .one (e.addend.tax e.wide (D).M)) ((e.H.mean e.wide).add e.addend).toRay)
    have er := (e.J.sub r).suppress (fun c hc z hz => ((e.heat c hc z hz).claim a).result) hS hS
    intro x hx
    simpa only [Series.sub_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero,
      Js, Series.squarefree_mark] using er hx

end Book

/-! ## Applying to the solve -/

variable [BoilerTheory] [Axis.Theory]
variable {k : Fuel i} {v : σ → Fuel i}

omit [ArcTheory] in
theorem heat (hl : h.Lit f .bare) (hk : h.Paid f .bare k)
    (hv : ∀ j, h.Fits f .bare (mon b • v j)) (hn : k.2 = 0)
    (c) (hc : 0 ≤ c) (z) (hz : z ∈ disc (b + c) 0) :
    h.Passes f c (100 * w₀) (f.solve .bare (affine k v z)) := by
  have t := hl.ticket (hl.paid_disc hk hv (disc_anti (le_add_of_nonneg_right hc) hz))
  have hm : Price c (mon (-b) • z) := by
    have hp : High (b + c) z := by simpa [mem_disc] using hz
    exact ((Price.mon _).smul hp.price).mono (by linarith)
  have hp : Price (c + f.oracle.floor .bare + w₀) (affine k v z).2 := by
    let := Fintype.ofFinite σ
    rw [affine_scale k v b z, affine_eq, Prod.snd_add, hn, zero_add, Prod.snd_sum, add_assoc]
    exact Price.sum (fun j _ => (hm j).smul (hv j).snd)
  exact t.pass hc le_rfl (fun a =>
    ((t.heat hp (.inl rfl)).2 a).mono (by linarith only [hl.valid.floor_large .bare, hl.valid.pos]))

public theorem gleam [IntegrationTheory] [TransferTheory] [FilterTheory] [HullTheory] [ElemTheory]
    (hl : h.Lit f .bare) (hk : h.Paid f .bare k) (hv : ∀ j, h.Wild (v j)) (hn : k.2 = 0)
    {S : Finset σ} (hS : S.card ≤ N) (a : Air) :
    Gleam Ω (f.dev a) (f.response .bare k v) S a := by
  obtain ⟨b, hb⟩ := (hl.scale_all hv).exists
  have cl (z) (hz : z ∈ disc b 0) :=
    (heat hl hk hb hn 0 le_rfl z (by rwa [add_zero])).claim a
  suffices e : Book h f b a (fun z => f.solve .bare (affine k v z)) (f.response .bare k v) from
    e.gleam hS
  refine ⟨hl.valid.wide, hl.valid.pos, fun z => f.solve_cap .., heat hl hk hb hn, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun x hx => hol_scaled hl
      ((plume_H hl).spark (x := (a, x)) hx) hk hb, ?_⟩, fun z hz => (cl z hz).well⟩
    intro x _ S _
    rw [HSeries, Series.squarefree_mark]
    exact (variation_eq_mixed (fun k => (f.solve .bare k).H a x) k v S).symm
  · intro ℓ
    refine ⟨⟨fun x hx => hol_scaled hl
      ((plume_G hl ℓ).spark (x := (a, x)) hx) hk hb, ?_⟩, fun z hz => (cl z hz).wellG ℓ⟩
    intro x _ S _
    rw [GSeries, Series.squarefree_mark]
    exact (variation_eq_mixed (fun k => (f.solve .bare k).G ℓ a x) k v S).symm
  · intro ℓ
    refine ⟨⟨fun x hx => hol_scaled hl
      ((plume_V hl ℓ).spark (x := (a, 0, x)) hx) hk hb, ?_⟩, fun z hz => (cl z hz).wellV ℓ⟩
    intro x _ S _
    rw [Vs, Series.squarefree_mark]
    exact (variation_eq_mixed (fun k => (f.solve .bare k).V ℓ a x) k v S).symm
  · refine ⟨fun x hx => hol_scaled hl
      ((plume_J hl).spark (x := (a, 0, x)) hx) hk hb, ?_⟩
    intro x _ S _
    rw [Js, Series.squarefree_mark]
    exact (variation_eq_mixed (fun k => (f.solve .bare k).J a x) k v S).symm

end

/-! ## Assembling Butterfly -/

section
open ZoomCalc

public theorem theory [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    [TransferTheory] [FilterTheory] [HullTheory] [RawTheory] [Axis.Theory] [BoilerTheory] :
    ButterflyTheory where
  hol hr hl := fun hk => hol hl hr hk
  rider hr hl := fun hk hv hj hu hc => rider hr hl hk hv hj hu hc
  lifts hr hl := fun hk => lifts hl hr hk
  plume_met _ := plume_met
  plume_seed _ := plume_seed
  plume_y := plume_y
  plume_F := plume_F
  plume_eff := plume_eff
  plume_H := plume_H
  plume_J := plume_J
  plume_G := plume_G
  plume_V := plume_V
  burn hl := fun hk => burn hl hk
  glass hl := fun hk => glass hl hk
  gleam hl := fun hk => gleam hl hk

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin
