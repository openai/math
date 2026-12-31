module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BJetBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Realization tools for the clock solve

We call *rendering* a particular real implementation compatible with
the zoom-field semantics: given representatives of the input data, it
returns representatives of the result. This is stronger than just
liftability. In particular:

* it does not ask for an extra, non-input real procedure to represent
  intermediate results;
* the implementation is fixed over a range of possible zooms
  (subject to hypotheses on scales used as input data);
* consequently it also works with parameters, including questions
  about the result asked at nonstandard inputs.

This is important to taking actual finite steps and checkpointing.

Here:
* shift operations on representatives;
* rendering the actions of oscillator operators;
* a common choice of two input scales, sufficient for derivatives
  and Picard limits under price estimates;
* helpers through a set of formal degrees.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Ext

open ZoomCalc Ultra

/-! ## Real types -/

section
variable {α : Type}

abbrev K4R := Fin 4 → ℝ
abbrev KMR := Matrix (Fin 4) (Fin 4) ℂ

abbrev ClockR (i : Type) := i → ℝ
abbrev ClocksR (ι : α → Type) := (a : α) → ClockR (ι a)

abbrev MFR := K4R → KMR
abbrev MPR (i : Type) := ClockR i × K4R → KMR
abbrev GMR (ι : α → Type) := ClocksR ι × K4R → KMR

abbrev OHR := K4R × K4R → ℂ
abbrev OPR (i : Type) := ClockR i × (K4R × K4R) → ℂ
abbrev GOR (ι : α → Type) := ClocksR ι × (K4R × K4R) → ℂ

end

/-! ## Clock operations -/

section
variable {α : Type} {ι : α → Type} {i R S : Type}

namespace Clock

variable [Finite i] [AddCommGroup S] [Module ℝ S]

def meanR (f : ClockR i × R → S) : R → S :=
  letI := Fintype.ofFinite i
  fun x => Render.boxIntegral 0 1 (fun t => f (t, x))

def oscR (f : ClockR i × R → S) : ClockR i × R → S := f - inert (meanR f)

end Clock

namespace Clocks

def focusR [DecidableEq α] (a : α) (f : ClocksR ι × R → S)
    (θ : ClocksR ι) : ClockR (ι a) × R → S :=
  fun p => f (Function.update θ a p.1, p.2)

def actR [DecidableEq α] {R' S' : Type} (a : α)
    (op : ClocksR ι → (ClockR (ι a) × R → S) → ClockR (ι a) × R' → S')
    (f : ClocksR ι × R → S) : ClocksR ι × R' → S' :=
  fun p => op p.1 (focusR a f p.1) (p.1 a, p.2)

variable [LinearOrder α] [∀ a, Finite (ι a)]
variable [AddCommGroup S] [Module ℝ S]

def meanR (a : α) (f : ClocksR ι × R → S) : ClocksR ι × R → S :=
  fun p => Clock.meanR (focusR a f p.1) p.2

variable [Finite α]

def beforeR (s : Set α) (f : ClocksR ι × R → S) : ClocksR ι × R → S :=
  fold meanR s f

def projR (a : α) (f : ClocksR ι × R → S) : ClocksR ι × R → S :=
  let g := beforeR (Set.Iio a) f
  g - meanR a g

end Clocks
end

end Ext
end

section
namespace ZoomCalc.ModelsOn

open Ultra Ext

variable {α : Type} {ι : α → Type} {i A B R S : Type} [Reps A R] [Reps B S] {U : Set A}

section
variable {X Y : Type} [Reps X Y]

/-- When using the helpers below in the fully global case, either specify
`(U := Set.univ)` or prepare with this lemma. -/
theorem allSnd {f : X × A → B} {g : Hy (Y × R → S)} (hf : Models f g) :
    ModelsOn f g (Prod.snd ⁻¹' Set.univ) := hf

theorem freeze {f : X × A → B} {g : Hy (Y × R → S)}
    (hf : ModelsOn f g (Prod.snd ⁻¹' U)) {t : X} {s : Hy Y} (ht : Reads t s) :
    ModelsOn (freeze f t) (freeze g s) U :=
  fun _ ha _ hx => hf ha (ht.pair hx)

theorem inert {f : A → B} {g : Hy (R → S)}
    (hf : ModelsOn f g U) :
    ModelsOn (inert (θ := X) f) (inert g) (Prod.snd ⁻¹' U) :=
  fun _ ha _ hx => hf ha hx.snd

end

variable [Zoom]

theorem focusR [DecidableEq α]
    {f : Clocks ι × A → B} {g : Hy (ClocksR ι × R → S)}
    (hf : ModelsOn f g (Prod.snd ⁻¹' U)) (a : α)
    {t : Clocks ι} {s : Hy (ClocksR ι)} (ht : Reads t s) :
    ModelsOn (Clocks.focus a f t) (Clocks.focusR a g s) (Prod.snd ⁻¹' U) := by
  intro z hz x hx
  refine hf hz (.pair ?_ hx.snd)
  intro b
  by_cases hb : b = a
  · subst b
    simpa using hx.fst
  · simpa [hb] using ht b

theorem actR [DecidableEq α] {A' B' R' S' : Type} [Reps A' R'] [Reps B' S']
    {V : Set A'} {a : α}
    {o : Clocks ι → (Clock (ι a) × A → B) → Clock (ι a) × A' → B'}
    {r : Hy (ClocksR ι → (ClockR (ι a) × R → S) → ClockR (ι a) × R' → S')}
    {f : Clocks ι × A → B} {g : Hy (ClocksR ι × R → S)}
    (hf : ModelsOn f g (Prod.snd ⁻¹' U))
    (h : ∀ ⦃t : Clocks ι⦄ ⦃s : Hy (ClocksR ι)⦄, Reads t s →
      ∀ ⦃q : Hy (ClockR (ι a) × R → S)⦄, ModelsOn (Clocks.focus a f t) q (Prod.snd ⁻¹' U) →
      ModelsOn (o t (Clocks.focus a f t)) (r s q) (Prod.snd ⁻¹' V)) :
    ModelsOn (Clocks.act a o f) (Clocks.actR a r g) (Prod.snd ⁻¹' V) :=
  fun _ hz _ hx => h hx.fst (hf.focusR a hx.fst) hz (.pair (hx.fst.apply a) hx.snd)

variable [RenderIntegrationTheory] [AddCommGroup B] [Module K B] [Prices B] [Arcs B]
    [Cart B] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem clock_meanR [Finite i]
    {f : Clock i × A → B} {g : Hy (ClockR i × R → S)}
    (hf : ModelsOn f g (Prod.snd ⁻¹' U)) :
    ModelsOn (Clock.mean f) (Clock.meanR g) U := by
  let := Fintype.ofFinite i
  intro x hx z hz
  exact render_boxZ_pi .zero .one fun _ _ _ h => hf hx (h.pair hz)

theorem oscR [Finite i]
    {f : Clock i × A → B} {g : Hy (ClockR i × R → S)}
    (hf : ModelsOn f g (Prod.snd ⁻¹' U)) :
    ModelsOn (Clock.osc f) (Clock.oscR g) (Prod.snd ⁻¹' U) :=
  fun _ hz _ hx => (hf hz hx).sub (hf.clock_meanR hz hx.snd)

variable [LinearOrder α] [∀ a, Finite (ι a)]
variable {f : Clocks ι × A → B} {g : Hy (ClocksR ι × R → S)}

theorem clocks_meanR (hf : ModelsOn f g (Prod.snd ⁻¹' U)) (a : α) :
    ModelsOn (Clocks.mean a f) (Clocks.meanR a g) (Prod.snd ⁻¹' U) :=
  fun _ hz _ hx => (hf.focusR a hx.fst).clock_meanR hz hx.snd

variable [Finite α]

theorem beforeR (hf : ModelsOn f g (Prod.snd ⁻¹' U)) (s : Set α) :
    ModelsOn (Clocks.before s f) (Clocks.beforeR s g) (Prod.snd ⁻¹' U) := by
  unfold Clocks.before Clocks.beforeR
  induction s using Clocks.setInduction with
  | empty => simpa only [Clocks.fold_empty]
  | insertMax a s h ih =>
      simp only [Clocks.fold_insert _ _ h]
      exact ih.clocks_meanR a

theorem projR (hf : ModelsOn f g (Prod.snd ⁻¹' U)) (a : α) :
    ModelsOn (Clocks.proj a f) (Clocks.projR a g) (Prod.snd ⁻¹' U) :=
  let h := hf.beforeR (Set.Iio a)
  fun _ hz _ hx => (h hz hx).sub (h.clocks_meanR a hz hx)

end ZoomCalc.ModelsOn
end

namespace Ext

open ZoomCalc Ultra

/-! ## Operator rendering -/

namespace Raw

abbrev ProfileR (θ : Type) := θ × K4R → KMR

structure OpsR (θ : Type) where
  T : ProfileR θ → ProfileR θ
  C : ProfileR θ → ProfileR θ

variable {α : Type} {ι : α → Type}

def OpsR.act [DecidableEq α] (a : α) (u : ClocksR ι → OpsR (ClockR (ι a))) :
    OpsR (ClocksR ι) where
  T := Clocks.actR a (fun θ => (u θ).T)
  C := Clocks.actR a (fun θ => (u θ).C)

variable [Zoom]

/-- A renderer for applying the operators successfully on admissible
inputs. These inputs need not be represented by smooth fields. -/
structure Ops.Runs {θ r : Type} [Reps θ r]
    (o : Ops θ) (z : Zone θ) (u : Hy (OpsR r)) : Prop where
  C : ∀ ⦃f⦄, z.saneY f → ∀ ⦃g : Hy (ProfileR r)⦄, Models f g → Models (o.C f) (u.C g)
  T : ∀ ⦃f⦄, z.saneF f → ∀ ⦃g : Hy (ProfileR r)⦄, Models f g → Models (o.T f) (u.T g)

namespace Ops.Runs

theorem mono {θ r : Type} [Reps θ r] {o : Ops θ} {z z' : Zone θ} {u : Hy (OpsR r)}
    (h : o.Runs z u)
    (hy : ∀ f, z'.saneY f → z.saneY f)
    (hf : ∀ f, z'.saneF f → z.saneF f) :
    o.Runs z' u where
  C _ h' := h.C (hy _ h')
  T _ h' := h.T (hf _ h')

theorem act [DecidableEq α] {a : α}
    {o : Clocks ι → Ops (Clock (ι a))} {z : Clocks ι → Zone (Clock (ι a))}
    {u : Hy (ClocksR ι → OpsR (ClockR (ι a)))}
    (h : ∀ ⦃t : Clocks ι⦄ ⦃s : Hy (ClocksR ι)⦄, Reads t s → (o t).Runs (z t) (u s)) :
    (Ops.act a o).Runs (Zone.act a z) (OpsR.act a u) where
  C _ hf _ hm := hm.allSnd.actR (V := Set.univ) (a := a)
    (o := fun t => (o t).C) (r := fun s => (u s).C) (fun t _ ht => (h ht).C (hf t))
  T _ hf _ hm := hm.allSnd.actR (V := Set.univ) (a := a)
    (o := fun t => (o t).T) (r := fun s => (u s).T) (fun t _ ht => (h ht).T (hf t))

end Ops.Runs
end Raw

/-! ## Rendering costs -/

/-- Two input parameters used to render derivatives and Picard limits. -/
structure RenderCost where
  scale : ℝ
  rate : ℝ

namespace RenderCost

/-- Limit renderer with linear-in-price rate. The budget allows the error
price to start low, e.g., linearly negative as a function of a degree. -/
def limit {R : Type} [AddCommGroup R] [Module ℝ R]
    (c : RenderCost) (budget : ℕ) (u : ℕ → R) : R :=
  Render.limit c.scale (fun j => c.rate ^ j / c.scale ^ budget) u

variable [Zoom]

/-- `scale` is used to read through some width `w` (or better). -/
def Scale (scale : Hy ℝ) (w : ℝ) : Prop :=
  ∃ p : ℝ, 0 < p ∧ w ≤ p ∧ ∃ s : K, ExactPrice p s ∧ Reads s scale

def Rate (rate : Hy ℝ) (gain : ℝ) : Prop :=
  ∃ p : ℝ, 0 < p ∧ p ≤ gain ∧ ∃ s : K, ExactPrice p s ∧ Reads s rate

/-- Input scales having positive exact prices; one at least `w`, one at most `gain`. -/
structure Clean (c : Hy RenderCost) (w gain : ℝ) : Prop where
  scale : Scale c.scale w
  rate : Rate c.rate gain

variable {c : Hy RenderCost} {w w' gain gain' : ℝ}

theorem Scale.mono {x : Hy ℝ} (h : Scale x w) (hw : w' ≤ w) : Scale x w' :=
  let ⟨_, h, hw', hx⟩ := h
  ⟨_, h, hw.trans hw', hx⟩

theorem Rate.mono {x : Hy ℝ} (h : Rate x gain) (hg : gain ≤ gain') : Rate x gain' :=
  let ⟨_, h, hg', hx⟩ := h
  ⟨_, h, hg'.trans hg, hx⟩

theorem Clean.mono (h : Clean c w gain) (hw : w' ≤ w) (hg : gain ≤ gain') :
    Clean c w' gain' :=
  ⟨h.scale.mono hw, h.rate.mono hg⟩

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem Clean.limit_reads (h : Clean c w gain) {budget : ℕ}
    {f : ℕ → A} {a : A} {u : Hy (ℕ → R)}
    (hf : ∀ j, Reads (f j) (u j)) (herr : ∀ j : ℕ, Price (j * gain - budget * w) (f j - a)) :
    Reads a (c.limit budget u) := by
  obtain ⟨p, hp, hw, s, hs, hs'⟩ := h.scale
  obtain ⟨q, hq, hg, t, ht, ht'⟩ := h.rate
  refine Render.limit_reads (p := fun j => j * q - budget * p)
    (r := fun j => t^j / s^budget) hs' hs hp
    (fun j => (ht'.pow j).div (hs'.pow _) (hs.pow _).ne_zero)
    (fun j => (ht.pow j).div (hs.pow _)) ?_ hf (fun j => (herr j).mono (by gcongr))
  intro v
  obtain ⟨j, hj⟩ := exists_nat_gt ((v + budget * p) / q)
  exact ⟨j, le_sub_iff_add_le.mpr ((div_lt_iff₀ hq).mp hj).le⟩

theorem Clean.limit_models (h : Clean c w gain) {budget : ℕ}
    {X Y : Type} [Reps X Y] {f : ℕ → X → A} {a : X → A}
    {u : Hy (ℕ → Y → R)} {U : Set X}
    (hf : ∀ j, ModelsOn (f j) (u j) U)
    (herr : ∀ j : ℕ, ∀ x ∈ U, Price (j * gain - budget * w) (f j x - a x)) :
    ModelsOn a (fun y => c.limit budget (fun j => u j y)) U :=
  fun x hx _ hy => h.limit_reads (f := fun j => f j x)
    (fun j => hf j hx hy) (fun j => herr j x hx)

theorem Scale.reads_difZ [TransferTheory] [FilterTheory] {scale : Hy ℝ}
    (h : Scale scale w)
    {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {f : A → B} {g : Hy (R → S)} {a v : A} {x u : Hy R}
    (hf : ModelsOn f g (disc w a)) (hh : Hol f (disc w a))
    (hx : Reads a x) (hv : Reads v u) :
    Reads (difZ f a v) (Render.difZ scale g x u) :=
  let ⟨_, hp, hw, _, hs, hs'⟩ := h
  hf.render_difZ hh hs' hs hp hw hx hv

end RenderCost

/-! ## Rendering through formal degrees -/

namespace Series

variable {σ A B R S : Type} {D D' : Set (MI σ)}

section Reflects

variable [Reps A R]

/-- Coefficientwise representation through a set of degrees. -/
def Reflects (D : Set (MI σ)) (f : Series σ A) (g : Hy (Series σ R)) : Prop :=
  ∀ ⦃n⦄, n ∈ D → Reads (f n) (g n)

namespace Reflects

variable {f f' : Series σ A} {g g' : Hy (Series σ R)}

theorem coeff (h : Reflects D f g) {n} (hn : n ∈ D) : Reads (f n) (g n) := h hn

theorem mono (h : Reflects D f g) (hd : D' ⊆ D) : Reflects D' f g := fun _ hn => h (hd hn)

theorem congr (h : Reflects D f g) (he : Agree D f f') : Reflects D f' g :=
  fun _ hn => he hn ▸ h hn

section

variable [AddCommGroup A] [AddCommGroup R] [RepsGroup A R]

theorem zero : Reflects D (0 : Series σ A) 0 := fun _ _ => Reads.zero

theorem add (h : Reflects D f g) (h' : Reflects D f' g') : Reflects D (f + f') (g + g') :=
  fun _ hn => (h hn).add (h' hn)

theorem sub (h : Reflects D f g) (h' : Reflects D f' g') : Reflects D (f - f') (g - g') :=
  fun _ hn => (h hn).sub (h' hn)

theorem neg (h : Reflects D f g) : Reflects D (-f) (-g) := fun _ hn => (h hn).neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Series σ A} {g : Hy (ι → Series σ R)}
    (h : ∀ i ∈ s, Reflects D (f i) (g i)) :
    Reflects D (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro n hn
  simp only [Series.sum_apply]
  exact Reads.sum fun i hi => h i hi hn

theorem single (n : MI σ) {a : A} {x : Hy R} (h : Reads a x) :
    Reflects D (single n a) (single n x) := by
  intro m _
  by_cases hm : m = n
  · subst m
    simpa only [single_same]
  · simp only [single_ne hm]
    exact Reads.zero

theorem one [One A] [One R] [RepsOne A R] :
    Reflects D (1 : Series σ A) 1 :=
  single 0 Reads.one

theorem eval [Finite σ] (h : Reflects D f g) {d : ℕ}
    (hd : ∀ ⦃n : MI σ⦄, n.size ≤ d → n ∈ D) :
    Reads (f.eval d) (g.eval d) := Reads.sum fun _ hn => h (hd (MI.mem_cap.mp hn))

end

variable [Finite σ] [Ring A] [Ring R] [RepsGroup A R]

theorem C {a : A} {x : Hy R} (h : Reads a x) :
    Reflects D (C a) (C x) := single 0 h

theorem mul [RepsMul A R] (h : Reflects D f g) (h' : Reflects D f' g')
    (hd : MI.Down D) : Reflects D (f * f') (g * g') := by
  intro n hn
  simp only [Series.mul_apply]
  exact Reads.sum fun _ hk =>
    (h (hd.mem hn (MI.fst_le hk))).mul (h' (hd.mem hn (MI.snd_le hk)))

end Reflects
end Reflects

variable [Reps A R] [Reps B S]

/-- Coefficientwise modeling through a set of degrees. -/
def RendersOn (D : Set (MI σ)) (f : Series σ (A → B))
    (g : Hy (Series σ (R → S))) (U : Set A) : Prop :=
  ∀ ⦃n⦄, n ∈ D → ModelsOn (f n) (g n) U

abbrev Renders (D : Set (MI σ)) (f : Series σ (A → B)) (g : Hy (Series σ (R → S))) : Prop :=
  RendersOn D f g Set.univ

namespace RendersOn

variable {f f' : Series σ (A → B)} {g g' : Hy (Series σ (R → S))} {U U' : Set A}

theorem coeff (h : RendersOn D f g U) {n} (hn : n ∈ D) : ModelsOn (f n) (g n) U := h hn

theorem reflects (h : RendersOn D f g U) {a : A} {x : Hy R}
    (ha : a ∈ U) (hx : Reads a x) :
    Reflects D ⟨fun n => f n a⟩ ⟨fun n => g n x⟩ :=
  fun _ hn => h hn ha hx

theorem mono (h : RendersOn D f g U) (hd : D' ⊆ D) : RendersOn D' f g U :=
  fun _ hn => h (hd hn)

theorem subset (h : RendersOn D f g U) (hU : U' ⊆ U) : RendersOn D f g U' :=
  fun _ hn => (h hn).mono hU

theorem congr (h : RendersOn D f g U)
    (he : ∀ n ∈ D, U.EqOn (f n) (f' n)) : RendersOn D f' g U :=
  fun _ hn => (h hn).congr (he _ hn)

theorem congr_raw (h : RendersOn D f g U)
    (he : ∀ n ∈ D, Ev (g n = g' n)) : RendersOn D f g' U :=
  fun _ hn => (h hn).congr_raw (he _ hn)

section

variable [AddCommGroup B] [AddCommGroup S] [RepsGroup B S]

theorem zero : RendersOn D (0 : Series σ (A → B)) 0 U :=
  fun _ _ _ _ _ _ => Reads.zero

theorem add (h : RendersOn D f g U) (h' : RendersOn D f' g' U) :
    RendersOn D (f + f') (g + g') U :=
  fun _ hn _ ha _ hx => (h hn ha hx).add (h' hn ha hx)

theorem sub (h : RendersOn D f g U) (h' : RendersOn D f' g' U) :
    RendersOn D (f - f') (g - g') U :=
  fun _ hn _ ha _ hx => (h hn ha hx).sub (h' hn ha hx)

theorem neg (h : RendersOn D f g U) : RendersOn D (-f) (-g) U :=
  fun _ hn _ ha _ hx => (h hn ha hx).neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Series σ (A → B)}
    {g : Hy (ι → Series σ (R → S))}
    (h : ∀ i ∈ s, RendersOn D (f i) (g i) U) :
    RendersOn D (∑ i ∈ s, f i) (∑ i ∈ s, g i) U := by
  intro n hn a ha x hx
  simp only [Series.sum_apply, Finset.sum_apply]
  exact Reads.sum fun i hi => h i hi hn ha hx

theorem single (n : MI σ) {v : A → B} {y : Hy (R → S)} (h : ModelsOn v y U) :
    RendersOn D (single n v) (single n y) U := by
  intro m _
  by_cases hm : m = n
  · subst m
    simpa only [single_same]
  · simp only [single_ne hm]
    exact fun _ _ _ _ => Reads.zero

theorem one [One B] [One S] [RepsOne B S] :
    RendersOn D (1 : Series σ (A → B)) 1 U :=
  single 0 fun _ _ _ _ => Reads.one

theorem eval [Finite σ] (h : RendersOn D f g U) {d : ℕ}
    (hd : ∀ ⦃n : MI σ⦄, n.size ≤ d → n ∈ D) :
    ModelsOn (f.eval d) (g.eval d) U := by
  intro a ha x hx
  simp only [Series.eval, Finset.sum_apply]
  exact Reads.sum fun _ hn => h (hd (MI.mem_cap.mp hn)) ha hx

end

variable [Finite σ] [Ring B] [Ring S] [RepsGroup B S]

theorem mul [RepsMul B S] (h : RendersOn D f g U) (h' : RendersOn D f' g' U)
    (hd : MI.Down D) : RendersOn D (f * f') (g * g') U := by
  intro n hn a ha x hx
  simp only [Series.mul_apply, Finset.sum_apply, Pi.mul_apply]
  exact Reads.sum fun _ hk =>
    (h (hd.mem hn (MI.fst_le hk)) ha hx).mul (h' (hd.mem hn (MI.snd_le hk)) ha hx)

end RendersOn
end Series
end Ext

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
