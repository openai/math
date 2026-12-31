module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Constructions

/-!
The analytic-space convention for Betti. We test holomorphicity (and
later forms) on holomorphic germs from coordinate spaces.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti


open Filter Topology

/-- Coordinate space of complex dimension n. -/
abbrev V (n : ℕ) := Fin n → ℂ

/-- A space equipped with a notion of when `p : V n → X` is holomorphic
near a point of its domain (a *plot* there). -/
class PlotSpace (X : Type) [TopologicalSpace X] where
  plot {n : ℕ} (p : V n → X) (z : V n) : Prop
  const {n : ℕ} (x : X) (z : V n) : plot (fun _ => x) z
  congr {n : ℕ} {p q : V n → X} {z : V n} :
    plot p z → p =ᶠ[𝓝 z] q → plot q z
  comp {n m : ℕ} {p : V n → X} {h : V m → V n} {z : V m} :
    plot p (h z) → AnalyticAt ℂ h z → plot (p ∘ h) z
  eventually {n : ℕ} {p : V n → X} {z : V n} :
    plot p z → ∀ᶠ y in 𝓝 z, plot p y
  continuousAt {n : ℕ} {p : V n → X} {z : V n} :
    plot p z → ContinuousAt p z

variable {X Y Z : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y] [TopologicalSpace Z] [PlotSpace Z]
  {m n : ℕ} {p q : V n → X} {z : V n}

/-- Holomorphic near z. -/
def Plot (p : V n → X) (z : V n) : Prop := PlotSpace.plot p z

lemma plot_const (x : X) (z : V n) : Plot (fun _ => x) z := PlotSpace.const ..

lemma Plot.congr (hp : Plot p z) (e : p =ᶠ[𝓝 z] q) : Plot q z :=
  PlotSpace.congr hp e

lemma Plot.comp {h : V m → V n} {w} (hp : Plot p (h w)) (hh : AnalyticAt ℂ h w) :
    Plot (p ∘ h) w :=
  PlotSpace.comp hp hh

lemma Plot.eventually (hp : Plot p z) : ∀ᶠ y in 𝓝 z, Plot p y :=
  PlotSpace.eventually hp

lemma Plot.continuousAt (hp : Plot p z) : ContinuousAt p z :=
  PlotSpace.continuousAt hp

/-- Standard analytic structure. -/
abbrev PlotSpace.standard (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] : PlotSpace E where
  plot p z := AnalyticAt ℂ p z
  const _ _ := analyticAt_const
  congr hp := AnalyticAt.congr hp
  comp hp := AnalyticAt.comp hp
  eventually hp := hp.eventually_analyticAt
  continuousAt hp := hp.continuousAt

instance : PlotSpace ℂ := .standard _
instance : PlotSpace (Fin n → ℂ) := .standard _

lemma Plot.analyticAt {p : V n → V m} (hp : Plot p z) : AnalyticAt ℂ p z := hp

lemma plot_id (z : V n) : Plot id z :=
  show AnalyticAt ℂ id z from analyticAt_id

/-! ### Holomorphic maps -/

structure Holo (f : X → Y) : Prop where
  continuous : Continuous f
  plot : ∀ ⦃n : ℕ⦄ ⦃p : V n → X⦄ ⦃z⦄, Plot p z → Plot (f ∘ p) z

def HoloAt (f : X → Y) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
    ∀ ⦃n : ℕ⦄ ⦃p : V n → X⦄ ⦃z⦄, p z = y → Plot p z → Plot (f ∘ p) z

variable {f f' : X → Y} {g : Y → Z} {x : X}

lemma Holo.holoAt (hf : Holo f) : HoloAt f x :=
  Eventually.of_forall fun _ => ⟨hf.continuous.continuousAt, fun _ _ _ _ hp => hf.plot hp⟩

lemma HoloAt.continuousAt (hf : HoloAt f x) : ContinuousAt f x :=
  (mem_of_mem_nhds hf).1

lemma HoloAt.plot (hf : HoloAt f (p z)) (hp : Plot p z) :
    Plot (f ∘ p) z :=
  (mem_of_mem_nhds hf).2 rfl hp

lemma HoloAt.eventually (hf : HoloAt f x) : ∀ᶠ y in 𝓝 x, HoloAt f y :=
  eventually_eventually_nhds.mpr hf

lemma holo_iff : Holo f ↔ ∀ x, HoloAt f x :=
  ⟨fun h _ => h.holoAt, fun h =>
    ⟨continuous_iff_continuousAt.mpr (fun x => (h x).continuousAt),
     fun _ _ _ hp => (h _).plot hp⟩⟩

lemma holo_id : Holo (id : X → X) :=
  ⟨continuous_id, fun _ _ _ hp => hp⟩

lemma holo_const (x : X) : Holo (fun _ : Y => x) :=
  ⟨continuous_const, fun _ _ _ _ => plot_const ..⟩

lemma Holo.comp (hg : Holo g) (hf : Holo f) : Holo (g ∘ f) :=
  ⟨hg.continuous.comp hf.continuous, fun _ _ _ hp => hg.plot (hf.plot hp)⟩

lemma HoloAt.comp (hg : HoloAt g (f x)) (hf : HoloAt f x) :
    HoloAt (g ∘ f) x := by
  filter_upwards [hf.eventually, hf.continuousAt.eventually hg.eventually]
    with y hfy hgy
  refine ⟨hgy.continuousAt.comp hfy.continuousAt, ?_⟩
  rintro _ _ _ rfl hp
  exact hgy.plot (p := f ∘ _) (hfy.plot hp)

lemma HoloAt.congr (hf : HoloAt f x) (e : f =ᶠ[𝓝 x] f') : HoloAt f' x := by
  filter_upwards [hf.eventually, eventually_eventually_nhds.mpr e] with y hy hey
  refine ⟨hy.continuousAt.congr hey, ?_⟩
  rintro _ _ _ rfl hp
  exact (hy.plot hp).congr (hp.continuousAt.eventually hey)

lemma Plot.holoAt (hp : Plot p z) : HoloAt p z := by
  filter_upwards [hp.eventually] with y hy
  refine ⟨hy.continuousAt, ?_⟩
  rintro _ _ _ rfl hh
  exact hy.comp hh

lemma plot_iff : Plot p z ↔ HoloAt p z :=
  ⟨Plot.holoAt, fun h => h.plot (p := id) (plot_id z)⟩

/-! ### Subspaces and products -/

variable {P : X → Prop}

instance : PlotSpace (Subtype P) where
  plot p z := Plot (Subtype.val ∘ p) z
  const _ _ := plot_const ..
  congr hp e := hp.congr (e.fun_comp _)
  comp hp hh := hp.comp hh
  eventually hp := hp.eventually
  continuousAt hp := IsInducing.subtypeVal.continuousAt_iff.mpr hp.continuousAt

lemma holo_val : Holo (Subtype.val : Subtype P → X) :=
  ⟨continuous_subtype_val, fun _ _ _ hp => hp⟩

lemma holoAt_subtype_iff {f : Y → Subtype P} {y} :
    HoloAt f y ↔ HoloAt (Subtype.val ∘ f) y := by
  refine ⟨fun h => holo_val.holoAt.comp h, fun h => ?_⟩
  filter_upwards [h] with y hy
  exact ⟨IsInducing.subtypeVal.continuousAt_iff.mpr hy.1, hy.2⟩

lemma holo_subtype_iff {f : Y → Subtype P} :
    Holo f ↔ Holo (Subtype.val ∘ f) := by
  simp only [holo_iff, holoAt_subtype_iff]

instance : PlotSpace (X × Y) where
  plot p z := Plot (Prod.fst ∘ p) z ∧ Plot (Prod.snd ∘ p) z
  const _ _ := ⟨plot_const .., plot_const ..⟩
  congr hp e := ⟨hp.1.congr (e.fun_comp _), hp.2.congr (e.fun_comp _)⟩
  comp hp hh := ⟨hp.1.comp hh, hp.2.comp hh⟩
  eventually hp := hp.1.eventually.and hp.2.eventually
  continuousAt hp := hp.1.continuousAt.prodMk_nhds hp.2.continuousAt

lemma holo_fst : Holo (Prod.fst : X × Y → X) :=
  ⟨continuous_fst, fun _ _ _ hp => hp.1⟩

lemma holo_snd : Holo (Prod.snd : X × Y → Y) :=
  ⟨continuous_snd, fun _ _ _ hp => hp.2⟩

lemma Holo.prodMk (hf : Holo f) {g : X → Z} (hg : Holo g) :
    Holo (fun x => (f x, g x)) :=
  ⟨hf.continuous.prodMk hg.continuous, fun _ _ _ hp => ⟨hf.plot hp, hg.plot hp⟩⟩

lemma HoloAt.prodMk (hf : HoloAt f x) {g : X → Z} (hg : HoloAt g x) :
    HoloAt (fun x => (f x, g x)) x := by
  filter_upwards [hf.eventually, hg.eventually] with y hfy hgy
  refine ⟨hfy.continuousAt.prodMk_nhds hgy.continuousAt, ?_⟩
  rintro _ _ _ rfl hp
  exact ⟨hfy.plot hp, hgy.plot hp⟩

/-- Antiholomorphic map. -/
structure Anti (f : X → Y) : Prop where
  continuous : Continuous f
  plot : ∀ ⦃n : ℕ⦄ ⦃p : V n → X⦄ ⦃z⦄, Plot p z →
    Plot (f ∘ p ∘ star) (star z)

end OAI.AlgebraicGeometry.Langlands.Betti
