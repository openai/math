module

public import OAI.NumberTheory.BSD.C06.Frame.Good
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.NumberTheory.BSD.AG.Widths.Add
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Metrizable.Urysohn

set_option autoImplicit false

@[expose] public section
noncomputable section
open Topology
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.C06.Frame

section
variable {s t : Scope} {σ : Type}

/-- Valid width between zero and default. -/
structure Small (s : Scope) (W : Width) : Prop where
  good : GoodWidth W
  pd : W.PD s
  le : W ≤ dflt s

/-- Quarter diagonal. -/
def quarter (s : Scope) : Width := diagW s fun _ => 1 / 4

lemma diagW_in (s : Scope) (x : Axis → ℝ) : (diagW s x).In s := .diag

lemma dflt_in (s : Scope) : (dflt s).In s := .diag

@[simp] lemma diagW_empty (x : Axis → ℝ) : diagW ∅ x = 0 := by
  simp [diagW, FMat.diag]

@[simp] lemma dflt_empty : dflt ∅ = 0 := diagW_empty _

lemma diagW_congr {x y : Axis → ℝ} (h : Set.EqOn x y s) :
    diagW s x = diagW s y :=
  Finset.sum_congr rfl (fun i hi => by dsimp only; rw [h hi])

lemma diagW_union (d : Disjoint s t) (x : Axis → ℝ) :
    diagW (s ∪ t) x = diagW s x + diagW t x :=
  Finset.sum_union d

lemma dflt_union (d : Disjoint s t) : dflt (s ∪ t) = dflt s + dflt t :=
  diagW_union d _

/-- Shorthand for renaming. -/
def renameW (s : Scope) (f : Axis → Axis) (W : Width) : Width :=
  pullW (graphW s f) W

end

/-- Width and polynomial API needed for state representation. -/
class WProp : Prop where
  small {s} : AllDiv s → Small s (dflt s)
  quarter_small {s} : AllDiv s → Small s (quarter s)
  pd_nonneg {s} {W : Width} : W.PD s → 0 ≤ W
  compact {s} : AllDiv s →
    IsCompact {P : EP.Poly | P.On s ∧ P.Nonneg 0 ∧ P (dflt s) = 1}
  secondCountable (s) : SecondCountableTopology (EP.space s)
  mono {P : EP.Poly} : P.Nonneg 0 → ∀ {U V}, RealWidth U → RealWidth V →
    0 ≤ U → U ≤ V → P U ≤ P V
  ext_le {s} : AllDiv s → ∀ {P Q : EP.Poly}, P.On s → Q.On s →
    (∀ W, Small s W → P W ≤ Q W) →
    P (quarter s) = Q (quarter s) → P = Q
  cut (s) (P : EP.Poly) (W : Width) :
    EP.cut s P W = P (W.restrict s s)
  restrict_real (s : Scope) {W : Width} : RealWidth W → RealWidth (W.restrict s s)
  restrict_nonneg (s : Scope) {W : Width} : 0 ≤ W → 0 ≤ W.restrict s s
  rename_small {s f W} : Renames s f → Small s W → Small (s.image f) (renameW s f W)
  rename_diag {s f} : Renames s f → ∀ x : Axis → ℝ,
    renameW s f (diagW s (x ∘ f)) = diagW (s.image f) x
  rename_in (s f W) : (renameW s f W).In (s.image f)
  rename_comp (s f g W) :
    renameW s (g ∘ f) W = renameW (s.image f) g (renameW s f W)
  rename_congr {s f g} : Set.EqOn f g (s : Scope) → renameW s f = renameW s g
  rename_split (f) {U V : Width} {s t} : U.In s → V.In t →
    renameW (s ∪ t) f (U + V) = renameW s f U + renameW t f V
  rename_id (s W) : renameW s id W = W.restrict s s

variable {s : Scope} {σ : Type} {W : Width}

lemma Small.supp (h : Small s W) : W.In s := h.pd.supp

lemma Small.real (h : Small s W) : RealWidth W := h.good.toRealWidth

lemma Small.nn [WProp] (h : Small s W) : 0 ≤ W := WProp.pd_nonneg h.pd

lemma Small.rename [WProp] (h : Small s W) {f} (hf : Renames s f) :
    Small (s.image f) (renameW s f W) := WProp.rename_small hf h

lemma ext_small [WProp] (ad : AllDiv s)
    {P Q : EP.Poly} (hP : P.On s) (hQ : Q.On s)
    (h : ∀ V, Small s V → P V = Q V) : P = Q :=
  WProp.ext_le ad hP hQ (fun V hv => (h V hv).le) (h _ (WProp.quarter_small ad))

lemma renameW_restrict [WProp] (s : Scope) (f : Axis → Axis) (V : Width) :
    renameW s f (V.restrict s s) = renameW s f V := by
  simpa only [Finset.image_id, WProp.rename_id, Function.comp_id]
    using (WProp.rename_comp s id f V).symm

lemma nonneg_eval {P : EP.Poly} (h : P.Nonneg 0) (hW : RealWidth W) (hn : 0 ≤ W) :
    0 ≤ P W := by simpa only [zero_add] using h hW hn

lemma nonneg_iff [WProp] {P : EP.Poly} (h : P.On s) :
    P.Nonneg 0 ↔ ∀ V, V.In s → RealWidth V → 0 ≤ V → 0 ≤ P V := by
  refine ⟨fun h' V _ => nonneg_eval h', fun h' V hr hn => ?_⟩
  rw [zero_add, ← h V]
  exact h' _ .restrict (WProp.restrict_real s hr) (WProp.restrict_nonneg s hn)

/-- Ambient vector space. -/
abbrev World (σ : Type) := Pattern σ → EP.Poly

/-- Evaluation. -/
def ev (u : Pattern σ) (W : Width) : World σ →L[ℝ] ℝ where
  toFun F := F u W
  map_add' _ _ := EP.Poly.add_apply ..
  map_smul' _ _ := EP.Poly.smul_apply ..
  cont := (EP.Poly.continuous_eval W).comp (continuous_apply u)

@[simp] lemma ev_apply (u : Pattern σ) (W : Width) (F : World σ) : ev u W F = F u W := rfl

/-- Mass of a state. -/
def mass : World σ →L[ℝ] ℝ := ev ∅ 0

/-- States form a cone. -/
structure IsState (F : World σ) : Prop where
  on (u) : (F u).On u.scope
  nonneg (u) : (F u).Nonneg 0
  rename {u : Pattern σ} {f} : Renames u.scope f → ∀ W,
    F (u.rename f) (renameW u.scope f W) = F u W
  freeze {u v : Pattern σ} : Disjoint u.scope v.scope → ∀ {W : Width}, W.In u.scope →
    F (u ∪ v) (W + dflt v.scope) = F u W

/-- Diagonal condition. -/
def Diag (F : World σ) : Prop :=
  ∀ u x, F u (diagW u.scope x) = mass F * diagVal u x

/-- Normalized states. -/
def states (σ : Type) : Set (World σ) := {F | IsState F ∧ mass F = 1}

/-- Normalized diagonal states. -/
def diagStates (σ : Type) : Set (World σ) := states σ ∩ {F | Diag F}

/-- Pure condition. -/
def Split (F : World σ) : Prop :=
  ∀ ⦃u v : Pattern σ⦄, Disjoint u.scope v.scope →
    EP.Split u.scope v.scope (F (u ∪ v)) (F u) (F v)

variable {F G : World σ}

namespace IsState

lemma value (h : IsState F) (u : Pattern σ) :
    F u (dflt u.scope) = mass F := by
  simpa only [zero_add, Pattern.empty_union, mass, ev_apply] using
    h.freeze (u := ∅) (v := u) (by simp) FMat.In.zero

lemma mass_nonneg (h : IsState F) : 0 ≤ mass F :=
  nonneg_eval (h.nonneg ∅) RealWidth.zero le_rfl

lemma value_le [WProp] (h : IsState F) {u : Pattern σ} (hW : Small u.scope W) :
    F u W ≤ mass F := by
  rw [← h.value u]
  exact WProp.mono (h.nonneg u) hW.real (WProp.small u.allDiv).real hW.nn hW.le

lemma zero : IsState (0 : World σ) where
  on _ _ := by simp
  nonneg _ _ _ _ := by simp
  rename _ _ := by simp
  freeze _ _ := by simp

lemma eq_zero [WProp] (h : IsState F) (hm : mass F = 0) : F = 0 :=
  funext fun u =>
    ext_small u.allDiv (h.on u) (zero.on u) fun W hW => by
      rw [Pi.zero_apply, EP.Poly.zero_apply]
      exact le_antisymm ((h.value_le hW).trans_eq hm) (nonneg_eval (h.nonneg u) hW.real hW.nn)

lemma add (h : IsState F) (k : IsState G) : IsState (F + G) where
  on u W := by simp only [Pi.add_apply, EP.Poly.add_apply, h.on u W, k.on u W]
  nonneg u W r n := by
    rw [Pi.add_apply, EP.Poly.add_apply]
    exact add_nonneg (h.nonneg u r n) (k.nonneg u r n)
  rename r W := by simp only [Pi.add_apply, EP.Poly.add_apply, h.rename r W, k.rename r W]
  freeze d _ i := by simp only [Pi.add_apply, EP.Poly.add_apply, h.freeze d i, k.freeze d i]

lemma smul (h : IsState F) {c : ℝ} (hc : 0 ≤ c) : IsState (c • F) where
  on u W := by simp only [Pi.smul_apply, EP.Poly.smul_apply, h.on u W]
  nonneg u W r n := by
    rw [Pi.smul_apply, EP.Poly.smul_apply]
    exact mul_nonneg hc (h.nonneg u r n)
  rename r W := by simp only [Pi.smul_apply, EP.Poly.smul_apply, h.rename r W]
  freeze d _ i := by simp only [Pi.smul_apply, EP.Poly.smul_apply, h.freeze d i]

lemma sub (h : IsState F) (k : IsState G)
    (le : ∀ u W, RealWidth W → 0 ≤ W → G u W ≤ F u W) : IsState (F - G) where
  on u W := by simp only [Pi.sub_apply, EP.Poly.sub_apply, h.on u W, k.on u W]
  nonneg u W r n := by
    rw [Pi.sub_apply, EP.Poly.sub_apply, zero_add]
    exact sub_nonneg.mpr (le u W r n)
  rename r W := by simp only [Pi.sub_apply, EP.Poly.sub_apply, h.rename r W, k.rename r W]
  freeze d _ i := by simp only [Pi.sub_apply, EP.Poly.sub_apply, h.freeze d i, k.freeze d i]

lemma normalize (h : IsState F) (hm : mass F ≠ 0) :
    (mass F)⁻¹ • F ∈ states σ := by
  refine ⟨h.smul (inv_nonneg.mpr h.mass_nonneg), ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hm]

end IsState

lemma Diag.add (h : Diag F) (k : Diag G) : Diag (F + G) := by
  intro u x
  rw [Pi.add_apply, EP.Poly.add_apply, h u, k u, map_add, add_mul]

lemma Diag.smul (h : Diag F) (c : ℝ) : Diag (c • F) := by
  intro u x
  rw [Pi.smul_apply, EP.Poly.smul_apply, h u, map_smul, smul_eq_mul, mul_assoc]

lemma convex_states (σ : Type) : Convex ℝ (states σ) := by
  rintro F ⟨h, hm⟩ G ⟨k, km⟩ a b ha hb hab
  refine ⟨(h.smul ha).add (k.smul hb), ?_⟩
  simp [hm, km, hab]

lemma convex_diagStates (σ : Type) : Convex ℝ (diagStates σ) :=
  (convex_states σ).inter (fun _ h _ k a b _ _ _ => (Diag.smul h a).add (Diag.smul k b))

open Filter

lemma isClosed_isState (σ : Type) : IsClosed {F : World σ | IsState F} := by
  rw [isClosed_iff_forall_filter]
  intro F l hl he ht
  have cv (u W) : Tendsto (fun G : World σ => G u W) l (𝓝 (F u W)) :=
    ((ev u W).continuous.tendsto F).mono_left ht
  have h : ∀ᶠ G in l, IsState G := le_principal_iff.mp he
  constructor
  · intro u W
    exact tendsto_nhds_unique_of_eventuallyEq (cv ..) (cv ..)
      (h.mono fun _ k => k.on u W)
  · intro u W hr hn
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (cv ..)
      (h.mono fun _ k => k.nonneg u hr hn)
  · intro u f r W
    exact tendsto_nhds_unique_of_eventuallyEq (cv ..) (cv ..)
      (h.mono fun _ k => k.rename r W)
  · intro u v d W i
    exact tendsto_nhds_unique_of_eventuallyEq (cv ..) (cv ..)
      (h.mono fun _ k => k.freeze d i)

lemma isClosed_diag (σ : Type) : IsClosed {F : World σ | Diag F} := by
  simp only [Diag, Set.ofPred_forall]
  exact isClosed_iInter fun u => isClosed_iInter fun x =>
    isClosed_eq (ev u (diagW u.scope x)).continuous (mass.continuous.mul continuous_const)

lemma isClosed_split (σ : Type) : IsClosed {F : World σ | Split F} := by
  simp only [Split, EP.Split, Set.ofPred_forall]
  repeat' apply isClosed_iInter; intro
  exact isClosed_eq (ev _ _).continuous ((ev _ _).continuous.mul (ev _ _).continuous)

lemma isClosed_states (σ : Type) : IsClosed (states σ) :=
  (isClosed_isState σ).inter (isClosed_eq mass.continuous continuous_const)

lemma isClosed_diagStates (σ : Type) : IsClosed (diagStates σ) :=
  (isClosed_states σ).inter (isClosed_diag σ)

lemma compact_states [WProp] (σ : Type) : IsCompact (states σ) :=
  (isCompact_pi_infinite fun u : Pattern σ => WProp.compact u.allDiv).of_isClosed_subset
    (isClosed_states σ) (fun _ h u => ⟨h.1.on u, h.1.nonneg u, (h.1.value u).trans h.2⟩)

lemma compact_diagStates [WProp] (σ : Type) : IsCompact (diagStates σ) :=
  (compact_states σ).inter_right (isClosed_diag σ)

namespace Good

lemma isState (g : Good σ) : IsState g.poly where
  on := g.on
  nonneg := g.nonneg
  rename := g.rename
  freeze {u v} d _ i := by rw [g.split d i (dflt_in _), g.normalized, mul_one]

lemma mass_eq (g : Good σ) : mass g.poly = 1 := by
  rw [← g.isState.value ∅, g.normalized]

lemma range_poly (σ : Type) :
    Set.range (poly (σ := σ)) = diagStates σ ∩ {F | Split F} := by
  ext F
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨⟨⟨g.isState, g.mass_eq⟩, ?_⟩, fun _ _ d => g.split d⟩
    intro u x
    rw [g.diag, g.mass_eq, one_mul]
  · rintro ⟨⟨⟨h, hm⟩, hd⟩, hs⟩
    refine ⟨⟨F, h.on, h.nonneg, h.rename, fun d => hs d, ?_⟩, rfl⟩
    intro u x
    rw [hd u x, hm, one_mul]

variable [WProp]

lemma value_le (g : Good σ) {u : Pattern σ} (h : Small u.scope W) :
    g.poly u W ≤ 1 := (g.isState.value_le h).trans_eq g.mass_eq

/-- Small evaluations separate in either direction, away from
any prescribed finite set if desired. -/
lemma exists_lt {g g' : Good σ} (hne : g ≠ g') (s : Scope) :
    ∃ u W, Disjoint u.scope s ∧ Small u.scope W ∧ g.poly u W < g'.poly u W := by
  by_contra! h
  apply hne
  symm
  refine ext fun u => WProp.ext_le u.allDiv (g'.on u) (g.on u) (fun W hW => ?_) ?_
  · obtain ⟨f, hf, d⟩ := exists_fresh_rename u.scope s
    rw [← g'.rename hf, ← g.rename hf]
    exact h _ _ (by rwa [Pattern.scope_rename hf])
      (by rw [Pattern.scope_rename hf]; exact hW.rename hf)
  · rw [quarter, g.diag, g'.diag]

private lemma compact (σ : Type) : CompactSpace (Good σ) := by
  rw [← isCompact_univ_iff, isEmbedding_poly.isCompact_iff, Set.image_univ, range_poly]
  exact (compact_diagStates σ).inter_right (isClosed_split σ)

end Good

attribute [local instance] WProp.secondCountable

lemma goodCompact [WProp] : GoodCompact where
  compact := Good.compact
  metrizable σ _ := by
    let r := Pattern.representative (σ := σ)
    let a (g : Good σ) (l) : EP.space (r l).scope := ⟨g.poly (r l), g.on _⟩
    have ha : Continuous a := continuous_pi fun l => (Good.continuous_poly _).subtype_mk _
    have := Good.compact σ
    refine (ha.isClosedEmbedding ?_).isEmbedding.metrizableSpace
    intro g g' e
    refine Good.ext fun u => EP.Poly.ext fun W => ?_
    obtain ⟨l, f, hf, he⟩ := u.exists_rename_representative
    have hh : g.poly (r l) = g'.poly (r l) := congrArg Subtype.val (congrFun e l)
    rw [← g.rename hf, ← g'.rename hf, show u.rename f = r l from he, hh]

end OAI.NumberTheory.BSD.C06.Frame

/-!
## Extreme states are pure; diagonal states are a face

We analyze the state cone by Krein–Milman. The first key fact is
that extreme points of normalized states are multiplicative at split
widths. Indeed we can condition on an appended pattern at small width;
the resulting (unnormalized) state is dominated by
the original and thus an exact multiple.

Checking on these pure states we obtain linear variance inequalities
on the cone. They are saturated on the prescribed diagonal subcone.
In particular this subcone is a face. Hence normalized diagonal
states are the closed convex hull of good states.
-/

namespace OAI.NumberTheory.BSD.C06.Frame

variable {σ : Type} {s : Scope} {f g k : Axis → Axis}

lemma renames_factor (hf : Renames s f) (hg : Renames s g) :
    ∃ k, Renames (s.image f) k ∧ Set.EqOn (k ∘ f) g s := by
  let l := Function.invFunOn f s
  have h : Set.EqOn (l ∘ f) id s := fun _ hi => hf.inj.leftInvOn_invFunOn hi
  have hh : (s.image f).image l = s := by
    rw [Finset.image_image, Finset.image_congr h, Finset.image_id]
  exact ⟨g ∘ l, Renames.comp (by rwa [hh]) hf.inv, fun _ hi => congrArg g (h hi)⟩

variable [WProp] {F G : World σ} {u v : Pattern σ} {U V : Width}

lemma cut_on (s : Scope) (P : EP.Poly) : (EP.cut s P).On s := by
  intro W
  rw [WProp.cut, WProp.cut, FMat.In.restrict.restrict_eq]

lemma IsState.rename_split (h : IsState F) (d : Disjoint u.scope v.scope)
    (hf : Renames u.scope f) (hg : Renames v.scope g)
    (d' : Disjoint (u.scope.image f) (v.scope.image g))
    (hU : U.In u.scope) (hV : V.In v.scope) :
    F (u.rename f ∪ v.rename g) (renameW u.scope f U + renameW v.scope g V) =
      F (u ∪ v) (U + V) := by
  obtain ⟨k, hk, hu, hv⟩ := Renames.amalgamate d hf hg d'
  have r := h.rename (u := u ∪ v) (f := k) (by rwa [Pattern.scope_union d]) (U + V)
  rw [Pattern.rename_union d hk, Pattern.scope_union d, WProp.rename_split k hU hV,
    Pattern.rename_congr hu, Pattern.rename_congr hv,
    WProp.rename_congr hu, WProp.rename_congr hv] at r
  exact r

namespace Append

/-- Compare split values at two placements of v disjoint from u,
also allowing renaming u. -/
lemma compare (h : IsState F)
    (hf : Renames v.scope f) (d : Disjoint (v.scope.image f) u.scope)
    (hk : Renames u.scope k)
    (hg : Renames v.scope g) (e : Disjoint (v.scope.image g) (u.scope.image k))
    (V : Width) (hU : U.In u.scope) :
    F (u.rename k ∪ v.rename g) (renameW u.scope k U + renameW v.scope g V) =
      F (u ∪ v.rename f) (U + renameW v.scope f V) := by
  obtain ⟨l, hl, he⟩ := renames_factor hf hg
  have dv : Disjoint u.scope (v.rename f).scope := by rwa [Pattern.scope_rename hf, disjoint_comm]
  have hl' : Renames (v.rename f).scope l := by rwa [Pattern.scope_rename hf]
  have el : Disjoint (u.scope.image k) ((v.rename f).scope.image l) := by
    rw [Pattern.scope_rename hf, Finset.image_image, Finset.image_congr he]
    exact e.symm
  have hin : (renameW v.scope f V).In (v.rename f).scope := by
    rw [Pattern.scope_rename hf]
    exact WProp.rename_in ..
  have r := h.rename_split dv hk hl' el hU hin
  rw [Pattern.scope_rename hf, ← Pattern.rename_comp hf hl, ← WProp.rename_comp,
    Pattern.rename_congr he, WProp.rename_congr he] at r
  exact r

structure Appends (F G : World σ) (v : Pattern σ) (V : Width) : Prop where
  on (u : Pattern σ) : (G u).On u.scope
  eval {u : Pattern σ} {f : Axis → Axis} : Renames v.scope f →
    Disjoint (v.scope.image f) u.scope → ∀ {U : Width}, U.In u.scope →
    G u U = F (u ∪ v.rename f) (U + renameW v.scope f V)

lemma exists_append (h : IsState F) (v : Pattern σ) (V : Width) :
    ∃ G, Appends F G v V := by
  choose f hf df using fun u : Pattern σ => exists_fresh_rename v.scope u.scope
  let G (u : Pattern σ) := EP.cut u.scope
    (EP.shift (renameW v.scope (f u) V) • F (u ∪ v.rename (f u)))
  refine ⟨G, fun u => cut_on _ _, ?_⟩
  intro u g hg d U hU
  dsimp only [G]
  rw [WProp.cut, EP.shift_apply, hU.restrict_eq, add_comm]
  simpa only [Pattern.rename_id, WProp.rename_id, hU.restrict_eq] using
    (compare h hg d (.id _) (hf u) (by rw [Finset.image_id]; exact df u) V hU)

lemma Appends.eval_self (a : Appends F G v V)
    (hV : V.In v.scope) (d : Disjoint u.scope v.scope) (hU : U.In u.scope) :
    G u U = F (u ∪ v) (U + V) := by
  simpa only [Pattern.rename_id, WProp.rename_id, hV.restrict_eq] using
    a.eval (.id _) (by rw [Finset.image_id]; exact d.symm) hU

lemma Appends.mass_eq (a : Appends F G v V) (hV : V.In v.scope) :
    mass G = F v V := by
  simpa only [Pattern.empty_union, zero_add, mass, ev_apply] using
    a.eval_self hV (u := ∅) (by simp) FMat.In.zero

lemma Appends.rename (a : Appends F G v V) (h : IsState F) (hk : Renames u.scope k)
    (W : Width) : G (u.rename k) (renameW u.scope k W) = G u W := by
  obtain ⟨f, hf, d⟩ := exists_fresh_rename v.scope u.scope
  obtain ⟨g, hg, e⟩ := exists_fresh_rename v.scope (u.rename k).scope
  have i : (renameW u.scope k W).In (u.rename k).scope := by
    rw [Pattern.scope_rename hk]
    exact WProp.rename_in ..
  rw [a.eval hg e i, ← a.on u W, a.eval hf d .restrict,
    ← renameW_restrict u.scope k W]
  exact compare h hf d hk hg (by rwa [← Pattern.scope_rename hk]) V .restrict

lemma Appends.freeze (a : Appends F G v V) (h : IsState F)
    {w : Pattern σ} (d : Disjoint u.scope w.scope) (hU : U.In u.scope) :
    G (u ∪ w) (U + dflt w.scope) = G u U := by
  obtain ⟨f, hf, e⟩ := exists_fresh_rename v.scope (u ∪ w).scope
  have eu := e.mono_right (Pattern.scope_mono (Pattern.le_union_left d))
  have ew := e.mono_right (Pattern.scope_mono (Pattern.le_union_right d))
  have hi : (U + dflt w.scope).In (u ∪ w).scope := by
    rw [Pattern.scope_union d]
    exact (hU.mono Finset.subset_union_left).add ((dflt_in _).mono Finset.subset_union_right)
  rw [a.eval hf e hi, a.eval hf eu hU]
  rw [← Pattern.scope_rename hf] at eu ew
  rw [Pattern.union_assoc d eu.symm ew.symm, Pattern.union_comm w,
    ← Pattern.union_assoc eu.symm d ew, add_right_comm U]
  refine h.freeze (Pattern.disjoint_union_left d ew) ?_
  rw [Pattern.scope_union eu.symm, Pattern.scope_rename hf]
  exact (hU.mono Finset.subset_union_left).add
    ((WProp.rename_in ..).mono Finset.subset_union_right)

lemma Appends.bounds (a : Appends F G v V) (h : IsState F) (hV : Small v.scope V)
    (u : Pattern σ) (W : Width) (hr : RealWidth W) (hn : 0 ≤ W) :
    0 ≤ G u W ∧ G u W ≤ F u W := by
  obtain ⟨f, hf, d⟩ := exists_fresh_rename v.scope u.scope
  have hs : Small (v.rename f).scope (renameW v.scope f V) := by
    rw [Pattern.scope_rename hf]
    exact hV.rename hf
  have rr := WProp.restrict_real u.scope hr
  have r := rr.add hs.real
  have n := add_nonneg (WProp.restrict_nonneg u.scope hn) hs.nn
  rw [← a.on u W, a.eval hf d .restrict]
  rw [← Pattern.scope_rename hf] at d
  rw [← h.on u W, ← h.freeze d.symm .restrict]
  exact ⟨nonneg_eval (h.nonneg _) r n, WProp.mono (h.nonneg _) r
    (rr.add (WProp.small (v.rename f).allDiv).real) n (add_le_add_right hs.le _)⟩

lemma Appends.isState (a : Appends F G v V) (h : IsState F) (hV : Small v.scope V) :
    IsState G where
  on := a.on
  rename := a.rename h
  freeze d _ i := a.freeze h d i
  nonneg u W hr hn := by rw [zero_add]; exact (a.bounds h hV u W hr hn).1

lemma Appends.sub (a : Appends F G v V) (h : IsState F) (hV : Small v.scope V) :
    IsState (F - G) :=
  h.sub (a.isState h hV) (fun u W hr hn => (a.bounds h hV u W hr hn).2)

end Append

lemma rigid (he : F ∈ (states σ).extremePoints ℝ)
    (h : IsState G) (k : IsState (F - G)) :
    G = mass G • F := by
  obtain ⟨⟨_, hm⟩, hex⟩ := mem_extremePoints.mp he
  rcases h.mass_nonneg.eq_or_lt with hz | hg
  · rw [← hz, zero_smul]; exact h.eq_zero hz.symm
  rcases k.mass_nonneg.eq_or_lt with hz | hk
  · have heq := sub_eq_zero.mp (k.eq_zero hz.symm)
    rw [← heq, hm, one_smul]
  have h₁ := smul_inv_smul₀ hg.ne' G
  have h₂ := smul_inv_smul₀ hk.ne' (F - G)
  have hs : mass G + mass (F - G) = 1 := by rw [← map_add, add_sub_cancel, hm]
  obtain ⟨e, _⟩ := hex _ (h.normalize hg.ne') _ (k.normalize hk.ne')
    ⟨_, _, hg, hk, hs, by rw [h₁, h₂, add_sub_cancel]⟩
  rw [e] at h₁
  exact h₁.symm

lemma pure_small (he : F ∈ (states σ).extremePoints ℝ)
    (d : Disjoint u.scope v.scope) (hU : U.In u.scope) (hV : Small v.scope V) :
    F (u ∪ v) (U + V) = F u U * F v V := by
  have h := (mem_extremePoints.mp he).1.1
  obtain ⟨G, a⟩ := Append.exists_append h v V
  rw [← a.eval_self hV.supp d hU, rigid he (a.isState h hV) (a.sub h hV),
    a.mass_eq hV.supp, Pi.smul_apply, EP.Poly.smul_apply, mul_comm]

theorem extreme_split (he : F ∈ (states σ).extremePoints ℝ) : Split F := by
  have h := (mem_extremePoints.mp he).1.1
  intro u v d U V hU hV
  have e : EP.cut v.scope (EP.shift U • F (u ∪ v)) = F u U • F v := by
    refine ext_small v.allDiv (cut_on _ _) ?_ (fun X hX => ?_)
    · intro X; rw [EP.Poly.smul_apply, EP.Poly.smul_apply, h.on v X]
    rw [WProp.cut, hX.supp.restrict_eq, EP.shift_apply, EP.Poly.smul_apply]
    exact pure_small he d hU hX
  have ee := congrArg (fun P : EP.Poly => P V) e
  simpa only [WProp.cut, hV.restrict_eq, EP.shift_apply, EP.Poly.smul_apply] using ee

omit [WProp] in
private theorem locallyConvex_poly : LocallyConvexSpace ℝ EP.Poly := by
  let l : EP.Poly →ₗ[ℝ] (Width → ℝ) := LinearMap.pi EP.Poly.eval
  have he : IsEmbedding l := by
    have e : (l : EP.Poly → Width → ℝ) = EP.Poly.toFun :=
      funext fun _ => funext fun _ => EP.Poly.eval_apply ..
    rw [e]
    exact EP.Poly.isEmbedding
  rw [he.eq_induced]
  exact .induced l

attribute [local instance] locallyConvex_poly

lemma nonneg_of_extreme (h : IsState F) (L : World σ →L[ℝ] ℝ)
    (hn : ∀ G ∈ (states σ).extremePoints ℝ, 0 ≤ L G) : 0 ≤ L F := by
  by_cases hm : mass F = 0
  · rw [h.eq_zero hm, map_zero]
  have all : states σ ⊆ {G | 0 ≤ L G} := by
    rw [← closure_convexHull_extremePoints (compact_states σ) (convex_states σ),
      ← closedConvexHull_eq_closure_convexHull]
    exact closedConvexHull_min (fun G hg => hn G hg)
      (convex_halfSpace_ge L.toLinearMap.isLinear 0) (isClosed_le continuous_const L.continuous)
  calc
    0 ≤ mass F * L ((mass F)⁻¹ • F) := mul_nonneg h.mass_nonneg (all (h.normalize hm))
    _ = L F := by rw [← smul_eq_mul, ← map_smul, smul_inv_smul₀ hm]

/-- The second moment is evaluated on a disjoint duplicate. -/
lemma secondMoment (u : Pattern σ) (x : Axis → ℝ) :
    ∃ M : World σ →L[ℝ] ℝ,
      (∀ F ∈ (states σ).extremePoints ℝ, M F = (F u (diagW u.scope x)) ^ 2) ∧
      (∀ F, Diag F → M F = mass F * (diagVal u x) ^ 2) := by
  obtain ⟨f, hf, d⟩ := exists_fresh_rename u.scope u.scope
  have e : Disjoint u.scope (u.rename f).scope := by rwa [Pattern.scope_rename hf, disjoint_comm]
  let y := (u.scope : Set Axis).piecewise x (x ∘ Function.invFunOn f u.scope)
  have eq : Set.EqOn y x u.scope := fun _ hi => Set.piecewise_eq_of_mem _ _ _ hi
  have eq' : Set.EqOn (y ∘ f) x u.scope := by
    intro i hi
    have hn : f i ∉ (u.scope : Set Axis) :=
      Finset.disjoint_left.mp d (Finset.mem_image_of_mem f hi)
    dsimp only [y, Function.comp_apply]
    rw [Set.piecewise_eq_of_notMem _ _ _ hn, Function.comp_apply, hf.inj.leftInvOn_invFunOn hi]
  let w := u ∪ u.rename f
  refine ⟨ev w (diagW w.scope y), ?_, ?_⟩
  · intro F he
    have h := (mem_extremePoints.mp he).1.1
    dsimp only [w]
    rw [ev_apply, Pattern.scope_union e, diagW_union e,
      extreme_split he e (diagW_in ..) (diagW_in ..), Pattern.scope_rename hf,
      ← WProp.rename_diag hf y, h.rename hf, diagW_congr eq, diagW_congr eq', pow_two]
  · intro F hd
    dsimp only [w]
    rw [ev_apply, hd, diagVal_union e, diagVal_rename hf,
      diagVal_congr u eq, diagVal_congr u eq', pow_two]

omit [WProp] in
private lemma variance_zero {m b c t : ℝ}
    (h : ∀ x, 0 ≤ c - 2 * x * b + x ^ 2 * m) (e : c - 2 * t * b + t ^ 2 * m = 0) :
    b = m * t := by
  have hd : discrim m (-2 * b) c ≤ 0 :=
    discrim_le_zero fun x => by linarith only [h x]
  unfold discrim at hd
  have : (b - m * t) ^ 2 ≤ 0 := by nlinarith [congrArg (m * ·) e]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _)))

theorem Diag.face (h : IsState F) (k : IsState G) (hd : Diag (F + G)) : Diag F := by
  intro u x
  obtain ⟨M, he, hm⟩ := secondMoment u x
  let L (t : ℝ) : World σ →L[ℝ] ℝ := M - (2 * t) • ev u (diagW u.scope x) + t ^ 2 • mass
  have eval (t : ℝ) (H) : L t H =
      M H - 2 * t * H u (diagW u.scope x) + t ^ 2 * mass H := rfl
  have nn (t : ℝ) {H} (hh : IsState H) : 0 ≤ L t H := by
    refine nonneg_of_extreme hh _ (fun K hk => ?_)
    rw [eval, he K hk, (mem_extremePoints.mp hk).1.2]
    nlinarith [sq_nonneg (K u (diagW u.scope x) - t)]
  have hz : L (diagVal u x) (F + G) = 0 := by
    rw [eval, hm _ hd, hd u x]
    ring
  rw [map_add] at hz
  refine variance_zero (c := M F) (fun t => nn t h) ?_
  exact ((add_eq_zero_iff_of_nonneg (nn _ h) (nn _ k)).mp hz).1

lemma isExtreme_diagStates (σ : Type) : IsExtreme ℝ (states σ) (diagStates σ) := by
  refine ⟨Set.inter_subset_left, ?_⟩
  rintro F h G k _ hd ⟨a, b, ha, hb, _, rfl⟩
  refine ⟨h, ?_⟩
  have hd' := Diag.face (h.1.smul ha.le) (k.1.smul hb.le) hd.2
  change Diag F
  simpa only [inv_smul_smul₀ ha.ne'] using hd'.smul a⁻¹

theorem hull_good (σ : Type) :
    closedConvexHull ℝ (Set.range (Good.poly (σ := σ))) = diagStates σ := by
  rw [Good.range_poly]
  apply Set.Subset.antisymm
  · exact closedConvexHull_min Set.inter_subset_left (convex_diagStates σ)
      (isClosed_diagStates σ)
  · have eq : closedConvexHull ℝ ((diagStates σ).extremePoints ℝ) = diagStates σ := by
      rw [closedConvexHull_eq_closure_convexHull]
      exact closure_convexHull_extremePoints (compact_diagStates σ) (convex_diagStates σ)
    refine eq.symm.subset.trans ((closedConvexHull ℝ).monotone (fun F he => ?_))
    exact ⟨(mem_extremePoints.mp he).1,
      extreme_split ((isExtreme_diagStates σ).extremePoints_subset_extremePoints he)⟩

end OAI.NumberTheory.BSD.C06.Frame

/-! ## Representing measure -/

namespace OAI.NumberTheory.BSD.C06.Frame

open MeasureTheory
open scoped NNReal

variable {σ : Type} {F G : World σ} {μ ν : Measure (Good σ)}

/-- Representing law. We also assume separately the law is finite. -/
def Represents (F : World σ) (μ : Measure (Good σ)) : Prop :=
  ∀ L : World σ →L[ℝ] ℝ, L F = ∫ g, L g.poly ∂μ

namespace Represents

lemma eval (h : Represents F μ) (u : Pattern σ) (V : Width) :
    F u V = ∫ g, g.poly u V ∂μ :=
  h (ev u V)

lemma linear (h : Represents F μ) (u : Pattern σ) (L : EP.Poly →L[ℝ] ℝ) :
    L (F u) = ∫ g, L (g.poly u) ∂μ :=
  h (L.comp (ContinuousLinearMap.proj u))

lemma mass_eq (h : Represents F μ) : mass F = μ.real Set.univ := by
  simpa only [Good.mass_eq, integral_const, smul_eq_mul, mul_one] using h mass

lemma prob_iff [IsFiniteMeasure μ] (h : Represents F μ) :
    IsProbabilityMeasure μ ↔ mass F = 1 := by
  rw [h.mass_eq, Measure.real_def]
  constructor
  · intro hm; simp
  · intro hm
    constructor
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), hm, ENNReal.ofReal_one]

lemma dirac (g : Good σ) : Represents g.poly (Measure.dirac g) :=
  fun _ => by rw [integral_dirac]

lemma zero : Represents (0 : World σ) 0 :=
  fun L => by rw [map_zero, integral_zero_measure]

lemma smul (h : Represents F μ) (c : ℝ≥0) :
    Represents ((c : ℝ) • F) (c • μ) := by
  intro L
  rw [map_smul, h L, integral_smul_nnreal_measure]
  rfl

variable [GoodCompact]

lemma integrable (μ : Measure (Good σ)) [IsFiniteMeasure μ] (L : World σ →L[ℝ] ℝ) :
    Integrable (fun g => L g.poly) μ :=
  (L.continuous.comp Good.isEmbedding_poly.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma add [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Represents F μ) (k : Represents G ν) : Represents (F + G) (μ + ν) := by
  intro L
  rw [map_add, h L, k L, integral_add_measure (integrable μ L) (integrable ν L)]

private lemma convex (σ : Type) :
    Convex ℝ {F : World σ | ∃ μ : ProbabilityMeasure (Good σ), Represents F μ} := by
  rintro F ⟨μ, h⟩ G ⟨ν, k⟩ a b ha hb hab
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  let ρ := a' • (μ : Measure (Good σ)) + b' • (ν : Measure (Good σ))
  have hr : Represents (a • F + b • G) ρ := (h.smul a').add (k.smul b')
  refine ⟨⟨ρ, hr.prob_iff.mpr ?_⟩, hr⟩
  simp [h.prob_iff.mp inferInstance, k.prob_iff.mp inferInstance, hab]

private lemma closed (σ : Type) :
    IsClosed {F : World σ | ∃ μ : ProbabilityMeasure (Good σ), Represents F μ} := by
  let S := {p : World σ × ProbabilityMeasure (Good σ) | Represents p.1 p.2}
  have e : Prod.fst '' S = {F : World σ | ∃ μ : ProbabilityMeasure (Good σ), Represents F μ} := by
    ext F
    exact ⟨by rintro ⟨p, h, rfl⟩; exact ⟨p.2, h⟩, by rintro ⟨μ, h⟩; exact ⟨(F, μ), h, rfl⟩⟩
  rw [← e]
  apply isClosedMap_fst_of_compactSpace
  simp only [S, Represents, Set.ofPred_forall]
  refine isClosed_iInter fun L => isClosed_eq (L.continuous.comp continuous_fst) ?_
  let f : C(Good σ, ℝ) := ⟨_, L.continuous.comp Good.isEmbedding_poly.continuous⟩
  exact (ProbabilityMeasure.continuous_integral_continuousMap f).comp continuous_snd

end Represents

variable [WProp]

theorem exists_law (h : IsState F) (hd : Diag F) :
    ∃ μ, IsFiniteMeasure μ ∧ Represents F μ := by
  have := goodCompact
  by_cases hm : mass F = 0
  · rw [h.eq_zero hm]
    exact ⟨0, inferInstance, Represents.zero⟩
  have hs : diagStates σ ⊆ {H | ∃ μ : ProbabilityMeasure (Good σ), Represents H μ} := by
    rw [← hull_good]
    refine closedConvexHull_min ?_ (Represents.convex σ) (Represents.closed σ)
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨Measure.dirac g, inferInstance⟩, Represents.dirac g⟩
  obtain ⟨μ, hr⟩ := hs ⟨h.normalize hm, hd.smul _⟩
  let m : ℝ≥0 := ⟨mass F, h.mass_nonneg⟩
  refine ⟨m • (μ : Measure (Good σ)), inferInstance, ?_⟩
  have hr' : Represents (mass F • (mass F)⁻¹ • F) _ := hr.smul m
  rwa [smul_inv_smul₀ hm] at hr'

end OAI.NumberTheory.BSD.C06.Frame
