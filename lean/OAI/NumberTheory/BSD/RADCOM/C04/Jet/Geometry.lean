module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Basic
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Measure
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Rules

/-!
# Page geometry laws
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set Tape First OAI.NumberTheory.HeckeWeil.AR

variable {T : First} {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Page

variable (p : Page T E ι)

/-- Geometry laws on a page (first component). Boxes assumed usable. -/
structure Geometry : Prop where
  valid : p.Valid

  /-- Raster interface: event is given by `paint` with valid portraits. -/
  portrait {P : ι → E.Point KB} {U} (hP : ∀ i, P i ∈ E.rational T.K)
      (hU : IsLowerSet U) (h : ℝ) :
    Portrait T.K h (p.rows P U)

  /-- Exact internal rank. -/
  rows_ratio (P) {U} (hU : IsLowerSet U) (u) :
    (p.rows P U u).ratio = p.dim.ratio * (axes p.span).real (Prod.mk u ⁻¹' U)

  /-- Ignoring axes irrelevant to an event. -/
  event_congr (w B) {C} {P Q : Labels T E ι} {U I}
      (h : ReadsOnly U I) (he : ∀ g ∈ C, EqOn (P g) (Q g) I) :
    p.event w B C P U = p.event w B C Q U

  len_event {w : ℝ} {B : Box} (hw : B.mass ≤ w) (C) {P U}
      (hP : Named T P) (hU : IsLowerSet U) :
    len (p.event w B C P U) = p.scale C * B.ell * (fiber B.h p.span).real U

  len_packet {w : ℝ} {B : Box} (hw : B.mass ≤ w) (C) :
    len (p.packet w B C) = p.scale C * B.mass

  event_empty {w : ℝ} {B : Box} (hw : B.mass ≤ w) (C P) : p.event w B C P ∅ = ⊥

  event_univ {w : ℝ} {B : Box} (hw : B.mass ≤ w) (C P) :
    p.event w B C P univ = p.packet w B C

  event_union {w : ℝ} {B : Box} (hw : B.mass ≤ w) (C) {P U V}
      (hP : Named T P) (hU : IsLowerSet U) (hV : IsLowerSet V) :
    p.event w B C P (U ∪ V) = p.event w B C P U ⊔ p.event w B C P V

  event_inter {w : ℝ} {B : Box} (hw : B.mass ≤ w) (C) {P U V}
      (hP : Named T P) (hU : IsLowerSet U) (hV : IsLowerSet V) :
    p.event w B C P (U ∩ V) = p.event w B C P U ⊓ p.event w B C P V

  event_restrict {w : ℝ} {B : Box} (hw : B.mass ≤ w) {A} (hA : A ≤ B)
      {C D} (hD : D ⊆ C) {P U} (hP : Named T P) (hU : IsLowerSet U) :
    p.event w B C P U ⊓ p.packet w A D = p.event w A D P U

  event_subdivide {w : ℝ} {B : Box} (hw : B.mass ≤ w)
      {κ : Type} [Finite κ] {f : κ → Band} (hf : B.band.Subdivision f) (C)
      {P U} (hP : Named T P) (hU : IsLowerSet U) :
    (⨆ j, p.event w (B.withBand (f j)) C P U) = p.event w B C P U

  complemented_event {w : ℝ} {B : Box} (hw : B.mass ≤ w) (C)
      {P U} (hP : Named T P) (hU : IsLowerSet U) :
    IsComplemented (p.event w B C P U)

  cut_simplex {w : ℝ} {B : Box} (hw : B.mass ≤ w) (C)
      {P b} (hP : Named T P) (hb : 0 ≤ b) {t : ℝ} (ht : 0 < t) :
    cut (p.simplex w B C P b) t = p.level w B C P b (B.h - t)

  /-- Unary independence, including color-dependent labels. -/
  front_free {w : ℝ} {B : Box} (hw : B.mass ≤ w) (C i)
      {κ : Type} [Fintype κ] (P : κ → T.Color → E.Point KB)
      (hP : ∀ j g, P j g ∈ E.rational T.K)
      (inj : ∀ g ∈ C, Function.Injective (fun j => P j g))
      (d : κ → ℝ) (hd : 0 ≤ d) (sum : ∑ j, d j ≤ p.span i) :
    len (⨆ j, p.front w B C i (P j) (d j)) = ∑ j, len (p.front w B C i (P j) (d j))

  /-- Sweeping age. -/
  level_sweep {w : ℝ} {B : Box} (hw : B.mass ≤ w) (C)
      {P b} (hP : Named T P) (hb : 0 ≤ b) (t : ℝ) :
    p.level w B C P b t =
      ⨆ u ∈ Ioc 0 B.h, p.pureCut w (B.band.box u) C P b (t-u)

/-- What is represented by a common age chart for two label choices.
All downset events can be read for the first choice on any subbox.
On axes where the second choice gives a distinct point, its unary prefixes
are read as suffixes. -/
structure ChartSpec (w : ℝ) (B : Box) (C : Set T.Color) (P Q : Labels T E ι)
    (D : EventChart (p.L w) (Age.law B p.span)) : Prop where
  lo : D.lo = ⊥
  scale : D.scale = p.scale C
  event {A} (hA : A ≤ B) {U} (hU : IsLowerSet U) :
    D.Has (Age.rectangle A p.span ∩ (Prod.snd ⁻¹' U)) (p.event w A C P U)
  rear {i} (hne : ∀ g ∈ C, Q g i ≠ P g i) {d} (hd : d ∈ Icc 0 (p.span i)) :
    D.Has {r | p.span i - d < r.y i} (p.front w B C i (fun g => Q g i) d)

/-- Existence of age charts. -/
def HasCharts : Prop :=
  ∀ {w : ℝ} {B : Box}, B.mass ≤ w → ∀ (C : Set T.Color) {P Q : Labels T E ι},
    Named T P → Named T Q → ∃ D, p.ChartSpec w B C P Q D

end Page

class GeometryAPI : Prop where
  geometry {T : First} [T.Valid] {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]
      {p : Page T E ι} : p.Valid → p.Geometry
  charts {T : First} [T.Valid] {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]
      {p : Page T E ι} : p.Valid → p.HasCharts

variable [GeometryAPI] [T.Valid] {p : Page T E ι}

lemma Page.Valid.geo (hp : p.Valid) : p.Geometry := GeometryAPI.geometry hp

lemma Page.Valid.charts (hp : p.Valid) : p.HasCharts := GeometryAPI.charts hp

end OAI.NumberTheory.BSD.RADCOM.Jet
