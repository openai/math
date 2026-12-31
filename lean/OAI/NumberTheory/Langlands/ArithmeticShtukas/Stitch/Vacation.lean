module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Quote
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Tray
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Plays
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Fly
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Winter
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Tangent
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Shaved

/-!
# From reimbursed pilots to trial conclusion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

open DG _root_.CategoryTheory
open LatticeModifications Cache Sweep Detect Mountain Bill Replay
open Filter _root_.Topology _root_.MeasureTheory UpperHalfPlane

variable {W : Type} {X Y : Cast}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  {L : Sweep.Grid}
variable [NormedAddCommGroup W] [NormedSpace ℝ W]
variable [Probe.PricingAPI]

def Compartment : Prop :=
  ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
    {X Y : Cast} {L : Sweep.Grid}
    {i : Poster W L.d X} {j : Poster W L.d Y}
    {K : Set W} {b : Booth W (Jordan μ) Y.base.toDial}
    {p : Bridge X.base.toDial b.cache} {n U V l t}
    (d : Tray L i j t l K b p n U V), Nonempty d.Cells

namespace Plays

variable (s : Plays W L)

lemma pin_stage (σ i) :
    stage s.left (s.screen.pin σ) i = (s.poster i).pay σ :=
  funext fun _ => funext fun _ => s.pin i σ _ _

lemma patrons (K : Set W) (i) :
    entrants s.left s.screen K i ⊆ Stitch.patrons L (s.poster i) K := by
  rintro _ ⟨r,hr,w,hw,rfl⟩
  unfold Stitch.patrons
  rw [SetLike.mem_coe]
  induction hr using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨σ,rfl⟩ := e
    rw [s.pin_stage]
    exact Submodule.subset_span ⟨w, hw, σ, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ x y => exact Submodule.add_mem _ x y
  | smul c _ _ x => exact Submodule.smul_mem _ c x

variable [IsTopologicalGroup G] [BorelSpace G] [μ.IsHaarMeasure]
    [T2Space G] [LocallyCompactSpace G] [CompleteSpace W]


theorem barred
    (office : OfficeHours) (cells : Compartment)
    (ob : Obstructs permit)
    (t : Climate G W) (l : G → ℝ) (K : Set W)
    (op : IsOpen (connectedComponent (1:G)))
    (g : Extract.Gauge μ l) (texture : Plaid.Texture l μ)
    (ad : ∀ i, Advert L t K μ (s.poster i) (s.poster (!i)) (s.last (!i)))
    (w : W) (booked : t.Booked w K) :
    ¬ CubesNear s.screen w := by
  intro launch
  have tangent : Tangents t s.screen s.left := by
    have z := fun i => (ad i).tangent (s.good i) (s.good _) texture
    filter_upwards [Filter.eventually_all.mpr z] with a aok
    intro U hu i
    obtain ⟨bar,avg,m⟩ := aok i U hu
    refine ⟨bar,avg, fun x => ?_⟩
    obtain ⟨y,b,d⟩ := m x
    refine ⟨y,b, fun σ v => ?_⟩
    simpa only [s.pin] using d σ v
  choose b p air using ad
  have f := fun i => (air i).1.ready.1
  obtain ⟨watch,v,u⟩ := cofit (f false) (f true)
  have z (i) : ∀ᶠ c in atTop,
      Offers L (s.poster i) (s.poster (!i)) K (b i) (p i) watch c :=
    office (air i).1 (by cases i; exact v; exact u)
  obtain ⟨c,h,large⟩ := ((Filter.eventually_all.mpr z).and (eventually_ge_atTop 16)).exists
  choose e lic col using s.chosen
  obtain ⟨V,cv,v⟩ := exists_compact_mem_nhds (1:G)

  refine winter (t := t) ob g op {
    C := s.C
    S := s.screen
    economy := s.economy
    w₀ := w
    last := fun i a f hf => (e i a f hf).trailer
    license := lic
    color := col
    B := L
    H := s.H
    fee := fun i => (s.good i).fare watch
    α := s.left
    exact := fun i => ((s.good i).bright.left I le_rfl).exact
    gap := fun i n => (s.good i).bright.left _ (by cases n <;> exact le_rfl)
    strong := fun i => strong (s.good i).bright
    lens := fun i => (s.good i).light.stage
    lensLast := fun i => (s.good i).light.color
    tangent := tangent
    K := K
    booked := booked
    V := V
    room := v
    cost := c
    large := large
    order := ?_ } launch
  intro i n hn k hk ε hp le f hf U hu
  obtain ⟨δ,d,r⟩ := h i n hn k hk ε hp le
  obtain ⟨tray,cash⟩ := (air i).serves (s.good i) (s.good _) texture cv hu hn d hf
  obtain ⟨cut⟩ := cells tray
  refine ⟨tray.menu cut, tray.stable cut, ?_, ?_⟩
  · intro σ x _
    rw [s.pin_stage, s.pin_stage]
    exact tray.tips cut σ x
  · intro a
    have q := r _ _ (cash a).1
    refine ⟨q.regular, q.ready, fun y hy => q.sparks y (s.patrons K i hy), fun hj => ?_⟩
    let t₀ := e (!i) hj f hf
    have pic := (cash a).2
    have used : s.last _ = some _ := t₀.used
    rw [used] at pic
    exact tray.final_credit cut _ t₀.pos _ pic q.placid

end Plays

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
