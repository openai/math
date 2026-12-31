module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Surf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Surf.Coast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Collar response from wave solvability
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Surf

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc Drums Profile Bell
open scoped FastAdd

variable [Zoom]

lemma chop_le {d : Day} (big : 10^200 ≤ d.k) :
    chop ≤ d.tickCost / 2 ∧ chop ≤ 0.9 * d.tickCost ∧
      0.9 * d.tickCost + 2*lossG ≤ d.tickCost := by
  have g : 10^200 ≤ (d.k : ℝ) := by exact_mod_cast big
  unfold Day.tickCost chop
  exact ⟨by price [g], by price [g], by price [g]⟩

abbrev pier (d : Day) (r : ℝ) := Shore.realDay d r

lemma tickets [Bell.Theory] {d : Day} (hd : d.Sound) {I I₀ : Type} [Reps I I₀] {P : Pad I} {c l}
    (v : d.Visible c P l) :
    Tour (pier d c.rate) P (fun i => d.stagePrism c (l i)) :=
  let f := Bell.Theory.festival hd v
  ⟨⟨Shore.real_ready hd v.ok.rate,f.yard⟩, f.mirror,
    .inr ⟨rfl,rfl,f.canon.congr_g (real_eq hd c.rate).symm⟩⟩

variable [ArcTheory] [SpoolTheory] [Profile.Theory]

namespace Tour
variable {I I₀ : Type} [Reps I I₀] {P : Pad I} {a : I → Profile.Prism (KV 4)}
variable {d : Day} {r : ℝ} (h : Tour (pier d r) P a) (hd : d.Sound) (big : 10^200 ≤ d.k)

include h big
lemma fromClose {y : Brush I}
    (hs : Stitch P (pier d r).M a 0 y)
    (hc : ∀ i ∈ P.s, CloseY d (d.tickCost/2) (y i)) :
    Stitch P (pier d r).M a chop (y-(pier d r).ground) :=
  (hs.sub (h.ready.baseStitch.mono swell_pos.le)).reprice
    fun i hi θ x hx => (hc i hi θ x hx).mono (chop_le big).1

lemma fromLaw {y : Brush I} {μ : Splash I} (hl : ∀ i ∈ P.s, LawY d (μ i) (y i))
    (hs : Stitch P (pier d r).M a 0 y)
    (hc : ∀ i ∈ P.s, CloseY d (d.tickCost/2) (y i)) :
    FoamSolution (pier d r) P a ((pier d r).source + μ) chop y where
  bound := le_rfl
  close := h.fromClose big hs hc
  skew i hi θ x := (hl i hi).skew θ x
  wave i hi θ x := (hl i hi).wave θ x
  wall i hi θ x := (hl i hi).wall θ x

variable [Drums.Theory] [FrameTheory] [ResolveTheory] [Silk.Ward]
include hd

lemma response {μ : Splash I}
    (m : Stitch P (pier d r).M (wallPrism a) d.tickCost μ) :
    ∃ y, FoamSolution (pier d r) P a ((pier d r).source + μ) (0.9*d.tickCost) y :=
  h.respond (chop_le big).2.1
    (fun x hx => by
      change Price _ (d.seed.drum.wave d.seed.ink d.y x)
      rw [hd.wave x (hall_sub hx)]
      exact .zero)
    (fun x hx => by
      rw [sub_eq_zero.mpr]
      · exact .zero
      · exact Prod.ext (hd.cauchy x hx).1 (hd.cauchy x hx).2)
    (m.mono (chop_le big).2.2)

lemma soft {μ : Splash I} {p y}
    (e : FoamSolution (pier d r) P a ((pier d r).source + μ) p y)
    (m : Stitch P (pier d r).M (wallPrism a) d.tickCost μ)
    (s : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ Yard, μ i θ x = μ i 0 x)
    {i} (hi : i ∈ P.s) (θ x) (hx : x ∈ Yard) :
    y i θ x = y i 0 x := by
  obtain ⟨v,w⟩ := h.ready.blank.response hd big
    ((Stitch.soft (m.extract s)).congr fun i t ρ x hx => (s i t ρ x hx).symm)
  have k : FoamSolution (pier d r) P a _ _ v :=
    { w with
      close := (Stitch.soft (w.close.blank_fringe 0)).congr
        (fun _ t ρ _ => w.close.blank_eq t 0 ρ) }
  rw [e.unique h k hi θ hx,e.unique h k hi 0 hx]
  exact (w.stitch h.ready).blank_eq hi θ 0 hx

end Tour

lemma Tour.single {d : Day} {r : ℝ} {b : Profile.Prism (KV 4)}
    (h : Tour (pier d r) soloPad (fun _ => b)) (big : 10^200 ≤ d.k)
    {μ y} (hl : LawY d μ y) (hs : Pat (pier d r).M b 0 y) (hc : CloseY d (d.tickCost/2) y) :
    FoamSolution (pier d r) soloPad (fun _ => b)
      ((pier d r).source + fun _ => μ) chop (fun _ => y) :=
  h.fromLaw big (fun _ _ => hl) hs (fun _ _ => hc)

variable [FrameTheory]

omit [Profile.Theory] in
lemma fabric_price {d : Day} (h : d.Sound) {p y} (hp : 0 ≤ p) (hc : CloseY d p y)
    (θ x) (hx : x ∈ Yard) :
    Price p (d.seed.drum.fabric (y θ) x - d.g x) := by
  rw [h.fabric _ (hall_sub hx)]
  have b := Shore.real_ready h (r := σG) ⟨le_rfl,by rarith⟩
  have q : Price 0 (d.y x) := (b.base.price hx).mono swell_pos.le
  have r := hc θ x hx
  exact fabric_diff b.framed (b.around hx) (by zprice [q,r,hp]) q r

variable [Drums.Theory] [Silk.Ward] [ResolveTheory]

omit [Zoom] in
theorem provider [Bell.Theory] : SurfTheory where
  solve hd big _ _ _ _ _ _ v _ m := by
    have h := tickets hd v
    obtain ⟨y,e⟩ := h.response hd big m
    exact ⟨y, (e.stitch h.ready).mono swell_pos.le, fun i hi =>
      ⟨⟨e.skew i hi, e.wave i hi, e.wall i hi⟩, e.close.price i hi⟩⟩
  unique hd big _ _ v _ _ _ hl hs hc hl' hs' hc' θ _ hx := by
    have h := tickets hd (v.visible (P := soloPad))
    exact (h.single big hl hs hc).unique h (h.single big hl' hs' hc') (i := 0) trivial θ hx
  wake hd big _ _ v _ _ hl hs hc m := by
    have h := tickets hd (v.visible (P := soloPad))
    have e := h.single big hl hs hc
    have hi : 0 ∈ soloPad.s := trivial
    have mu := h.ready.source.add (m.mono (show 0 ≤ _ by unfold Day.tickCost; positivity))
    refine ⟨fun θ _ hx => e.sound h hi θ hx, ?_, ?_,
      fun s => h.soft hd big e m (fun _ _ => s) hi⟩
    · intro θ x hx
      exact e.wallAt h hi θ hx (mu.holAt h.wallVenue.sound hi θ (wall_mem hx))
    · intro θ x hx
      exact e.ein h
        (fun i t ρ x hx => mu.holAt h.wallVenue.sound t ρ (wall_mem hx)) hi θ hx
  mixed hd big _ _ v _ _ _ hs hc ha tv skew mix zero θ x hx := by
    have h := tickets hd (v.visible (P := soloPad))
    exact h.mixed_kernel (h.fromClose big hs (fun _ _ => hc)) (fun _ _ => ha)
      tv (fun _ _ => skew) (fun _ _ => mix) (fun _ _ => zero) 0 trivial θ x hx
  fabric hd big _ _ _ _ _ _ v _ hs hc := by
    have h := tickets hd v
    exact h.toVenue.cloth (small_of_close h.ready (h.fromClose big hs hc))
  fabric_price h := fabric_price h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Respond.Surf.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Surf
