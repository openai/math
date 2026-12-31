module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Circuit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Sharding

/-!
# Tipping a circuit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

open DG _root_.CategoryTheory
open LatticeModifications Cache Sweep Detect Mountain Bill Replay
open Filter _root_.Topology MeasureTheory UpperHalfPlane

variable {W : Type} {X Y : Cast}

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  {L : Sweep.Grid}

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

variable [Probe.PricingAPI]
  {i : Poster W L.d X} {j : Poster W L.d Y}
  {K : Set W} {b : Booth W (Jordan μ) Y.base.toDial}
  {p : Bridge X.base.toDial b.cache}
  {n : ℕ} {Ω : Jordan μ}
  {s : Climate G W} {last : Option (Partnering Y)}

namespace Circuit

variable (c : Circuit L i j K b p n Ω)

lemma tipped_box (r : Index) (w : W) (v : X.H.Act) :
    c.z.tipped b.terms.deg
      (fun m => i.pay r w ((c.pilot m).D.stage.bow.T.obj v)) (i.pay r w v) := by
  have ok := (c.pilot 0).ok
  rw [← (c.pilot 0).checkin r w v]
  obtain ⟨g,deg,e,h⟩ := ok.backs.xSpire Ω (L.label n) c.slope (ok.okay w) (postSeat p r v)
  refine ⟨g,deg,e,?_⟩
  intro m
  dsimp only
  rw [(c.pilot m).bill]
  apply h
  refine ⟨(c.pilot m).task,⟨(c.pilot m).domain,rfl,rfl⟩,c.aperture m,
    (c.pilot m).lot.T,?_,rfl⟩
  have hv := (c.pilot m).opens.T
  rw [c.line] at hv; exact hv

lemma tipped_shard (r : Index) (v : X.H.Act)
    {ω : Jordan μ} (le : ω ≤ Ω) (pos : 0 < μ.real ω)
    {w w' : W} (avg : b.terms.avg ω w w')
    (u : ℕ → Y.H.Act)
    (t : ∀ m, Shutter (((c.pilot m).D.stage.tap ω).app v) (u m)) :
    c.z.tipped b.terms.deg (fun m => j.pay r w (u m)) (μ.real ω / μ.real Ω * i.pay r w' v) := by
  have ok := (c.pilot 0).ok
  rw [← (c.pilot 0).checkin r w' v]
  simp_rw [fun m => (c.pilot m).shard r w le pos (t m)]
  apply Zoom.tipped.mul_left
  obtain ⟨g,deg,e,h⟩ :=
    ok.backs.ySpire ω (L.label n) 0 (ok.okay w) (ok.okay w') avg (postSeat p r v)
  refine ⟨g,deg,e,?_⟩
  intro m
  apply h
  let d := c.pilot m
  refine ⟨d.stop ω,⟨d.opens.domain ω le pos,rfl,rfl⟩,c.aperture m,d.lot.S ω,?_,rfl⟩
  simpa only [zero_mul, add_zero] using d.opens.S ω le pos

lemma tipped_stage (r : Index) (v : X.H.Act)
    {w w' : W} (avg : b.terms.avg Ω w w') :
    c.z.tipped b.terms.deg
      (fun m => j.pay r w ((c.pilot m).D.stage.S.obj v)) (i.pay r w' v) := by
  have h (m : ℕ) : Shutter (((c.pilot m).D.stage.tap Ω).app v)
      ((c.pilot m).D.stage.S.obj v) := by
    rw [((c.pilot m).matched.switch v).whole]
    exact ⟨𝟙 _,𝟙 _,Category.id_comp _,Category.id_comp _⟩
  have pos := (c.pilot 0).pos
  simpa only [div_self pos.ne',one_mul] using
    c.tipped_shard r v le_rfl pos avg (fun m => (c.pilot m).D.stage.S.obj v) h

end Circuit

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
