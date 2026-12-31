module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Circuit.Tip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Placid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Neighborhood
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Tangent booking at nearby masks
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
  {i : Poster W L.d X} {j : Poster W L.d Y}
  {K : Set W} {b : Booth W (Jordan μ) Y.base.toDial}
  {p : Bridge X.base.toDial b.cache}
  {n : ℕ} {Ω : Jordan μ}
  {s : Climate G W} {last : Option (Partnering Y)}

namespace Circuit

variable (c : Circuit L i j K b p n Ω)

lemma tends : Tendsto (fun m => (c.pilot m).radius) atTop (𝓝 0) := by
  have a : Tendsto (fun m => ((c.pilot m).a:ℝ)) atTop (𝓝 0) := by
    simp_rw [c.aperture]; exact c.z.shrinks'
  have y : Tendsto (fun m => (c.pilot m).offset) atTop (𝓝 0) := by
    simp only [Pilot.offset,c.line,Rat.cast_add,Rat.cast_mul,add_sub_cancel_left]
    simpa using a.const_mul (c.slope:ℝ)
  unfold Pilot.radius thresholdCost
  simpa using (a.add y.abs).const_mul b.badge.meter.R

lemma tends_mass (v : X.H.Act) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, (Y.H.P I).mass ((c.pilot m).D.stage.S.obj v) ≤
      (1+ε)*(X.H.P I).mass v := by
  have h : 0 < (min ε 1)^b.badge.meter.g := by positivity
  filter_upwards [c.tends.eventually (ge_mem_nhds h)] with m hm
  exact (((c.pilot m).placid (lt_min he zero_lt_one) (min_le_right ..) hm).mass v).trans
    (mul_le_mul_of_nonneg_right (by gcongr; exact min_le_left ..) ((X.H.P I).mass_nonneg _))

end Circuit

lemma Advert.tangent [IsTopologicalGroup G] [BorelSpace G] [μ.IsHaarMeasure]
    {l : G → ℝ} (h : Advert L s K μ i j last)
    (left : i.OK L) (right : j.OK L) (t : Plaid.Texture l μ) :
    ∀ᶠ g in 𝓝 (1:G), ∀ U ∈ 𝓝 g,
      ∃ bar, s.Average U bar ∧
        ∀ x : X.H.Act, ∃ y : ℕ → Y.H.Act,
          (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, (Y.H.P I).mass (y m) ≤
            (1+ε)*(X.H.P I).mass x) ∧
          ∀ r w, Tendsto (fun m => j.pay r w (y m)) atTop (𝓝 (i.pay r (bar w) x)) := by
  obtain ⟨b,p,h⟩ := h
  have hn : 0 < dawn L := by unfold dawn; omega
  obtain ⟨V,v,jump⟩ := h.circuits left right hn zero_lt_one (Or.inl rfl)
  filter_upwards [eventually_eventually_nhds.mpr v] with g hg
  intro U hU
  obtain ⟨Ω,sub,pos⟩ := local_mask t (inter_mem hg hU)
  obtain ⟨avg,c,-⟩ := jump Ω (fun _ hx => (sub hx).1) pos
  obtain ⟨bar,ok,e⟩ := avg Ω le_rfl pos
  refine ⟨bar,?_,fun x => ⟨_,fun _ he => c.tends_mass x he,fun r w =>
    (c.tipped_stage r x (e w)).tendsto⟩⟩
  intro w
  apply (closedConvexHull ℝ).monotone _ (ok w)
  exact Set.image_mono (fun _ hx => (sub hx).2)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
