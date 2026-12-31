module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Trial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Pilot

/-!
# Flights over one stationary mask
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

structure Circuit (L : Sweep.Grid)
    (i : Poster W L.d X) (j : Poster W L.d Y)
    (K : Set W) (b : Booth W (Jordan μ) Y.base.toDial)
    (p : Bridge X.base.toDial b.cache) (n : ℕ) (Ω : Jordan μ) where
  z : Zoom
  slope : ℚ
  pilot : ℕ → Pilot L i j K b p n Ω
  aperture (m) : (pilot m).a = z.a m
  line (m) : (pilot m).y = L.label n + slope * (pilot m).a

lemma Airing.circuits (h : Airing s K i j last b p)
    (left : i.OK L) (right : j.OK L)
    (hn : n < dawn L) {δ : ℝ} (hp : 0 < δ)
    {f : ℝ} (hf : Floor f) :
    ∃ U ∈ 𝓝 (1:G), ∀ Ω : Jordan μ, (Ω:Set G) ⊆ U → 0 < μ.real Ω →
      b.Avgs s Ω ∧ ∃ c : Circuit L i j K b p n Ω,
        ∀ m, (c.pilot m).Tiny δ ∧ Photos last f hf Ω n (c.pilot m).D := by
  obtain ⟨ok,fits,air⟩ := h
  obtain ⟨U,hU,h⟩ := air n hn f hf δ hp
  refine ⟨U,hU,?_⟩
  intro Ω sub pos
  obtain ⟨avg,k,e⟩ := h Ω sub pos
  have small : Tendsto (fun a : ℚ => (a:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt] using
      Rat.continuous_coe_real.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  have small' : Tendsto (fun a : ℚ => (k:ℝ)*(a:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using small.const_mul (k:ℝ)
  have get : ∀ᶠ a : ℚ in 𝓝[>] 0, ∃ d : Pilot L i j K b p n Ω,
      d.a = a ∧ d.y = L.label n + k * d.a ∧ d.Tiny δ ∧ Photos last f hf Ω n d.D := by
    filter_upwards [e,small.eventually (ge_mem_nhds hp),small'.eventually (ge_mem_nhds hp)]
      with a o ha hk
    obtain ⟨lot,D,x,z,ξ,hξ,open',mat,claim,v⟩ := o
    refine ⟨⟨a,_,ξ,lot,D,x,z,left,right,ok,fits,pos,open',mat,claim⟩,rfl,rfl,⟨ha,?_,hξ⟩,v⟩
    change (((L.label n + k*a : ℚ):ℝ) - L.label n) ≤ _
    simpa using hk
  obtain ⟨z,hz⟩ := Zoom.exists_good get
  choose d a line t using hz
  exact ⟨avg,⟨z,k,d,a,line⟩,t⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
