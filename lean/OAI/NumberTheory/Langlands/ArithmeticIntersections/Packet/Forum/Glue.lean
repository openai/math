module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WeakDLO
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Reindex
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ForumFee
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.Priced.Pull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SeamsReindex
import OAI.NumberTheory.Langlands.CopiesCost
import OAI.NumberTheory.Langlands.SlotPeriod
import OAI.NumberTheory.Langlands.MPZoom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Chart.ChartReindex

/-!
# Gluing along suborders of epochs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}
variable {κ : Type} [LinearOrder κ]

namespace Forum

/-- Conclusions of weak energy theory at one forum. -/
def Glows (T : Forum G ι S) : Prop :=
  T.Strong ∧ ∃ h E, T.Energized h E

def chartValue (T : Forum G ι S) (P : Chart G ι) (i : ι) (f : Profile G) : ℝ≥0∞ :=
  ENNReal.ofReal P.pack.size * T.gauge i (T.slot P.pack (P.base + Finsupp.single i f))

/-- A height function is valid at an epoch if it represents gauge on fresh slots. -/
def Fits (T : Forum G ι S) (h : ℝ → Profile G → ℝ≥0∞) (i : ι) : Prop :=
  ∀ P : Chart G ι, P.Fresh i → ∀ f, T.chartValue P i f = h P.width f

variable {T : Forum G ι S} {σ : κ ↪o ι} {h h' : ℝ → Profile G → ℝ≥0∞}
    {E : (TimeGroup G → ℝ) → ℝ≥0∞}

theorem Energized.fits (he : T.Energized h E) (i : ι) : T.Fits h i :=
  fun _ hp f => he.cost_eq i _ _ hp f

theorem Fits.unique [NoMinOrder ι] {i} (a : T.Fits h i) (b : T.Fits h' i) : h = h' := by
  funext w f
  obtain ⟨P, rfl, hp⟩ := Chart.exists_width_fresh G i w
  rw [← a P hp, ← b P hp]

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
private theorem fresh_reindex {P : Chart G κ} {j : κ} (hp : P.Fresh j) (σ : κ ↪o ι) :
    (P.reindex σ).Fresh (σ j) := by
  classical
  intro i hi
  change i ∈ (P.base.mapDomain σ).support at hi
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hi)
  exact σ.strictMono (hp k hk)

private theorem value_reindex (T : Forum G ι S) (σ : κ ↪o ι)
    (P : Chart G κ) (i : κ) (f : Profile G) :
    (T.reindex σ).chartValue P i f = T.chartValue (P.reindex σ) (σ i) f := by
  rw [chartValue, chartValue, reindex_gauge, reindex_slot,
    Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  rfl

theorem Fits.reindex {i} (a : T.Fits h (σ i)) : (T.reindex σ).Fits h i := by
  intro P hp f
  rw [value_reindex, a _ (fresh_reindex hp σ), Chart.width_reindex]

private theorem cut_value (T : Forum G ι S) (hs : T.Strong)
    (P : Chart G ι) (i : ι) (f : Profile G) :
    ((T.stage hs).gauge i).cut ((T.stage hs).slots.slot P (.single i f)) =
      T.chartValue P i f := by
  rw [Slots.slot_eq, Slots.atPack, ((T.stage hs).gauge i).cut_copies,
    Pack.card_keys, chartValue, Pack.size, ENNReal.ofReal_natCast]
  rfl

variable [T2Space G] [SecondCountableTopology G]
  [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι] [Stabilization]

theorem chartValue_congr (hs : T.Strong) (hi : T.Indisc)
    {P Q : Chart G ι} {i : ι} (hp : P.Fresh i) (hq : Q.Fresh i) (e : P.width = Q.width)
    (f : Profile G) :
    T.chartValue P i f = T.chartValue Q i f := by
  rw [← cut_value T hs, ← cut_value T hs,
    (Stabilization.priced (T.stage hs) hi).zoom hp hq 1 (by simp [e]), MP.zoom_one]
  simp

theorem Fits.of_reindex [NoMinOrder κ] (hs : T.Strong) (hi : T.Indisc)
    {i} (a : (T.reindex σ).Fits h i) : T.Fits h (σ i) := by
  intro P hp f
  obtain ⟨Q, e, hq⟩ := Chart.exists_width_fresh G i P.width
  rw [chartValue_congr hs hi hp (fresh_reindex hq σ) (by rw [Chart.width_reindex, e]),
    ← value_reindex, a Q hq, e]

theorem number_reindex (hs : T.Strong) (hi : T.Indisc) [Infinite κ]
    (σ : κ ↪o ι) : (T.reindex σ).slots.number = T.slots.number :=
  (Stabilization.priced (T.stage hs) hi).seams.number_reindex σ.injective

theorem Glows.reindex (g : T.Glows) (hi : T.Indisc) [Infinite κ]
    (σ : κ ↪o ι) : (T.reindex σ).Glows := by
  obtain ⟨hs, h, E, he⟩ := g
  exact ⟨T.reindex_strong σ hs, h, E, he.toHasHeightLaw,
    fun i p b hb => (he.fits (σ i)).reindex ⟨p, b⟩ hb,
    he.energy, by rw [number_reindex hs hi]; exact he.cert⟩

theorem glow_of_cover (hi : T.Indisc) (anchor : ι)
    (cover : ∀ i : ι,
      ∃ (κ : Type) (_ : LinearOrder κ) (_ : NoMinOrder κ) (_ : NoMaxOrder κ)
        (σ : κ ↪o ι) (a j : κ),
        σ a = anchor ∧ σ j = i ∧ (T.reindex σ).Glows) :
    T.Glows := by
  obtain ⟨κ, _, _, _, σ, a, _, rfl, _, gs, h, E, he⟩ := cover anchor
  let : Nonempty κ := ⟨a⟩
  have hs : T.Strong := by
    apply T.strong_of_pull_fee (T.reindex σ) rfl _ gs
    intro i
    obtain ⟨α, _, _, _, τ, b, j, e, rfl, gst, _⟩ := cover i
    let : Nonempty α := ⟨b⟩
    refine ⟨a, ?_⟩
    intro p f hf
    simp only [reindex_slot, reindex_gauge, Finsupp.mapDomain_single, ← e]
    have hp := Stabilization.priced _ (show ((T.reindex τ).stage gst).Indisc from
      T.reindex_indisc τ hi)
    have slot (k : α) :
        T.slot p (.single (τ k) f) = (T.reindex τ).slot p (.single k f) := by
      rw [reindex_slot, Finsupp.mapDomain_single]
    rw [slot j, slot b]
    intro Y hy d hd
    exact hp.pull_fee b j p hf hy hd
  refine ⟨hs, h, E, he.toHasHeightLaw, ?_, he.energy, ?_⟩
  · intro i p b hb
    obtain ⟨α, _, _, _, τ, c, j, e, rfl, _, h', _, he'⟩ := cover i
    have va := Fits.of_reindex hs hi (he.fits a)
    have vc := Fits.of_reindex hs hi (he'.fits c)
    rw [e] at vc
    rw [va.unique vc]
    exact Fits.of_reindex hs hi (he'.fits j) ⟨p, b⟩ hb
  · rw [← number_reindex hs hi σ]
    exact he.cert

end Forum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
