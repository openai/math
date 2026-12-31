module

public import OAI.NumberTheory.Langlands.BlochKato.Hydrated
public import OAI.NumberTheory.Langlands.BlochKato.HS.TraceAPI
public import OAI.NumberTheory.Langlands.BlochKato.SR.Project
import OAI.NumberTheory.Langlands.BlochKato.SR.MintPay
import OAI.NumberTheory.Langlands.BlochKato.SR.Lower

/-! # Supplying ripe devices from hydrated engines -/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands
open Filter _root_.MeasureTheory

lemma cutoff {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ultrafilter I} {b : I → Bill μ}
    {F : I → Ω → ℝ} {f g : Ω → ℝ} (h : WeakMean.Weak U b F f)
    {r : Ω → ℝ} (hr : Measurable r)
    (hoff : ∀ᶠ i in (U : Filter I), ∀ ω, r ω = 0 → F i ω = 0)
    (hg : ∀ ω, g ω = if r ω = 0 then 0 else f ω) :
    WeakMean.Weak U b F g := by
  let s := {ω | r ω ≠ 0}
  have hs : MeasurableSet s := (measurableSet_eq_fun hr measurable_const).compl
  have e (t : Ω → ℝ) : g * t = f * s.indicator t := by
    ext ω
    by_cases h : r ω = 0 <;> simp [hg, h, s]
  constructor
  · intro t ht; rw [e]; exact h.integrable (ht.indicator hs)
  · intro t ht
    rw [e]
    refine (h.tendsto (ht.indicator hs)).congr' (hoff.mono fun i hi => congrArg _ ?_)
    ext ω
    by_cases h : r ω = 0
    · simp [hi ω h]
    · simp [h, s]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

namespace SR.Fleet

variable {M : Age.Score G} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {lab : Ω → TimeGroup G} {X : Type} [PseudoMetricSpace X]
  {F : Fleet M μ lab X} {f : Age G}

lemma cut_sees (hf : Paper M f) (hl : Measurable lab) (law : ∀ i, (F.B i).Law)
    {D D'} (h : F.Sees f D)
    (e : ∀ x y ω, D' x y ω = if f (lab ω) = 0 then 0 else D x y ω) :
    F.Sees f D' := by
  intro x y
  refine cutoff (h x y) (f.measurable.comp hl) (.of_forall fun i ω hω => ?_) (e x y)
  have z x := ((law i).toKeeps.solar_backed hf x).off ω hω
  simp [z]

lemma cut_swims (hf : Paper M f) (hl : Measurable lab) (law : ∀ i, (F.B i).Law)
    {N χ j} (h : F.Swims f N 0 χ j) {N' : Ω → ℝ} {χ' ε} {k : X → X → Ω → ℝ}
    (hc : χ' ≤ χ) (hN : ∀ᵐ ω ∂μ, |N ω - N' ω| ≤ ε * f (lab ω) ^ 2)
    (e : ∀ x y ω, k x y ω = if f (lab ω) = 0 then 0 else j x y ω) :
    F.Swims f N' ε χ' k := by
  obtain ⟨m,a,hm,ha,hd,hj⟩ := h
  refine ⟨m,a,hm,ha.weak hc,?_,fun x y => ?_⟩
  · intro δ hδ
    filter_upwards [hd δ hδ] with i hi
    filter_upwards [hN, hi] with ω hN' hi'
    rw [zero_add] at hi'
    rw [add_comm ε, add_mul]
    exact (abs_sub_le _ (N ω) _).trans (add_le_add hi' hN')
  · refine cutoff (hj x y) (f.measurable.comp hl) (hm.mono fun i hi ω hω => ?_) (e x y)
    have z := ((law i).backed hf hi).off ω hω
    simp [Mint.inc, z, ((law i).pool ω).zero_left]

end SR.Fleet

open Lab EN SR

public theorem Engine.Tank.sails [HS.TraceAPI]
    {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
    {B : Surface G} {A : Lab finiteKit} {E : Engine B}
    {P : Plan E.remote A} {c : ℝ} {hc : 0 < c} {F}
    (T : E.Tank P c F)
    {q : G →ₜ* R.G} {hq : Function.Surjective q}
    (C : Console R.M B.score q hq) :
    (E.device R q P c hc).Sails (C.fleet F) := by
  have ready := C.ready F T.ready
  have hl := (TimeGroup.map q).continuous.measurable
  have paper : ∀ {f}, R.Tile f → Paper R.M f :=
    fun hf => ⟨hf.nonneg, hf.compact, hf.continuous, hf.test⟩
  refine ⟨ready, ?_, ?_⟩
  · intro f hf
    have sea := C.sees F (T.sees (C.paper (paper hf)))
    refine Fleet.cut_sees (paper hf) hl ready.law sea (fun x y z => ?_)
    let t := f (TimeGroup.map q z)
    let d := c * E.rel.δ x y t z
    change (t * (d / t)) ^ 2 = if t = 0 then 0 else d ^ 2
    split
    · rename_i e; rw [e]; simp
    · rw [mul_div_cancel₀ _ ‹_›]
  · intro f N ε χ b hf _ h
    obtain ⟨σ,hσ,he,hw,hN,hc,rfl⟩ := h
    have swim := C.swims F (paper hf) (T.swims (C.paper (paper hf)) hσ he hw)
    refine Fleet.cut_swims (paper hf) hl ready.law swim hc hN (fun x y z => ?_)
    let t := f (TimeGroup.map q z)
    let d := c ^ 2 * E.readInc σ x y z
    change t * (d / t) = if t = 0 then 0 else d
    split
    · rename_i e; rw [e, zero_mul]
    · rw [mul_div_cancel₀ _ ‹_›]

public theorem Engine.Hydrated.ripe [HS.TraceAPI]
    {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
    {B : Surface G} {A : Lab finiteKit} {E : Engine B}
    (h : E.Hydrated) {q : G →ₜ* R.G} {hq : Function.Surjective q}
    (compat : R.M.Compatible B.score q hq)
    {P : Plan E.remote A} (hp : P.Valid) (hz : P.rel = 0) (c hc) :
    (E.device R q P c hc).Ripe := by
  obtain ⟨C⟩ := console R.valid.dense compat
  obtain ⟨F,T⟩ := h P hp hz c hc
  exact ⟨_, T.sails C⟩

end OAI.NumberTheory.Langlands.BlochKato
