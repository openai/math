module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Calibrated

/-! # Restricting a calibration -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open EN Filter _root_.MeasureTheory

variable {I J : Type} {U : UFrame I} {V : UFrame J} {a : J → I}

lemma Hits.post
    {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    {H : Type} {T : UFrame H} {b : H → J} {w : ∀ s, Ω (a (b s))}
    (h : Hits V (fun j => μ (a j)) T b w)
    (ha : Tendsto a V.f U.f) :
    Hits U μ T (fun s => a (b s)) w := by
  intro S hS
  change Tendsto _ U.f _ at hS
  exact h (show (fun z : Sigma (fun j => Ω (a j)) => (⟨a z.1, z.2⟩ : Sigma Ω)) ⁻¹' S ∈ _
    from hS.comp ha)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {D : Hub} {P : Pattern C D} {r : ℝ}
  {k : I → ℕ} {B : ∀ i, Surface (C.G (k i))}
  {E : ∀ i, Engine (B i)} {pick : Crayon D k}
  {c : Loom P k (fun i => (E i).X)}

lemma TestsOn.restrict {pitch : Set ℝ}
    (h : TestsOn P U k r E pick pitch c) (ha : Tendsto a V.f U.f) :
    TestsOn P V (fun j => k (a j)) r (fun j => E (a j)) (fun j => pick (a j))
      pitch (fun j => c (a j)) where
  wide := h.wide.comp ha
  size S Q := ha.eventually (h.size S Q)
  slope S Q p := ha.eventually (h.slope S Q p)
  weighs := h.weighs.comp ha
  round_unit j := h.round_unit (a j)
  round_meas j := h.round_meas (a j)
  base T b hb := h.base T (a ∘ b) (ha.comp hb)
  rel T b w hw := h.rel T (a ∘ b) w (hw.post (a := a) (b := b) _ ha)
  axis t p hp _ T b w hw := h.axis t p hp T (a ∘ b) w (hw.post (a := a) (b := b) _ ha)
  ray p hp t ht _ T b w hw := h.ray p hp t ht T (a ∘ b) w (hw.post (a := a) (b := b) _ ha)

lemma Calibrated.restrict (h : Calibrated P U k r E pick c) (ha : Tendsto a V.f U.f) :
    Calibrated P V (fun j => k (a j)) r (fun j => E (a j)) (fun j => pick (a j))
      (fun j => c (a j)) := TestsOn.restrict h ha

lemma Acquired.eventually {S : ∀ k, Surface (C.G k)} {F : ∀ k, Engine (S k)}
    (h : Acquired P r F) {p : ℕ → Prop} (hp : ∀ᶠ k in atTop, p k) :
    ∃ (I : Type) (U : UFrame I) (k : I → ℕ) (pick : Crayon D k)
      (c : Loom P k (fun i => (F (k i)).X)),
      Calibrated P U k r (fun i => F (k i)) pick c ∧ ∀ i, p (k i) := by
  classical
  obtain ⟨I, U, k, pick, c, h⟩ := h
  have hp := h.wide.eventually hp
  obtain ⟨i₀, h₀⟩ := hp.exists
  let a := fun i => if p (k i) then i else i₀
  have ha : Tendsto a U.f U.f :=
    tendsto_id.congr' <| hp.mono fun i hi => (ite_eq_left hi).symm
  refine ⟨I, U, _, _, _, h.restrict ha, ?_⟩
  intro i
  change p (k (if p (k i) then i else i₀))
  split <;> assumption

end OAI.NumberTheory.Langlands.BlochKato.Cal
