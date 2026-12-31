module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Pile

/-!
# Changing field, width root, fee parameters and level
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter Topology

variable {μ : Type} [Finite μ] [SceneAPI]
variable {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
variable {F E : GField} {p p' q : Pin} {d : Dial μ}
variable {a l h : μ → ℝ} {t m c w fee : ℝ}

include hu

namespace Dial

theorem gap_test_up
    (hF : F ≤ E) (hp : p.Through F) (hd : d.Over F) (hq : q.Through F)
    {τ : Raw μ u} (ht : Regular τ) (ht' : τ ∈ over u F) (a l h : μ → ℝ) (t : ℝ) :
    let Y (F : GField) := times τ (book u F q l h)
    let X (F : GField) := d.lit u F p a t
    gapW E (X E) (Y E) = gapW F (X F) (Y F) ∧ gapW E (Y E) (X E) = gapW F (Y F) (X F) := by
  dsimp only [gapW]
  constructor
  · rw [rate_test_up hu hF hp hd hq ht ht', rate_lit_up hu hF hp hd]
  · rw [inf_comm, inf_comm (times _ (book _ F _ _ _)),
      rate_test_up hu hF hp hd hq ht ht',
      rate_times hu E ht.ne (legal_book hu), rate_times hu F ht.ne (legal_book hu),
      rate_book hu (hq.mono hF), rate_book hu hq]

lemma Holds.down (hF : F ≤ E) (hp : p.Through F) (hd : d.Over F)
    (H : d.Holds u E p a t m c fee) : d.Holds u F p a t m c fee where
  bounds q hq l h τ ht ht' := by
    obtain ⟨h₁,h₂⟩ := gap_test_up hu hF hp hd hq ht ht' a l h t
    dsimp only
    rw [← h₁, ← h₂]
    exact H.bounds q (hq.mono hF) l h τ ht (over_mono hF ht')

lemma Holds.change (hp : p.Through F) (hp' : p'.Through F) (hw : Pin.width p = Pin.width p')
    (H : d.Holds u F p a t m c fee) : d.Holds u F p' a t m c fee where
  bounds q hq l h τ ht ht' := by
    obtain ⟨σ,hs,hs',he⟩ := lit_shift_pin (μ := μ) hu hp' hp hw.symm
    have hg := H.bounds q hq l h (σ * τ) (hs.mul ht) (over_mul hs' ht')
    dsimp only at hg
    have hl := (legal_book (F := F) (p := q) (l := l) (h := h) hu).times hu τ
    rw [times_mul, ← he, gapW_times hu F hs.ne hl (legal_lit hu),
      gapW_times hu F hs.ne (legal_lit hu) hl] at hg
    exact hg

lemma bill_of_frequently (hw : Pin.width p = w)
    (H : ∃ᶠ F : GField in atTop, d.Holds u F p a t m c fee) :
    d.Bill u w a t m c fee := by
  intro F hd p' hp' hw'
  obtain ⟨E,hE,hF,hp⟩ := (H.and_eventually
    ((eventually_ge_atTop F).and p.eventually_galois)).exists

  exact (hE.change hu hp (hp'.mono hF) (hw.trans hw'.symm)).down hu hF hp' hd

lemma gapW_lit_left (F : GField) (p : Pin) (a : μ → ℝ) (d : Dial μ) (t : ℝ)
    {Y : Word μ u} (hy : Legal Y) :
    let X := d.lit u F p a
    Tendsto (fun s => gapW F (X s) Y) (𝓝[≤] t) (𝓝 (gapW F (X t) Y)) ∧
    Tendsto (fun s => gapW F Y (X s)) (𝓝[≤] t) (𝓝 (gapW F Y (X t))) :=
  ⟨(rate_left hu lit_closed (fun _ => legal_lit hu) F t).sub
    (rate_left hu (lit_closed.inf (Edge.closed_const Y))
      (fun _ => (legal_lit hu).inf hy) F t),
    tendsto_const_nhds.sub
      (rate_left hu ((Edge.closed_const Y).inf lit_closed)
        (fun _ => hy.inf (legal_lit hu)) F t)⟩

variable {ι : Type*} {l₀ : Filter ι} [l₀.NeBot]
variable {tt mm cc ff : ι → ℝ}

lemma holds_limit
    (ht : Tendsto tt l₀ (𝓝[≤] t))
    (hm : Tendsto mm l₀ (𝓝 m))
    (hc : Tendsto cc l₀ (𝓝 c))
    (hf : Tendsto ff l₀ (𝓝 fee))
    (H : ∀ᶠ i in l₀, d.Holds u F p a (tt i) (mm i) (cc i) (ff i)) :
    d.Holds u F p a t m c fee where
  bounds q hq l h τ hr hr' := by
    obtain ⟨h₁,h₂⟩ := gapW_lit_left hu F p a d t

      ((legal_book (F := F) (p := q) (l := l) (h := h) hu).times hu τ)
    have hb : Tendsto (fun i => debit (mm i) q l h) l₀ (𝓝 (debit m q l h)) :=
      tendsto_const_nhds.mul (hm.min tendsto_const_nhds)
    exact ⟨le_of_tendsto_of_tendsto (hc.mul (hb.sub (h₂.comp ht))) hf
      (H.mono fun _ hi => (hi.bounds q hq l h τ hr hr').1),
      le_of_tendsto_of_tendsto hf (hc.mul (hb.add (h₁.comp ht)))
        (H.mono fun _ hi => (hi.bounds q hq l h τ hr hr').2)⟩

lemma bill_limit
    (ht : Tendsto tt l₀ (𝓝[≤] t))
    (hm : Tendsto mm l₀ (𝓝 m))
    (hc : Tendsto cc l₀ (𝓝 c))
    (hf : Tendsto ff l₀ (𝓝 fee))
    (H : ∀ᶠ i in l₀, d.Bill u w a (tt i) (mm i) (cc i) (ff i)) :
    d.Bill u w a t m c fee :=
  fun hd _ hp hw => holds_limit hu ht hm hc hf (H.mono fun _ hi => hi hd hp hw)

omit hu [Finite μ] [SceneAPI]

lemma Holds.add {c' fee'} (H : d.Holds u F p a t m c fee)
    (H' : d.Holds u F p a t m c' fee') :
    d.Holds u F p a t m (c+c') (fee+fee') where
  bounds q hq l h τ ht ht' := by
    obtain ⟨l₁,r₁⟩ := H.bounds q hq l h τ ht ht'
    obtain ⟨l₂,r₂⟩ := H'.bounds q hq l h τ ht ht'
    simp only [add_mul]
    exact ⟨add_le_add l₁ l₂, add_le_add r₁ r₂⟩


lemma Holds.smul {r : ℝ} (hr : 0 ≤ r) (H : d.Holds u F p a t m c fee) :
    d.Holds u F p a t m (r*c) (r*fee) where
  bounds q hq l h τ ht ht' := by
    obtain ⟨l₁,r₁⟩ := H.bounds q hq l h τ ht ht'
    simp only [mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left l₁ hr, mul_le_mul_of_nonneg_left r₁ hr⟩

lemma Bill.add {c' fee'} (H : d.Bill u w a t m c fee)
    (H' : d.Bill u w a t m c' fee') :
    d.Bill u w a t m (c+c') (fee+fee') :=
  fun hd _ hp hw => (H hd hp hw).add (H' hd hp hw)

lemma Bill.smul {r : ℝ} (hr : 0 ≤ r) (H : d.Bill u w a t m c fee) :
    d.Bill u w a t m (r*c) (r*fee) :=
  fun hd _ hp hw => (H hd hp hw).smul hr

end Dial

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
