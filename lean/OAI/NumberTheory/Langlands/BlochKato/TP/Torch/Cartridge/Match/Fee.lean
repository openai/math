module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Match
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.LitLaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Gap

/-!
# Match: anchor fee
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter Topology

namespace Cartridge

variable {μ L : Type} [Finite μ] [CompleteLattice L] [Ranked L] [CutOK L]
variable {C : Cartridge μ L} {u : Ultrafilter ℕ} {p : Pin} {a : μ → ℝ} {c : ℝ}
variable {x y : L} {X Y : GField → Word μ u}

variable [BookAPI] {k : L} {m : ℝ} {τ : Raw μ u}

namespace Match

/-- Matched cuts themselves satisfy asymptotic debit bounds. -/
theorem fees (hx : C.Match u p a c x X)
    (hu : (u : Filter ℕ) ≤ atTop) (hc : 0 ≤ c)
    (hk : C.TellsAt u (Pin.width p) a c k m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ F : GField in atTop, ∀ (q : Pin), q.Through F →
      ∀ (l h : μ → ℝ) (τ : Raw μ u), Regular τ → τ ∈ over u F →
      let Y := times τ (book u F q l h)
      c * (debit m q l h - gapW F Y (X F)) ≤ gap x k + ε ∧
        gap x k ≤ c * (debit m q l h + gapW F (X F) Y) + ε := by
  obtain ⟨d,t,hx',hX⟩ := hx.approx (ε/2) (half_pos hε)
  filter_upwards [hx.legal, hX, d.eventually_over, p.eventually_galois] with F hL hd hF hp
  intro q hq l h τ ht ht'
  let Y := times τ (book u F q l h)
  let z := (C.eval d).ge t
  let Z := d.lit u F p a t
  have hY : Legal Y := (legal_book hu).times hu τ
  have hZ : Legal Z := Dial.legal_lit hu
  obtain ⟨lo,hi⟩ := (hk d t hF hp rfl).bounds q hq l h τ ht ht'
  change _ ≤ gap z k at lo
  change gap z k ≤ _ at hi
  have xz : gap x z ≤ ε/2 := (gap_le_rdist ..).trans hx'
  have zx : gap z x ≤ ε/2 := (gap_le_rdist ..).trans ((rdist_comm ..).le.trans hx')
  have xz' : c * gapW F (X F) Z ≤ ε/2 :=
    (mul_le_mul_of_nonneg_left (gapW_le_distW _ _ hZ.fits) hc).trans hd
  have zx' : c * gapW F Z (X F) ≤ ε/2 :=
    (mul_le_mul_of_nonneg_left ((gapW_le_distW _ _ hL.fits).trans (distW_comm ..).le) hc).trans hd
  constructor
  · linarith only [zx,xz',lo,gap_triangle z x k,
      mul_le_mul_of_nonneg_left (gapW_triangle hu F hY hL hZ) hc]
  · linarith only [xz,zx',hi,gap_triangle x z k,
      mul_le_mul_of_nonneg_left (gapW_triangle hu F hZ hL hY) hc]

variable {q : Pin} {l h : μ → ℝ}

theorem gap_anchor_le (hx : C.Match u p a c x X)
    (hu : (u : Filter ℕ) ≤ atTop) (hc : 0 ≤ c)
    (hk : C.TellsAt u (Pin.width p) a c k m) (ht : Regular τ)
    (hi : ∀ᶠ F in atTop, X F ≤ times τ (book u F q l h)) :
    gap x k ≤ c * debit m q l h := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨F,hF,hq,ht',h₁⟩ := ((hx.fees hu hc hk hε).and
    (q.eventually_galois.and (ht.eventually_over.and hi))).exists
  simpa only [gapW_of_le F h₁, add_zero] using (hF q hq l h τ ht ht').2

theorem le_gap_anchor (hx : C.Match u p a c x X)
    (hu : (u : Filter ℕ) ≤ atTop) (hc : 0 ≤ c)
    (hk : C.TellsAt u (Pin.width p) a c k m) (ht : Regular τ)
    (hi : ∀ᶠ F in atTop, times τ (book u F q l h) ≤ X F) :
    c * debit m q l h ≤ gap x k := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨F,hF,hq,ht',h₁⟩ := ((hx.fees hu hc hk hε).and
    (q.eventually_galois.and (ht.eventually_over.and hi))).exists
  simpa only [gapW_of_le F h₁, sub_zero] using (hF q hq l h τ ht ht').1

theorem gap_anchor (hx : C.Match u p a c x (fun F => times τ (book u F q l h)))
    (hu : (u : Filter ℕ) ≤ atTop) (hc : 0 ≤ c)
    (hk : C.TellsAt u (Pin.width p) a c k m) (ht : Regular τ) :
    gap x k = c * debit m q l h :=
  le_antisymm (hx.gap_anchor_le hu hc hk ht (Eventually.of_forall fun _ => le_rfl))
    (hx.le_gap_anchor hu hc hk ht (Eventually.of_forall fun _ => le_rfl))

end Match
end Cartridge

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
