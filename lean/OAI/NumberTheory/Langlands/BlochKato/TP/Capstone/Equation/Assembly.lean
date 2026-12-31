module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Equation.Warranty
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixture
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Equation.Credit
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Valid.Hinge
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Hit

/-! Putting together the claim, given asymptotic sampler performance. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Equation

open Gait Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Wing Echo Filter
open scoped High

variable {J : Type} {r : Radar K J} [r.R.Valid]
variable {D : Cadre K} {d : Desk K}

-- Stitching at one test: both stitching requirements use the same comb.
private lemma layout (he : D.Equipped r.R)
    (hd : d.Valid) (db : d.b = D.b) (ds : d.S = r.S)
    {x y : ℕ} (ne : x ≠ y) (l : Label K) (k : ℕ)
    (height : ∀ z, l.e z ≤ Real.log (dy k))
    (read : r.Reads (dy k) l.e (r.comb (dy k) l.e)) :
    let s := r.span (dy k) l.e
    TestLayout D r x y (dy k) l.e
      (d.page x k) (d.page y (l.next k))
      (bank d x y k s) (wharf d x y l k) (yard d x y l k s) := by
  intro s
  have hs : 0 ≤ s := r.span_nonneg ..
  have L := Credit.layout hd db ne (fun U => (he.rect U).toRect) r ds l k
  exact {
    toYardLayout := L
    height := height
    reads := read
    stitch U i j z hz := hit_exists (he.rect U) ne read L.fits_fee L.room_x L.room_y hz i j
    stitch_bank U i j z hz := hit_exists (he.rect U) ne read
      (sub_add_cancel ..).le
      (by rw [← db]; exact Credit.bank_room_x hd hs)
      (by rw [← db]; exact Credit.bank_room_y hd hs)
      hz i j }

private lemma dy_tendsto : Tendsto dy atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))

theorem assembly (he : D.Equipped r.R)
    (hd : d.Valid) (db : d.b = D.b) (ds : d.S = r.S)
    (performance : ∀ l : Label K, l.Valid →
      ∃ m : ℕ, ∀ᶠ p in atTop,
        r.Reads p l.e (r.comb p l.e) ∧ r.span p l.e ≤ Real.exp (Real.log p ^ m)) :
    Warranty D r d where
  price := d.run_width
  warm x k i := by rw [← db]; exact Credit.page_pos hd
  pad x k m le := hd.snip_split db.symm x le
  layout x y l ne hl := by
    obtain ⟨_, h⟩ := performance l hl
    have height : ∀ᶠ p : ℕ in atTop, l.h ≤ Real.log p :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop l.h)
    filter_upwards [dy_tendsto.eventually height, dy_tendsto.eventually h] with k ht hk
    exact layout he hd db ds ne l k (fun z => (hl.sash.le z).trans ht) hk.1
  span l hl := by
    obtain ⟨m, h⟩ := performance l hl
    exact ⟨m, h.mono fun _ hp => hp.2⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Equation
