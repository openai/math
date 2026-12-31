module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Blip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rectangular.Screen
import OAI.NumberTheory.Langlands.BlochKato.TP.Light.CombPie

/-!
# Existence of hit in finite row
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio Light

variable [Burst]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} {r : Radar K J} [r.R.Valid] {D : Cadre K} {U : Coef}
  {x y p : ℕ} {e : Seam K} {b v : ℕ →₀ Pole K}

lemma hit_exists (h : (D.rect U).OK r.R.catalog.pulse)
    (ne : x ≠ y) (read : r.Reads p e (r.comb p e))
    (pay : b + Finsupp.single x (Pole.pin K (sticker r.S p)) ≤ v)
    (hx : r.span p e < D.b x + Pole.width (v x))
    (hy : r.span p e < D.b y + Pole.width (v y))
    {z} (hz : z ∈ D.X U b)
    (i j : J) :
    ∃ c, Hit r D U x y p e v i j z c := by
  let f := (D.rect U).film x y
  have w : f.Wide (r.comb p e).r v := by
    constructor
    · change _ < ((D.rect U).weight v).w x
      rw [Rectangular.weight_w]
      exact (le_abs_self _).trans_lt hx
    · change _ < ((D.rect U).weight v).w y
      rw [Rectangular.weight_w]
      exact (le_abs_self _).trans_lt hy
  have le : b ≤ v - f.cut (r.comb p e).bill := by
    rw [Comb.bill, read.side, read.fee, Film.cut_x]
    exact le_sub_iff_add_le.mpr pay
  obtain ⟨c, a, t⟩ := (h.litPulse ne).stitch read.ok w (fun t => r.sample p e i j t • z)
    (fun _ => zsmul_mem (h.mono le hz) _)
  exact ⟨c, a, t⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
