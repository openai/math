module

public import OAI.NumberTheory.BSD.C04.E.Vertical
public import OAI.NumberTheory.BSD.C04.Vertical
public import OAI.NumberTheory.BSD.C04.ProbeLaw
public import OAI.NumberTheory.BSD.C05.Flags.More

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

open C02 C04

lemma C04.GRW.vol_coord (b : GRW) (K : NF) :
    (b.coord K).vol K = (b.W : ℝ)⁻¹ := by
  rw [Coord.vol, GRW.mult_coord, mul_inv, mul_assoc, inv_mul_cancel₀, mul_one]
  exact_mod_cast K.deg_pos.ne'

lemma C04.GRW.tape_rate (b : GRW) (K : NF) :
    ((b.coord K).tape K b.W).rate = 1 := by
  have h : (0 : ℝ) < b.W := by exact_mod_cast b.W_pos
  rw [Coord.tape_rate, ← Coord.vol, GRW.vol_coord, max_eq_left h.le, inv_mul_cancel₀ h.ne']

namespace C02.Hub
section

variable {C : ℝ} {b : GRW} {K : NF} (H : Hub C (b.scale K) K)

/-- Initial tape (first ambient at a component). -/
abbrev firstTape := H.tapeCA (b.coord K) b.W

lemma total_first : total H.firstTape.L = 1 :=
  (H.vol _).trans (b.tape_rate K)

/-- Join over colors; used at different tape widths. Intended for usable
boxes, labels defined over K, and valid selectors; default values elsewhere
won't matter. -/
def hdown (E : Geo) (w : ℝ) (B : Box) (c : Selector) (P : Fin b.g → Pt) :
    DownRep B.h b.spans (H.T (b.coord K) w).Cut :=
  Classical.epsilon fun D ↦ ∀ (hc : c.Ok K) (d), D.cut d = ⨆ g ∈ c.colors hc,
    (H.vdown E (b.layout K) w B ⟨K,g⟩ (fun i ↦ (Tint.mk K g).vert E (P i))).cut d

/-- Answers at the initial tape. -/
def probes (E : Geo) : Probes b H.firstTape.L where
  digit p := assemble _ fun t ↦ H.prim (b.coord K) b.W p (b.W * (1-t))
  rep := H.hdown E b.W

end

class ProbeAPI : Prop where
  probes_law {C : ℝ} {b : GRW} {K : NF} (H : Hub C (b.scale K) K)
      (E : Geo) (hC : 0 ≤ C) :
    ProbeLaw E (jetBound C E) b H.firstTape (H.probes E)

  scut_digit {C : ℝ} {b : GRW} {K : NF} (H : Hub C (b.scale K) K)
      (E : Geo) (p : Nat.Primes) (t : ℝ) :
    scut ((H.probes E).digit p) t = H.prim (b.coord K) b.W p (b.W * (1-t))

  probes_tint {C : ℝ} {b : GRW} {K : NF} (H : Hub C (b.scale K) K)
      {E : Geo} {B : Box} {c : Tint} {P : Fin b.g → Pt}
      (hw : B.m ≤ b.W) (hc : c.F ≤ K) (hP : ∀ i, P i ∈ Defined E c.F.field) :
    (H.probes E).rep B (.tint c) P =
      H.vdown E (b.layout K) b.W B c (fun i ↦ c.vert E (P i))

export ProbeAPI (probes_law scut_digit probes_tint)

end C02.Hub
end OAI.NumberTheory.BSD
