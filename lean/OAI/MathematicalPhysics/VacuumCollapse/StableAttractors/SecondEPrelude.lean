module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPiece
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Geometric inputs to transport

Prelude to applying the estimates of OpticAPI.
`Piece.optic` puts the repetition, damping, scale behavior and ray
frequency bounds together; it doesn't need the full background.
Also a rate-window conversion (`CoreModel.window`) and log-scale
shift formula. For applications see e.g. WaveAPI, where we produce
`Red` and `Blue` from station optics.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Cyl

namespace ER.Piece

variable {k : ℕ∞} {bc : Wave.Boundary} {a b P : ℝ} {p : Settings} {g : TenF}

theorem optic (h : Piece k bc 1 a b P p g)
    {c l u : ℝ} (hk : 4 ≤ k) (hg : ∀ x ∈ tube 1, GoodAt 4 (tensor g) x)
    (hs : p.scale = [])
    (hl : ∀ x ∈ tube 1, p.ell (x + X.cons P 0) = p.ell x + c * P)
    (hd : ∃ n, COn ⊤ n (tube 1) ∧ Periodic n P ∧ ∀ x ∈ tube 1,
      ((p.repeated a P).freeze g).Damped g n x)
    (hf : Freq (tensor g) (tube 1) l u)
    (hlo : -1 ≤ l) (hhi : u ≤ 1) :
    ((p.repeated a P).freeze g).Optic g P c l u := by
  obtain ⟨_, _, hm⟩ := h.seamed
  obtain ⟨n, hn, hp, hd⟩ := hd
  have hper := (h.periodic.rep_link a h.pos).freeze (.of_eq (funext h.periodic_g))
  refine {
    period := h.pos
    good := hg
    periodic := h.periodic_g
    a := (hm.a_reg h.base g).lower hk
    lam := by rw [h.periodic.rep_lam]; exact fun _ _ => contDiffAt_const
    f := (hm.f_reg h.base g).lower hk
    periodic_a := congrFun hper.a.shift_eq
    periodic_lam := congrFun hper.lam.shift_eq
    periodic_f := congrFun hper.f.shift_eq
    log := ⟨p.ell, h.base.ell.lower le_add_self, hl, ?_⟩
    damp := ⟨n, hn.lower le_top, hp, hd⟩
    freq := hf
    low := hlo
    high := hhi }
  intro x _
  rw [hm.channels.rep_a hs]
  rfl

end ER.Piece

theorem Cyl.ell_shift (s : Side) (P : ℝ) (x : X 4) :
    ell s (x + X.cons P 0) = ell s x + s.sign * P := by
  cases s with
  | inner =>
    simpa [echo, Side.sign, sub_eq_add_neg] using (ell_good 1 P).shift .inner x
  | outer =>
    simpa [echo, Side.sign] using (ell_good 1 (-P)).shift .outer x

theorem CoreModel.window {m : CoreModel} {r : ℝ}
    (h : |m.s - (r + 1/2)| < 1/10) : |1 / m.v.κ - r| < 1/10 := by
  rwa [show m.s - (r + 1/2) = 1 / m.v.κ - r by unfold s Rates.s; ring] at h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
