module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sparkler
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Prize.Medal
public import OAI.NumberTheory.Langlands.LatticeModifications.SunDial
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.Compass

/-!
# Building prizes from all live axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.Filter LatticeModifications Supply PIT
open scoped Ac

namespace Prize

open Forge

variable
    {I : Type} {M : Machine I}

section
variable {F : Face} {e : Edict M Idle F}

private theorem along (hd : e.head = bareHead F) (w : Qty) :
    e.head.lab (I := I) (w.path 1) = F.pack w := by
  rw [hd]
  change F.pack ((1 : ℚ) • w) = _
  rw [one_smul]

private theorem sun (ne : F.Nonempty) (z : F → ℚ)
    (hz : (bareHead F).cone.Pos (Lab.qr z)) : F.Sunray (F.extend z) := by
  -- As in Emission.Years.Age.resourced
  have zpos (c : F) : 0 < z c := by
    have : (0:ℝ) < ↑(z c) := hz c
    exact_mod_cast this
  refine ⟨F.supports_extend z, Face.extend_nonneg (fun c => (zpos c).le), fun eq => ?_⟩
  obtain ⟨c,hc⟩ := ne
  have g := F.pack_extend z
  rw [eq, map_zero] at g
  exact (zpos ⟨c,hc⟩).ne (congrFun g _)

theorem bare [BurstLaw] [WheelLaw] [DialLaw] [e.st.U.CI]
    (basic : e.Basic) (hd : e.head = bareHead F) (ne : F.Nonempty)
    (s : ℕ → ℕ)
    (each : ∀ w, F.Sunray w → ∃ p, Offers e p w.path ∧ p.n = w.height s) :
    Prize e (F.light s) F.cone := by
  have rim : e.stencil 0 (fun a => (F.rays a).path) = F.window F := by
    unfold Edict.stencil Face.window
    congr 1
    · rw [hd]
      rfl
    · funext a
      exact along hd _
  refine win basic ?_ (fun a => (F.rays a).path) ?_ ?_ ?_
  · intro z hz
    have ray := sun ne z (hd ▸ hz)
    obtain ⟨p,o,h⟩ := each _ ray
    exact ⟨p, _, o, h.trans_le (ray.le s), (along hd _).trans (F.pack_extend z)⟩
  · intro a
    obtain ⟨p,o,-⟩ := each _ (F.sun_rays a)
    exact ⟨p,o⟩
  · rw [rim, Face.window_route, Face.route_self, hd]
    exact Lab.Route.enters_id _
  · rw [rim]
    exact F.window_covers

end

open Wall Teller

variable {F : Face} {R : Roster} {S : Wall.Shape R} {Q : Counter S F}
variable {e : Edict M Q.Yaw Q.ι} {n : ℕ} {s : Sparkler M Q.Yaw}

lemma alongYaw (hd : e.head = Q.ledger.heading) (z) :
    e.head.lab (I := I) (rate (Q.ledger.width z) (Q.ledger.yaw z) 1) = z := by
  rw [hd]
  change Q.ledger.label ((1 : ℚ) • _) ((1 : ℚ) • _) = _
  rw [one_smul, one_smul, Ledger.label_self]

lemma offersPaid (hd : e.head = Q.ledger.heading) (h : s.Empowers e n)
    {x b} (u : Q.ledger.live x b) :
    Offers e (s.axis n x b) (rate x b) :=
  ⟨rfl, h.bright (by rw [hd]; exact u) le_rfl, fun E k => h.stock E k⟩

theorem paid [BurstLaw] [WheelLaw] [DialLaw] [e.st.U.CI]
    (basic : e.Basic) (hd : e.head = Q.ledger.heading) (healthy : Q.Healthy)
    (ledger : Q.ledger.Valid) (h : s.Empowers e n) : Prize e n Q.footing.cone := by
  have g : Spans (e.stencil 0 (spokes I Q)) Q.footing.cone e.head.cone := by
    unfold Edict.stencil
    rw [hd]
    exact spans_spokes Q healthy
  refine win basic ?_ _ ?_ g.enters g.covers
  · intro z u
    rw [hd] at u
    exact ⟨_, _, offersPaid hd h (ledger.openAt_of_pos u), le_rfl, alongYaw hd z⟩
  · intro a
    exact ⟨_, offersPaid hd h (healthy.open_footing _ a.property)⟩

end Prize

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
