module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Provision
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Rigging.Pilot
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Clutch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Step.Redemption

/-!
# From winch certificates to sleeve certificates
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications.Sweep _root_.CategoryTheory UpperHalfPlane

noncomputable section

/-! Use a fixed schedule and plan. All labels, pilots, dash
constants are fixed before requesting steps at high accuracy. -/

private structure Logbook where
  mesh : Mesh
  r : Schedule
  R : Rigging
  C : ℝ
  M : ℝ
  g : ℝ
  cap : 1 ≤ C
  budget : 1 ≤ M
  size : 16 ≤ g

private abbrev Logbook.plan (b : Logbook) : Plan where
  mesh := b.mesh
  G := b.r.G
  C := fun _ => b.C
  C_one := fun _ => b.cap
  M := b.M
  M_one := b.budget
  c := b.g
  c_ge := b.size

variable [Probe.PricingAPI]
variable {b : Logbook}

/-- Fee paid for a transfer meeting tolerance η at label n.
Also buys a preparation if firing. -/
private def Logbook.Buys (b : Logbook) (n : ℕ) (η ε : ℝ) : Prop :=
  ∀ {X Y : Davit} (w : Winch X Y (b.r.G.label n)) (c : Cable b.r.G.d X.dial Y.dial),
    w.Power b.R c η ε →
    ∃ D : ℝ,
      Advance b.r.G n (w.x.port b.r (n+1)) (w.y.port b.r n) b.C D η w.β ∧
      ∀ Γ₀,
        Transfers n η (X.shelf Γ₀ b.r (n+1)) (Y.shelf w.readY b.r n) w.S ∧
        ∀ (a : Bow X.Act) k, w.Fires c a η b.g k →
          Launch b.r.G n (w.y.port b.r n) b.C D (X := X.slot Γ₀) w.S
            (fun f v => miss (X.P I) f (a.β.app v))

private def Logbook.Cleared (b : Logbook) : Prop :=
  ∀ n, n ≤ b.plan.N → ∀ η, 0 < η → ∃ ε, 0 < ε ∧ b.Buys n η ε

private lemma cleared (size : b.plan.N < b.r.size)
    (pilot : b.R.Pilots b.r) (dash : Dash b.r b.C) :
    b.Cleared := by
  intro n hn η pos
  obtain ⟨ε, p, ask⟩ := pilot.2.2 n η pos
  refine ⟨ε, p, ?_⟩
  intro X Y w c h
  obtain ⟨s, ξ, taut, small, heard⟩ := h.ready
  obtain ⟨pr, lock⟩ := ask (X := w.x) (Y := w.y) c s ξ taut h.aperture h.offset
    small h.label (hn.trans_lt size)
  have live : c.Live s b.r.m := pilot.2.1.symm ▸ taut.toLive
  obtain ⟨π, cert⟩ := h.holds
  obtain ⟨sm, D, _, launch, advance⟩ := dash
    (X := w.x) (Y := w.y) (β := w.β)
    ⟨h.integralX, h.reports⟩ ⟨h.integralY, s, heard⟩ live heard pr
    ⟨cert.gives rfl, cert.exact, π, cert.shows, cert.source, cert.square⟩
  exact ⟨D, (advance _ pos.le lock h.seed).1, fun _ =>
    ⟨⟨cert.exact, Drift.sends (sm 0), h.drift, h.passes⟩, fun _ _ F => launch _ F.routed⟩⟩

variable {D : ℕ → Davit}

private def Logbook.Strides (b : Logbook) (D : ℕ → Davit)
    (mark : ∀ n, (ℕ → (D n).Act) → Prop) : Prop :=
  ∀ n, n ≤ b.r.G.d + 4 → ∀ Γ η, 0 < η → ∀ k, 0 < k →
    ∃ Z Γ', ∃ s : Step b.plan n ((D (n+1)).shelf Γ b.r (n+1))
        Z ((D n).shelf Γ' b.r n), ∃ N,
      s.Backing N ∧
      s.Ready η k ∧
      (2 ≤ n → s.Quiet) ∧
      (n = 1 → mark n (s.L.obj ∘ N)) ∧
      (n = 0 → ∀ u, mark (n + 1) u → s.Insured N u)

private lemma strides (ok : b.Cleared) (arm : Armed D b.r.G b.mesh b.R) :
    ∃ mark, b.Strides D mark := by
  obtain ⟨mark, ask⟩ := arm.2
  refine ⟨mark, ?_⟩
  intro n hn Γ η p k hk
  obtain ⟨ε, pos, buy⟩ := ok n (hn.trans (Nat.le_succ _)) η p
  obtain ⟨Z, w, c, θ, P, power, sv, quiet, stamp, record⟩ := ask n hn η ε p pos k hk
  obtain ⟨a, advance, h⟩ := buy w c power
  let Zi := Z.shelf w.readX b.r (n+1)
  let s : Step b.plan n ((D (n+1)).shelf Γ b.r (n+1)) Zi ((D n).shelf w.readY b.r n) :=
    ⟨θ, w.S, w.L, w.β, a, fun j => Wraps Z.Q (P j)⟩
  have stock : s.Backing P := ⟨sv.proto, sv.narrow, power.seed.1, fun r => r⟩
  refine ⟨Zi, w.readY, s, P, stock, ?_, fun n2 => stock.quiet (quiet n2), stamp, record⟩
  exact ⟨sv.spread .., (h _).1, advance,
    stock.mass, stock.tight sv.tight, stock.low, sv.cover⟩

omit [Probe.PricingAPI] in
private lemma runner {mark : ∀ n, (ℕ → (D n).Act) → Prop}
    (h : b.Strides D mark)
    (bound : ∀ v, |(D 0).y v| ≤ b.M * ((D 0).P I).mass v) :
    ∀ n, n ≤ b.r.G.d + 3 → ∀ Γ, CanRun b.plan n ((D (n+2)).shelf Γ b.r (n+2)) := by
  intro n
  induction n with
  | zero =>
    intro _ Γ η p k hk
    obtain ⟨Z, Γ', s, _, hs, ready, _, stamp, _⟩ := h 1 (by omega) Γ η p k hk
    refine ⟨_, _, s, ready, ?_⟩
    intro η' p' k' hk'
    obtain ⟨_, _, t, _, ht, ready', _, _, read⟩ := h 0 (Nat.zero_le _) Γ' η' p' k' hk'
    exact ⟨_, _, t, ready',
      Step.redeem hs ht ready' ⟨_, bound⟩ (read rfl _ (stamp rfl)), bound⟩
  | succ n ih =>
    intro hn Γ η p k hk
    obtain ⟨_, _, s, _, _, ready, quiet, _⟩ := h (n+2) (by omega) Γ η p k hk
    exact ⟨_, _, s, ready, quiet (by omega), ih (by omega) _⟩

private lemma prepare {X : Davit}
    (ok : b.Cleared) (arm : Armed D b.r.G b.mesh b.R)
    (bound : ∀ v, |(D 0).y v| ≤ b.M * ((D 0).P I).mass v)
    (prep : Maneuver X (D b.plan.N) b.r.G b.R b.g) :
    ∃ Γ, ApproxCalendar b.plan (X.shelf Γ b.r (b.plan.N + 1)) := by
  -- Starting reading is immaterial.
  obtain ⟨w₀, _⟩ := prep 1 1 one_pos one_pos 1 Nat.one_pos
  refine ⟨w₀.readX, ?_⟩
  obtain ⟨_, h⟩ := strides ok arm
  intro η p k hk
  obtain ⟨ε, pos, buy⟩ := ok _ le_rfl η p
  obtain ⟨w, c, a, power, f⟩ := prep η ε p pos k hk
  obtain ⟨d, _, step⟩ := buy w c power
  obtain ⟨tr, launch⟩ := step w₀.readX
  refine ⟨(D b.plan.N).shelf w.readY b.r b.plan.N, ⟨a, w.S, d⟩,
    ?_, runner h bound _ le_rfl _⟩
  exact ⟨f.quick, f.loss, f.passive, f.move, f.passesA, f.passesT, tr, launch _ _ f⟩

public theorem providedAPI [DashAPI] : ProvidedAPI where
  ready {X} q := by
    obtain ⟨μ, G, R, D, g, layers, rig, arm, hg, prep⟩ := q
    obtain ⟨M, hm, bound⟩ := arm.1
    obtain ⟨w, k, pilots⟩ := rig.ready G (G.d + 6)
    obtain ⟨C, cap, dash⟩ := DashAPI.dash pilots.1
    let b : Logbook :=
      ⟨μ, ⟨G, R.meter, w, k, G.d + 6⟩, R, C, M, g, cap, hm, hg⟩
    have ok : b.Cleared := cleared (Nat.lt_succ_self _) pilots dash
    obtain ⟨_, z⟩ := prepare ok arm bound prep
    exact ⟨b.plan, _, _, _, layers, z⟩
