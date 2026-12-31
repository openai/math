module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Revue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Aperture
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Flyer
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Slow
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Takeoff

/-!
# Revue at the table

Close out SSP offers: drift-compatible flint.

First, at Lab scale replay upgrade frequencies via warm panels.
Then, at table scale, the compatible move for bell analysis is
the air PEG. Since panel motion is available for any such peg,
display identification with the guessed Socket becomes literal.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

open _root_.CategoryTheory LatticeModifications _root_.Filter _root_.Topology Telemetry Supply

section

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

lemma poles [HasDonors g K] (q : Aero.Pole g K) :
    ∃ p : ℕ → Aero.Pole g K, (∀ j, q.d.p ≠ (p j).d.p) ∧
      ∀ S : Finset Nat.Primes, ∀ᶠ j in UFrame.omega.f, (p j).d.p ∉ S := by
  have h (n : ℕ) : ∃ p : Aero.Pole g K, q.d.p ≠ p.d.p ∧ (n : ℝ) < p.d.P := by
    obtain ⟨d, h₁, h₂, h₃⟩ := HasDonors.exists g K 1 (insert q.d.p g.S₀) n
    rw [Finset.mem_insert, not_or] at h₁
    exact ⟨⟨d, h₁.2, h₃⟩, Ne.symm h₁.1, h₂⟩
  choose p n b using h
  refine ⟨p, n, fun S => UFrame.omega_le_atTop ?_⟩
  obtain ⟨B, hB⟩ := (S.finite_toSet.image
    (fun x : Nat.Primes => Real.log (x : ℕ))).bddAbove
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)]
    with j hj hw
  exact (hj.trans_lt (b j)).not_ge (hB (Set.mem_image_of_mem _ hw))

lemma motion_sep {A I : Type} {U : UFrame I} {k : I → A → ℤ}
    (d : Donor K) (hk : Lags.Escapes U k) (a b : Option A) (ne : a ≠ b) :
    Tendsto (fun i =>
        |(Hall.extend (d.frobs (k i)) a).1.toAdd - (Hall.extend (d.frobs (k i)) b).1.toAdd|)
      U.f atTop := by
  let e (i : I) (a : Option A) := a.elim 0 (k i)
  have t (i : I) (a : Option A) : (Hall.extend (d.frobs (k i)) a).1.toAdd = e i a * d.P := by
    cases a with
    | none => simp [Hall.extend, e]
    | some a =>
      change ((d.F ^ k i a).1).toAdd = _
      simp [d.time, e, Donor.P]
  simp only [t, ← sub_mul, abs_mul, abs_of_pos d.P_pos, ← Int.cast_sub, ← Int.cast_abs]
  apply Tendsto.atTop_mul_const d.P_pos
  apply tendsto_intCast_atTop_atTop.comp
  rcases a with _|a <;> rcases b with _|b
  · cases ne rfl
  · simpa [e, Function.comp_def] using tendsto_abs_atTop_atTop.comp (hk.high b)
  · simpa [e, Function.comp_def] using tendsto_abs_atTop_atTop.comp (hk.high a)
  · exact hk.sep (by simpa using ne)

end

open scoped Ac
open Galley Galley.Brine SSP Arch

open ArithmeticIntersections Arith FundamentalCurve GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g)

variable {Λ : Type} [Finite Λ] {I J Δ : Type} {q : Aero.Pole g W.T.K} {p : J → Aero.Pole g W.T.K}
variable (U : UFrame I) (V : UFrame J) (ws : Routes p q I) (A : UFrame Δ)
  {E : Estate (straight W.street .direct)} {b : Spark g} {c : Multiplier}
  {core : W.store.Region} {m : W.store.Move} {hm : Snug (tile W.hall) m}
  {r : Race Λ (dial U V) W.rdress.console.w}

abbrev scene (S : Finset Nat.Primes) :
    SSP.Chart (dial U V).Field (W.gdress S (.last g.N_pos)).position W.rdress.position :=
  streak W S (.last g.N_pos) fun j => (ws j.1).cup.sked.wind j.2

abbrev knobAt (hm : Snug (tile W.hall) m) :
    Knob (W.street.R.years Unit) (Shelf W.rdress.console.w) :=
  Arch.dial W.hall W.rdress hm

variable [W.B.Valid] [W.T.Valid] [ArenaAPI] [WinningPolicy W.T.K]
variable {U V ws}

theorem encore (years : W.Executed)
    (fresh : ∀ S : Finset Nat.Primes, ∀ᶠ j in V.f, (p j).d.p ∉ S)
    (h : Revival E b c U V ws (knobAt W hm) r)
    (bank : W.store.Bank core) :
    r.Offers (scene W U V ws g.S₀) core := by
  have esc (j : J) :
      W.T.Escapes (Hall.extend ∘ (ws j).cup.sked.wind) (cupF U).f :=
    motion_sep _ (h.ok j).cup.right.primary.escapes
  have : (dial U V).fieldF.CI := by
    have := h.ci
    change (V.bind fun _ => cupF U).CI
    infer_instance
  refine offers W g.S₀ (.last g.N_pos) _ esc h.source ?_ bank
  filter_upwards [eventually_ge_atTop g.S₀] with S ss
  unfold Race.Recovery
  refine (fresh S).mono fun j away f a clear => ?_
  refine h.silent ss (years.upgrade subset_rfl ss _) j away a (fun l => ?_)
  have beam := fly_beam W S (.last g.N_pos) _ _
    (years.seal.fly ss ((h.ok j).lab_fly away))
  exact ⟨_, left_tune W S _ mainU (cupF U) (ws j).cup.sked.wind
    (esc j) beam hm (f l) (a l) (clear l) _ _ _⟩

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

open LatticeModifications Emission Supply Lab Telemetry Galley Galley.Brine SSP Arch
open scoped Ac

open Couture

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} {D : ChartBook Ω} {k : PackOn D K}
  {S₀ S : WireSys K} {d₀ : RankDress S₀ k} {d : RankDress S k}
variable {I J : Type} {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
  {t₀ : Trip d₀ U} {t : Trip d V} {T : Theme I} {T' : Theme J} {L : Layout Ω}
  (p : Port (harbor d₀ t₀) T) (p' : Port (harbor d t) T')
  {b : U.Branch V} (a : Shift (p.years L) b (p'.years L))
  {Λ : Type} {c : Seal.Mode} {F : Face} {i : T.Records} {j : T'.Records}
  {m : Ω.Move} (hm : Snug L m)

private abbrev chimes (x : Dish Λ (p.years L) U c F i) :
    Bell Λ (vessel p L c F i) := ⟨x.J, x.u⟩

lemma runways
    {g : Gate t₀.stock t.stock} (carry : g.Carries b.base)
    {c : SSP.Chart J d₀.position d.position}
    (reading : g.Reads (h := d₀.console.scales) (k := d.console.scales) b.base c)
    (h : ∀ i j, ∀ᶠ x in U.f, ∀ good,
      Sunlit d₀ d c ((a.calendar.scope i j).foot x good).src) :
    Runways p p' a g :=
  ⟨castor d₀ d (b := b) reading,
   fun i j whole => takeoff d₀ d (b := b) reading carry _ whole (h i j)⟩

variable [U.CI] [V.CI] [Ω.Pulls] [DG.Db.Law] [PrismLaw] [Probe.PricingAPI]
  [PIT.Rollout.Tools] [InkLaw] [WakeLaw]

theorem refrain_of_display [Finite Λ] {core}
    {g : Gate (harbor d₀ t₀).W (harbor d t).W} (h : Prize Λ g b.base core)
    {x : Dish Λ (p.years L) U c F i} {y : Dish Λ (p'.years L) V c F j}
    {z : F → ℂ} {q : (vessel p' L c F j).D.Obj → ℂ}
    (hz : z ∈ (orth F).tube) (high : ∀ i, 1 ≤ (z i).im)
    (move : Air x y a)
    (run : Runways p p' a g)
    (display :
      let B := vessel p' L c F j
      let P := server y (B.price z) q (knob d p' hm)
      ∀ cmd, (∀ u, cmd (entry (v := d.console.scales) t u) = P.play u) →
        g.Equalizes core (replay P cmd) → h.Pattern (replay P cmd)) :
    Refrain p p' a core hm c F i j q := by
  refine ⟨Λ, ‹_›, g, h, run, z, hz, high, fun R perm peg =>
    ⟨peg.iso, socket_drift p p' R perm peg, chimes p x, chimes p' y, move peg, ?_⟩⟩
  let B := vessel p' L c F j
  let new := (chimes p' y).panel hm (B.price z) q
  refine display new.play (fun u => ?_)
  exact congrArg B.D.triCat.packMor (chime_raw perm.right hm u)

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

open LatticeModifications Emission Supply Lab Telemetry Galley Galley.Brine SSP Arch
open scoped Ac

open ArithmeticIntersections Arith FundamentalCurve GlobalLanglandsGroup

section
variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g)

variable {Λ : Type} [Finite Λ] {I J Δ : Type} {q : Aero.Pole g W.T.K} {p : J → Aero.Pole g W.T.K}
variable (U : UFrame I) (V : UFrame J) (ws : Routes p q I) (A : UFrame Δ)
  {E : Estate (straight W.street .direct)} {b : Spark g} {c : Multiplier}
  {core : W.store.Region} {m : W.store.Move} {hm : Snug (tile W.hall) m}
  {r : Race Λ (dial U V) W.rdress.console.w}

private lemma beam (years : W.Executed)
    (ok : ∀ j, (ws j).OK U) :
    Beam W.hall (dress W) W.rdress
      (streak W g.S₀ (.last g.N_pos) (timing ws Δ).wind) (tableShift U V A (traffic W) ws) :=
  fly_beam W g.S₀ _ _ _
    (years.seal.fly subset_rfl ((timing_ready ws V A ok).fly q.good))

variable [W.B.Valid] [W.T.Valid]
variable [DG.Db.Law] [PrismLaw] [Probe.PricingAPI]
  [PIT.Rollout.Tools] [InkLaw] [WakeLaw] [ArenaAPI] [WinningPolicy W.T.K]
variable {U V ws}

private theorem perform (years : W.Executed)
    (fresh : ∀ S : Finset Nat.Primes, ∀ᶠ j in V.f, (p j).d.p ∉ S)
    (hne : ∀ j, q.d.p ≠ (p j).d.p) (ci : V.CI)
    (h : Revival E b c U V ws (knobAt W hm) r)
    (bank : W.store.Bank core) :
    ∃ (Δ : Type) (A : UFrame Δ), Repertoire W E b c U V ws A core hm := by
  obtain ⟨Δ, A, delay, offer⟩ := encore W years fresh h bank
  refine ⟨Δ, A, h.ci, ci, delay, hne, h.ok, h.fits, h.withdraws A, fun s t => ?_⟩
  obtain ⟨gate, carries, ⟨reading⟩, prize, wins⟩ := offer s t
  have := main_ci
  have := h.ci
  obtain ⟨x, y, z, move, tubo, high, reg, cap, matchPanel⟩ := h.finalists A
  refine refrain_of_display _ _ _ _ prize tubo high move ?_ ?_
  · refine runways _ _ _ carries reading (fun i j => ?_)
    exact (beam W U V ws A years h.ok).mono (fun _ a good => a _ _ good)
  · intro B P cmd heq
    exact wins (replay P cmd) cap reg (matchPanel _ t cmd heq)

end

variable [DG.Db.Law] [PrismLaw] [Probe.PricingAPI]
  [PIT.Rollout.Tools] [InkLaw] [WakeLaw] [ArenaAPI]

theorem revue [RevivalAPI] : RevueLaw where
  opens := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ W _ _ _ _ _ _ _ q _ _ years sum fare plays hush short prize bank hm
    obtain ⟨p, ne, esc⟩ := poles q
    obtain ⟨I, U, ws, Λ, fin, r, h⟩ :=
      RevivalAPI.awakes (k := knobAt W hm) sum fare plays hush short (dial_full ..)
        prize UFrame.omega p ne
    exact ⟨I, U, p, ws, perform W years esc ne inferInstance h bank⟩
