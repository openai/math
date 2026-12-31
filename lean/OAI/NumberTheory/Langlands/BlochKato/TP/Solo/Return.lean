module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Keeper
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Deliver
public import OAI.NumberTheory.Langlands.BlochKato.TP.Fanfare.Festal.Procession
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Finite
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Transit

/-!
# Returning from a temperature measurement

Presaturation charge of Arch solution rank against the finite score.
If sufficiently high, we attain the ceiling.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Crown Fanfare Palace Scale Studio _root_.Filter

variable {ep : Unit} [Epoch ep]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ I d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype I] [DecidableEq I] [Fintype d]
  [DecidableEq d] [Nonempty Δ] [Nonempty I] {c : Cargo K p Δ I d}

variable (troupe : Troupe R True) (cert : Certified R) (header : Header R c)
  {S : Finset (Place ℚ)} {r : ℕ}

include troupe cert header

/-- Fix a solution source with local maps into the ports. Earn the
inequality via transit into a finite test. -/
private theorem fixed_test {A : Aura K} {e : Court A.S}
    (z : Zenith R c.χ A e) (tr : Routes c S) (a : Axes A.b)
    (f : Orb z.sound c.q S) (d₀ : Dress e tr) (seed : c.ink.Seed archSpot r)
    {X : Type} [AddCommGroup X] [Module A.Z.R X] {m : Mooring A.Z (Seam K) X}
    {seat} (tiller : Tiller a f c.R m 0 seat)
    {w : ℕ} (lo : w ≤ A.Z.length X) :
    (w : ℝ) ≤ 2 * (score a e.B tr.safe c.ink - r) := by
  obtain ⟨read, -, inj⟩ := tiller.listens
  obtain ⟨b, pres, bound⟩ :=
    (cert.transit troupe.tag header z tr a f d₀ seed read inj).exists
  obtain ⟨α, gift⟩ := pres.get
  obtain ⟨_, step⟩ := (bound α gift (d₀.main.gallery A.T a).first).exists
  exact step.earns lo

variable (kp : Keeper R) (pw : Powered R)
  {D : Cadre K} {dye : D.Pigment} {B : Braid D dye} {W : D.Swivel dye}
  {T : TanShift D.E} {Ω : Zoom T.target}

local notation "A" => W.aura (T.zoom Ω)

include kp pw
variable [ContactMarginal K] [PrimeDistribution K] [R.Valid]

private theorem at_zenith {e : Court (A).S}
    (z : Zenith R c.χ A e) (tr : Routes c S) (a : Axes D.b)
    (seed : c.ink.Seed archSpot r)
    (ch : Charged R W c.q S) (sa : Sailing c.R c.q)
    (win : (Gait.window S).Nonempty)
    (av : Visit.Apparent (D.baseline S) B T (c.R.radar R S))
    {w : ℕ}
    (lo : w ≤ (((D.baseline S).orchestra B T (c.R.radar R S)).auditorium a.J).rank) :
    (w : ℝ) ≤ 2 * (score a e.B tr.safe c.ink - r) := by
  obtain ⟨f⟩ := troupe.summit.ascend troupe.pixel z.sound z.lights.face tr.taxed
  obtain ⟨d₀⟩ := Dress.nonempty troupe.cafe e tr
  obtain ⟨fin, _, tiller⟩ := kp.pilots (U := Ω) pw ch sa win av a f
  exact fixed_test troupe cert header z tr a f d₀ seed tiller
    (lo.trans (ACloud.temp_length _ Ω fin).ge)

variable [StabProjection K] [ArtinContact K]
variable [PeriodRings]

omit troupe cert header kp pw [PeriodRings] in
open Classical in
private theorem windows :
    ∀ᶠ S in atTop, (Gait.window S).Nonempty :=
  (eventually_ge_atTop {.finite (Wind.place ⟨2, Nat.prime_two⟩)}).mono fun _ h ↦
    ⟨_, Finset.mem_erase.mpr ⟨by simp, h (Finset.mem_singleton_self _)⟩⟩

/-- Earn full height if visibility and enough Arch rank are available at trials. -/
public theorem settle (Ω : Zoom T.target)
    {H : HilbRep (TimeGroup K)} {J : Type} [Fintype J] [DecidableEq J]
    {m : J → Mode c (Δ × Fin 2)} {t : Toy 2} {u : Toy p}
    (h : Festal H m t u r)
    (lights : Launch.Lights R c.χ (W.aura (T.zoom Ω)))
    (rings : ∃ (G : ℕ → Local.Globe) (g : D.Gnomon G), (∀ i, (G i).Works) ∧ g.Balanced dye)
    (sample :
      ∀ {S}, Armor.Safe p S → Charged R W c.q S → Sailing c.R c.q →
        (Gait.window S).Nonempty →
        ∀ a : Axes D.b,
          Visit.Apparent (D.baseline S) B T (c.R.radar R S) ∧
            ↑(total m) ≤
              (((D.baseline S).orchestra B T (c.R.radar R S)).auditorium a.J).rank) :
    total m = 2 * altitude (pRep h.legal.sound.globalRep) := by
  obtain ⟨e,z⟩ := troupe.morning.atDawn lights rings
  obtain ⟨a⟩ := Axes.nonempty e.ready.rendered
  have cap := h.ceiling _ _ e.B _ e.checked (e.benchmark 2 Fact.out) (e.benchmark p Fact.out)
  obtain ⟨S, ceil, win, tr, safe⟩ :=
    (cap.and (windows.and (Routes.often troupe.pixel.tax h.legal))).exists
  have ch : Charged R W c.q S :=
    ⟨lights.stage.fixture, lights.stage.ok, lights.face, tr.taxed⟩
  have sa : Sailing c.R c.q := ⟨h.legal.sound, h.legal.lesser⟩
  obtain ⟨av, lo⟩ := sample tr.safe ch sa win a
  have price := at_zenith troupe cert header kp pw z tr a h.seed ch sa win av lo
  have upper := price.trans (ceil _ _ _ (throws a e.B safe t.ink)
    (throws a e.B tr.safe u.ink) (throws a e.B tr.safe c.ink)
    (troupe.coal z.sound a safe tr.safe t u h.two h.other))
  exact le_antisymm (by exact_mod_cast upper) h.ht

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
