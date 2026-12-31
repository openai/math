module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Exhibition
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Performance
import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Wing

/-!
# Interpreting acute prizes
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open Crown Scale _root_.Filter
open scoped ENNReal

private def exactLengths {E : Point} (s : Scroll E) (h r : ℕ) : Prop :=
  E.length s.H = (h : ℝ≥0∞) + r ∧ E.length s.Y = h

private lemma peel_lengths {E : Point} (v : Vial E) (H : Submodule E.R v.full) {h r : ℕ}
    (ok : exactLengths (v.fill H) h r) :
    E.length H = (h : ℝ≥0∞) + r ∧ E.length (H.map v.q) = h := by
  refine ⟨ok.1, ?_⟩
  have k := ok.2
  change E.length (LinearMap.range (v.q ∘ₗ H.subtype)) = _ at k
  rwa [LinearMap.range_comp, Submodule.range_subtype] at k

private lemma half (n : ℕ) : ((2 * n : ℕ) : ℝ≥0∞) / 2 = n := by
  push_cast
  rw [mul_comm, ENNReal.mul_div_cancel_right]
  · norm_num
  · norm_num

private lemma at_pure {ι : Type} {f : ι → ℝ≥0∞} {i : ι} {x}
    (h : Tendsto f (pure i) (nhds x)) : f i = x :=
  tendsto_nhds_unique (by simp [Filter.Tendsto]) h

private lemma lengths {E : Point} {X Δ I : Type} [AddCommGroup X] [Module E.R X]
    {g : Gaze E X} {s : I → Scroll E} {i : I} {m r h : ℕ}
    (t : Treaty g Δ (pure i) s m r) (eq : m = 2 * h) :
    exactLengths (s i) h r := by
  unfold exactLengths
  rw [at_pure t.full, at_pure t.shaved, eq, half]
  exact ⟨rfl,rfl⟩

open Studio CMP Duality

section

variable [PeriodRings]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d}
  {A : Aura K} {e : Court A.S} {S : Finset VPlace}
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

section
variable {B : Stage K} {e₀ : Court B} {k : BKF.Kit p J} {v : k.Wing}
  {ρ : AbsGal ℚ →* Matrix J J ℤ_[p]}
  (u : Uniform e₀ S v ρ) (a : Axes B.b) (T : Zoom B.E)
  {X : Type} [AddCommGroup X] [Module T.target.R X] {g : Gaze T.target X}
local notation "ℱ" => u.festivity a
local notation "α" => v.arcs ρ
local notation "z" => score a e₀.B u.safe (v.ink ρ)
local notation "G" => u.gallery T a

omit [Fintype Δ] [DecidableEq Δ] in
private lemma shows {w : ℕ} (prize : (G).Prize True g Δ (α).plus z w)
    (rate : z = (α).height + ((α).plus : ℝ)) (eq : w = 2 * (α).height)
    (pitch : Notes.Pitch α (here u.safe) (night ℱ)) (season : Season ℱ) :
    ∀ᶠ b in FIN.boards, ∀ p : (G).Pin, ∀ᶠ i in depths,
      Shown ℱ b i.1 T p.val i.2.1 (max i.2.1 i.2.2) (le_max_left ..) := by
  unfold Season at season
  filter_upwards [prize.shows, season] with b sh pr q
  have prod : ∀ᶠ i in depths, Production ℱ b i.1 q.val i.2.1 (max i.2.1 i.2.2)
      (le_max_left ..) := by
    unfold depths
    rw [eventually_curry_iff]
    filter_upwards [pr] with D pr
    rw [eventually_curry_iff]
    filter_upwards [pr q.val q.prop.1 q.prop.2] with t pr
    have ht : Tendsto (fun t' => max t t') atTop atTop :=
      tendsto_atTop_mono (fun t' => le_max_right t t') tendsto_id
    filter_upwards [ht.eventually pr] with t' pr
    exact pr _
  filter_upwards [(sh q).2 trivial, prod] with i sh prod
  have n := lengths sh.1 eq
  let mill := (u.festival a).bench b i.1
  have n : exactLengths ((heat T mill).fill
      (kiln T mill q.val _ _ (le_max_left i.2.1 i.2.2))) (α).height (α).plus := by
    rw [show mill = u.bench a b i.1 from rfl]
    exact n
  obtain ⟨sat,day⟩ := peel_lengths (heat T mill)
    (kiln T mill q.val _ _ (le_max_left i.2.1 i.2.2)) n
  exact with_production ℱ _ _ T _ _ _ _ prod e₀.sky rate pitch sat day

end

omit [PeriodRings] in
private lemma rate_eq {z : ℝ} {m h r : ℕ} (eq : m = 2 * h)
    (rate : 2 * (z - r) = m) : z = h + (r : ℝ) := by
  rw [eq, Nat.cast_mul, Nat.cast_ofNat] at rate
  linarith

theorem exhibits [BearingTheory]
    (hc : c.Legal.{0}) (t : Toy 2) (u : Toy p) (r : ℕ) (m : I → Mode c J)
    (ht : t.Legal.{0}) (hu : u.Legal.{0}) (rt : t.wing.Relevant) (rel : c.wing.Relevant)
    (tate : TateOK 2) (fl : Flutters (pRep hc.sound.globalRep))
    (er : r = dPlus (pRep hc.sound.globalRep))
    (em : total m = 2 * altitude (pRep hc.sound.globalRep))
    (z : Zenith R c.χ A e)
    (ok : ∀ (F : FIN.Festival A.S p (Δ × ι)) (h : F.Hyp), Season h) :
    ∀ᶠ S in atTop, ∀ (tr : Routes c S) (s : Armor.Safe 2 S) (a : Axes A.b),
      HitZero a e s tr.safe t u →
      ∀ f d₀, Triumph True r m z tr a f d₀ → Exhibit z tr a d₀ := by
  subst r
  have boot := boot_from_edge tate e.checked (e.benchmark 2 Fact.out) ht rt hu
  have pitch := stable_pitch c.wing _ (e.benchmark p Fact.out) hc.sound.P_continuous
    fl rel hc.restriction
  filter_upwards [boot,pitch] with S hb hp tr s a hit f d₀ win
  have good := hb (throws a e.B s t.ink) (throws a e.B tr.safe u.ink) hit
  have rate := rate_eq em win.prize.rate
  refine shows d₀.main a A.T win.prize rate em ?_ (ok ..)
  have h := d₀.main.festivity a
  exact hp (.inr good) _ _ rfl rfl h.ink _ _ h.scene h.card.ge rate

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
