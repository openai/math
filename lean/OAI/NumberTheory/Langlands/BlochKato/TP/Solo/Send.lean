module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Single
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Scale
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Supply
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Advent
public import OAI.NumberTheory.Langlands.BlochKato.TP.HasStill.StationaryAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Mix
import OAI.NumberTheory.Langlands.BlochKato.TP.DuetSummon
import OAI.NumberTheory.Langlands.BlochKato.TP.EuchreMission
import OAI.NumberTheory.Langlands.BlochKato.TP.Chime.Born.RealizeProof

/-!
# Arrange single-input match for TP

The same simple arithmetic input supplies all incidences (one complex
mode repeated). Here we set up the cargo for that experiment, its
comparison ceiling, and a second, more collective arithmetic source
for an auxiliary comparison argument (`Advent`).

Closely related to the collective setup used in Euchre and Fanfare;
in particular this works already given the *upper* bound. We can
fix the common Lie quotient before choosing how deeply to twist.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

noncomputable section
namespace BlochKato.TP.Solo

open BKF CMP Crown Fanfare Filter

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {p : ℕ} [Fact p.Prime]
  {H : HilbRep (TimeGroup K)}

omit [Stabilizers K] in
private theorem level {J I : Type}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (still : HasStill H)
    {R : Rotor K p J} {R' : Rotor K p I}
    (s : R.Sound) (s' : R'.Sound) :
    ∃ (w : H) (q : LieQuotient K), ‖w‖ = 1 ∧
      (∀ z : TimeGroup K, q.proj z.2 = 1 → H.ρ z w = w) ∧
      R.Lesser q ∧ R'.Lesser q := by
  obtain ⟨w, q₀, hn, hw⟩ := still
  obtain ⟨q₁, h⟩ := s.exists_lesser
  obtain ⟨q₂, h'⟩ := s'.exists_lesser
  refine ⟨w, q₀ ⊔ (q₁ ⊔ q₂), hn, fun z e => hw z ?_,
    h.mono (le_sup_of_le_right le_sup_left), h'.mono (le_sup_of_le_right le_sup_right)⟩
  simpa using congrArg (LieQuotient.projOfLE (le_sup_left (a := q₀) (b := q₁ ⊔ q₂))) e

private theorem estimate {J D d : Type}
    [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D] [Fintype d]
    {c : Cargo K p D J d} {t u r k} (h : c.Limit.{0} t u r k) :
    Ceiling c t u r (2 * k) := by
  intro E W B b chk h2 hp
  filter_upwards [h.ceiling chk h2 hp] with S hS
  intro x y z hx hy hz xy
  have := hS ⟨_, _, hx, hy, xy⟩ _ hz
  push_cast
  linarith

private theorem mode_sum {h n : ℕ} {m : ℤ} (u : (h : ℤ) ≤ m) :
    2 * (2 * n * h) ≤ ∑ _ : Fin n, 4 * m.toNat :=
  calc 2 * (2 * n * h)
    _ = n * (4 * h) := by ring
    _ ≤ n * (4 * m.toNat) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

variable [PeriodRings] [LocalWDData] [BearingTheory]

theorem send
    (unitary : H.Unitary) (active : Active H) (still : HasStill H)
    (source : Source.{0}) (tate : TateOK 2)
    (supply : SquadronSupply)
    (scale : ScaleSelmer) (kit : Supply)
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {V : FRep (QpBar p) (AbsGal ℚ)}
    (geom : V.Geometric) (simple : V.Simple) (weight : V.HasWeight ι (-1))
    (upper : (V.hSelmer ∅ : ℤ) ≤ V.ordL ι ∅) :
    ∃ (D J d : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
      (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (_ : Fintype d) (_ : DecidableEq d)
      (n : ℕ) (_ : NeZero n) (U : K → Matrix D D ℂ) (c : Cargo K p D J d)
      (w : Word c n) (t : Toy 2) (u : Toy p) (r : ℕ),
      Single H ι V U w t u r ∧ Advent c := by
  classical
  obtain ⟨D, I, _, _, _, _, _, _, n, _, U, a, R, sound, R', bad, r₀,
      dim, lit, trace, pack, model, rate, awake, bad_p, unram,
      sound', rate', awake', unram', winds, x, π, link⟩ :=
    kit active ι V geom (supply ι V geom simple weight)
  obtain ⟨flutters, ht, plus⟩ := scale geom weight model
  -- Markers & quotient.
  obtain ⟨_, q, hn, hw, l, l'⟩ := level still sound sound'
  have lm := lesser (U := fun _ => U) 0 pack l
  obtain ⟨d, _, χ, C, born, spare, ample, rank, duet⟩ :=
    summonMore (U := fun _ : Unit => U) (m := fun _ => (V.ordL ι ∅).toNat)
      p unitary (fun _ => lit) (fun _ => lm) hn hw
  -- Choose twist. Arrange Advent at this twist from the second rotor.
  obtain ⟨k, b, sb, rel, pos, fk⟩ := obtain_wing source _ flutters
  let N := max r₀ (2 * k.w + 1)
  let c : Cargo K p D (Fin (2 * n)) d := ⟨R, N, bad, q, χ, Choir.empty, k, b⟩
  have legal : c.Legal.{0} := by
    have soundχ : χ.Sound := by
      obtain ⟨_, i, _⟩ := born
      exact i.sound
    exact ⟨⟨sound, rate, awake, l, bad_p, unram, soundχ,
      born.lesser q (fun _ _ e => e), spare, Choir.sound_empty _ _,
      sb, pos, le_max_right r₀ (2 * k.w + 1)⟩, fk⟩
  have advent : Advent c := by
    obtain ⟨W, h⟩ := winds q l' N (le_max_left ..)
    exact ⟨I, inferInstance, inferInstance, inferInstance, R', W, x, π, link,
      sound', rate', awake', l', unram', h⟩
  -- Arithmetic ceiling and mode accounting.
  obtain ⟨t, u, trel, lim⟩ := Cargo.limit_of_flutters source tate legal rel flutters
  let w : Word c n :=
    ⟨realify p U, C (), (V.ordL ι ∅).toNat, ins a, test a⟩
  have solos : Solos w.mode :=
    ⟨fun i => ⟨Fanfare.sound p lit.toLit, lm, rfl, ample (), rank (),
      weave (U := fun _ => U) i pack sound rate⟩, split a⟩
  have nn : 0 ≤ V.ordL ι ∅ := (Int.natCast_nonneg _).trans upper
  have fest : Festal H w.mode t u (TP.dPlus (pRep sound.gal)) := by
    refine ⟨legal, lim.two, lim.other, lim.seed, solos, ?_, born, estimate lim,
      tate, rel, trel, flutters, ?_, rfl⟩
    · simp only [Fintype.card_prod, Fintype.card_fin]
      ring
    · change 2 * altitude (pRep sound.gal) ≤ _
      rw [ht]
      exact mode_sum upper
  exact ⟨D, _, d, _, _, inferInstance, _, _, inferInstance, _, inferInstance,
    n, inferInstance, U, c, w, t, u, _,
    ⟨fest, mix a dim (Fintype.card_fin _) lit.toLit trace pack sound rate model,
      duet (), lit, rfl, (Int.toNat_of_nonneg nn).symm, ht, plus⟩, advent⟩

end BlochKato.TP.Solo
end
end OAI.NumberTheory.Langlands
