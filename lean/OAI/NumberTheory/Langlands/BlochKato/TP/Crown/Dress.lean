module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Court
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Routes
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.API

/-!
# Dress rehearsals

Outfits for running finite tests. The Café provides the uniforms (and
dress options). Any such choice will do.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio Armor CMP ENV ENV.Shader Local BKF Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {p : ℕ} [Fact p.Prime] {S : Finset VPlace} {s : Stage K}

abbrev Court.g (e : Court s) (p : ℕ) [Fact p.Prime] := e.L.gleam p

lemma Court.cafe (e : Court s) (safe : Safe p S) (api : CafeAPI) : Cafe (e.g p) S :=
  api e.ready.toPrimed e.chord e.strong safe (e.lighthouse.vicinal p)

/-- Score of a test, with the designated spot and horizon. -/
abbrev score {E : Point} {W : Nominal E.R} {b : ℕ → ℝ}
    (a : Axes b) (B : Album W) (safe : Safe p S)
    {ι κ : Type} [Fintype ι] [Fintype κ] (i : Ink p ι κ) : ℝ :=
  B.rate S (Real.log 2) (here safe) i a.J

lemma throws {E : Point} {W : Nominal E.R} {b : ℕ → ℝ}
    (a : Axes b) (B : Album W) (safe : Safe p S)
    {ι κ : Type} [Fintype ι] [Fintype κ] (i : Ink p ι κ) :
    B.Throws S i (score a B safe i) :=
  ⟨_, _, pin_mem safe, scene safe, a.card.ge, rfl⟩

structure Uniform (e : Court s) (S : Finset VPlace)
    {I : Type} [Fintype I] [DecidableEq I]
    {k : BKF.Kit p I} (w : k.Wing)
    (ρ : AbsGal ℚ →* Matrix I I ℤ_[p]) where
  safe : Safe p S
  sound : Sound ρ S
  wing : w.Sound.{0}
  res : ∀ u, ρ ((base p).galMap u) = k.ρ u
  ink : (w.ink ρ).Good S (pSpot p)
  tier : ENV.Staff (s.spools.warp p) I
  coat : Coat (ofKit k) tier
  seated : coat.Seated ρ S (e.g p)
  warren : coat.Warren ρ S (e.g p) w

lemma uniform_toy (api : CafeAPI) (e : Court s)
    {t : Toy p} (ht : t.Legal.{0}) (safe : Safe p S) :
    Nonempty (Uniform e S t.wing (chassis p)) := by
  have sound := toy_sound safe
  obtain ⟨_, T, O, _, seated, warren⟩ :=
    ((e.cafe safe api).kit ht.wing sound ht.restriction).exists
  exact ⟨⟨safe, sound, ht.wing, ht.restriction, toy_ink safe ht, T, O, seated, warren⟩⟩

variable {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d}

/-- Dress for Cargo. The main uniform enters the finite test
definition; this requires that the archives can use the auxiliary
Tate uniforms with their rib.
-/
structure Dress (e : Court s) (tr : Routes c S) where
  main : Uniform e S c.wing tr.ρ
  tPlus : ENV.Staff (s.spools.warp p) Unit
  tMinus : ENV.Staff (s.spools.warp p) Unit
  plus : Coat (Shader.plus p c.n) tPlus
  minus : Coat (Shader.minus p c.n) tMinus
  seatedPlus : plus.Seated (square ℚ p c.n) S (e.g p)
  seatedMinus : minus.Seated (square ℚ p (-c.n : ℤ)) S (e.g p)
  rib : Rib tMinus main.tier
  inj : rib.Injected minus main.coat

lemma Dress.nonempty (api : CafeAPI) (e : Court s) (tr : Routes c S) :
    Nonempty (Dress e tr) := by
  have cafe := e.cafe tr.safe api
  obtain ⟨_, T, O, _, seated, warren⟩ :=
    (cafe.kit tr.legal.wing tr.sound tr.legal.restriction).exists
  let main : Uniform e S c.wing tr.ρ :=
    ⟨tr.safe, tr.sound, tr.legal.wing, tr.legal.restriction, tr.ink, T, O, seated, warren⟩
  obtain ⟨_, P, i, _, hi⟩ := (cafe.plus c.n (square_sound tr.safe _)).exists
  obtain ⟨_, M, j, _, hj⟩ := (cafe.minus c.n (square_sound tr.safe _)).exists
  obtain ⟨rib, inj⟩ := cafe.rib tr.legal.wing.under tr.sound tr.high hj seated
  exact ⟨⟨main, P, M, i, j, hi, hj, rib, inj⟩⟩

lemma Routes.nonneg [BearingTheory] (a : Axes s.b) (e : Court s) (tr : Routes c S) :
    0 ≤ score a e.B tr.safe c.ink :=
  (BearingTheory.converge e.checked (scene tr.safe) _ tr.ink a.card.ge).2

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
