module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Fare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Diagrams
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Low
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Wind

/-!
# Finite delivery synthesis
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter

namespace BSD.P4.Fax.Msg
open SharedCat Common

variable (m : Msg) (C : Context)

private lemma score_cert {A p} {x : FormIn A p} (h : x.Safe) {π}
    (u : x.Unitary π) (cert : SeedCert p π x.v)
    (s : Cut ℝ) (hs : (1 : ℝ) ≤ s.val) :
    ∀ᶠ d in clears, Score C (x.msg h) s d := by
  rcases x with ⟨v,a,b,c,e⟩
  cases cert with
  | low M l => exact score_low C M p l _ h rfl s hs
  | high g => exact score_spins ⟨_,u⟩ g (fun _ => spins C) s hs

private lemma fair_form {A p} {x : FormIn A p} (h : x.Safe) : (x.msg h).Fair C := by
  induction h with
  | atomic u r cert =>
    exact fair_of_score ⟨_,u⟩ r (score_cert C _ u cert)
  | post _ a ih =>
    obtain ⟨d,pos,k⟩ := ih
    exact ⟨d,pos,fun s c => Quote.post a (k s c)⟩
  | down _ a g pos tr ih =>
    obtain ⟨d,pe,h⟩ := ih
    have p := Nat.mul_pos pos pe
    exact ⟨_,p,fun s c => (Quote.down a g tr (h s c)).mono (mul_price_dvd _ p dvd_rfl s c)⟩
  | collect _ _ a b D E v w q k i j =>
    obtain ⟨d,pos,h⟩ := i
    obtain ⟨e,pe,l⟩ := j
    have p := Nat.mul_pos pos pe
    exact ⟨_,p,fun s c => Quote.collect a b v w k
      (h.mono p (dvd_mul_right ..) s c) (l.mono p (dvd_mul_left ..) s c)⟩

theorem fair : m.Fair C :=
  fair_form C m.safe

/-- One explicit denominator works at all finite pin durations and cutoffs.
`Copies d f` means: for any n jointly clearing the sensor columns
(`Loaded` at n*d, true in particular for all sufficiently divisible n),
the integral arrow n • f induces the columns for n*d.
At the away sensors, `Copies.away` identifies the readings of f itself.
The result includes any d divisible by the explicit price. -/
theorem deliver :
    ∃ D, 0 < D ∧ ∀ (s : Cut ℝ) (c : ℝ) d,
      D * m.p.val ^ (D * ⌈(1 + s.val / Real.exp c)^2⌉₊) ∣ d →
      m.Paid d ∧ ∀ (W : WX C) [Subsingleton W.α] [Nonempty W.α] (i : W.I),
        ∃! f : m.Blank W i s c, Copies d f := by
  obtain ⟨d,pos,b⟩ := m.fair C
  obtain ⟨e,pe,k⟩ := clears_iff.mp m.clears_paid
  have p := Nat.mul_pos pos pe
  exact ⟨_,p,fun s c _ h => ⟨k _ ((dvd_mul_left ..).trans ((dvd_mul_right ..).trans h)),
    (b.mono p (dvd_mul_right ..) s c).mono h⟩⟩

theorem dispatch (s : Cut ℝ) (c : ℝ) :
    ∀ᶠ d in clears, m.Paid d ∧
      ∀ (W : WX C) [Subsingleton W.α], Nonempty W.α → ∀ i : W.I,
        ∃ f : m.Letter W i s c, Receives d f := by
  obtain ⟨D,pos,h⟩ := m.deliver C
  refine clears_iff.mpr ⟨_,price_pos m.p pos s c,fun d dvd => ?_⟩
  obtain ⟨p,k⟩ := h s c d dvd
  refine ⟨p,fun W _ _ i => ?_⟩
  obtain ⟨_,a,-⟩ := k W i
  exact ⟨_,a.away p⟩

end BSD.P4.Fax.Msg

end OAI.NumberTheory.BirchSwinnertonDyer
