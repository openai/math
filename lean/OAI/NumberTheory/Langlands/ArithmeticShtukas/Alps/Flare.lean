module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Glow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Dies
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sponsor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Direct

/-!
# Agency: enabling fees by sparks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.Filter LatticeModifications Supply PIT
open scoped Ac

open Place Wall Teller Nickel Yard

namespace Sparkler
variable {I D : Type} [AddCommGroup D] [Module ℚ D] {M : Machine I}
    (s : Sparkler M D)

/-- The button permission at any yaw. -/
abbrev pass (b : D) : Input M := fun i n A v => v = s.splice b n i A

lemma axis_eq (m x b) : s.axis m x b = forge m x (s.pass b) := rfl

end Sparkler

variable [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {x : Rise l y I}

omit [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
private lemma mate_legal
    (q : Fleet) (w) {X X' Y Y'} {x : q.each X = X'} {y : q.each Y = Y'}
    {g} {f : q.DCar g X Y} {i}
    (h : q.mate w x y f i) : (q.ink w).Legal f := by
  subst X' Y'
  exact Fleet.Echo.legal h

variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}

namespace Arena

variable {a : Arena x t s U f Q.Yaw Q.ι}
variable {d : Sparkler a.engine Q.Yaw} {n : ℕ}

/-- Eligibility certificate at one paid era. -/
structure Brilliant
    (a : Arena x t s U f Q.Yaw Q.ι) (d : Sparkler a.engine Q.Yaw) (n : ℕ) : Prop where
  level (i) : a.j.level i = Cloud.normalize (a.H i)
  head : a.old.head = Q.ledger.heading
  here : d.Glows a.old n a.office
  away (k : a.Trail) :
    ∃ d', Sparkler.Glows d' k.edict n k.office ∧
      ∀ b i (A : Tokens), A.Plain → A ⊆ (a.old.st.K i).tokens →
        ((k.twins i).fleet.enamel (a.j.level i)).MoverMate (d.spark b i A)
          (fun j => d'.spark b ⟨i, j⟩ A)

namespace Brilliant
variable (u : a.Brilliant d n) (ok : a.Ground) (sp : a.Sponsor)
include u

include ok in
lemma guard (b i) (A : Tokens) (pl : A.Plain) (l : A ⊆ (a.old.st.K i).tokens) :
    a.paper.guard.accepts i (Forge.toCar i (d.spark b i A)) := by
  obtain ⟨k,-⟩ := ok.has false (fun _ _ => 1)
  obtain ⟨_, _, h⟩ := u.away k
  have p := h b i A pl l
  rw [u.level] at p
  exact mate_legal _ _ p.mate

omit [VelocityKit] in
lemma there (k : a.Trail) :
    ∃ d', Sparkler.Glows d' k.edict n k.office ∧
      ∀ b, k.Strikes (d.pass b) (d'.pass b) := by
  obtain ⟨d', g, h⟩ := u.away k
  refine ⟨d', g, ?_⟩
  intro b i r A pl l v _ p
  change v = _ at p
  subst v
  exact ⟨_, fun j => ⟨g.rank _ _ _, rfl⟩, h _ i A pl l⟩

include ok sp

theorem empowers : d.Empowers (a.edict a.beta) n where
  rank := u.here.rank
  guard := u.guard ok
  bright := by
    intro x₀ b m live le
    have ep : ∀ k : a.Trail, ∃ q, k.Strikes (d.pass b) q ∧
        (forge m x₀ q).Bright (x.repeatRate (rate x₀ b)) k.edict := by
      intro k
      obtain ⟨d', g, h⟩ := u.there k
      have e : a.old.head = k.edict.head := ok.head k.seen
      have p : k.edict.head.live x₀ b := by rw [← e]; exact live
      exact ⟨_, h b, g.bright p le⟩
    have old := u.here.bright live le
    rw [d.axis_eq] at old ⊢
    exact sp.bright ok old ep

theorem warms : d.Warms (a.edict a.beta) n a.crew := by
  intro z pos E δ td q sl l yes D eff y p
  refine sp.late yes eff ?_ ?_
  · rw [u.head]
    exact u.here.washes pos td sl D y p
  · intro k
    obtain ⟨d', g, h⟩ := u.there k
    have mirror : ∃ u : k.Play q, u.Mirrors ∧ u.Stands ∧
        (d'.rod n z).Slice k.edict.st (E ∘ Sigma.fst) (δ ∘ Sigma.fst)
          (x.repeatRate (bid Q z)) 1 u.motion := by
      have sl' : (forge n (Q.ledger.width z) (d.pass (Q.ledger.yaw z))).Slice
          a.old.st E δ (bid Q z) 1 q := sl
      exact (h _).mirror ok td one_pos sl'
    obtain ⟨play, m, stand, sl'⟩ := mirror
    refine ⟨play, m, stand, ?_⟩
    have e : k.edict.head = Q.ledger.heading := (ok.head k.seen).symm.trans u.head
    rw [e]
    have td' : Tendsto (δ ∘ Sigma.fst) (x.burst U).f atTop :=
      td.comp (x.cabin.fstBurst U).tendsto
    exact g.washes pos td' sl' D y p

end Brilliant
end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
