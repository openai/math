module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.Report

/-!
# Putting together the global calculation

A console is the output of the interior engine: settlement for
a diagram read pointwise by assembled tags. It is level-independent
(all data at the rationalised limit). One ABI for V and Tate; V
uses reflections and Tate uses strictness.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN
open Studio Local CMP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

lemma Cable.Settled.neg {R V T : Type} [Ring R] [Fintype V] {P Q : Ob R}
    {C : Cable P Q V} {f : T → Q} (h : C.Settled f) :
    C.Settled (-f) where
  send := h.send
  period t := C.obs.neg_mem (h.period t)
  rigid := h.rigid
  solve y hy hz := by
    have w := h.solve (-y) (neg_mem hy) (neg_mem hz)
    refine (existsUnique_congr (fun t => ?_)).mp w
    rw [←neg_mem_iff, neg_sub, Pi.neg_apply, sub_neg_eq_add,sub_neg_eq_add,add_comm]

namespace Bench

variable {Q : Bench A p I} {ok : Holes → Holes → Prop} {g : Q.Cool ok}
    {P : Q.Principal} {k : ℝ}

abbrev Principal.VP (P : Q.Principal) :=
  Ob.of A.E.R (∀ x : ↥Q.J, P.ob (.vertex x))
abbrev Principal.VQ (P : Q.Principal) :=
  Ob.of A.E.R (∀ e : Edge Q.J, P.ob (e.long Q.b))

def Principal.diff (P : Q.Principal) : P.VP →ₗ[A.E.R] P.VQ :=
  LinearMap.pi fun e => (P.see _ (.vertex e.y)) ∘ₗ LinearMap.proj e.y -
    (P.see _ (.vertex e.x)) ∘ₗ LinearMap.proj e.x

structure Program (P : Q.Principal) (E T : Ob A.E.R) where
  nom : E →ₗ[A.E.R] T
  paper : E →ₗ[A.E.R] P.VP
  flash : T →ₗ[A.E.R] P.VQ


variable {E T : Ob A.E.R}

structure Program.Right (j : Program P E T) (u : Q.Places) (reflection : E → Prop) : Prop where
  exam (t y) : P.diff y = j.flash t ↔ ∃ e, j.nom e = t ∧ j.paper e = y
  joint (e) : j.nom e = 0 → j.paper e = 0 → e = 0
  day (e) : reflection e → j.nom e = 0 ∧ ∀ x : ↥Q.J,
    j.paper e x ∈ (P.harbor (.vertex x) x Q.b.C ∅ Q.day).room u

/-- Opaque carrier of simultaneous interior inputs. -/
structure Console (g : Q.Cool ok) (E : Ob A.E.R) where
  T : Ob A.E.R
  P : Q.Principal
  pitch : Program P E T
  μ : T →ₗ[A.E.R] P.VP
  info : Report g T

namespace Console

variable (C : Console g E)

abbrev beta := C.pitch.flash + C.P.diff ∘ₗ C.μ
abbrev base := C.pitch.paper + C.μ ∘ₗ C.pitch.nom
abbrev cable := C.info.cable C.P

structure Tuned (k : ℝ) (reflection : E → Prop) (strict : Prop) : Prop where
  floor : C.P.Complete g k
  right : C.pitch.Right g.night reflection
  works : C.info.Works
  air : ClearAway g
  strict_info : strict → C.info.Strict
  link (t) : -(C.info.sent C.P t) = C.beta t

namespace Tuned

variable {C} {reflection strict}
  (f : C.Tuned k reflection strict)

include f

lemma settled : C.cable.Settled C.beta := by
  have h := f.works.settled f.floor f.air
  have m : -(C.info.sent C.P : C.T → C.P.VQ) = (C.beta : C.T → C.P.VQ) :=
    funext f.link
  rw [←m]
  exact h.neg


lemma daylight {e} (re : reflection e) (x : ↥Q.J) :
    C.base e x ∈ (C.P.harbor (.vertex x) x Q.b.C ∅ Q.day).room g.night := by
  obtain ⟨h,m⟩ := f.right.day e re
  rw [base, LinearMap.add_apply, LinearMap.comp_apply, h, map_zero, add_zero]
  exact m x

end Tuned
end Console

/-- Assembly output used by the blade criterion. -/
def Sounding (Q : Bench A p I) (E : Ob A.E.R) (reflection : E → Prop)
    (strict : Prop) : Prop :=
  ∃ ok, ∃ g : Q.Cool ok, Q.Crossing ok ∧
  ∃ C : Console g E, ∃ k, C.Tuned k reflection strict

end Bench
end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
