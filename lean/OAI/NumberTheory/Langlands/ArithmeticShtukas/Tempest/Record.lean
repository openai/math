module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Still
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.Path

/-!
# Recording

Use a standard multiplier for a year-independent appointment.
Every time we follow the path for the same multiplier,
we traverse this appointment (up to a reindex preserving
the actual visit filters, year by year). This will let us
acquire scores directly through this appointment, e.g.
through the standard-multiplier billing journey itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open VHS Vice Filter

variable {P : Nat.Primes} {H I J : Type} {U : UFrame I} {V : UFrame J}

def Recorded (b : U.Branch V) (k : J → H → ℤ) (z : J → Cyc.Pt P)
    (f : Screening P H I) : Prop :=
  ∃ π : J → f.J, (∀ i, Tendsto π (b.over i).f (f.over i).f) ∧
    k = f.lag ∘ π ∧ z = f.spot ∘ π

variable {b : U.Branch V} {k : J → H → ℤ} {z : J → Cyc.Pt P}

lemma Recorded.sweep : Recorded b k z (Screening.sweep b k z) :=
  ⟨id, fun _ => tendsto_id, rfl, rfl⟩

variable {K : Type} {R : UFrame K}

abbrev allYears (f : Screening P H Unit) : Screening P H I :=
  f.repeatAt fun _ => ()

lemma Recorded.pre {f : Screening P H Unit}
    (h : Recorded b k z (allYears f)) (a : R.Branch U) :
    Recorded (a.trans b) k z (allYears f) := by
  obtain ⟨π, g, hk, hz⟩ := h
  refine ⟨π, ?_, hk, hz⟩
  intro i s hs
  change ∀ᶠ j in ((a.trans b).over i).f, π j ∈ s
  exact (a.eventually_trans_iff b).mpr (.of_forall fun i => g i hs)

open VTraj

variable (P) {n : ℕ} {s : Stage n} {Ang : Type}
    (x : s.Packet) (Ω : UFrame Ang) (ν : Multiplier)

abbrev standard : Screening P s.Packet Unit :=
  Screening.sweep (path P x Screening.unit Ω fun _ => ν) lag VTraj.z

lemma standard_active (y : s.Packet) :
    (standard P x Ω ν).Active Screening.unit y :=
  .of_forall fun i =>
    (AddAngle.path_angle P x Screening.unit Ω (fun _ => ν) i).pace.sound y

lemma recorded_standard (U : UFrame I) :
    Recorded (path P x U Ω fun _ => ν) lag VTraj.z (allYears (standard P x Ω ν)) :=
  ⟨_, (AddAngle.bridges_path P x Screening.unit Ω (fun _ => ν) U fun _ => ()).traces, rfl, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
