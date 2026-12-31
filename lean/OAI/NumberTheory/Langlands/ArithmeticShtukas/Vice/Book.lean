module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VTraj.Angle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stage
public import OAI.NumberTheory.Langlands.PrimeFact

/-!
# Vertical reading instructions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice

variable {n : ℕ} {s : Stage n} {Ang : Type} {P : Nat.Primes}
variable {I J K : Type} {U : UFrame I} {V : UFrame J} {Z : UFrame K}

/-- Instructions ending in a disk reading. Nominal contact `t`
is independent of the duration and actual width. -/
structure Book (s : Stage n) (Ang : Type) (P : Nat.Primes) (J : Type) where
  k : J → s.Packet → ℤ
  z : J → Cyc.Pt P
  ζ : J → Ang
  t : J → Multiplier

/-- Exactly timed instruction after a year branch. -/
structure Book.Time (B : Book s Ang P J) (x : s.Packet) (Ω : UFrame Ang)
    (b : U.Branch V) (d : I → Multiplier) (W : J → Multiplier) : Prop where
  pace (i : I) : VTraj.AfterAngle (b.over i) x B.k (fun j => (B.t j).val) B.z Ω B.ζ
  width (j : J) : (W j).val = (B.t j).val * (d (b.base j)).val

abbrev Book.pull (B : Book s Ang P J) (f : K → J) : Book s Ang P K :=
  ⟨B.k ∘ f, B.z ∘ f, B.ζ ∘ f, B.t ∘ f⟩

abbrev Book.early (B : Book s Ang P J) (f : J → Ang) : Book s Ang P J :=
  { B with ζ := f }

/-- Angular projection after each year. -/
def Projection (Ω : UFrame Ang) (b : U.Branch V) (ζ : J → Ang) : Prop :=
  ∀ i, ∃ a : Ω.Branch (b.over i), a.base = ζ

variable {x : s.Packet} {Ω : UFrame Ang}
variable {d : I → Multiplier} {b : U.Branch V}

lemma Projection.tendsto {ζ : J → Ang} (h : Projection Ω b ζ) (i : I) :
    Filter.Tendsto ζ (b.over i).f Ω.f := by
  obtain ⟨a,rfl⟩ := h i
  exact a.tendsto

lemma Book.Time.post {W} {B : Book s Ang P J} (h : B.Time x Ω b d W)
    (c : V.Branch Z) :
    (B.pull c.base).Time x Ω (b.trans c) d (W ∘ c.base) where
  pace i := (h.pace i).post (show (b.over i).Branch ((b.trans c).over i)
    from ⟨c.base,c.over,c.back,.rfl⟩)
  width j := h.width (c.base j)

lemma Book.Time.pre {W} {B : Book s Ang P K} {c : V.Branch Z}
    (h : B.Time x Ω c (d ∘ b.base) W)
    {ζ : J → Ang} (p : Projection Ω b ζ) :
    (B.early (ζ ∘ c.base)).Time x Ω (b.trans c) d W where
  pace i := .over b c i ζ (p i) (.of_forall fun j => (h.pace j).pace)
  width j := h.width j

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice
