module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Focus

/-!
# Local test for focus

On any air passage, annual contest with good records, aligned
inventory. For focus it suffices to know that in each such contest
the physical rule computes sails on entries.
-/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open LatticeModifications _root_.CategoryTheory Filter DG PIT Emission Supply

variable {K : Ac.{0}} [Tensor K] {I J : Type}


variable [Serre.Available.{0}]
variable {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F : Face} {m : S.Records} {n : T.Records} {r : ℝ}


/-- The years at which movement credentials are needed. At year
`i`, compare to the new year family, via the new index over `i`. -/
structure Contest (k : Shift x b y) (i : I) (m : (S i).Record) (n : T.Records) : Prop where
  src : m.Sound
  tgt : ∀ᶠ j in (b.over i).f, (n j).Sound ∧ m.tray = (n j).tray
  accept : (k.coil i).day.accepts m n

theorem contests (h : k.Air p q s F m n r) :
    ∀ᶠ i in U.f, Contest k i (m i) n := by
  obtain ⟨_,a⟩ := h.src
  obtain ⟨_,d⟩ := h.tgt
  have s := h.ignited.stable.accepts h.links a.sound d.sound
  filter_upwards [a.sound,b.eventually_iff.mp (d.sound.and s.tray), s.accepts] with i ha hh good
  refine ⟨ha, ?_,good⟩
  filter_upwards [hh,b.back i] with j u e
  exact ⟨u.1, by rw [u.2,e]⟩

variable {i : I} {t : (S i).Record}

/-- Contest tests rule `W`. -/
def Contest.Tests (h : Contest k i t n)
    (W : Correspondence ((x i).rod t) (y.rod n)) :=
  ∀ c d f l g, ((k.coil i).day.foot t n h.accept).Sail c d f l g ↔ W c d f l g

/-- A move can be entirely tested this way. -/
abbrev Exam (x : Years K S) (y : Years K T) :=
  ∀ (i : I) (t : (S i).Record) (n : T.Records), Correspondence ((x i).rod t) (y.rod n)

def Passes (k : Shift x b y) (W : Exam x y) : Prop :=
  ∀ᶠ i in U.f, ∀ t n (c : Contest k i t n), c.Tests (W i t n)

theorem Passes.focused {W : Exam x y} (z : Passes k W) (h : k.Air p q s F m n r) :
    Focused (k.projector F m n) (fun i => W i (m i) n) := by
  filter_upwards [z,contests h] with i u c
  exact ⟨c.accept, u _ _ c⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
