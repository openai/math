module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Grove.Warehouse

/-!
A tree from deterministic Year proposals. Totalize to avoid
carrying any validity hypotheses in syntax.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Grove

open Tender

variable {B : Backdrop} {W : WireSys B.N} {t : Tree g B W}
  {s : Stage g.d.N} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} {N : ℕ}

variable {S : Finset Nat.Primes}

lemma pick_good [HasDonors g K] (h : g.S₀ ⊆ S) (N) :
    (Road.pickN g K s S 1 N).d.p ∉ g.S₀ :=
  fun a => (pick_wide ..).prime (h a)

variable (g K B W s) in
abbrev Propose :=
  ∀ d : Donor K, d.p ∉ g.S₀ → (s.Packet → TimeGroup K) →
    (Col → g.clock.Color) → Quote g.setup W

open Classical in
variable (g K B W s S) in
def plant (q : Propose g K B W s) : Tree g B W where
  farm N :=
    if h : HasDonors g K ∧ g.S₀ ⊆ S then
      letI := h.1
      let r := Road.pickN g K s S 1 N
      q r.d (pick_good h.2 N) r.pre
    else fun _ _ _ _ => False

lemma farm_plant [HasDonors g K] (h : g.S₀ ⊆ S)
    (q : Propose g K B W s) (N) :
    (plant g K B W s S q).farm N =
      q _ (pick_good (s := s) h N) (Road.pickN g K s S 1 N).pre := by
  simp only [plant,dite_eq_left (And.intro (inferInstance : HasDonors g K) h)]

end Grove
end OAI.NumberTheory.Langlands.ArithmeticShtukas
