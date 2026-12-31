module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Unique
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Pinned
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Contest
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Focused.Transmit

/-!
Pinning criteria: moving and sampling.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Emission _root_.CategoryTheory

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F : Face} {m : S.Records} {n : T.Records} {r : ℝ}

variable (mode : Seal.Mode)
variable [BareLaw] [UniqueLaw]

lemma pins_transmission (h : k.Air p q s F m n r) {W : Exam x y} (z : Passes k W) :
    Pins (Transmits b (fun i => W i (m i) n) mode (x.screen U F m) (y.screen V F n) r)
      ((bareDepot K mode).emit k F m n) :=
  let d := z.focused h
  ⟨d.transmits_iff.mpr ((BareLaw.valid K mode).emits h),
    fun _ t => h.eq_emit (d.transmits_iff.mp t)⟩

variable {L : Type} {W : UFrame L} {H : L → Type}
variable {Z : ∀ i, UFrame (H i)} {π : (W.bind Z).Reindex U}

lemma pins_samples (h : x.Choir π p s F m) :
    Pins
      ((x.clips π F m).Emulates (eff := F.plainHead.eff) (x.venue U mode F m)
        (x.repeatBook π F m mode)
        ((x.scene U F m).gen mode) (x.clipRows π F m mode))
      ((bareDepot K mode).scan x π F m) :=
  ⟨(BareLaw.valid K mode).sampled h,fun _ t => h.eq_scan t⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
