module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Roll.Bag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Task.Priced
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Charter
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Hiring

/-!
# Active Era appointments
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

set_option autoImplicit false
open LatticeModifications Supply PIT Emission Cache Cuisine Stereo Sweep Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {A : Theme I} {B : Theme J}
  {c : Crew K A} {m : A.Records} {d : Crew K B} {n : B.Records}
variable {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
  {π : (W.bind R).Reindex V}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {t : Twin} {o : Thermo t}

namespace Thermo

variable {w : S.clock.Panel → ℝ}

/-- In the convention for the Era application (real thickness products). -/
abbrev canal (o : Thermo t) (j : ℚ) : Tide.Strait t :=
  ⟨o.X.hub.val.2, o.Y.hub.val.2, (o.card.g : ℝ) * j⟩

omit [Serre.Available] in
lemma strait_eq (o : Thermo t) (j : ℚ) : o.strait j = o.canal j := rfl

structure Motor (o : Thermo t) (S : FieldSetup F) (w : S.clock.Panel → ℝ) : Prop where
  ready : o.Ready (fun _ => S.clock.totalDim)
  positive (k) : 0 < w k

variable {x : Years K A} {p : x.Buttons} {g : Roll S x U m}

/-- A standing Era offer at the interchangeable-weeks level. -/
structure Anchor (o : Thermo t) (x : Years K A) (U : UFrame I) (p : x.Buttons)
    (m : A.Records) (g : Roll S x U m) : Prop where
  ready : Tide.Ready U p (fun _ => S.clock.totalDim) t m
  active (j : ℚ) : 0 < j → Tide.Active (o.canal j) m (g j)

lemma Anchor.charter (a : o.Anchor x U p m g) (h : o.Motor S w)
    {τ : Task (Worth.Mask S)} (u : τ.Priced S) :
    o.Charter p (fun _ => S.clock.totalDim) (g.bids w τ) τ := by
  refine ⟨h.ready, u.1.1, Task.rate_pos S τ 0 w u.2 h.positive u.1.1, a.ready, ?_, ?_, ?_⟩
  · rw [strait_eq]; exact (a.active τ.a u.1.1).live
  · rw [strait_eq]
    exact (a.active τ.a u.1.1).kept.left.bountiful
      a.ready.age.choose_spec.1 ⟨rfl,rfl,Finset.subset_union_left⟩
  · rw [strait_eq]
    exact (a.active τ.a u.1.1).kept.right.bountiful
      a.ready.age.choose_spec.2.1 ⟨rfl,rfl,Finset.subset_union_right⟩

end Thermo

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
