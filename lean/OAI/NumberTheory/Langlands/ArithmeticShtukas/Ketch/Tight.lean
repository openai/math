module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual
import OAI.NumberTheory.Langlands.LatticeModifications.Smooth

/-!
Arrange exact soundness on arrival, even though on the base
trajectory it's only required almost everywhere.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open Filter LatticeModifications Theme Supply Emission

variable {I J : Type} {S : Theme I} {T : Theme J}
  {U : UFrame I} {V : UFrame J}

theorem repair {d : Deck U} {m : S.Records} {A : S.Patch}
    (v : d.Valid) (h : A.OK d m) :
    ∃ n : S.Records,
      (∀ᶠ i in U.f, m i = n i) ∧
      (∀ i, n.tray i = d.tray i) ∧ (∀ i, (n i).Sound) ∧ A.OK d n := by
  classical
  let n : S.Records := fun i => {
    (m i) with
    tray := d.tray i,
    plan := if (m i).plan.On (d.tray i).sigils then (m i).plan else (m i).plan.repair }
  have e : ∀ᶠ i in U.f, m i = n i := by
    filter_upwards [h.tray,h.on] with i ht ho
    change (m i).plan.On (d.tray i).sigils at ho
    dsimp only [n]
    rw [ite_eq_left ho, ← ht]
  refine ⟨n, e, fun _ => rfl, ?_, h.congr e⟩
  intro i
  constructor
  · change (d.tray i).Names
    -- same argument as Patch.OK.sound
    intro t ht s hs he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hs
    exact congrArg (fun a => a.ticket i) (v.names ha hb he)
  · dsimp only [n]
    split
    · assumption
    · apply Script.Plan.on_repair

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
  {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}

theorem relink {m : S.Records} {n n' : T.Records} (hs : k.Stable)
    (h : k.Links m n) (e : ∀ᶠ j in V.f, n j = n' j) :
    k.Links m n' where
  tray := (h.tray.and e).mono fun _ h => h.2 ▸ h.1
  reel := by
    filter_upwards [hs, h.reel, b.eventually_iff.mp e] with i v r hi
    intro w hw
    exact v.works.congr (hi.mono fun _ h => congrArg (fun q => q.plan w) h) (r w hw)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
