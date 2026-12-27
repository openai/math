module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Zephyr.Zephyr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Counterpart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Ascent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Germs

/-!
# Ultrapower sites and exponential precision sites
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

open _root_.CategoryTheory CategoryTheory Limits Opposite Probe
open BSDSpec.Zephyr hiding Pre
open BSDSpec.Laurent
open scoped ENNReal

open Filter P3.Spec P4.Spec.WaterProof BSDSpec.Ports

public theorem saturate : Saturate := by
  intro Q J h R u S T s t
  let a : Stem (quiet Q) u (fun _ x => x) S :=
    ⟨s.seq, s.join, s.onto, s.join_eq, s.id, s.comp, s.silent, s.loss⟩
  let b : Stem R.atm u (fun _ x => x) T :=
    ⟨t.seq, t.join, t.onto, t.join_eq, t.id, t.comp, t.silent, t.loss⟩
  exact a.ascends b (counterpart Q J h R).2.2.2.2.2 (.of_forall fun _ _ => le_rfl)

private def zoom {P : Plaza} {L : Alphabet P} {i : Disk.Index} (s : Disk.Lens L i) :
    Stem (sat L.S) i.u (fun n x => x / n) s.R.S :=
  ⟨s.seq, s.join, fun _ _ f => ⟨_, s.run_spec f⟩, s.join_eq, s.id, s.comp, s.silent, s.loss⟩

private theorem lensTransfer {P Q : Plaza} (L : Alphabet P) (M : Alphabet Q)
    (h : L.S = M.S) (i) (s : Disk.Lens L i) : Nonempty (Disk.Lens M i) := by
  cases L; cases M; cases h
  exact ⟨⟨s.Q, s.R, s.seq, s.join, s.join_eq, s.run, s.run_spec, s.id, s.comp, s.silent, s.loss⟩⟩

public theorem precision : Precision := by
  constructor
  · intro P L i
    obtain ⟨A, _, B, e⟩ := fromSite L.S
    exact lensTransfer (gAlphabet (⊤ : B.Privacy)) L e i (lens _ i)
  · intro _ _ _ _ i s t _ b
    refine (zoom s).ascends (zoom t) b ?_
    filter_upwards [(eventually_ge_atTop 1).filter_mono i.free] with n hn x
    exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right bot_le (by exact_mod_cast hn))

-- End adapted from P3.Spec.Dimensioned
public theorem probeSites : ProbeSites := by
  intro Q u h
  let A := (probe Q).upScale u (fun _ => 1)
  have : A.Saturated := Up.saturated h
  refine ⟨site (one A), ⟨{
    seq := ⟨Up.val, Up.mkObj (P := probe Q), fun _ => rfl, fun _ => rfl⟩
    join := Up.arrow
    onto := fun _ _ f => ⟨_, Up.arrow_run f⟩
    join_eq _ _ := Up.arrow_eq
    id := Up.arrow_id
    comp := Up.arrow_comp
    silent := Up.silent_arrow
    loss := fun a => ?_
  }⟩⟩
  change Tendsto (fun n => (probe Q).loss (a n)) u (nhds (A.loss (Up.arrow a)))
  rw [Up.loss_arrow, Up.scale_one]
  exact (u.map _).le_nhds_lim

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
