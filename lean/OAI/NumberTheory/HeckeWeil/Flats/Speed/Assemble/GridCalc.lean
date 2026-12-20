module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Paths
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Finish

/-!
# Grid coefficients, contract and hardware
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

namespace Splice

-- large instance terms with `Hidden`
set_option synthInstance.maxSize 512

variable {c : Scale} (π : c.Partition) {s : Stage c} {r : Rep s.src}
  (e : Cell s r)

/-- Grid coefficient: cell coefficients wired via segment variables,
checking at terminals. -/
def coeff (d : s.Descriptor) (y : s.GridInput r) : ℚ :=
  ∑ h : Hidden s, check π y h * ∏ a, e.coeff (d a) (image π y h a)

lemma contract (y : s.GridInput r) :
    Contract c s.gridMass aggregate (fun d => coeff π e d y) (∏ a, r.block (y a)) := by
  rw [← collapse π y]
  exact Contract.sum (fun h =>
    (Contract.pi (fun a => e.contract (image π y h a))).sign _)
    (by oom [Bus.card (Hidden s)])

@[oom_inline] abbrev Guess := Hidden s × (s.Pos → e.bank.α)

lemma small : width (Guess e) ≤ s.gridMass := by oom

/-- Include segment variables in guesses -/
def run (p : s.Descriptor × s.GridInput r × Guess e) :
    Finish s.focus.b s.focus.w s.GridWire :=
  combine (check π p.2.1 p.2.2.1)
    (fun a => e.run (p.1 a, image π p.2.1 p.2.2.1 a, p.2.2.2 a))

lemma gates : Gates (run π e) s.gridCost := by
  wire [run, check]
  oom

lemma spec (d : s.Descriptor) (y : s.GridInput r) :
    coeff π e d y = ∑ g, weight (run π e (d, y, g)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp_rw [e.spec]
  exact (sum_weight_combine _ (fun a u => e.run (d a, image π y h a, u))).symm

lemma visited (d : s.Descriptor) (y : s.GridInput r) (g : Guess e)
    (nz : weight (run π e (d, y, g)) ≠ 0) :
    visits (run π e (d, y, g)) ≤ (aggregate d).room.val :=
  visits_combine_le _ _ (fun a => (d a).room.val)
    (fun _ => e.visited _ _ _) nz

end Splice
end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
