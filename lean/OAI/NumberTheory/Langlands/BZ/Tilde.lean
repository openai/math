module

public import OAI.RepresentationTheory.Langlands.GK.API
public import OAI.NumberTheory.Langlands.WhBasic
public import OAI.NumberTheory.Langlands.Tilde

/-!
# GK duality for Whittaker functions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BZ

open RepresentationTheory.Langlands
open MGL GK

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}
  {ψ : AddCharacter K} {π : SmRep (MGL n K)}

def whTilde (L : wh ψ π) : wh ψ⁻¹ (π.pull theta) :=
  ⟨L.val.comp (π.ρ (long n K)), by
    intro u hu v
    have hh := Whittaker_isWhittaker (whFn_mem L v)
    simpa only [mul_one, RS.tilde, whFn_apply, π.ρ_mul, map_one, Module.End.one_apply]
      using! hh.tilde.eq hu 1⟩

lemma tilde_whFn (L : wh ψ π) (v : π) :
    RS.tilde (whFn L v) = whFn (whTilde L) v := by
  funext x; rw [RS.tilde, whFn_apply, π.ρ_mul]; rfl


lemma tilde_mem_pull {W} (hw : W ∈ Whittaker ψ π) :
    RS.tilde W ∈ Whittaker ψ⁻¹ (π.pull theta) :=
  Whittaker_induction_on hw
    (fun L v => tilde_whFn L v ▸ whFn_mem (whTilde L) v)
    (Whittaker _ _).zero_mem
    (fun _ _ => (Whittaker _ _).add_mem)
    (fun c _ => (Whittaker _ _).smul_mem c)

lemma tilde_mem [GK.Theory] [LocallyCompactSpace K] [IsUltrametricDist K]
    (h : π.Irred) (a : π.Admissible)
    {W} (hw : W ∈ Whittaker ψ π) :
    RS.tilde W ∈ Whittaker ψ⁻¹ π.dual := by
  rw [(GK.Theory.dual_isIso h a).whittaker_eq]
  exact tilde_mem_pull hw

end OAI.NumberTheory.Langlands.BZ
