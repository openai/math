module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Schur
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Harp.Pitch
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Label
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Range

/-!
# Construct the fundamental module
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function
open scoped RealInnerProductSpace
open Complex (I)
open LinearAlgebra.Langlands.Complexif

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  {T : SubTor G} {C : T.Chamber}

namespace Harp
variable [ConnectedSpace G] [HWTheory.{0}] (p : Harp C)

private theorem note_lattice {m} (hm : m ∈ T.X) (dm : C.Dominant m) :
    Nonempty (p.toPin.Note m) := by
  obtain ⟨σ,rfl⟩ := C.exists_highest p.max hm dm
  obtain ⟨v,nz,hv⟩ := p.high σ
  exact ⟨⟨σ.Space,ears σ.urep,v,nz,hv⟩⟩

private theorem note {m} (dm : C.Dominant m)
    {k : ℕ} (pos : 0 < k) (hk : (k:ℝ) • m ∈ T.X)
    (labels : ∀ a : strings C, ⟪m,T.coroot a⟫ = 0 ∨ ⟪m,T.coroot a⟫ = 1) :
    ∃ n : p.toPin.Note m, n.lad.Simple ∧ FiniteDimensional ℂ n.space := by
  have hx : Ladder.Strict (strings C) C.rho := fun a => C.strict_rho p.max _ (note_pos a)
  have inj : Injective (fun i : ℕ => (i:ℝ) * k) := by
    intro i j h
    exact_mod_cast mul_right_cancel₀ (by positivity) h
  have notes (i : ℕ) : Nonempty (p.toPin.Note (((i:ℝ)*k) • m)) := by
    apply p.note_lattice
    · rw [mul_smul,Nat.cast_smul_eq_nsmul]
      exact nsmul_mem hk _
    · intro a ha
      rw [inner_smul_right]
      exact mul_nonneg (by positivity) (dm a ha)
  obtain ⟨n,s⟩ := Pin.specialize p.generates hx inj notes
  exact ⟨n,s,range p.max ⟨n.high,n.nz,hx,s,note_two,labels,p.toPin.nil n.act hx⟩⟩

include p in
theorem strike (a : T.h) : Timbre C a := by
  obtain ⟨m,h,dm,k,pos,hk⟩ := label p.max C a
  have labels (b : strings C) : ⟪m,T.coroot b⟫ = 0 ∨ ⟪m,T.coroot b⟫ = 1 := by
    rw [h _ b.property]
    split <;> simp
  obtain ⟨n,s,fin⟩ := p.note dm pos hk labels
  let e := (Module.finBasis ℂ n.space).equivFun
  let : NormedAddCommGroup n.space := NormedAddCommGroup.induced _ _ e e.injective
  let : NormedSpace ℂ n.space := NormedSpace.induced _ _ _ e
  exact ⟨m,h,n.space, inferInstance,inferInstance,fin,
    restrictReal n.act,n.v,
    schur_restrict (p := p) s n.high n.nz (fun b => C.strict_rho p.max _ (note_pos b)),n.nz,
    restrict_tone (p := p) n.high.wt⟩

end Harp
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
