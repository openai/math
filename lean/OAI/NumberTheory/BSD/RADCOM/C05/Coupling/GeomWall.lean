module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Marked
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Input
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Iteration
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.GeomCover
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Ultra

/-! Building the auxiliary rational tensor walls with marker. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05
open Filter Sheet
open scoped Topology

variable {T : Tower} {C : Sheet} [C.Length] [C.Tensor] [C.Linear KB]

namespace Geom

variable [UPTheory] [T.Laws] [C.Ab] [C.Ranked] [C.Rectangle] [C.ProductLength]
  [C.Compatible KB]

private theorem ultra (G : Geom T C) {U : Ultrafilter ℕ} (e : G.F = U) :
    (Padded.ultra U G.W).IsMarked G.pool ∧
      (Padded.ultra U G.W).toTensorWalls.Triangle G.pool := by
  have h := G.standard
  rw [e] at h
  have rk {s : Finset ℕ} {A} (hs : ↑s ⊆ G.pool) (a : (D s).Valid A) :
      Tendsto (fun n ↦ ((G.W n).X s A).rk) U (𝓝 (A.restr s).detP) := by
    rw [← e]
    exact tendsto_const_nhds.congr' (EventuallyEq.symm (G.rk hs a))

  have fit : Padded.Bounded U G.W G.pool D :=
    fun _ _ hs a ↦ .of_tendsto (rk hs a)
  have laws := h.coverLaws .aux fit
  refine ⟨⟨laws, h.coherent .aux fit, fun hs ↦
    ⟨laws.laws hs, laws.cover hs, fun a ↦ ?_⟩⟩, ?_⟩
  · rw [one_mul]
    exact WallRep.ultra_rk (rk hs a)
  · intro i j
    refine Tri.build fun t ht ↦ ?_
    have hs : ↑t.z ⊆ G.pool := fun i ↦ ht i
    have j := G.triangle t hs
    rw [e] at j
    exact ((h.data .aux fit).wall hs).im_le_sup t.valid t.step_r t.step_p t.step_q j



theorem exists_marked (T : Tower) [T.Laws] [T.CouplingInput]
    {pool : Set ℕ} {Y : TensorWalls C} (h : Y.IsStd pool false) {c : Color}
    (hc : ∀ i ∈ pool, color i = c) :
    ∃ U : Ultrafilter ℕ, FreeUl U ∧ ∃ W : Padded T (UPow U C),
      W.IsMarked pool ∧ W.toTensorWalls.Triangle pool := by
  obtain ⟨σ, inp⟩ := Tower.CouplingInput.exists_specs (T:=T) c
  let U := Ultrafilter.of divFilter
  have le : (U : Filter ℕ) ≤ divFilter := Ultrafilter.of_le _
  let G : Geom T C := ⟨pool,c,hc,σ,inp,U,le,Y,h⟩
  exact ⟨U, FreeUl.of_nat (le.trans divFilter.le_atTop), _, ultra G (U:=U) rfl⟩

end Geom
end OAI.NumberTheory.BSD.RADCOM.C05
