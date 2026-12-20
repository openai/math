module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UL.Uniform
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law

/-!
# UI input from WeakRFs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
open Sheet Filter Topology

variable {ι : Type*} {U : Ultrafilter ι}
  {W : ι → Coh} [∀ i, (W i).Here] {V : Coh} [V.Here]
  {P : GoodSet} {X : ∀ i, (W i).C.RF} {R : V.C.RF} {c : ℝ}

theorem of_weak
    (h : ∀ᶠ i in U, (X i).WeakRF P)
    (r : R.IsRF P) (c0 : 0 ≤ c)
    (rho : Tendsto (fun i => (X i).ρ) U (𝓝 (c * R.ρ)))
    (degree : ∀ B w, Tendsto (fun i => (W i).d ((X i).S B w)) U (𝓝 (c * V.d (R.S B w)))) :
    TestRF U P X R c where
  nonneg := c0
  refRF := r
  rank j := (rho.mul_const _).congr' (h.mono fun _ b => (b.rank j).symm)
  laws := h.mono fun _ b => b.toRFLaws
  neutral w := h.mono fun _ b => b.tape.neutral w
  bundle_S B w := h.mono fun _ b => b.bundle_S B w
  degree := degree
  ui B w ε e := by
    obtain ⟨p,hp⟩ := P.exists_mem
    exact ⟨_, h.mono fun _ b => (b.lower hp B w).put.trans_le e.le⟩
  two hp hq ne _ _ hu hv := by
    refine tendsto_const_nhds.congr' (h.mono fun i b => ?_)
    dsimp only
    rw [((W i).η.iso_arrT (b.tape.two hp hq ne hu hv)).epi.im,Ob.rk,sub_self]
  period hp _ _ _ _ part := by
    refine tendsto_const_nhds.congr' (h.mono fun i b => ?_)
    dsimp only
    rw [(b.period hp part 1 zero_le_one).epi.im,charge_full,sub_self]
  sharp B _ hp _ _ hu := h.mono fun _ b => b.sharp B hp hu
  crossing hp _ hd _ _ align w := h.mono fun _ b => by
    rw [← (b.isCross hp hd align.cross).eval w]
    exact Arr.ker_le_ker_comp ..

end OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
