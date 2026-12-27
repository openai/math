module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Regula
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.PairProof.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Calibration.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Negative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Cone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Passage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Ticket
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Access
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Reach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Admitted

/-!
# The motivic regulator and its columns
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage

open Common Plate BSDSpec.RegImage


namespace PairProof

open Cord P6.SampleSpec P6.RegImage BSDSpec.Samples

variable {E : EC ℚ} {n : ℕ} (hn : 1 ≤ n)

local notation "V" => E.cof.shift n
local notation "W" => profile V
local notation "L" => ledger E n hn
local notation "R" => E.coordinates n

/-- The relation for polarization sign ε. -/
def pair (ε : ℚ) (x : Ensemble (L).K) : Mark W → Prop :=
  accords R (ε • (L).reg x)

variable {ε : ℚ} (hs : ε * ε = 1)

theorem mem_reg (ε : ℚ) (x : Ensemble (L).K) :
    ε • (L).reg x ∈ reg E (n+1) :=
  (reg_range E n hn).symm ▸ Submodule.smul_mem _ _ ⟨x,rfl⟩

include hs in
theorem paired : ImageTheorem atlas W (pair hn ε) where
  add := by
    intro x y s t h g
    rw [pair,map_add,smul_add]
    exact Coordinates.Aligned.add h g
  smul := by
    intro q x s h
    rw [pair,map_smul,smul_comm ε q]
    exact Coordinates.Aligned.smul h q
  exists_mark x := by
    obtain ⟨s,u⟩ := exists_aligned hn (mem_reg hn ε x)
    exact ⟨markEquiv V s,u⟩
  loop s := by
    obtain ⟨s,rfl⟩ := (markEquiv V).surjective s
    rw [pair,map_zero,smul_zero,accords,Equiv.symm_apply_apply,
      Coordinates.aligned_zero (E.qp.cordOne_negative _ (by omega))]
    refine exists_congr fun w => and_congr Iff.rfl ?_
    rw [← mark_loop,(markEquiv V).injective.eq_iff]
    exact eq_comm
  backed := by
    intro x s h
    obtain ⟨s,rfl⟩ := (markEquiv V).surjective s
    exact (backed_iff s).mpr (backed_aligned hn (mem_reg hn ε x) h)
  admitted := by
    intro s h
    obtain ⟨s,rfl⟩ := (markEquiv V).surjective s
    obtain ⟨hb,hk⟩ := (admitted_iff s).mp h
    obtain ⟨x,hx,u⟩ := reach hn s hb hk
    rw [reg_range E n hn] at hx
    obtain ⟨x,rfl⟩ := hx
    refine ⟨ε • x, ?_⟩
    rw [pair,map_smul,smul_smul,hs,one_smul]
    exact u

open Calibration P6.PathMark.Thom

include hs in
theorem law (g : E.qp.cordOne.space → Sprite E.qp 1)
    (hg : ∀ v, run (g v) = v.val) :
    ColumnLaw («V» := profile E.cof) (a := atlas)
      (puncture E) projs W (Equiv.refl _)
      (fun v => (g (rep E ε v)).val)
      n (L).K (pair hn ε) where
  cover x := by
    obtain ⟨r,h,b,D,z,_,u⟩ := cover _ x
    exact ⟨r,h,b,D,z,u⟩
  extract k r hr β D z hz x hx := by
    obtain ⟨pr,h,e,w⟩ := (L).certificate k hr β D z hz x hx
    let y := D.port β z hz
    have hy := D.coeff_port β z hz
    refine ⟨_,_,castReads k (root_smooth E) (diag E r) y hy r,
      seat k (flag (diag E r) y) ∘ₗ back («V» := E.qp.cordOne.twist (n+1:ℕ)) R ε,
      pr,?_,?_,fun v => ?_,fun u q => ?_⟩
    · rw [pair,e]
      exact extraction («V» := E.qp.cordOne.twist (n+1:ℕ)) (U := plane k (flag (diag E r) y))
        R h (E.qp.cordOne_negative _ (by omega)) (plane_honest ..) hs
        (factor_ne_zero n)
    · have hu : h.cls ∈ reg E (n+1) := by
        have := mem_reg hn (factor n)⁻¹ x
        rwa [e,inv_smul_smul₀ (factor_ne_zero n)] at this
      obtain ⟨T,hT⟩ := ticket E (n+1) (by omega) h hu
      exact (present k (root_smooth E) (diag E r) y hy).pass (2*r) r pr h.right T hT
    · let t := back R ε v
      let s := g (rep E ε (v ∘ Equiv.refl _))
      refine source k y hy r E (diag E r) (seat k (flag (diag E r) y) t) s (by omega) ?_
      have hs' : run s = t.val := by unfold s; rw [hg,rep_eq E ε n]; rfl
      rw [hs']
      exact seat_apply k (flag (diag E r) y) hr t
    · exact (restricts ..).trans (w u q).symm

end PairProof

open PairProof Calibration P6.SampleSpec P6.RegImage

public theorem proof (E : EC ℚ) :
    Regula atlas E.spec (profile E.cof)
      (fun n => profile (E.cof.shift n)) := by
  obtain ⟨b,_,g,hg,c⟩ := seeds E
  refine ⟨b,E.sap.S,_,_,puncture E,models,projs,
    (fun n h => (ledger E n h).K), (fun _ => Equiv.refl _),
    fun n => reindexes E.cof n,
    ⟨_,E.transpose_luff_cast,E.mul_self_luff_cast⟩, ?_⟩
  intro J h
  obtain ⟨ε,hs,rfl⟩ := skew_sign_luff E J h.1 h.2
  exact ⟨_,c ε hs,fun n hn => ⟨_,law hn hs g hg,paired hn hs⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
