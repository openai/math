module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.SlotBasic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.GapData
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Split
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Principal

/-! Bundle sections and obstructions on the corner. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry BFlag Surf

variable {k ι : Type} [Field k] [IsAlgClosed k] [Fintype ι] [DecidableEq ι]
  [ExpansionLaw] {d n n' : ℕ} (P : Panel k d)

def secTip (m : ι → ℤ) (w : ℕ) (E : (P.D n).TB ι) :
    E.sec (P.baseD n) →ₗ[k] (ι → Band k (Mark d) n w) :=
  tip m w ∘ₗ P.secExp E

variable {E : (P.D n).TB ι}

lemma cutVec_secExp (h : n' ≤ n) (s : E.sec (P.baseD n)) :
    cutVec h (P.secExp E s) = P.secExp (P.thin h E) (P.secThin h E s) :=
  funext fun _ => (P.expn_cut h _).symm

lemma cutVec_secTip (m : ι → ℤ) (w : ℕ) (h : n' ≤ n) (s : E.sec (P.baseD n)) :
    cutVec h (P.secTip m w E s) = P.secTip m w (P.thin h E) (P.secThin h E s) := by
  simp only [secTip, LinearMap.comp_apply, cutVec_tip, cutVec_secExp]

lemma secExp_vertical (s : E.sec (P.baseD n)) : P.secExp E s ∈ vertical :=
  fun _ => P.vert_expn _

variable {m : ι → ℤ} {w : ℕ}

/-- Horizontal restriction, no surjectivity assumption. -/
lemma cutVec_horSide (h : n' ≤ n) {z} (hz : z ∈ P.horSide m w E) :
    cutVec h z ∈ P.horSide m w (P.thin h E) := by
  obtain ⟨x,⟨hx,hi⟩,rfl⟩ := hz
  exact ⟨_, ⟨P.mer_cut h hx, cutVec_inside h hi⟩, (cutVec_tip h m _ _).symm⟩

variable [PrincipalLaw]

lemma range_secTip (e : E.Neutral) (f : Fits m n w) :
    (P.secTip m w E).range = P.horSide m w E ⊓ vertSide m w :=
  P.range_tip_comp E f (P.range_secExp e)

lemma injective_secTip (e : E.Neutral) (f : Fits m n w) (det : P.WDetect m w E) :
    Function.Injective (P.secTip m w E) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  apply P.injective_secExp e
  rw [map_zero]
  exact det.zero (P.secExp_mem_mer s) (f.inside (P.secExp_vertical s)) hs

lemma slot_defect (e : E.Neutral) (f : Fits m n w)
    (interp : ∀ z, ∃ y ∈ P.mer E, z - y ∈ inside m) :
    Module.finrank k ((ι → Band k (Mark d) n w) ⧸ (P.horSide m w E ⊔ vertSide m w)) =
      E.sheaf.h (P.baseD n) 1 :=
  letI := E.sheaf.scalar (P.baseD n).spSections
  P.finrank_defect E f interp (P.boundary E) (P.surjective_boundary e)
    (fun _ => P.boundary_eq_zero_iff e)

lemma map_horSide_cutVec (e : E.Neutral)
    {K : ℤ} (interp : Interpolates (P.mer E) K) (hm : ∀ i, K ≤ m i) (h : n' ≤ n) :
    (P.horSide m w E).map (cutVec h) = P.horSide m w (P.thin h E) := by
  have r : cutVec h ∘ₗ tip m w = tip m w ∘ₗ
      (cutVec h : (ι → Jet k (Mark d) n) →ₗ[k] _) :=
    LinearMap.ext (cutVec_tip h m w)
  unfold horSide
  rw [← Submodule.map_comp, r, Submodule.map_comp, interp.map_cut hm, P.map_mer_cutVec e]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
