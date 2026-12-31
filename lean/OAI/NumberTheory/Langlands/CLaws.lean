module

public import OAI.NumberTheory.Langlands.CForm.CIntegral

/-! Completed restriction, projection and sum laws. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac ENNReal
open Filter Topology

universe u
variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C} {A B D : FB C}

namespace CForm
open Geometry.Langlands.Finish EBT

variable {S : FG C} {x x' : CForm P} {y y' : CForm Q} {z : CForm R}

variable {i p : Mor P Q}

theorem integral_restrict_self (hi : i.Monic) (y : CForm Q) :
    Integral (restrict hi y) y i := by
  refine ind y (closed_integral (by fun_prop) (by fun_prop)) ?_
  intro M
  rw [restrict_mk, integral_mk, ← LForm.le_restrict_iff (hi := hi)]

theorem integral_project_self (hp : p.Epic) (x : CForm P) :
    Integral x (project hp x) p := by
  refine ind x (closed_integral (by fun_prop) (by fun_prop)) ?_
  intro L
  rw [project_mk, integral_mk, ← LForm.project_le_iff (hp := hp)]

theorem integral_restrict (hi : i.Monic) (f : Mor R P) :
    Integral z (restrict hi y) f ↔ Integral z y (f ≫ₐ i) := by
  refine ⟨fun h ↦ h.seq (integral_restrict_self ..), fun h ↦ ?_⟩
  refine ind_integral h (closed_integral (by fun_prop) (by fun_prop)) ?_
  simp [LForm.integral_restrict_iff]

theorem integral_project (hp : p.Epic) (f : Mor Q R) :
    Integral (project hp x) z f ↔ Integral x z (p ≫ₐ f) := by
  refine ⟨fun h ↦ (integral_project_self ..).seq h, fun h ↦ ?_⟩
  refine ind_integral h (closed_integral (by fun_prop) (by fun_prop)) ?_
  simp [LForm.integral_project_iff]

theorem le_restrict (hi : i.Monic) : x ≤ restrict hi y ↔ Integral x y i := by
  rw [← integral_aid, integral_restrict, Mor.aid_seq]

theorem project_le (hp : p.Epic) : project hp x ≤ y ↔ Integral x y p := by
  rw [← integral_aid, integral_project, Mor.seq_aid]

theorem restrict_inf (hi : i.Monic) :
    restrict hi (y ⊓ y') = restrict hi y ⊓ restrict hi y' :=
  eq_of_forall_le_iff fun _ ↦ by simp [le_restrict, integral_inf]

theorem project_sup (hp : p.Epic) :
    project hp (x ⊔ x') = project hp x ⊔ project hp x' :=
  eq_of_forall_ge_iff fun _ ↦ by simp [project_le, integral_sup]

section
variable (e : IsoA P Q)

theorem integral_reframe (x : CForm P) : Integral x (reframe e x) e.hom := by
  refine ind x (closed_integral (by fun_prop) (by fun_prop)) ?_
  simp [LForm.integral_reframe]

theorem integral_reframe_inv (x : CForm P) : Integral (reframe e x) x e.inv := by
  refine ind x (closed_integral (by fun_prop) (by fun_prop)) ?_
  simp [LForm.integral_reframe_inv]

theorem integral_from_reframe (f : Mor Q R) :
    Integral (reframe e x) z f ↔ Integral x z (e.hom ≫ₐ f) :=
  ⟨fun h ↦ (integral_reframe e x).seq h, fun h ↦ by simpa using (integral_reframe_inv e x).seq h⟩

theorem integral_to_reframe (f : Mor R Q) :
    Integral z (reframe e x) f ↔ Integral z x (f ≫ₐ e.inv) :=
  ⟨fun h ↦ h.seq (integral_reframe_inv e x), fun h ↦ by simpa [Mor.seq_assoc] using h.seq (integral_reframe e x)⟩

theorem reframe_le : reframe e x ≤ y ↔ Integral x y e.hom := by
  rw [← integral_aid, integral_from_reframe, Mor.seq_aid]

theorem le_reframe : y ≤ reframe e x ↔ Integral y x e.inv := by
  rw [← integral_aid, integral_to_reframe, Mor.aid_seq]

theorem reframe_eq : reframe e x = y ↔ Integral x y e.hom ∧ Integral y x e.inv := by
  rw [le_antisymm_iff, reframe_le, le_reframe]

@[simp] theorem reframe_symm (x : CForm P) : reframe e.symm (reframe e x) = x :=
  (reframe_eq _).mpr ⟨integral_reframe_inv e x, integral_reframe e x⟩

@[simp] theorem reframe_le_reframe : reframe e x ≤ reframe e x' ↔ x ≤ x' := by
  rw [reframe_le, integral_to_reframe]
  simp [integral_aid]

def reframeIso : CForm P ≃o CForm Q where
  toFun := reframe e
  invFun := reframe e.symm
  left_inv := reframe_symm _
  right_inv := reframe_symm e.symm
  map_rel_iff' := reframe_le_reframe _

end

open bip
section
variable (x : CForm P) (y : CForm Q)

theorem integral_inl : Integral x (sum x y) inl := by
  refine ind₂ x y (closed_integral (by fun_prop) (by fun_prop)) ?_
  simp [LForm.integral_inl]

theorem integral_inr : Integral y (sum x y) inr := by
  refine ind₂ x y (closed_integral (by fun_prop) (by fun_prop)) ?_
  simp [LForm.integral_inr]

theorem integral_fst : Integral (sum x y) x fst := by
  refine ind₂ x y (closed_integral (by fun_prop) (by fun_prop)) ?_
  simp [LForm.integral_fst]

theorem integral_snd : Integral (sum x y) y snd := by
  refine ind₂ x y (closed_integral (by fun_prop) (by fun_prop)) ?_
  simp [LForm.integral_snd]

theorem integral_to_sum (f : Mor R (bip P Q)) :
    Integral z (sum x y) f ↔ Integral z x (f ≫ₐ fst) ∧ Integral z y (f ≫ₐ snd) := by
  refine ⟨fun h => ⟨h.seq (integral_fst x y), h.seq (integral_snd x y)⟩, fun h => ?_⟩
  rw [← lift_eta f]
  exact (h.1.seq (integral_inl x y)).add (h.2.seq (integral_inr x y))

theorem integral_from_sum (f : Mor (bip P Q) R) :
    Integral (sum x y) z f ↔ Integral x z (inl ≫ₐ f) ∧ Integral y z (inr ≫ₐ f) := by
  refine ⟨fun h => ⟨(integral_inl x y).seq h, (integral_inr x y).seq h⟩, fun h => ?_⟩
  rw [← desc_eta f]
  exact ((integral_fst x y).seq h.1).add ((integral_snd x y).seq h.2)

theorem integral_from_push (f : Mor P Q) (g : Mor Q R) :
    Integral (push f x y) z g ↔ Integral x z (f ≫ₐ g) ∧ Integral y z g := by
  simp only [push, integral_project, integral_from_sum, inl_desc_seq, inr_desc_seq,
    Mor.aid_seq, Mor.neg_seq]
  rw [and_comm]
  exact and_congr ⟨fun h => by simpa using h.neg, Integral.neg⟩ Iff.rfl

theorem integral_to_pull (f : Mor P Q) (g : Mor R P) :
    Integral z (pull f x y) g ↔ Integral z x g ∧ Integral z y (g ≫ₐ f) := by
  simp [pull, integral_restrict, integral_to_sum, and_comm]

end

theorem sum_inf (x x' : CForm P) (y y' : CForm Q) :
    sum (x ⊓ x') (y ⊓ y') = sum x y ⊓ sum x' y' := by
  refine ind₄ x x' y y' (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.sum_inf]

theorem sum_sup (x x' : CForm P) (y y' : CForm Q) :
    sum (x ⊔ x') (y ⊔ y') = sum x y ⊔ sum x' y' := by
  refine ind₄ x x' y y' (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.sum_sup]

theorem restrict_seq {j : Mor Q R} (hi : i.Monic) (hj : j.Monic) (z : CForm R) :
    restrict hi (restrict hj z) = restrict (hi.seq hj) z :=
  eq_of_forall_le_iff fun _ ↦ by rw [le_restrict, integral_restrict, le_restrict]

theorem project_seq {q : Mor Q R} (hp : p.Epic) (hq : q.Epic) (x : CForm P) :
    project hq (project hp x) = project (hp.seq hq) x :=
  eq_of_forall_ge_iff fun _ ↦ by rw [project_le, integral_project, project_le]

end CForm

omit [GenericSeed] in
private theorem epi_aux {C : Ac} [Abel C] {P Q R S T : C}
    {i : Mor P Q} {j : Mor R S} {p : Mor Q S} {q : Mor S T} {r : Mor P R}
    (hi : ShortExactA i (p ≫ₐ q)) (hj : ShortExactA j q) (hp : p.Epic)
    (h : r ≫ₐ j = i ≫ₐ p) : r.Epic := by
  intro x
  obtain ⟨y,hy⟩ := hp (j x)
  have : (p ≫ₐ q) y = 0 := by
    rw [Mor.seq_apply, hy]
    exact (hj.exact _).mpr ⟨_, rfl⟩
  obtain ⟨z,rfl⟩ := (hi.exact y).mp this
  exact ⟨z, hj.monic (by rw [← Mor.seq_apply, h, Mor.seq_apply, hy])⟩

variable {S T : FG C} {i : Mor P Q} {j : Mor R S} {p : Mor Q S} {q : Mor S T} {r : Mor P R}

namespace LForm

theorem Integral.lift_congr {L : LForm P} {M : LForm Q} {f g : Mor P Q}
    (a : L.Chart A) (b : M.Chart B) (hf : L.Integral M f) (hg : L.Integral M g)
    (h : f = g) : hf.lift a b = hg.lift a b := by subst g; rfl

/-- Independence of order for subquotient restriction. -/
theorem subquotient (hi : ShortExactA i (p ≫ₐ q)) (hj : ShortExactA j q) (hp : p.Epic)
    (hr : r.Epic) (h : r ≫ₐ j = i ≫ₐ p) (M : LForm Q) :
    (M.restrict hi.monic).project hr = (M.project hp).restrict hj.monic := by
  let L := M.restrict hi.monic
  let N := M.project hp
  let R' := N.restrict hj.monic
  let Z := N.project hj.epic
  have I : Res L M i := restrict_res ..
  have J : Res R' N j := restrict_res ..
  have P' : Proj M N p := project_proj ..
  have Q' : Proj N Z q := project_proj ..
  have PQ : Proj M Z (p ≫ₐ q) :=
    (project_eq_iff _ _ hi.epic).mp (M.project_seq hp hj.epic)
  have fr : L.Integral R' r := by
    unfold R'
    rw [integral_restrict_iff, h]
    exact I.integral.seq P'.integral
  let a := L.chart; let b := M.chart; let c := R'.chart; let d := N.chart; let e := Z.chart
  apply (project_eq_iff ..).mpr
  refine proj_of_strictEpi a c _ ?_ (fr.gen_lift a c)
  have Sp := P'.strictEpi hp b d
  have Si := lift_short hi I PQ a b e
  have Sj := lift_short hj J Q' c d e
  have eq : PQ.integral.lift b e = _ := Integral.lift_seq b d e P'.integral Q'.integral
  rw [eq] at Si
  intro t
  have K := Si t
  rw [AF.map_seq] at K
  apply epi_aux K (Sj t) (Sp t)
  rw [← AF.map_seq, ← AF.map_seq,
    ← Integral.lift_seq a c d fr J.integral, ← Integral.lift_seq a b d I.integral P'.integral,
    Integral.lift_congr _ _ _ (I.integral.seq P'.integral) h]

end LForm

namespace CForm

open Geometry.Langlands

theorem subquotient (hi : ShortExactA i (p ≫ₐ q)) (hj : ShortExactA j q) (hp : p.Epic)
    (hr : r.Epic) (h : r ≫ₐ j = i ≫ₐ p) (y : CForm Q) :
    project hr (restrict hi.monic y) = restrict hj.monic (project hp y) := by
  refine Finish.ind y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.subquotient hi hj hp hr h]

end CForm
end OAI.NumberTheory.Langlands
