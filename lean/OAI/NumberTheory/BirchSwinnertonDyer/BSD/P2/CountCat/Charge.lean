module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Internal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Tests and length
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer


open _root_.CategoryTheory CategoryTheory Limits SharedCat Count Count.Reduced Filter Topology
open scoped ENNReal

namespace CountCat

variable {σ : Scale} {X Y : CountCat σ} {I : Index} {x : X.Test I} {S : Subobject X}

theorem weight_eq (X : CountCat σ) : X.weight = ENNReal.ofReal (len X) := by
  rw [len_eq, weight, ENNReal.ofReal_toReal X.bounded]

theorem In.charge_le (h : In x S) : charge x ≤ ENNReal.ofReal (size S) := by
  obtain ⟨y,rfl⟩ := h
  exact (charge_app_le ..).trans ((charge_le_weight y).trans (weight_eq _).le)

theorem charge_app (u : X ⟶ Y) [Mono u] (x : X.Test I) :
    charge (CountCat.app I u x) = charge x := by
  obtain ⟨v,h⟩ := has_retraction u
  apply (charge_app_le ..).antisymm
  calc
    charge x = charge (CountCat.app I v (CountCat.app I u x)) := by rw [← app_comp,h,app_id]
    _ ≤ _ := charge_app_le ..

theorem exists_charge (S : Subobject X) :
    ∃ (I : Index) (x : X.Test I), In x S ∧ charge x = ENNReal.ofReal (size S) :=
  ⟨_, _, in_arrow S (universal _), (charge_app ..).trans ((charge_universal _).trans (weight_eq _))⟩

theorem In.charge_proj_le (h : In x S) (T : Subobject X) :
    charge (CountCat.app I T.proj x) ≤ ENNReal.ofReal (dirDist S T) := by
  rw [dirDist_eq_size_push]
  exact (h.app T.proj).charge_le

/-- Move to another cut with charge loss at most directional distance. -/
theorem In.move (h : In x S) (T : Subobject X) :
    ∃ y, In y T ∧ charge (x-y) ≤ ENNReal.ofReal (dirDist S T) := by
  obtain ⟨v,hv⟩ := has_section T.proj
  refine ⟨x-CountCat.app I v (CountCat.app I T.proj x), ?_, ?_⟩
  · rw [in_iff_proj,map_sub, ← app_comp, hv, app_id, sub_self]
  · rw [sub_sub_cancel]
    exact (charge_app_le ..).trans (h.charge_proj_le T)

theorem in_of_tendsto {A : Type*} {l : Filter A} [l.NeBot] {f : A → Subobject X}
    (h : Tendsto f l (𝓝 S)) (hx : ∀ᶠ a in l, In x (f a)) : In x S := by
  rw [in_iff_proj, ← charge_eq_zero]
  have hh : Tendsto (fun a => ENNReal.ofReal (dist (f a) S)) l (𝓝 0) := by
    simpa only [Function.comp_def, dist_self, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp (h.dist tendsto_const_nhds (b := S))
  exact le_antisymm (ge_of_tendsto hh (hx.mono fun _ hx =>
    (hx.charge_proj_le S).trans (ENNReal.ofReal_le_ofReal (dirDist_le_dist ..)))) zero_le

@[simp] theorem in_finset_inf {A : Type*} (s : Finset A) (f : A → Subobject X) :
    In x (s.inf f) ↔ ∀ a ∈ s, In x (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => simp [ih]

@[simp] theorem in_iInf {A : Sort*} {f : A → Subobject X} :
    In x (⨅ i, f i) ↔ ∀ i, In x (f i) := by
  classical
  refine ⟨fun h i => h.mono (iInf_le ..), ?_⟩
  intro h
  have e : (⨅ i : PLift A, f i.down) = ⨅ i, f i :=
    le_antisymm (le_iInf fun i => iInf_le (fun j : PLift A => f j.down) ⟨i⟩)
      (le_iInf fun i => iInf_le _ _)
  rw [← e]
  exact in_of_tendsto (tendsto_finset_inf _) (Eventually.of_forall fun _ =>
    (in_finset_inf ..).mpr fun _ _ => h _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat
