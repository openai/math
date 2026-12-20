module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.FaceLift
public import OAI.NumberTheory.BSD.C04.Face.Split
import OAI.NumberTheory.BSD.C04.Herm.Order
import Mathlib.Algebra.Order.Star.Real

/-!
# Effective widths and costs for double faces

`f.eff W` is computed on chosen tangent bases. Inequality or equality
of effective widths on `f` persists on any extension and after any lift.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD

section

open Matrix
variable {ι κ σ : Type*} [Finite ι] [Finite κ] [Finite σ]

namespace Face

theorem eff_le_lift {F : Face ι ℝ} {A B : Herm ι ℝ} (h : F.eff A ≤ F.eff B) (e : QEmb ι κ) :
    (F.lift e).eff (A.lift e) ≤ (F.lift e).eff (B.lift e) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let G := F.lift e
  have ho (w) (hw : w ∈ F.support) :
      (G.tangent ℝ * e.M ℝ) *ᵥ w.col.vec ℝ = 0 := by
    rw [← mulVec_mulVec, Col.M_mulVec_vec, mulVec_smul]
    have hz := (G.isTangent_tangent ℝ).orth (w.push e)
      ((push_mem_support_lift ..).mpr hw)
    rcases w.col_push_parallel e with hp|hp <;> rw [hp] at hz <;>
      try simp only [Col.vec_neg, mulVec_neg, neg_eq_zero] at hz
    all_goals rw [hz, smul_zero]
  obtain ⟨U, hU⟩ := (F.isTangent_tangent ℝ).factor_orth ho
  change G.eff _ ≤ G.eff _
  simp only [eff, Herm.lift_eq_push, Herm.push_push, ← hU]
  rw [← Herm.push_push, ← Herm.push_push]
  exact Herm.push_mono h _

end Face
end

namespace C05

variable {ι κ σ : Bool → Type}

namespace DFace

variable {f g : DFace ι} {w : DWall ι}

section Cost

@[simp] theorem cost_bot : (⊥ : DFace ι).cost = 0 := funext fun _ => Face.cost_bot

theorem Free.cost_add (hw : f.Free w) {t} (ht : 0 ≤ t) :
    (f.add w t).cost = f.cost + t • w.cost := by
  funext i
  by_cases h : i = w.1
  · subst i
    simp only [cost_apply, add_fst, Pi.add_apply, Pi.smul_apply, DWall.cost_fst]
    exact Face.Free.cost_add hw ht
  · simp [add_ne _ h, w.cost_ne h]

theorem Cuts.cost {t} (h : f.Cuts g w t) :
    g.cost = f.cost + t • w.cost :=
  h.eq_add ▸ h.free.cost_add h.pos.le

theorem cost_eq_sum (f : DFace ι) :
    f.cost = ∑ w ∈ f.support, f.thick w • w.cost := by
  classical
  induction f using induction with
  | empty => simp
  | append f w t ih hw ht =>
    rw [hw.cost_add ht.le, hw.support_add ht, Finset.sum_insert hw.notMem,
        hw.add_self ht.le, add_comm, ih]
    congr 1
    exact Finset.sum_congr rfl fun v hv => by rw [f.subset_add w t v hv]

theorem cost_erase (f : DFace ι) (w) :
    (f.erase w).cost = f.cost - f.thick w • w.cost := by
  by_cases h : w ∈ f.support
  · rw [(cuts_erase h).cost, add_sub_cancel_right]
  · have he : f.erase w = f := by simpa [thick_zero h] using f.add_erase w
    simp [he, thick_zero h]

variable [∀ i, Finite (ι i)] [∀ i, Finite (κ i)]

theorem cost_nonneg (f : DFace ι) : 0 ≤ f.cost := fun i => (f i).cost_nonneg

theorem cost_mono (h : ∀ w, f.thick w ≤ g.thick w) :
    f.cost ≤ g.cost := by
  intro i
  rw [cost_apply, cost_apply, Face.cost_eq_weight, Face.cost_eq_weight]
  exact WallExp.weight_mono (fun u => h ⟨i, u⟩)

theorem Subset.cost_le (h : f.Subset g) : f.cost ≤ g.cost := by
  refine cost_mono fun w => ?_
  by_cases hw : w ∈ f.support
  · exact (h w hw).ge
  · exact (thick_zero hw).trans_le (g.nonneg _)

theorem cost_lift (f : DFace ι) (e : DEmb ι κ) :
    (f.lift e).cost = f.cost.lift e :=
  funext fun _ => Face.cost_lift ..

theorem cost_pad (f : DFace ι) (i : DInc ι κ) :
    (f.pad i).cost = f.cost.pad i := by
  rw [← lift_pad, cost_lift, DWidth.lift_pad]

end Cost
end DFace

variable [∀ i, Finite (ι i)] [∀ i, Finite (κ i)] [∀ i, Finite (σ i)]

theorem DIso.cost_joinFace (s : DIso (DSum ι κ) σ) (f : DFace ι) (g : DFace κ) :
    (s.joinFace f g).cost = s.joinWidth f.cost g.cost :=
  funext fun i => Face.cost_join (f i) (g i) (s i)

namespace DFace

theorem cost_block (f : DFace ι) (g : DFace κ) :
    (f.block g).cost = f.cost.block g.cost := by
  rw [← DIso.id_joinFace, DIso.cost_joinFace, DIso.id_joinWidth]

section Eff

abbrev tanAxes (f : DFace ι) (i : Bool) := Fin (f i).dim

def eff (f : DFace ι) (W : DWidth ι) : DWidth f.tanAxes :=
  fun b => (f b).eff (W b)

@[simp] theorem eff_apply (f : DFace ι) (W : DWidth ι) (b : Bool) :
    eff f W b = (f b).eff (W b) := rfl

variable (f : DFace ι)

theorem pd_eff {W} : (f.eff W).PD ↔ f.PD W := Iff.rfl

@[simp] theorem eff_zero :
    f.eff 0 = 0 :=
  funext fun _ => Face.eff_zero _

theorem eff_add (U V) :
    f.eff (U + V) = f.eff U + f.eff V :=
  funext fun _ => Face.eff_add ..

theorem eff_sub (U V) :
    f.eff (U - V) = f.eff U - f.eff V :=
  funext fun _ => Face.eff_sub ..

theorem eff_smul (r : ℝ) (W) :
    f.eff (r • W) = r • f.eff W :=
  funext fun _ => Face.eff_smul ..

theorem eff_neg (W) :
    f.eff (-W) = -f.eff W :=
  funext fun _ => Face.eff_neg ..

def effLin : DWidth ι →ₗ[ℝ] DWidth f.tanAxes where
  toFun := f.eff
  map_add' := f.eff_add
  map_smul' := f.eff_smul

@[simp] theorem effLin_apply (W) : f.effLin W = f.eff W := rfl

theorem eff_sum {α : Type*} (s : Finset α) (W : α → DWidth ι) :
    f.eff (∑ a ∈ s, W a) = ∑ a ∈ s, f.eff (W a) := map_sum f.effLin W s

theorem eff_surjective : Function.Surjective f.eff :=
  fun X => ⟨fun i => ((f i).eff_surjective (X i)).choose,
    funext fun i => ((f i).eff_surjective (X i)).choose_spec⟩

variable {U V : DWidth ι}

theorem eff_mono (h : U ≤ V) : f.eff U ≤ f.eff V :=
  fun i => Herm.push_mono (h i) _

@[simp] theorem eff_cost : f.eff f.cost = 0 :=
  funext fun _ => Face.eff_cost _

variable {f} {g : DFace ι}

theorem eff_cost_of_subset (h : g.support ⊆ f.support) : f.eff g.cost = 0 :=
  funext fun i => Face.eff_cost_of_subset (support_subset_iff.mp h i)

theorem eff_wall_zero {w : DWall ι} (hw : ¬ f.Free w) : f.eff w.cost = 0 := by
  funext i
  by_cases h : i = w.1
  · subst i
    rw [eff_apply, DWall.cost_fst]
    exact Face.eff_wall_zero hw
  · simp [w.cost_ne h]

theorem eff_support {w : DWall ι} (hw : w ∈ f.support) : f.eff w.cost = 0 :=
  eff_wall_zero (fun hn => hn.notMem hw)

theorem eff_le_mono (h : f.support ⊆ g.support) (hle : f.eff U ≤ f.eff V) :
    g.eff U ≤ g.eff V := by
  intro i
  obtain ⟨_, _, he⟩ := Face.eff_factor (K := ℝ) (support_subset_iff.mp h i)
  rw [eff_apply, eff_apply, he, he (V i)]
  exact Herm.push_mono (hle i) _

theorem eff_eq_mono (h : f.support ⊆ g.support) (he : f.eff U = f.eff V) :
    g.eff U = g.eff V :=
  le_antisymm (eff_le_mono h he.le) (eff_le_mono h he.ge)

theorem pd_congr (h : f.eff U = f.eff V) : f.PD U ↔ f.PD V := by
  rw [← pd_eff, h, pd_eff]

theorem val_congr (h : f.eff U = f.eff V) :
    f.val U = f.val V :=
  congrArg₂ (· * ·) (Face.val_congr (congrFun h _)) (Face.val_congr (congrFun h _))

theorem cap_congr (h : f.eff U = f.eff V) :
    f.cap U = f.cap V :=
  congrArg₂ (· * ·) (Face.cap_congr (congrFun h _)) (Face.cap_congr (congrFun h _))

theorem bot_eff_injective : Function.Injective (⊥ : DFace ι).eff :=
  fun _ _ h => funext fun i => Face.bot_eff_injective (congrFun h i)

theorem PD.mono_eff (h : f.PD U) (hle : f.eff U ≤ f.eff V) : f.PD V :=
  fun i => Herm.PD.mono (h i) (hle i)

theorem PD.mono (h : f.PD U) (hle : U ≤ V) : f.PD V :=
  h.mono_eff (eff_mono _ hle)

theorem eff_le_lift (h : f.eff U ≤ f.eff V) (e : DEmb ι κ) :
    (f.lift e).eff (U.lift e) ≤ (f.lift e).eff (V.lift e) :=
  fun i => Face.eff_le_lift (h i) (e i)

theorem eff_eq_lift (h : f.eff U = f.eff V) (e : DEmb ι κ) :
    (f.lift e).eff (U.lift e) = (f.lift e).eff (V.lift e) :=
  le_antisymm (eff_le_lift h.le e) (eff_le_lift h.ge e)

theorem eff_le_lift_iff (e : DIso ι κ) :
    (f.lift e.toEmb).eff (U.lift e.toEmb) ≤ (f.lift e.toEmb).eff (V.lift e.toEmb) ↔
      f.eff U ≤ f.eff V := by
  refine ⟨fun h => ?_, fun h => eff_le_lift h _⟩
  have := eff_le_lift h e.symm.toEmb
  rwa [lift_symm, DWidth.lift_symm, DWidth.lift_symm] at this

theorem eff_eq_lift_iff (e : DIso ι κ) :
    (f.lift e.toEmb).eff (U.lift e.toEmb) = (f.lift e.toEmb).eff (V.lift e.toEmb) ↔
      f.eff U = f.eff V := by
  rw [le_antisymm_iff, eff_le_lift_iff, eff_le_lift_iff, ← le_antisymm_iff]

end Eff
end DFace

namespace DIso

open DFace
variable {f : DFace ι} {g : DFace κ} {U U' : DWidth ι} {V V' : DWidth κ}
variable (s : DIso (DSum ι κ) σ)

theorem eff_le_join (hf : f.eff U ≤ f.eff U') (hg : g.eff V ≤ g.eff V') :
    (s.joinFace f g).eff (s.joinWidth U V) ≤
      (s.joinFace f g).eff (s.joinWidth U' V') := by
  rw [joinWidth, joinWidth, eff_add, eff_add]
  exact add_le_add
    (eff_le_mono (s.subset_joinFace_left f g).support (eff_le_lift hf _))
    (eff_le_mono (s.subset_joinFace_right f g).support (eff_le_lift hg _))

theorem eff_eq_join (hf : f.eff U = f.eff U') (hg : g.eff V = g.eff V') :
    (s.joinFace f g).eff (s.joinWidth U V) =
      (s.joinFace f g).eff (s.joinWidth U' V') :=
  le_antisymm (s.eff_le_join hf.le hg.le) (s.eff_le_join hf.ge hg.ge)

end DIso
end C05
end OAI.NumberTheory.BSD
