module

public import OAI.NumberTheory.BSD.C14.DCut

/-! Additional dual cut API for Stage. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000

open OAI.NumberTheory.HeckeWeil.AR Function
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} {X Y X' Y' : C.Obj}

namespace Hom

/-- Forward image horizontally by `g` and backwards preimage vertically by `u`.

The commutative square (dual orientation) is:

```
    g
  X → Y
u ↓   ↓ v
 X' → Y'
    g'
```
-/
theorem dmap_dcomap_le {u : X' ⟶ₒ X} {v : Y' ⟶ₒ Y} {g : Y ⟶ₒ X} {g' : Y' ⟶ₒ X'}
    (sq : g.comp v = u.comp g') (U : X'.DCut) :
    g.dmap (u.dcomap U) ≤ v.dcomap (g'.dmap U) := by
  rw [← dmap_le_iff_le_dcomap, ← comp_dmap, sq, comp_dmap, dmap_dcomap]
  exact g'.dmap_mono inf_le_right

theorem dmap_dcomap_eq_horiz {u : X' ⟶ₒ X} {v : Y' ⟶ₒ Y} {g : Y ⟶ₒ X} {g' : Y' ⟶ₒ X'}
    (sq : g.comp v = u.comp g') (hg : Surjective g.dapply) (hg' : Injective g'.dapply)
    (U : X'.DCut) :
    g.dmap (u.dcomap U) = v.dcomap (g'.dmap U) := by
  nth_rw 1 [← g'.dcomap_dmap_of_injective hg' U]
  rw [← comp_dcomap, ← sq, comp_dcomap, dmap_dcomap_of_surjective hg]

theorem dmap_dcomap_eq_vert {u : X' ⟶ₒ X} {v : Y' ⟶ₒ Y} {g : Y ⟶ₒ X} {g' : Y' ⟶ₒ X'}
    (sq : g.comp v = u.comp g') (hu : Surjective u.dapply) (hv : Injective v.dapply)
    (U : X'.DCut) :
    g.dmap (u.dcomap U) = v.dcomap (g'.dmap U) := by
  nth_rw 2 [← u.dmap_dcomap_of_surjective hu U]
  rw [← comp_dmap, ← sq, comp_dmap, dcomap_dmap_of_injective hv]

variable {f : X ⟶ₒ Y}

theorem dmap_le_dmap_iff_of_injective (h : Injective f.dapply) {U V : Y.DCut} :
    f.dmap U ≤ f.dmap V ↔ U ≤ V := by
  rw [dmap_le_iff_le_dcomap, dcomap_dmap_of_injective h]

theorem dcomap_le_dcomap_iff_of_surjective (h : Surjective f.dapply) {U V : X.DCut} :
    f.dcomap U ≤ f.dcomap V ↔ U ≤ V := by
  rw [← dmap_le_iff_le_dcomap, dmap_dcomap_of_surjective h]

theorem injective_dmap (h : Injective f.dapply) : Injective f.dmap :=
  LeftInverse.injective (dcomap_dmap_of_injective h)

theorem injective_dcomap (h : Surjective f.dapply) : Injective f.dcomap :=
  LeftInverse.injective (dmap_dcomap_of_surjective h)

theorem surjective_dmap (h : Surjective f.dapply) : Surjective f.dmap :=
  fun _ => ⟨_, dmap_dcomap_of_surjective h _⟩

theorem surjective_dcomap (h : Injective f.dapply) : Surjective f.dcomap :=
  fun _ => ⟨_, dcomap_dmap_of_injective h _⟩

theorem dmap_inf_of_injective (h : Injective f.dapply) (U V : Y.DCut) :
    f.dmap (U ⊓ V) = f.dmap U ⊓ f.dmap V := by
  rw [← dmap_inf_dcomap, dcomap_dmap_of_injective h]

theorem dcomap_sup_of_surjective (h : Surjective f.dapply) (U V : X.DCut) :
    f.dcomap (U ⊔ V) = f.dcomap U ⊔ f.dcomap V := by
  rw [← dcomap_sup_dmap, dmap_dcomap_of_surjective h]

variable (f)

theorem dmap_finset_sup {ι : Type*} (s : Finset ι) (U : ι → Y.DCut) :
    f.dmap (s.sup U) = s.sup (fun i => f.dmap (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, dmap_sup, ih]

theorem dcomap_finset_inf {ι : Type*} (s : Finset ι) (U : ι → X.DCut) :
    f.dcomap (s.inf U) = s.inf (fun i => f.dcomap (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.inf_insert, Finset.inf_insert, dcomap_inf, ih]

theorem comp_drange (g : Y ⟶ₒ X') (f : X ⟶ₒ Y) :
    (g.comp f).drange = f.dmap g.drange := rfl

theorem comp_dker (g : Y ⟶ₒ X') (f : X ⟶ₒ Y) :
    (g.comp f).dker = g.dcomap f.dker :=
  comp_dcomap g f ⊥

theorem gap_dmap_le (U V : Y.DCut) :
    gap (f.dmap U) (f.dmap V) ≤ gap U V := by
  rw [gap_dmap]
  exact gap_anti_right _ (dmap_le_iff_le_dcomap.mp le_rfl)

theorem gap_dcomap_le (U V : X.DCut) :
    gap (f.dcomap U) (f.dcomap V) ≤ gap U V := by
  rw [← gap_dmap]
  exact gap_mono_left (dmap_le_iff_le_dcomap.mpr le_rfl) _

theorem d1_dmap_le (U V : Y.DCut) : d1 (f.dmap U) (f.dmap V) ≤ d1 U V :=
  add_le_add (f.gap_dmap_le U V) (f.gap_dmap_le V U)

theorem d1_dcomap_le (U V : X.DCut) : d1 (f.dcomap U) (f.dcomap V) ≤ d1 U V :=
  add_le_add (f.gap_dcomap_le U V) (f.gap_dcomap_le V U)

variable {f}

theorem gap_dmap_of_injective (h : Injective f.dapply) (U V : Y.DCut) :
    gap (f.dmap U) (f.dmap V) = gap U V := by
  rw [gap_dmap, dcomap_dmap_of_injective h]

theorem gap_dcomap_of_surjective (h : Surjective f.dapply) (U V : X.DCut) :
    gap (f.dcomap U) (f.dcomap V) = gap U V := by
  rw [← gap_dmap, dmap_dcomap_of_surjective h]

variable (f)
variable [C.Full]

theorem dmap_iSup {ι : Sort*} (U : ι → Y.DCut) :
    f.dmap (⨆ i, U i) = ⨆ i, f.dmap (U i) :=
  f.dgc.l_iSup

theorem dcomap_iInf {ι : Sort*} (U : ι → X.DCut) :
    f.dcomap (⨅ i, U i) = ⨅ i, f.dcomap (U i) :=
  f.dgc.u_iInf

theorem lipschitz_dmap : LipschitzWith 1 f.dmap :=
  .of_dist_le_mul fun U V => by simpa [dist_eq_d1] using f.d1_dmap_le U V

theorem lipschitz_dcomap : LipschitzWith 1 f.dcomap :=
  .of_dist_le_mul fun U V => by simpa [dist_eq_d1] using f.d1_dcomap_le U V

theorem continuous_dmap : Continuous f.dmap := f.lipschitz_dmap.continuous
theorem continuous_dcomap : Continuous f.dcomap := f.lipschitz_dcomap.continuous

variable {f}

theorem dmap_iInf_of_injective (h : Injective f.dapply)
    {ι : Sort*} [Nonempty ι] (U : ι → Y.DCut) :
    f.dmap (⨅ i, U i) = ⨅ i, f.dmap (U i) := by
  let W := ⨅ i, f.dmap (U i)
  have hd : W ≤ f.drange := iInf_le_of_le (Classical.arbitrary ι) (f.dmap_le_drange _)
  have e : f.dcomap W = ⨅ i, U i := by
    rw [show W = ⨅ i, f.dmap (U i) from rfl, dcomap_iInf]
    simp_rw [dcomap_dmap_of_injective h]
  rw [← e, dmap_dcomap, inf_eq_right.mpr hd]

theorem dcomap_iSup_of_surjective (h : Surjective f.dapply)
    {ι : Sort*} [Nonempty ι] (U : ι → X.DCut) :
    f.dcomap (⨆ i, U i) = ⨆ i, f.dcomap (U i) := by
  let W := ⨆ i, f.dcomap (U i)
  have hd : f.dker ≤ W := le_iSup_of_le (Classical.arbitrary ι) (f.dker_le_dcomap _)
  have e : f.dmap W = ⨆ i, U i := by
    rw [show W = ⨆ i, f.dcomap (U i) from rfl, dmap_iSup]
    simp_rw [dmap_dcomap_of_surjective h]
  rw [← e, dcomap_dmap, sup_eq_right.mpr hd]

end Hom
end OAI.NumberTheory.ShaFiniteness.Stage.Obj
