module
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Charge
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic

/-!
# Strict charge gap helpers

Convenience for calculations bounded by a common strict region:
with `h : q.Strict X`, e.g. `h.gap_triangle`. See `q.loc` for
additional API.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Charge

variable {C : Sheet} (q : C.Charge) {U V : C.Cut}

theorem gap_of_le (l : U ≤ V) : q.gap U V = 0 :=
  q.loc.gap_of_le l

theorem gap_of_ge (l : V ≤ U) : q.gap U V = q U - q V :=
  q.loc.gap_of_ge l

theorem gap_self (U) : q.gap U U = 0 :=
  q.loc.gap_self _

theorem gap_bot (U) : q.gap U ⊥ = q U :=
  q.loc.gap_bot _

theorem d1_of_le (l : U ≤ V) : q.d1 U V = q V - q U :=
  q.loc.d1_of_le l

theorem d1_comm (U V) : q.d1 U V = q.d1 V U :=
  q.loc.d1_comm U V

theorem d1_self (U) : q.d1 U U = 0 :=
  q.loc.d1_self _

namespace Strict

variable {q} {X : C.Cut}
variable (h : q.Strict X)
include h

theorem eq_of_le (hv : V ≤ X) (l : U ≤ V) (m : q V ≤ q U) : U = V :=
  q.loc.eq_of_le (h.of_le hv) l m

theorem eq_of_eq (hv : V ≤ X) (l : U ≤ V) (m : q U = q V) : U = V :=
  h.eq_of_le hv l m.ge

variable {W : C.Cut} {f : C.Arr}

theorem gap_nonneg (hu : U ≤ X) (V : C.Cut) : 0 ≤ q.gap U V :=
  q.loc.gap_nonneg (h.of_le hu) V

theorem sub_le_gap (U : C.Cut) (hv : V ≤ X) :
    q U - q V ≤ q.gap U V :=
  q.loc.sub_le_gap U (h.of_le hv)

theorem gap_le (hu : U ≤ X) (V : C.Cut) : q.gap U V ≤ q U :=
  q.loc.gap_le (h.of_le hu) V

theorem gap_anti_right (hu : U ≤ X) (l : V ≤ W) : q.gap U W ≤ q.gap U V :=
  q.loc.gap_anti_right (h.of_le hu) l

theorem gap_mono_left (hv : V ≤ X) (l : U ≤ V) (W : C.Cut) : q.gap U W ≤ q.gap V W :=
  q.loc.gap_mono_left (h.of_le hv) l W

theorem gap_triangle (hu : U ≤ X) (hv : V ≤ X) (W : C.Cut) :
    q.gap U W ≤ q.gap U V + q.gap V W :=
  q.loc.gap_triangle (h.of_le hu) (h.of_le hv) W

theorem gap_sort (hu : U ≤ X) (hv : V ≤ X) (U' V' : C.Cut) :
    q.gap (U ⊓ V) (U' ⊓ V') + q.gap (U ⊔ V) (U' ⊔ V') ≤ q.gap U U' + q.gap V V' :=
  q.loc.gap_sort (h.of_le hu) (h.of_le hv) U' V'

theorem gap_inf_le (hu : U ≤ X) (hv : V ≤ X) (U' V' : C.Cut) :
    q.gap (U ⊓ V) (U' ⊓ V') ≤ q.gap U U' + q.gap V V' :=
  q.loc.gap_inf_le (h.of_le hu) (h.of_le hv) U' V'

theorem gap_sup_le (hu : U ≤ X) (hv : V ≤ X) (U' V' : C.Cut) :
    q.gap (U ⊔ V) (U' ⊔ V') ≤ q.gap U U' + q.gap V V' :=
  q.loc.gap_sup_le (h.of_le hu) (h.of_le hv) U' V'

theorem gap_inf_right_le (hu : U ≤ X) (V W : C.Cut) : q.gap (U ⊓ W) (V ⊓ W) ≤ q.gap U V :=
  q.loc.gap_inf_right_le (h.of_le hu) V W

theorem gap_inf_left_le (hu : U ≤ X) (V W : C.Cut) : q.gap (V ⊓ U) (V ⊓ W) ≤ q.gap U W :=
  q.loc.gap_inf_left_le (h.of_le hu) V W

theorem gap_sup_right_le (hu : U ≤ X) (hw : W ≤ X) (V : C.Cut) :
    q.gap (U ⊔ W) (V ⊔ W) ≤ q.gap U V :=
  q.loc.gap_sup_right_le (h.of_le hu) (h.of_le hw) V

theorem gap_sup_left_le (hu : U ≤ X) (hv : V ≤ X) (W : C.Cut) :
    q.gap (U ⊔ V) (U ⊔ W) ≤ q.gap V W :=
  q.loc.gap_sup_left_le (h.of_le hu) (h.of_le hv) W

theorem gap_le_d1 (U : C.Cut) (hv : V ≤ X) : q.gap U V ≤ q.d1 U V :=
  q.loc.gap_le_d1 U (h.of_le hv)

theorem d1_nonneg (hu : U ≤ X) (hv : V ≤ X) : 0 ≤ q.d1 U V :=
  q.loc.d1_nonneg (h.of_le hu) (h.of_le hv)

theorem abs_sub_le_d1 (hu : U ≤ X) (hv : V ≤ X) : |q U - q V| ≤ q.d1 U V :=
  q.loc.abs_sub_le_d1 (h.of_le hu) (h.of_le hv)

theorem d1_triangle (hu : U ≤ X) (hv : V ≤ X) (hw : W ≤ X) :
    q.d1 U W ≤ q.d1 U V + q.d1 V W :=
  q.loc.d1_triangle (h.of_le hu) (h.of_le hv) (h.of_le hw)

theorem d1_inf_le {U' V' : C.Cut} (hu : U ≤ X) (hv : V ≤ X)
    (hu' : U' ≤ X) (hv' : V' ≤ X) :
    q.d1 (U ⊓ V) (U' ⊓ V') ≤ q.d1 U U' + q.d1 V V' :=
  q.loc.d1_inf_le (h.of_le hu) (h.of_le hv) (h.of_le hu') (h.of_le hv')

theorem d1_inf_right_le (hu : U ≤ X) (hv : V ≤ X) (W : C.Cut) :
    q.d1 (U ⊓ W) (V ⊓ W) ≤ q.d1 U V :=
  q.loc.d1_inf_right_le (h.of_le hu) (h.of_le hv) W

theorem d1_inf_left_le (U : C.Cut) (hv : V ≤ X) (hw : W ≤ X) :
    q.d1 (U ⊓ V) (U ⊓ W) ≤ q.d1 V W :=
  q.loc.d1_inf_left_le U (h.of_le hv) (h.of_le hw)

theorem d1_sup_le {U' V' : C.Cut} (hu : U ≤ X) (hv : V ≤ X)
    (hu' : U' ≤ X) (hv' : V' ≤ X) :
    q.d1 (U ⊔ V) (U' ⊔ V') ≤ q.d1 U U' + q.d1 V V' :=
  q.loc.d1_sup_le (h.of_le hu) (h.of_le hv) (h.of_le hu') (h.of_le hv')

theorem d1_sup_right_le (hu : U ≤ X) (hv : V ≤ X) (hw : W ≤ X) :
    q.d1 (U ⊔ W) (V ⊔ W) ≤ q.d1 U V :=
  q.loc.d1_sup_right_le (h.of_le hu) (h.of_le hv) (h.of_le hw)

theorem d1_sup_left_le (hu : U ≤ X) (hv : V ≤ X) (hw : W ≤ X) :
    q.d1 (U ⊔ V) (U ⊔ W) ≤ q.d1 V W :=
  q.loc.d1_sup_left_le (h.of_le hu) (h.of_le hv) (h.of_le hw)

theorem gap_eq_zero (hu : U ≤ X) : q.gap U V = 0 ↔ U ≤ V :=
  q.loc.gap_eq_zero (h.of_le hu)

theorem d1_eq_zero (hu : U ≤ X) (hv : V ≤ X) : q.d1 U V = 0 ↔ U = V :=
  q.loc.d1_eq_zero (h.of_le hu) (h.of_le hv)

theorem gap_map_le (f : C.Arr) (hu : U ≤ X) (V : C.Cut) :
    q.gap (f.map U) (f.map V) ≤ q.gap U V :=
  q.loc.gap_map_le f (h.of_le hu) V

theorem d1_map_le (f : C.Arr) (hu : U ≤ X) (hv : V ≤ X) :
    q.d1 (f.map U) (f.map V) ≤ q.d1 U V :=
  q.loc.d1_map_le f (h.of_le hu) (h.of_le hv)

theorem gap_map_map (hf : f.Mono) (hu : U ≤ X)
    (hu' : U ≤ f.src.full) (hv : V ≤ f.src.full) :
    q.gap (f.map U) (f.map V) = q.gap U V :=
  q.loc.gap_map_map hf (h.of_le hu) hu' hv

theorem map_le (f : C.Arr) (hu : U ≤ X) : q (f.map U) ≤ q U :=
  q.loc.map_le f (h.of_le hu)

theorem nonneg (hu : U ≤ X) : 0 ≤ q U := by
  rw [← q.gap_bot]
  exact h.gap_nonneg hu _

end Strict
end OAI.NumberTheory.BSD.RADCOM.Sheet.Charge
