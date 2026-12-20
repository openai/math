module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Comp
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.TensorComp

/-!
# Linear coherent categories

Can upgrade a compatible linear structure on either the coherent
sheet or the generic sheet (if fields act integrally on the unit).
For maps, linearity can be tested on either sheet. We can also
push a linear structure along a map.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Sheet.Ob

variable (W : Coh) {K L : Type*} [Field K] [Field L]

variable (K) in
/-- Upgrade a compatible linear structure on the coherent sheet. -/
@[instance_reducible]
def linearOfC [W.C.Linear K] [W.C.Compatible K] : W.Linear K where
  g := W.η.pushLinear K
  g_compatible := W.η.compatible_push K
  η_linear := W.η.linear_push K

@[instance_reducible]
def linearOfUnit (s : K →+* W.C.UnitEnd) : W.Linear K :=
  let := W.C.linearOfUnit s
  let := W.C.compatible_linearOfUnit s
  W.linearOfC K

theorem sca_linearOfUnit_one (s : K →+* W.C.UnitEnd) (a : K) :
    letI := W.linearOfUnit s
    (1 : W.C.Ob).sca a = (s a).arr :=
  W.C.sca_linearOfUnit_one s a

variable [W.Strict]

theorem eta_mapUnit_injective : Function.Injective W.η.mapUnit := by
  intro f g h
  apply Hom.ext
  apply W.bundle_one.ext f.on g.on
  simpa only [W.η.arr_mapUnit_strict] using congrArg Hom.arr h

theorem exists_integral_scalar [W.G.Linear K]
    (h : ∀ a : K, W.Integral 1 1 ((1 : W.G.Ob).sca a)) :
    ∃ s : K →+* W.C.UnitEnd,
      ∀ a, W.η.mapUnit (s a) = algebraMap K W.G.UnitEnd a := by
  let s (a : K) : W.C.UnitEnd :=
    ⟨W.lift 1 1 ((1 : W.G.Ob).sca a), W.lift_on ..⟩
  have hs (a) : W.η.mapUnit (s a) = algebraMap K W.G.UnitEnd a := by
    apply Hom.ext
    rw [W.η.arr_mapUnit_strict]
    exact (h a).eta_lift
  let s' : K →+* W.C.UnitEnd := {
    toFun := s
    map_zero' := W.eta_mapUnit_injective (by rw [hs, map_zero, map_zero])
    map_one' := W.eta_mapUnit_injective (by rw [hs, map_one, map_one])
    map_add' x y := W.eta_mapUnit_injective (by rw [hs, map_add, map_add, hs, hs])
    map_mul' x y := W.eta_mapUnit_injective (by rw [hs, map_mul, map_mul, hs, hs]) }
  exact ⟨s', hs⟩

/-- Upgrade a compatible linear structure on the generic sheet. -/
@[instance_reducible]
def linearOfG [W.G.Linear K] [W.G.Compatible K]
    (h : ∀ a : K, W.Integral 1 1 ((1 : W.G.Ob).sca a)) :
    W.Linear K :=
  let s := (W.exists_integral_scalar h).choose
  let := W.C.linearOfUnit s
  let := W.C.compatible_linearOfUnit s
  { η_linear := W.η.linear_iff_unit.mpr fun a => by
      have ha : algebraMap K W.C.UnitEnd a = s a :=
        Hom.ext (W.C.sca_linearOfUnit_one s a)
      rw [ha]
      exact (W.exists_integral_scalar h).choose_spec a }

theorem integral_sca_one [W.Linear K] (a : K) :
    W.Integral 1 1 ((1 : W.G.Ob).sca a) :=
  W.integral W.bundle_one W.bundle_one (by wt) (W.η.arr_sca_one a)

variable {W}

omit [W.Strict] in
theorem integral_sca [W.Linear K] {A : W.C.Ob} (h : W.Bundle A) (a : K) :
    W.Integral A A ((W.η.ob A).sca a) :=
  W.integral h h (by wt) (W.η.arr_scaT _ _)

omit [W.Strict] in
theorem Integral.smul [W.Linear K] {A B f} (h : W.Integral A B f)
    (a : K) : W.Integral A B (a • f) := by
  refine W.integral h.left h.right (i := a • W.lift A B f) (by wt) ?_
  rw [W.η.arr_smulT, h.eta_lift]

omit [W.Strict] in
theorem Integral.lift_smul [W.Linear K] {A B f} (h : W.Integral A B f)
    (a : K) : W.lift A B (a • f) = a • W.lift A B f :=
  W.lift_eq h.left h.right (by wt) (by rw [W.η.arr_smulT, h.eta_lift])

namespace Tower

variable [Algebra K L] [W.Linear K] [W.Linear L]

theorem of_c (h : W.C.Tower K L) : W.Tower K L where
  c := h
  g := .of_unit fun a => by
    rw [← W.η.arr_sca_one, h.sca, W.η.arr_sca_one]

theorem of_g (h : W.G.Tower K L) : W.Tower K L where
  c := .of_unit fun a => by
    apply W.bundle_one.ext (A := 1) (by wt) (by wt)
    rw [W.η.arr_sca_one, W.η.arr_sca_one, h.sca]
  g := h

end Tower

namespace Map

variable {U V : Coh} [U.Strict] [V.Strict]
variable [W.Linear K] (F : W.Map V)

section
variable [U.Linear K] [V.Linear K]

theorem linear_of_g (h : F.g.Linear K) : F.Linear K where
  g := h
  c := F.c.linear_iff_unit_strict.mpr fun a => by
    apply V.bundle_one.ext (A := 1) (by wt) (by wt)
    rw [F.eta_arr, W.η.arr_sca_one, V.η.arr_sca_one, F.g.arr_sca_one]

theorem linear_of_c (h : F.c.Linear K) : F.Linear K where
  c := h
  g := F.g.linear_iff_unit_strict.mpr fun a => by
    rw [← W.η.arr_sca_one, ← F.eta_arr, F.c.arr_sca_one, V.η.arr_sca_one]

instance : (id W).Linear K := by
  apply linear_of_c
  exact inferInstanceAs (W.C.idMap.Linear K)

instance [F.Linear K] (P : U.Map W) [P.Linear K] : (F.comp P).Linear K := by
  apply linear_of_c
  exact inferInstanceAs ((F.c.comp P.c).Linear K)

theorem linear_comp_iff_left (P : U.Map W) [P.Linear K] :
    (F.comp P).Linear K ↔ F.Linear K :=
  ⟨fun h => F.linear_of_c ((F.c.linear_comp_iff_left P.c).mp h.c), fun _ => inferInstance⟩

end

theorem integral_sca_target [V.G.Linear K] [F.g.Linear K] (a : K) :
    V.Integral 1 1 ((1 : V.G.Ob).sca a) := by
  refine V.integral V.bundle_one V.bundle_one
    (i := F.c.arr ((1 : W.C.Ob).sca a)) (by wt) ?_
  rw [F.eta_arr, W.η.arr_sca_one, F.g.arr_sca_one]

variable (K)

/-- Push linearity along a map; stores `F.c.pushLinear K` on the
coherent sheet. -/
@[instance_reducible]
def pushLinear : V.Linear K :=
  let := F.c.pushLinear K
  let := F.c.compatible_push K
  V.linearOfC K

theorem linear_push :
    letI := F.pushLinear K
    F.Linear K := by
  let := F.pushLinear K
  exact F.linear_of_c (F.c.linear_push K)

theorem exists_linear : ∃ _ : V.Linear K, F.Linear K :=
  ⟨F.pushLinear K, F.linear_push K⟩

end Map
end OAI.NumberTheory.BSD.RADCOM.Coh
