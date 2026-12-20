module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindsBasic
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeColor

/-!
# Kinds: masking and kind of a ray
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Kinds

variable {k : Kinds} {v : QRow ℕ} {J : Type} {p : Wall J}
variable {s : Finset ℕ} {c d rw : Bool} {i : ℕ}

theorem Ray.kind (h : k.Ray v) {i j} (hij : v i j ≠ 0) : k j = k.rayKind v :=
  (h.rayKind_graded.color hij).symm

theorem Ray.rayKind_eq (h : k.Ray v) (g : ∀ ⦃i j⦄, v i j ≠ 0 → k j = c) :
    k.rayKind v = c := by
  by_contra hn
  apply h.ne
  apply QMat.ext
  intro i j
  change v i j = 0
  by_contra nz
  exact hn ((h.kind nz).symm.trans (g nz))

@[simp]
theorem rayKind_unitRow : k.rayKind (QMat.unitRow i) = k i :=
  (Ray.unitRow.kind (i := ()) (by simp [QMat.unitRow_apply])).symm

theorem RayOn.part (h : k.RayOn s v) : k.RayOn (k.part (k.rayKind v) s) v :=
  ⟨fun _ _ nz => mem_part.mpr ⟨h.cols nz, h.ray.kind nz⟩, h.ray⟩

theorem Mono.rayKind_eq (hs : k.Mono c s) (h : k.RayOn s v) : k.rayKind v = c :=
  h.ray.rayKind_eq fun _ _ nz => hs (h.cols nz)

theorem step_part (h : (k.dom s rw).Step p) :
    (k.dom (k.part (k.rayKind p.v) s) rw).Step p :=
  ⟨h.ray.part, h.scalar, h.nonneg⟩

variable {A : HMat ℕ}

theorem onSet_eq_part (k : Kinds) (c : Bool) (h : A.On s) :
    A.onSet (k ⁻¹' {c}) = A.onSet (k.part c s) := by
  let : DecidablePred (fun i => i ∈ k ⁻¹' {c}) :=
    inferInstanceAs (DecidablePred (fun i => k i = c))
  exact h.onSet_eq_filter _

theorem on_part (k : Kinds) (c : Bool) (h : A.On s) :
    (A.onSet (k ⁻¹' {c})).On (k.part c s) := by
  rw [onSet_eq_part _ _ h]
  exact HMat.on_onSet_coe ..

theorem Mono.onSet_eq_self (hs : k.Mono c s) (h : A.On s) :
    A.onSet (k ⁻¹' {c}) = A := by
  rwa [onSet_eq_part _ _ h, hs.part_eq_self, HMat.onSet_eq_self_coe]

theorem Mono.onSet_eq_zero (hs : k.Mono c s) (ne : d ≠ c) (h : A.On s) :
    A.onSet (k ⁻¹' {d}) = 0 := by
  rw [onSet_eq_part _ _ h, hs.part_eq_empty ne]; simp

theorem Valid.part (h : k.Valid s rw A) (c : Bool) :
    k.Valid (k.part c s) rw (A.onSet (k ⁻¹' {c})) :=
  ⟨on_part _ _ h.on, h.width.onSet _⟩

theorem wt_onSet_eq (h : (k.dom s rw).Step p) :
    p.wt.onSet (k ⁻¹' {k.rayKind p.v}) = p.wt :=
  (mono_part ..).onSet_eq_self (valid_wt (step_part h)).on

theorem wt_onSet_eq_zero (h : (k.dom s rw).Step p) (ne : c ≠ k.rayKind p.v) :
    p.wt.onSet (k ⁻¹' {c}) = 0 :=
  (mono_part ..).onSet_eq_zero ne (valid_wt (step_part h)).on

theorem Allows.onSet_true (h : k.Allows s A) :
    A.onSet (k ⁻¹' {true}) = A :=
  (mono_part ..).onSet_eq_self h.part.on

theorem Allows.onSet_false (h : k.Allows s A) :
    A.onSet (k ⁻¹' {false}) = 0 :=
  (mono_part ..).onSet_eq_zero (by decide) h.part.on

end OAI.NumberTheory.BSD.RADCOM.C05.Kinds
