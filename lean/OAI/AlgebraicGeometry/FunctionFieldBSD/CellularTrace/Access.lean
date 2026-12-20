module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Bridge
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CellularTrace.BankRow
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Slot
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Disk

/-!
# Access to the cohomology of the model

Compact cohomology maps there (`project`), bijective above degree 1.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

open Function OAI.NumberTheory.Transcendence _root_.AlgebraicGeometry CategoryTheory Limits

lemma shore_strict (k : Type) [Field k] [IsAlgClosed k] :
    IsStrictCenter (Shore.inc k default) := by
  rw [Shore.inc_center]
  exact Disk.center_ps

namespace Coast.Model

variable {k : Type} [Field k] [IsAlgClosed k]
variable {U V : Scheme.{0}} {g : V ⟶ U} {C : Coast k U} (M : C.Model g)
variable (R : Type) [AddCommGroup R]

lemma XD_vanish (v : Bool) {i : ℤ} (hi : i ≠ 0) : Subsingleton (Et.cohom R (M.XD v) i) :=
  Slot.vanish R (pullback.snd ..) (shore_strict k) hi

lemma XD_finite [Finite R] (v : Bool) (i : ℤ) : Finite (Et.cohom R (M.XD v) i) := by
  obtain rfl|h := eq_or_ne i 0
  · exact Slot.finite_H R (.of_hasPullback ..) (shore_strict k)
  have := M.XD_vanish R v h
  infer_instance

lemma allL_vanish {i : ℤ} (hi : i ≠ 0) :
    Subsingleton ((M.bank R).allL.H i) :=
  have _van (v) : Subsingleton (((M.bank R).L v).H i) := M.XD_vanish R v hi
  (Cx.pi.HEquiv _ _).injective.subsingleton

abbrev shore : Et.cohom R M.X 0 →+ (∀ v, Et.cohom R (M.XD v) 0) :=
  (M.bank R).toRim

variable [IsFinite g] [BridgeTheory]
variable {R} {A : AbSh.{1,0} (EtSite U)} (w : Witness g A R)

abbrev project (i : ℤ) : (C.pack A).C.H i →+ Et.cohom R M.X i :=
  (M.bank R).project (M.bridge w i)

abbrev fromShore : (∀ v, Et.cohom R (M.XD v) 0) →+ (C.pack A).C.H 1 :=
  (M.bank R).fromRim (M.bridge w 1)

lemma project_bijective {i : ℤ} (hi : 1 < i) : Bijective (M.project w i) :=
  (M.bank R).project_bijective _ (M.allL_vanish R (by omega)) (M.allL_vanish R (by omega))

lemma compact_low (h : Subsingleton ((C.pack A).C.H 0)) :
    Injective (M.shore R) ∧ Exact (M.shore R) (M.fromShore w) ∧
    Exact (M.fromShore w) (M.project w 1) ∧ Surjective (M.project w 1) :=
  (M.bank R).compact_low _ (M.bridge w 0).surjective.subsingleton (M.allL_vanish R (by decide))

variable {S : Type} [AddCommGroup S] {B : AbSh.{1,0} (EtSite U)}
variable (w' : Witness g B S) (ψ : R →+ S)

lemma project_post (a : (C.pack A).Hom (C.pack B)) (h : w.Align w' a.U.arrow (𝟙 _) ψ)
    (i : ℤ) (x) :
    M.project w' i (a.C.H i x) = (Et.post _ ψ).H i (M.project w i x) :=
  (M.post ψ).project _ _ (M.bridge_post w w' ψ a h i x)

lemma project_sail {σ : k →+* k} {m : C.Motion σ} (s : Sail M m)
    (a : (C.pack A).Arrow (C.pack B))
    (hl : ∀ v, (a.L v).base = EtSite.map (Shore.spin σ))
    (h : w.Align w' a.U s.main ψ)
    (i : ℤ) (x) :
    M.project w' i (a.C.H i x) =
      (Et.post _ ψ).H i ((Et.pull _ s.total).H i (M.project w i x)) := by
  conv_rhs => rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H]
  exact (s.post ψ).project _ _ (M.bridge_sail w w' ψ s a hl h i x)

end Coast.Model
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
