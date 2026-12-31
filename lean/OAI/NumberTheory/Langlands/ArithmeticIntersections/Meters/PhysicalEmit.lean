module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.EmGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel
public import OAI.NumberTheory.Langlands.Digit.API

/-!
# Physical digit model: emitter lattice and grades

In particular the nonsplit grades through an auxiliary shear. See `EmGap`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit EN Lab Function

/-- The addition shear of finite abelian groups. -/
def addRightEquiv {D E : Type} [AddCommGroup D] [AddCommGroup E] (f : D →+ E) :
    D × E ≃+ D × E where
  toFun x := (x.1, x.2 + f x.1)
  invFun x := (x.1, x.2 - f x.1)
  left_inv x := Prod.ext rfl (add_sub_cancel_right ..)
  right_inv x := Prod.ext rfl (sub_add_cancel ..)
  map_add' x y := Prod.ext rfl (by
    change x.2 + y.2 + f (x.1 + y.1) = _
    rw [map_add, add_add_add_comm]
    rfl)

/-- Turning an additive function into a map. -/
def shearMap {D E : ALab finiteKit} (f : D →+ E) : Map D.lab E.lab :=
  ⟨f, True.intro⟩

instance {p : ℕ} {D E : ALab finiteKit} [PPower p D] [PPower p E] :
    PPower p (D.prod E) :=
  (inferInstance : PPower p (D × E))

namespace PhysicalModel.Valid

variable {p : Nat.Primes} {G : Geo finiteKit} {M : PhysicalModel p G} {w : ℝ}
    (m : M.Valid w) (D E : ALab finiteKit)
    [PPower p D] [PPower p E] [Digit.API]

include m
omit [Digit.API] in
lemma push_shear (f : D →+ E) {W} (h : IsShell (p := p) (M := DA p (D × E)) W) :
    M.read (D.prod E) (Digit.project (addRightEquiv f) W) =
      push (shear E (shearMap f)) (M.read (D.prod E) W) := by
  rw [m.project (D.prod E) (D.prod E) (addRightEquiv f) h]
  congr 1
  exact Gate.ext fun _ => rfl

variable {U : DShell p D} {V : DShell p E}

lemma emit_iff_shear (f : D →+ E) (hU : IsShell U) (hV : IsShell V) :
    Emit E (shearMap f) (M.read D U) (M.read E V) ↔
      (physical p (D × E)).gap (Digit.project (addRightEquiv f) (Digit.direct U V))
        (Digit.direct U V) = 0 := by
  rw [Emit, ← m.direct D E hU hV]
  have hW := hU.direct hV
  exact (m.laws _).fixed_iff m.pos _ hW (hW.project (addRightEquiv f).surjective)
    (m.push_shear D E f hW)

/-- Shear emission by pointwise inclusion. -/
lemma emit (f : D →+ E) (hU : IsShell U) (hV : IsShell V)
    (hl : ∀ t ∈ Set.Ioc (-logP p) 0, Digit.project f U t ≤ V t) :
    Emit E (shearMap f) (M.read D U) (M.read E V) := by
  have hW := hU.direct hV
  rw [m.emit_iff_shear D E f hU hV]
  apply gapOn_of_le (hW.project (addRightEquiv f).surjective) hW
  intro t ht
  rw [← sup_eq_right]
  have he := sup_project_shear (f := f) (σ := addRightEquiv f) (fun _ _ => rfl) U V
  have hs := congrFun he t
  rw [Pi.sup_apply, direct_apply, direct_apply, Pi.sup_apply, sup_eq_right.mpr (hl t ht)] at hs
  exact hs


theorem emulates : Emulates w D (physical p D) (M.read D) where
  toOnDigit := m.laws D
  pos := m.pos
  emit {U V} hU hV := by
    refine (m.emit_iff_shear D D (AddMonoidHom.id D) hU hV).trans ?_
    have e := gapOn_project_shear hU hV
      (σ := addRightEquiv (AddMonoidHom.id D)) (fun _ _ => rfl)
    exact ⟨fun a => e.symm.trans a, fun a => e.trans a⟩

lemma em_direct (hU : IsShell U) (hV : IsShell V) :
    (m.emulates (D.prod E)).em (hU.direct hV) =
      ((m.emulates D).em hU).pair ((m.emulates E).em hV) :=
  Em.ext (m.direct D E hU hV)


variable [EmCore G] [∀ (D : ALab finiteKit), BTMetric (Em G D)]

/-- The read of the shear lattice meets the original pair as predicted. -/
private lemma shear_meet (f : D →+ E) (hf : Surjective f)
    (hU : IsShell U) (hV : IsShell V) :
    ∃ y : Em G (D.prod E),
      let x := (m.emulates D).em hU
      let z := (m.emulates E).em hV
      y.state = push (shear E (shearMap f)) (x.pair z).state ∧
      y ⊓ x.pair z = x.pair ((m.emulates E).em (hU.project hf) ⊓ z) := by
  have hW := hU.direct hV
  have hs : IsShell (Digit.project (addRightEquiv f).toAddMonoidHom (Digit.direct U V)) := by
    exact hW.project (f := (addRightEquiv f).toAddMonoidHom) (addRightEquiv f).surjective
  refine ⟨(m.emulates (D.prod E)).em hs, ?_⟩
  dsimp only
  rw [← m.em_direct D E hU hV]
  refine ⟨m.push_shear D E f hW, ?_⟩
  rw [← Emulates.em_sup, ← Emulates.em_sup,
    ← m.em_direct D E hU ((hU.project hf).sup hV)]
  exact Em.ext (congrArg (M.read _) (sup_project_shear (f := f) (fun _ _ => rfl) U V))

variable {D} {A Q : ALab finiteKit}

theorem grades (F : ALab.Flag A D Q) (hU : IsShell U) :
    F.ker (M.read D U) = M.read A (restrict F.i.addHom U) ∧
    F.quot (M.read D U) = M.read Q (Digit.project F.p.addHom U) := by
  let : PPower p A := PPower.of_injective F.i.addHom F.injective
  let : PPower p Q := PPower.of_surjective F.p.addHom F.surjective
  have hi : Injective F.i.addHom := F.injective
  have hp : Surjective F.p.addHom := F.surjective
  have hv := hU.restrict hi
  have hu := hU.project hp
  apply meter_grade F ((m.emulates D).em hU) ((m.emulates A).em hv) ((m.emulates Q).em hu)
  · exact m.emit D Q _ hU hu (fun _ _ => le_rfl)
  · exact m.emit A D _ hv hU (fun _ _ => Submodule.map_comap_le _ _)
  · have he : Exact F.i.addHom F.p.addHom := F.exact'
    simp only [Emulates.state_em]
    rw [(m.laws D).lon hU, (m.laws Q).lon hu, (m.laws A).lon hv, ← mul_add]
    exact congrArg (w * ·) (cost_exact hi he hp hU).symm
  · intro t
    let g := physical p Q
    have e : (m.emulates Q).em (g.valid_delta t g.valid_std) = Em.c G Q t :=
      Em.ext ((m.laws Q).anchor t)
    rw [← e]
    exact m.shear_meet D Q _ hp hU _

end PhysicalModel.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
