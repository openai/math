module

public import OAI.NumberTheory.BSD.Cat.Ultra.Square.NatIso
public import OAI.NumberTheory.BSD.Cat.Ultra.Localization
import OAI.NumberTheory.BSD.Cat.SquareTensor

/-!
# Comparing two squares when the top transport is presenting

Two squares with the same top, bottom and left functors induce a natural
isomorphism between their right functors (`σ.compare τ ht`), compatible
with the squares. This uses fraction expressions for arrows in the target
of the top transport. Compatible with monoidal structures.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
open Obj

variable {ι : Type*} {κ : Type*} {C : ι → Stage} {D : κ → Stage} {C' D' : Stage}
variable {ρ : κ → ι} {L : ∀ j, AddFun (C (ρ j)) (D j)}
    {T : Transport C C'} {B : Transport D D'}

variable {R R' : AddFun C' D'}

theorem ext_app {σ σ' : Square ρ L R T B}
    (h : ∀ {X} (h : T.adm X), σ.app h = σ'.app h) : σ = σ' := by
  cases σ; cases σ'
  congr
  funext X hx
  exact h hx

variable (σ : Square ρ L R T B) (τ : Square ρ L R' T B)
variable {X : ∀ i, (C i).Obj} {x : C'.Obj}

/-- The left and bottom bridge before further link changes. -/
def appAt (t : T.Link X x) : R.obj x ≅ₒ B.obj (σ.adm t.adm) :=
  (R.mapIso t.iso).symm.trans (σ.app t.adm)

theorem appAt_root (h : T.adm X) : σ.appAt (T.root h) = σ.app h := by
  change (R.mapIso (.refl _)).symm.trans _ = _
  rw [AddFun.mapIso_refl]
  ext x; simp

theorem appAt_sq {Y y} {t : T.Link X x} {t' : T.Link Y y} {f a} (h : t.relHom t' f a) :
    Sq (σ.appAt t).hom (σ.appAt t').hom (R.map a)
      (B.map _ _ (fun j => (L j).map (f (ρ j)))) := by
  have s : Sq (R.mapIso t.iso).hom (R.mapIso t'.iso).hom
      (R.map (T.map t.adm t'.adm f)) (R.map a) :=
    Sq.map ⟨h.comm⟩ _
  have s' : Sq (σ.app t.adm).hom (σ.app t'.adm).hom
      (R.map (T.map t.adm t'.adm f)) (B.map _ _ (fun j => (L j).map (f (ρ j)))) :=
    ⟨σ.naturality _ _ _⟩
  exact s.vinv.vert s'

theorem appAt_natural : Presents.IsNatural (P := T) R R'
    (fun t => ((σ.appAt t).trans (τ.appAt t).symm).hom) :=
  fun h => ((σ.appAt_sq h).vert (τ.appAt_sq h).vinv).w

variable [T.Exact] (ht : T.Presents)

def compare : R.NatIso R' :=
  ht.descIso R R'
    (fun t => (σ.appAt t).trans (τ.appAt t).symm)
    (appAt_natural σ τ)

theorem compare_appAt (t : T.Link X x) :
    (σ.compare τ ht).app x = (σ.appAt t).trans (τ.appAt t).symm :=
  ht.descIso_app R R' (fun t => (σ.appAt t).trans (τ.appAt t).symm) (appAt_natural σ τ) t

theorem compare_app (h : T.adm X) :
    (σ.compare τ ht).app (T.obj h) = (σ.app h).trans (τ.app h).symm := by
  rw [σ.compare_appAt τ ht (T.root h), appAt_root, appAt_root]

theorem changeRight_compare : σ.changeRight (σ.compare τ ht) = τ := by
  apply ext_app
  intro X h
  change ((σ.compare τ ht).app _).symm.trans _ = _
  rw [compare_app]
  ext x
  simp

section
variable {Y : ∀ j, (D j).Obj} {y : D'.Obj}
variable {l : ∀ j, (L j).Link (X (ρ j)) (Y j)}
variable {t : T.Link X x} {b : B.Link Y y}

theorem compat_compare_iff {r : R'.Link x y} :
    σ.Compat l (r.pull (σ.compare τ ht)) t b ↔ τ.Compat l r t b := by
  rw [← compat_changeRight_iff, changeRight_compare]

theorem compat_compare {r : R.Link x y} (h : σ.Compat l r t b) :
    τ.Compat l (r.pull (σ.compare τ ht).symm) t b := by
  have e := h.changeRight (σ.compare τ ht)
  rw [changeRight_compare] at e
  exact e
end

variable [∀ i, (C i).Tensor] [∀ j, (D j).Tensor] [C'.Tensor] [D'.Tensor]
  [∀ j, (L j).Monoidal] [T.Monoidal] [B.Monoidal]

variable [R.Monoidal] [R'.Monoidal]

theorem compare_mono (hσ : σ.IsMonoidal) (hτ : τ.IsMonoidal) :
    (σ.compare τ ht).IsMonoidal where
  unit := (AddFun.unit_pull_iff _).mp
    (((σ.compat_compare_iff τ ht).mpr hτ.unit).right_unique hσ.unit)
  tens x y := by
    apply ((R'.root x).tens_pull_iff (R'.root y) _).mp
    have hx := τ.compat_bottom (fun j => (L j).root _) (R'.root x) (ht.link x)
    have hy := τ.compat_bottom (fun j => (L j).root _) (R'.root y) (ht.link y)
    apply Compat.right_unique ((σ.compat_compare_iff τ ht).mpr (hτ.tens hx hy))
    exact hσ.tens ((σ.compat_compare_iff τ ht).mpr hx) ((σ.compat_compare_iff τ ht).mpr hy)

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
