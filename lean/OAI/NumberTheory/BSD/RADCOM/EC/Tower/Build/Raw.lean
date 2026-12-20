module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Sections
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Represent
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Seeds
import Mathlib.Algebra.Algebra.Shrink

/-!
# Raw model

Shrink the countable algebra to obtain a tower. Fix total linear maps
from section coordinates (arbitrary projection onto sections first),
define levels as ranges for standard lines and H as eventual levels.
This file isolates the direct specification Raw, before the law proofs.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tower.Construction

open CategoryTheory AG AG.Space Filter

public structure Raw (T : Tower) where
  view : T.A →ₐ[KB] Large T.X
  inj : Function.Injective view
  pts : T.pts = Set.range fun p => (Pi.evalAlgHom KB _ p).comp view
  pre_eq {P : QMat ℕ ℕ} (h : P.Allowed) (s : T.A) :
    view (T.pull P s) = pre h (view s)
  send : ℕ → Line T.X → T.X.Fn →ₗ[KB] T.A
  send_eq {D L} {s : T.X.Fn} : 0 < D → T.Strict L → s ∈ L.sects →
    view (send D L s) = emb D L s
  send_repr (D L s) : ∃ t ∈ L.sects, send D L t = send D L s
  level_eq {D W} : Valid D W → T.level D W = (send D (T.levelLine D W)).range
  level_bot {D W} : ¬ Valid D W → T.level D W = ⊥
  mem {W s} : s ∈ T.H W ↔ ∀ᶠ D in divFilter, s ∈ T.level D W
  sx (i) : T.sx i = send 1 (T.levelLine 1 ((2:ℕ) • HMat.diagId {i}))
    ((T.E.axis KB color i).comap ((T.curve i).sx KB))
  sy (i) : T.sy i = send 1 (T.levelLine 1 ((3:ℕ) • HMat.diagId {i}))
    ((T.E.axis KB color i).comap ((T.curve i).sy KB))
  sz (i) : T.sz i = send 1 (T.levelLine 1 (HMat.diagId {i}))
    ((T.E.axis KB color i).comap ((T.curve i).sz KB))

variable {E : Curve} {A : Type} [CommRing A] [Algebra KB A] (e : A ≃ₐ[KB] total E)

private def view : A →ₐ[KB] Large (Ax E) := (total E).val.comp e

private lemma view_inj : Function.Injective (view e) :=
  Subtype.val_injective.comp e.injective

private def send' (D : ℕ) (L : Line (Ax E)) : (Ax E).Fn →ₗ[KB] A :=
  (view e).toLinearMap.leftInverse ∘ₗ emb D L

private def send (D : ℕ) (L : Line (Ax E)) : (Ax E).Fn →ₗ[KB] A :=
  send' e D L ∘ₗ (L.sects.restrictScalars KB).subtype ∘ₗ (L.sects.restrictScalars KB).subtype.leftInverse

private lemma send_apply {D : ℕ} {L : Line (Ax E)} {s : (Ax E).Fn} (hs : s ∈ L.sects) :
    send e D L s = send' e D L s := by
  have h := LinearMap.leftInverse_apply_of_inj (L.sects.restrictScalars KB).ker_subtype ⟨s,hs⟩
  exact congrArg (fun v : L.sects => send' e D L v.val) h

private lemma view_send {D : ℕ} {L : Line (Ax E)} {W : HMat ℕ} {s : (Ax E).Fn}
    (hD : 0 < D) (h : E.StrictWidth kbI color L W) (hs : s ∈ L.sects) :
    view e (send e D L s) = emb D L s := by
  obtain ⟨y,hy⟩ := e.surjective ⟨_, emb_total hD h hs⟩
  have eq : (view e).toLinearMap y = emb D L s := congrArg Subtype.val hy
  rw [send_apply e hs, send', LinearMap.comp_apply, ← eq,
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (view_inj e))]
  rfl

private abbrev atWidth (D : ℕ) (W : HMat ℕ) :=
  send e D (E.width kbI color (D ^ 2 • W))

open scoped Classical in
private def lvl (D : ℕ) (W : HMat ℕ) : Submodule KB A :=
  if Valid D W then (atWidth e D W).range else ⊥

private def ev (W : HMat ℕ) : Submodule KB A where
  carrier := {s | ∀ᶠ D in divFilter, s ∈ lvl e D W}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq] at *
    exact Eventually.of_forall fun _ => Submodule.zero_mem _
  add_mem' hs ht := by
    simp only [Set.mem_ofPred_eq] at *
    exact (Eventually.and hs ht).mono fun _ h => Submodule.add_mem _ h.1 h.2
  smul_mem' c _ hs := by
    simp only [Set.mem_ofPred_eq] at *
    exact Eventually.mono hs fun _ h => Submodule.smul_mem _ c h

variable [CubeLaw]

open scoped Classical in
private def pull (P : QMat ℕ ℕ) : A →ₐ[KB] A :=
  if h : P.Allowed then
    e.symm.toAlgHom.comp (((pre h).comp (view e)).codRestrict (total E)
      (fun s => pre_total h (e s).property))
  else AlgHom.id _ _

private lemma view_pull {P : QMat ℕ ℕ} (h : P.Allowed) (s : A) :
    view e (pull e P s) = pre h (view e s) := by
  rw [pull, dite_eq_left h]
  exact congrArg Subtype.val
    (e.apply_symm_apply ⟨pre h (view e s), pre_total h (e s).property⟩)

variable [Nontrivial A] [Countable A]

private def model : Tower where
  E := E
  A := A
  H := ev e
  «level» := lvl e
  pull := pull e
  pts := Set.range fun p => (Pi.evalAlgHom KB _ p).comp (view e)
  sx i := atWidth e 1 ((2:ℕ) • HMat.diagId {i})
    ((E.axis KB color i).comap (((color i).curve E).sx KB))
  sy i := atWidth e 1 ((3:ℕ) • HMat.diagId {i})
    ((E.axis KB color i).comap (((color i).curve E).sy KB))
  sz i := atWidth e 1 (HMat.diagId {i})
    ((E.axis KB color i).comap (((color i).curve E).sz KB))

private def raw : Raw (model e) where
  view := view e
  inj := view_inj e
  pts := rfl
  pre_eq := view_pull e
  send := send e
  send_eq := by
    rintro D L s hD ⟨W,h⟩ hs
    exact view_send e hD h hs
  send_repr D L s :=
    let t := (L.sects.restrictScalars KB).subtype.leftInverse s
    ⟨t,t.property,send_apply e t.property⟩
  level_eq h := ite_eq_left h
  level_bot h := ite_eq_right h
  mem := Iff.rfl
  sx _ := rfl
  sy _ := rfl
  sz _ := rfl

public lemma exists_raw [UnaryCover] [Curve.WidthRank] (E : Curve) :
    ∃ T : Tower, T.E = E ∧ Nonempty (Raw T) := by
  have := compatible_nonempty E
  have := total_countable E
  let e := Shrink.algEquiv.{0} KB (total E)
  have := e.injective.countable
  have := e.symm.injective.nontrivial
  exact ⟨model e,rfl,⟨raw e⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Tower.Construction
