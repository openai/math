module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.IterExt
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.DualVB
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pull
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.OfEquiv
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Exact

/-!
# Iterated extensions of vector bundles
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {L M : X.Mod} {n : ℕ}
namespace IterExt

lemma vb (h : IterExt L n M) (vb : L.VB) : M.VB := by
  induction h with
  | one e => exact vb.of_equiv e
  | add s _ _ il ir => exact s.vb_middle il ir

lemma dual (h : IterExt L n M) (hv : L.VB) : IterExt L.dual n M.dual := by
  induction h with
  | one e => exact .one e.dual
  | add s l r il ir =>
      have hl := l.vb hv
      have hr := r.vb hv
      obtain ⟨_, _, t⟩ := s.dual hl.fp (s.vb_middle hl hr).fp hr
      rw [add_comm]
      exact .add t ir il

lemma pb (h : IterExt L n M) (hv : L.VB) (f : Y ⟶ X) : IterExt (L.pb f) n (M.pb f) := by
  induction h with
  | one e => exact .one (e.pb f)
  | add s _ r il ir => exact .add (s.pb (r.vb hv) f) il ir

lemma lTensor (h : IterExt L n M) (hv : L.VB) (N : X.Mod) :
    IterExt (N.tensor L) n (N.tensor M) := by
  induction h with
  | one e => exact .one (.tensor (.refl _) e)
  | add s _ r il ir => exact .add (s.lTensor _ (.inr (r.vb hv))) il ir

lemma rTensor (h : IterExt L n M) (hv : L.VB) (N : X.Mod) :
    IterExt (L.tensor N) n (M.tensor N) := by
  induction h with
  | one e => exact .one (e.tensor (.refl _))
  | add s _ r il ir => exact .add (s.rTensor _ (.inr (r.vb hv))) il ir

lemma tensor {L' M' : X.Mod} {n' : ℕ} (h : IterExt L n M) (h' : IterExt L' n' M')
    (hv : L.VB) (hv' : L'.VB) : IterExt (L.tensor L') (n * n') (M.tensor M') :=
  (h.rTensor hv M').refine (h'.lTensor hv' L)

end IterExt

end OAI.NumberTheory.Transcendence.ModSh
