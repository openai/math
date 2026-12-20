module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Cut
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.NumberTheory.Transcendence.Geo.QC.Push

/-! # Shifting dimensions using the cut sequence -/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

public section

variable {k : Type} [Field k] {X Y : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.ModSh

lemma ShortExact.h_shift {A B C : X.Mod} {u : A.Hom B} {v : B.Hom C}
    (s : ShortExact u v) (f : X ⟶ Sp k) (i : ℤ)
    (h : Subsingleton (B.H i)) (h' : Subsingleton (B.H (i+1))) :
    C.h f i = A.h f (i+1) := by
  let := A.scalar f.spSections
  let := C.scalar f.spSections
  exact (LinearEquiv.ofBijective (s.connLinear (i := i) f.spSections rfl)
    ⟨Cx.inj_of_exact_zero (s.les.right rfl) h, Cx.surj_of_exact_zero (s.les.left rfl) h'⟩).finrank_eq

lemma Map.IsBC.h_shift {g : Y ⟶ X} {M : X.Mod} {N : Y.Mod}
    {u : Map g.map𝒪 M N} (hu : u.IsBC)
    {L : X.Line} {s : X.Raw} (hg : g.IsHypersurface s) (hs : L.Reg s)
    (hn : ∀ x, IsRegular (s x))
    (hm : M.VB) (ha : M.Acyclic) (f : X ⟶ Sp k) {i : ℤ} (hi : 0 < i) :
    N.h (g ≫ f) i = (M.twist L⁻¹).h f (i+1) := by
  have := hg.closed
  rw [← h_fwd f ((hu.vb hm).qc)]
  exact (hg.shortExact_cut_vb hs (fun x => isRegular_iff_mem_nonZeroDivisors.mp (hn x))
    hm hu).h_shift f i (ha i (by omega)) (ha _ (by omega))

end OAI.NumberTheory.Transcendence.ModSh
