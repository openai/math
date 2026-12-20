module

public import OAI.NumberTheory.BSD.C04.Wall.Slice
public import OAI.NumberTheory.BSD.C04.Wall.MarkerRestrict

/-!
# Slicing a marker action on the full axes
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage

variable {ι κ σ : Type} [Finite ι] [Finite κ] [Finite σ]

omit [Finite κ] in
lemma Herm.Slice.add_push (s : Herm.Slice ι κ ℚ) (B A) :
    s.w (A + B) = s.w A + B.push ((QEmb.pad s.e).M ℚ) := by
  rw [s.add, ← Herm.lift_pad]
  rfl

namespace MarkerAct

variable {C : Stage} {M : MarkAlg} {X : Herm κ ℚ → C.Obj}
variable (m : MarkerAct M (.id _) X) (s : Herm.Slice ι κ ℚ)

/-- Action by labels on active axes, at widths in the slice. -/
def slice : MarkerAct M (.id _) (fun A => X (s.w A)) :=
  m.restrict s.w _ ((QEmb.pad s.e).M ℚ) s.add_push

lemma slice_apply (a : M.Lbl ι) :
    m.slice s a = (m (a.pad s.e)).restrict s.w a.wt := rfl

lemma slice_run (a : M.Lbl ι) (A B) :
    (m.slice s a).run A B = (m (a.pad s.e)).run (s.w A) (s.w B) := by
  rw [slice_apply]
  apply GOp.run_restrict₂_of_injective _ _ s.w_injective
  rw [m.deg, MarkAlg.Lbl.wt_pad]
  exact fun _ => s.add ..

lemma slice_range (a : M.Lbl ι) (A) :
    (m.slice s a).range A = (m (a.pad s.e)).range (s.w A) :=
  m.restrict_range s.w (.id _) _ s.add_push ..

lemma slice_ker (a : M.Lbl ι) (A) :
    (m.slice s a).ker A = (m (a.pad s.e)).ker (s.w A) :=
  m.restrict_ker s.w (.id _) _ s.add_push ..

lemma slice_refl : m.slice (.refl _ _) = m := by
  apply MarkerAct.ext
  funext a
  exact GOp.ext (by simp) (by funext; simp [slice_run]; rfl)

lemma slice_slice (u : Herm.Slice σ ι ℚ) : (m.slice s).slice u = m.slice (u.trans s) := by
  apply MarkerAct.ext
  funext a
  exact GOp.ext (by simp) (by funext; simp [slice_run, MarkAlg.Lbl.pad_pad]; rfl)

variable {m}

lemma Linear.slice {K} (h : m.Linear K) (s : Herm.Slice ι κ ℚ) : (m.slice s).Linear K :=
  h.restrict s.add_push

lemma Commutes.slice {D : WallAct WallPos.weight X} (h : m.Commutes D) (s : Herm.Slice ι κ ℚ) :
    (m.slice s).Commutes (D.slice s) :=
  h.restrict s.add_push s.add_weight

lemma Cover.slice (h : m.Cover) {s : Herm.Slice ι κ ℚ} {k} (hs : s.Ok k) : (m.slice s).Cover := by
  intro a b p A hpd
  rw [GOp.Cover, slice_range, slice_range]
  apply h (p.pad s.e)
  simpa only [MarkAlg.Lbl.wt_pad, AddMonoidHom.id_apply, ← s.sub, hs.pd] using hpd

end MarkerAct
end OAI.NumberTheory.BSD
