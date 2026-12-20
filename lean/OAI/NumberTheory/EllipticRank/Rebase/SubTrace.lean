module
public import OAI.NumberTheory.EllipticRank.Rebase.Send

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r : Trace X X'} {s : Trace Y Y'} {t : Trace Z Z'}
variable {L U : X.Sub} {K V : Y.Sub}
variable {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

variable {S : X.Sub} {S' : X'.Sub}

/-- Restrict relation. -/
def Trace.on (r : Trace X X') (S : X.Sub) (S' : X'.Sub) : Trace S.obj S'.obj :=
  (S.inc.prod S'.inc).preimage r

/-- Push relation forward. -/
def Trace.off (r : Trace X X') (f : X ⟶ₕ Y) (f' : X' ⟶ₕ Y') : Trace Y Y' :=
  (f.prod f').image r

@[legal] theorem Trace.legal_on : Legal (@Trace.on G κ C) := by unfold on; legal
@[legal] theorem Trace.legal_off : Legal (@Trace.off G κ C) := by unfold off; legal

theorem on_match {x : S.obj.El o} {x' : S'.obj.El o} :
    Match (r.on S S') x x' ↔ Match r (S.inc x) (S'.inc x') := by
  simp [Match,Trace.on]

theorem off_match {y : Y.El o} {y'} :
    Match (r.off f f') y y' ↔ ∃ x x', Match r x x' ∧ f x = y ∧ f' x' = y' := by
  simp [Match,Trace.off,Hom.mem_image,El.exists_pair]

namespace Frames
variable (h : Frames r L U)
include h

theorem on_frames (e : r.down S = S') :
    Frames (r.on S S') (S.inc.preimage L) (S.inc.preimage U) := by
  apply of_match
  · exact fun m n => S'.inc_injective (h.eq (on_match.mp m) (on_match.mp n))
  · intro x'
    obtain ⟨x,a,m⟩ := mem_down.mp (e.ge (S'.inc_mem x'))
    exact ⟨S.inObj _ a,on_match.mpr (by simpa)⟩
  · simp [on_match,h.lower]
  intro x; rw [Hom.mem_preimage]
  constructor
  · rintro ⟨_,m⟩; exact h.upper (on_match.mp m)
  · intro a
    obtain ⟨x',m⟩ := h.post a
    exact ⟨S'.inObj _ (e.le (m.down (S.inc_mem x))), on_match.mpr (by simpa)⟩

theorem off_frames (k : r.down f.ker = f'.ker) (surj : f'.Surjective) :
    Frames (r.off f f') (f.image L) (f.image U) := by
  apply of_match
  · intro y y' z' m n
    obtain ⟨x,x',a,c,d⟩ := off_match.mp (m.sub n)
    rw [sub_self] at c
    exact sub_eq_zero.mp (d.symm.trans (Hom.mem_ker.mp (k.le (a.down (Hom.mem_ker.mpr c)))))
  · intro y'
    obtain ⟨x',rfl⟩ := surj y'
    obtain ⟨_,m⟩ := h.lift x'
    exact ⟨_,off_match.mpr ⟨_,_,m,rfl,rfl⟩⟩
  · intro y
    rw [off_match,Hom.mem_image]
    constructor
    · rintro ⟨x,x',m,rfl,d⟩
      obtain ⟨z,c,n⟩ := mem_down.mp (k.ge (Hom.mem_ker.mpr d))
      exact ⟨_,h.ker.le (m.diff n),by simp [Hom.mem_ker.mp c]⟩
    · rintro ⟨_,l,rfl⟩
      exact ⟨_,_,h.lower.mpr l,rfl,by simp⟩
  intro y
  rw [Hom.mem_image]
  constructor
  · rintro ⟨_,m⟩
    obtain ⟨x,x',a,rfl,-⟩ := off_match.mp m
    exact ⟨_,h.upper a,rfl⟩
  · rintro ⟨_,u,rfl⟩
    obtain ⟨_,m⟩ := h.post u
    exact ⟨_,off_match.mpr ⟨_,_,m,rfl,rfl⟩⟩

end Frames

end OAI.NumberTheory.RankCircuits.Square
