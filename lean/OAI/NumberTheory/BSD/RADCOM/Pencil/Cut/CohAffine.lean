module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Koszul
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic

/-! Square affinity of rank and degree in a coherent pencil module. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

variable {T : Tower} {W : Coh} {F : Pen T W.C}
variable {u d : HMat ℕ} {s t : T.A}

lemma ExAt.r_affine (h : F.ExAt u d s t) :
    W.r (F.obj u) + W.r (F.obj (u+d+d)) = 2 * W.r (F.obj (u+d)) := by
  simpa [two_mul] using (W.r_shortExact h).symm

lemma ExAt.d_affine (h : F.ExAt u d s t) :
    W.d (F.obj u) + W.d (F.obj (u+d+d)) = 2 * W.d (F.obj (u+d)) := by
  simpa [two_mul] using (W.d_shortExact h).symm

variable [T.Laws]

lemma Ex.r_affine (h : F.Ex) (hu : u ∈ F.dom) (hon : d.On F.supp) (hd : d.Step) :
    W.r (F.obj u) + W.r (F.obj (u+d+d)) = 2 * W.r (F.obj (u+d)) := by
  obtain ⟨_,_,hp⟩ := T.exists_pencil hd
  exact (h.exAt hu hon hd hp).r_affine

lemma Ex.d_affine (h : F.Ex) (hu : u ∈ F.dom) (hon : d.On F.supp) (hd : d.Step) :
    W.d (F.obj u) + W.d (F.obj (u+d+d)) = 2 * W.d (F.obj (u+d)) := by
  obtain ⟨_,_,hp⟩ := T.exists_pencil hd
  exact (h.exAt hu hon hd hp).d_affine

end OAI.NumberTheory.BSD.RADCOM.Pen
