module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbShift


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

open Function

/-- `rg` on a commutative square. -/
lemma rg_square {S T U V : Site} {A : CxSh S} {B : CxSh T} {C : CxSh U} {D : CxSh V}
    {a : A.Arrow B} {b : B.Arrow D} {c : A.Arrow C} {d : C.Arrow D}
    (h : b.comp a = d.comp c) (i : ℤ) (x) :
    b.rg.H i (a.rg.H i x) = d.rg.H i (c.rg.H i x) := by
  simpa only [Arrow.rg_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply] using
    congrArg (fun f => f.rg.H i x) h

open truncLE

variable {S T : Site} {K : CxSh S} {L : CxSh T} {n i j : ℤ}

def Concentrated (K : CxSh S) (n : ℤ) : Prop :=
  ∀ i, i ≠ n → ∀ p, Subsingleton ((K.stalk p).H i)

namespace Concentrated

lemma incl (h : K.Concentrated n) : (K.truncLE n).ι.Qiso :=
  qiso_iff.mpr fun p _ hi => h _ hi.ne' p

lemma proj_qiso (h : K.Concentrated n) : (proj K n).Qiso := by
  intro p j
  obtain rfl | hj := eq_or_ne j n
  · exact Cx.truncLE.proj_H_bijective
  · have : Subsingleton (((AbSh.single n (K.H n)).stalk p).E j) :=
      Cx.single.subsingleton (A := (K.stalk p).H n) hj
    exact ⟨fun _ _ _ => (h.incl p j).1 ((h j hj p).elim ..),
      fun _ => ⟨0, Subsingleton.elim ..⟩⟩

/-- The canonical identification on hypercohomology. -/
def equiv (h : K.Concentrated n) (e : i+n=j) :
    K.Rsections.H j ≃+ (K.H n).H i :=
  (AddEquiv.ofBijective _ (h.incl.rg j)).symm.trans
    ((AddEquiv.ofBijective _ (h.proj_qiso.rg j)).trans ((K.H n).shiftEquiv e))

lemma equiv_incl (h : K.Concentrated n) (e : i+n=j) (x) :
    h.equiv e ((K.truncLE n).ι.rg.H j x) =
      (K.H n).shiftEquiv e ((proj K n).rg.H j x) := by
  unfold equiv
  have hx : (AddEquiv.ofBijective _ (h.incl.rg j)).symm ((K.truncLE n).ι.rg.H j x) = x :=
    (AddEquiv.ofBijective _ (h.incl.rg j)).symm_apply_apply x
  rw [AddEquiv.trans_apply, hx]
  rfl

lemma natural (h : K.Concentrated n) (h' : L.Concentrated n)
    (f : K.Arrow L) (e : i+n=j) (x) :
    h'.equiv e (f.rg.H j x) = (f.H n).H i (h.equiv e x) := by
  obtain ⟨x,rfl⟩ := (h.incl.rg j).2 x
  have h₁ := rg_square (f.ι_restrict (mapsTo f n)) j x
  have h₂ := rg_square (naturality f n) j x
  simp only [Hom.rg_arrow] at h₁ h₂
  rw [← h₁, h'.equiv_incl, h.equiv_incl, ← h₂, AbSh.Arrow.shiftEquiv]

end Concentrated

end OAI.NumberTheory.Transcendence.CxSh
