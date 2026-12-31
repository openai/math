module

public import OAI.NumberTheory.Langlands.TreeGroup
public import OAI.NumberTheory.Langlands.LawGrade

/-! # Grading and transport -/

public section
namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {A B : Ac} [Abel A] [Abel B] {I : Type*} [Finite I]
  {X Y : I → A} {n : ℕ}

theorem AF.Exact.sub_head {R : AF A B} (h : R.Exact)
    (o : LinearOrder I) (U : Sb (bipro X)) (i : I) :
    R.sub (U.head o i) =
      ((R.biproIso X).hom.push (R.sub U)).head o i := by
  have face : (R.biproIso X).hom.push (R.sub (Sb.face X (Set.Iic i))) =
      Sb.face _ (Set.Iic i) := by
    unfold Sb.face
    rw [R.sub_prodPi]
    congr 1
    funext j
    split <;> simp
  rw [Sb.head, Sb.head, h.sub_push, h.sub_inf, ← face, ← (R.biproIso X).hom_monic.push_inf,
      ← Mor.seq_push, R.biproIso_hom_proj]

namespace NFlag

theorem head_along_iso (F : NFlag n (Sb (bipro X))) (e : ∀ i, IsoA (X i) (Y i))
    (o : LinearOrder I) (i : I) :
    (F.along (bipro.iso e)).head o i = (F.head o i).along (e i) := by
  let u := bipro.iso e
  ext k : 1
  apply le_antisymm

  · have l := (F.along_inv_zero u).head_map (f := fun j => (e j).inv) o i
    simpa [u, ← Mor.seq_push] using
      (e i).hom.push_mono (Mor.sends_iff_push.mp (l k))
  · have l := (F.along_zero u).head_map (f := fun j => (e j).hom) o i
    exact Mor.sends_iff_push.mp (l k)

variable {P Q : A} (F : NFlag n (Sb (copies I P)))

theorem head_array {R : AF A B} (h : R.Exact) (o : LinearOrder I) (i) :
    (F.array R).head o i = (F.head o i).transport R := by
  ext k : 1
  exact (h.sub_head o (F.ge k) i).symm

theorem Loss.array_map {F} {G : NFlag n (Sb (copies I Q))}
    (R : AF A B)
    {f : I → Mor P Q} {d} (h : Loss (bipro.map f) F G d) :
    Loss (bipro.map (fun i => R.map (f i))) (F.array R) (G.array R) d :=
  (h.transport R).along _ _ (R.biproIso_natural _)

variable {J K : Type*} [Finite J] [Finite K]
    (s : I ≃ J × K)

theorem array_group (R : AF A B) :
    (F.array R).group s =
      ((F.group s).array R).along (bipro.iso (fun _ => R.biproIso _)) := by
  rw [group, group, array, array, along_transport]
  simp only [along_seq]
  congr 1


  rw [IsoA.trans_assoc, show R.iso (copies.packProd P s).symm = (R.iso (copies.packProd P s)).symm from rfl]
  let e := R.iso (copies.packProd P s)
  have h := congrArg (fun z => e.symm.trans (z.trans (copies.packProd (R P) s).symm))
    (pack_coherence R P s)
  simp only [IsoA.trans_assoc, IsoA.self_trans_symm, IsoA.trans_refl] at h
  rw [← IsoA.trans_assoc e.symm, IsoA.symm_trans_self, IsoA.refl_trans] at h
  exact h

theorem head_group_array {R : AF A B} (h : R.Exact) (o : LinearOrder J) (j) :
    ((F.array R).group s).head o j = ((F.group s).head o j).array R := by
  rw [array_group, head_along_iso, head_array _ h]
  rfl

end NFlag
end OAI.NumberTheory.Langlands

