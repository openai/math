module
public import OAI.NumberTheory.HeckeWeil.G.UFrame
public import OAI.NumberTheory.HeckeWeil.G.Copies

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Copies in ultraproduct frames -/

namespace Ultra

open Filter Aux

variable {ι : Type 1} {U : Ultrafilter ι} {F : ι → Frame}
variable [∀ i, Copies (F i)]

namespace Aux

def write (I : Slots) (ω : Ω F) :
    I ≃ L U (fun i => (F i).copy I) ω :=
  Equiv.ofBijective
    (fun j => UP.all U fun i => (F i).write I (ω i) j) (by
      constructor
      · intro j k h
        obtain ⟨i, e⟩ := (UP.all_eq.mp h).exists
        exact ((F i).write I (ω i)).injective e
      · intro x
        obtain ⟨a, rfl⟩ := UP.all_surjective x
        choose f h using fun i => ((F i).write I (ω i)).surjective (a i)
        obtain ⟨j, e⟩ := (U.map f).eq_pure_of_finite
        have : ∀ᶠ i in U, f i = j := by
          change {k | k = j} ∈ U.map f
          rw [e]
          exact Ultrafilter.mem_pure.mpr rfl
        exact ⟨j, UP.all_eq.mpr (this.mono fun i hi => hi ▸ h i)⟩)

lemma write_mk (p : Patch U) (I : Slots) (ω : Ω F) (j : I) :
    write I ω j = UP.mk p (fun i _ => (F i).write I (ω i) j) :=
  UP.all_mk ..

variable {A B : Reg F}

def ctrl (I : Slots) (g : I → Gs U A B) :
    Gs U (box (fun i => (F i).copy I) A) (box (fun i => (F i).copy I) B) :=
  UP.map (fun i => (F i).ctrl I) (UP.collect g)

lemma ctrl_mk (p : Patch U) (I : Slots) (g : I → p.Sec (fun i => A i ⟶ᵍ B i)) :
    ctrl I (fun j => UP.mk p (g j)) = UP.mk p
      (fun i h => (F i).ctrl I (fun j => g j i h)) := by simp [ctrl]

lemma eval_ctrl (I : Slots) (g : I → Gs U A B) (ω : Ω F) (j : I) (a : L U A ω) :
    eval (ctrl I g) ω (pack (write I ω j, a)) =
      pack (write I ω j, eval (g j) ω a) := by
  obtain ⟨p, g, rfl⟩ := UP.exists_batch g
  obtain ⟨a, rfl⟩ := UP.mk_surjective p a
  simp [ctrl_mk, write_mk p, pack_mk, eval_mk]

lemma eval_perm (I J : Slots) (e : I ≃ J) (ω : Ω F) (j : I) :
    eval (A := fun i => (F i).copy I) (B := fun i => (F i).copy J)
      (UP.all U fun i => (F i).perm I J e) ω (write I ω j) =
        write J ω (e j) := by
  simp [UP.all, write_mk (⊤ : Patch U), eval_mk]

lemma eval_fuse (I J : Slots) (ω : Ω F) (j : I) (k : J) :
    eval (A := box (fun i => (F i).copy I) (fun i => (F i).copy J))
      (B := fun i => (F i).copy (I.prod J))
      (UP.all U fun i => (F i).fuse I J) ω (pack (write I ω j, write J ω k)) =
        write (I.prod J) ω (j, k) := by
  simp [UP.all, write_mk (⊤ : Patch U), pack_mk, eval_mk]

end Aux

instance : Copies (frame U F) where
  copy I i := (F i).copy I
  write := write
  perm I J e := total U fun i => (F i).perm I J e
  fuse I J := total U fun i => (F i).fuse I J
  ctrl I _ _ := ctrl I
  eval_perm := Aux.eval_perm
  eval_fuse := Aux.eval_fuse
  eval_ctrl I _ _ := Aux.eval_ctrl I

lemma perm_total (I J : Slots) (e : I ≃ J) :
    (frame U F).perm I J e = total U (fun i => (F i).perm I J e) := rfl

lemma fuse_total (I J : Slots) :
    (frame U F).fuse I J = total U (fun i => (F i).fuse I J) := rfl

variable {A B : frame U F}

lemma ctrl_gate (p : Patch U) (I : Slots) (g : I → Sections p A B) :
    (frame U F).ctrl I (fun j => gate p (g j)) =
      gate p (fun i h => (F i).ctrl I (fun j => g j i h)) :=
  ctrl_mk p I g

lemma ctrl_total (I : Slots) (g : I → ∀ i, A i ⟶ᵍ B i) :
    (frame U F).ctrl I (fun j => total U (g j)) =
      total U (fun i => (F i).ctrl I (fun j => g j i)) :=
  ctrl_gate ⊤ I (fun j i _ => g j i)

end OAI.NumberTheory.HeckeWeil.G.Ultra
