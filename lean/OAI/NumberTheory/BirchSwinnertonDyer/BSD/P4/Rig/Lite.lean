module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelRig

/-!
# Divisible lifts
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Preadditive

namespace BSD.P4.Rig

variable {P C : Type*} [Category* P] [Preadditive P] [Category* C] {F : P ⥤ C}
  {a b c : C}

/-- Lifts, and even lifts divided by n. -/
def Lite (u : Rig F a) (v : Rig F b) (n : ℕ) (f : a ⟶ b) :=
  ∃ g, u.ap v (n • g) = f

variable {u : Rig F a} {v : Rig F b} {w : Rig F c} {f : a ⟶ b} {g : b ⟶ c} {n : ℕ}

lemma lite_one : u.Lite v 1 f ↔ u.Lift v f := by simp [Lite,Lift]

lemma Lite.lift (h : u.Lite v n f) : u.Lift v f :=
  let ⟨_,e⟩ := h
  ⟨_,e⟩

lemma Lite.post (h : u.Lite v n f) (k : v.Lift w g) : u.Lite w n (f ≫ g) :=
  let ⟨f,h⟩ := h
  let ⟨g,k⟩ := k
  ⟨f ≫ g,by rw [← nsmul_comp, ap_comp u v,h,k]⟩

lemma Lite.pre (h : v.Lite w n g) (k : u.Lift v f) : u.Lite w n (f ≫ g) :=
  let ⟨f,k⟩ := k
  let ⟨g,h⟩ := h
  ⟨f ≫ g,by rw [← comp_nsmul, ap_comp u v,k,h]⟩

lemma LSM.lite_of_comp (h : v.LSM w g) (k : u.Lite w n (f ≫ g)) :
    u.Lite v n f := by
  obtain ⟨_,t,e⟩ := h.exists_ret
  simpa [e] using k.post t

lemma LSE.lite_of_comp (h : u.LSE v f) (k : u.Lite w n (f ≫ g)) :
    v.Lite w n g := by
  obtain ⟨_,t,e⟩ := h.exists_sec
  simpa [reassoc_of% e] using k.pre t

variable [Preadditive C] [F.Additive]

lemma ap_nat_smul (x : u.rep ⟶ v.rep) :
    u.ap v (n • x) = n • u.ap v x := by
  rw [ap,ap,Functor.map_nsmul,nsmul_comp,comp_nsmul]

lemma Lift.lite (h : u.Lift v f) (n : ℕ) : u.Lite v n (n • f) :=
  let ⟨x,e⟩ := h
  ⟨x, by rw [ap_nat_smul,e]⟩

lemma Lite.add {g} (h : u.Lite v n f) (k : u.Lite v n g) :
    u.Lite v n (f+g) :=
  let ⟨x,h⟩ := h
  let ⟨y,k⟩ := k
  ⟨x+y, by rw [smul_add,ap_add,h,k]⟩

lemma Lite.nsmul (h : u.Lite v n f) (k : ℕ) : u.Lite v n (k • f) :=
  let ⟨x,e⟩ := h
  ⟨k • x,by rw [smul_comm,ap_nat_smul,e]⟩

end BSD.P4.Rig

end OAI.NumberTheory.BirchSwinnertonDyer
