module
public import OAI.NumberTheory.EllipticRank.HX.Integer

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA.Scale

set_option synthInstance.maxSize 4096

/-- Rows indexed by I, columns by J. -/
@[ext]
structure MatZ (G : Scale) (I J : Obj.{0}) [G.Small I] [G.Small J] where
  entry : I → J → G.Integer
  legal : Legal entry

namespace MatZ

variable {G : Scale} {I J K : Obj.{0}} [G.Small I] [G.Small J] [G.Small K]

instance : CoeFun (G.MatZ I J) (fun _ => I → J → G.Integer) := ⟨entry⟩

/-- Underlying internal integer matrix; `raw_apply` gives the original entries. -/
def raw (A : G.MatZ I J) : I ⟶ᵢ J ⟶ᵢ ℤˢ :=
  ipack fun i => ipack fun j => (A i j : ℤˢ)

instance : Law (G.MatZ I J) (internalSpace Dyn.{0}) := Law.pull raw
instance : AllLegal (G.MatZ I J) := ⟨fun A => legal_all A.raw⟩

@[legal] theorem legal_raw : Legal (@raw G) := by
  legal_intro T I hI J hJ m hm n hn A hA
  exact hA

@[legal] theorem legal_mk : Legal (@MatZ.mk G) := by
  legal_intro T I hI J hJ m hm n hn f hf e he
  exact show Plot (fun k => ipack fun i => ipack fun j => (f k i j : ℤˢ)) from by legal

theorem raw_apply (A : G.MatZ I J) (i j) : A.raw i j = A i j := by
  unfold raw
  cases A; dsimp
  rw [ipack_apply,ipack_apply] <;> legal

@[legal] theorem legal_entry : Legal (@entry G) := by
  legal_intro T I hI J hJ m hm n hn A hA i hi j hj
  change Plot (fun k => (A k (i k) (j k) : ℤˢ))
  simp_rw [←raw_apply]
  legal

instance : Zero (G.MatZ I J) := ⟨⟨fun _ _ => 0, by legal⟩⟩
instance : Add (G.MatZ I J) := ⟨fun A B => ⟨fun i j => A i j + B i j, by legal⟩⟩
instance : Neg (G.MatZ I J) := ⟨fun A => ⟨fun i j => -A i j, by legal⟩⟩

@[legal] theorem legal_zero : Legal
    (fun I J [G.Small I] [G.Small J] => (0 : G.MatZ I J)) := by legal
@[legal] theorem legal_add : Legal
    (fun I J [G.Small I] [G.Small J] (A B : G.MatZ I J) => A+B) := by legal
@[legal] theorem legal_neg : Legal
    (fun I J [G.Small I] [G.Small J] (A : G.MatZ I J) => -A) := by legal

@[simp] theorem zero_entry (i j) : (0 : G.MatZ I J) i j = 0 := rfl
@[simp] theorem add_entry (A B : G.MatZ I J) (i j) : (A+B) i j = A i j + B i j := rfl
@[simp] theorem neg_entry (A : G.MatZ I J) (i j) : (-A) i j = -A i j := rfl

theorem eq_of_entries {A B : G.MatZ I J} (h : ∀ i j, A i j = B i j) : A = B :=
  MatZ.ext (funext fun i => funext fun j => h i j)

instance : AddCommGroup (G.MatZ I J) where
  add_assoc _ _ _ := eq_of_entries fun _ _ => add_assoc _ _ _
  add_comm _ _ := eq_of_entries fun _ _ => add_comm _ _
  add_zero _ := eq_of_entries fun _ _ => add_zero _
  zero_add _ := eq_of_entries fun _ _ => zero_add _
  neg_add_cancel _ := eq_of_entries fun _ _ => neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

@[legal] theorem legal_sub : Legal
    (fun I J [G.Small I] [G.Small J] (A B : G.MatZ I J) => A-B) := by
  simp only [sub_eq_add_neg]; legal

@[simp] theorem sub_entry (A B : G.MatZ I J) (i j) : (A-B) i j = A i j - B i j := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; rfl

def comp (A : G.MatZ I J) (B : G.MatZ J K) : G.MatZ I K :=
  ⟨fun i k => Integer.sum (fun j => A i j * B j k), by legal⟩

theorem comp_entry (A : G.MatZ I J) (B : G.MatZ J K) (i k) :
    A.comp B i k = Integer.sum (fun j => A i j * B j k) := rfl

@[legal] theorem legal_comp : Legal (@comp G) := by unfold comp; legal

open Classical in
/-- Matrix selecting entries of the input according to a legal function. -/
def pick (G : Scale) {I J : Obj.{0}} [G.Small I] [G.Small J]
    (p : I → J) (hp : Legal p := by legal) : G.MatZ I J :=
  ⟨fun i j => if p i = j then 1 else 0, by legal⟩

@[legal] theorem legal_pick : Legal (@pick G) := by unfold pick; legal

open Classical in
@[simp] theorem pick_entry (p : I → J) (hp : Legal p) (i j) :
    pick G p hp i j = if p i = j then 1 else 0 := rfl

@[simp] theorem pick_comp_entry (p : I → J) (hp : Legal p) (B : G.MatZ J K) (i k) :
    (pick G p hp).comp B i k = B (p i) k := by
  rw [comp_entry,Integer.sum_eq_single (p i) _ _ _]
  · rw [pick_entry,ite_eq_left rfl,one_mul]
  · intro j h; rw [pick_entry,ite_eq_right (Ne.symm h),zero_mul]
  · legal

def transpose (A : G.MatZ I J) : G.MatZ J I :=
  ⟨fun j i => A i j, by legal⟩

@[legal] theorem legal_transpose : Legal (@transpose G) := by unfold transpose; legal
@[simp] theorem transpose_entry (A : G.MatZ I J) (j i) : A.transpose j i = A i j := rfl

@[simp] theorem comp_pick_transpose_entry (A : G.MatZ I J) (p : K → J) (hp : Legal p) (i k) :
    A.comp (pick G p hp).transpose i k = A i (p k) := by
  rw [comp_entry,Integer.sum_eq_single (p k) _ _ _]
  · rw [transpose_entry,pick_entry,ite_eq_left rfl,mul_one]
  · intro j h; rw [transpose_entry,pick_entry,ite_eq_right (Ne.symm h),mul_zero]
  · legal

def id (G : Scale) (I : Obj.{0}) [G.Small I] : G.MatZ I I :=
  pick G (fun i => i)

@[legal] theorem legal_id : Legal (@id G) := by unfold id; legal

open Classical in
@[simp] theorem id_entry (i j : I) : id G I i j = if i = j then 1 else 0 := rfl

end MatZ
end OAI.NumberTheory.RankCircuits.NSA.Scale
