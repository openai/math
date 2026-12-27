module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModN
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ALog

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Function

namespace MarkDivision

variable {Y J J' : Type} [AddCommGroup Y] [AddCommGroup J] [AddCommGroup J']
variable (n : ℕ) (u : Y →+ J)

/-- Raw presentation: y in Y, S in J dividing u(y). -/
@[ext] structure Rep where
  y : Y
  pt : J
  bound : n • pt = u y

namespace Rep

instance : Zero (Rep n u) := ⟨⟨0,0,by simp⟩⟩
instance : Add (Rep n u) := ⟨fun a b => ⟨a.y + b.y, a.pt + b.pt, by
  rw [smul_add,a.bound,b.bound,map_add]⟩⟩
instance : Neg (Rep n u) := ⟨fun a => ⟨-a.y,-a.pt, by rw [smul_neg,a.bound,map_neg]⟩⟩

variable {n u}

@[simp] lemma zero_y : (0 : Rep n u).y = 0 := rfl
@[simp] lemma zero_pt : (0 : Rep n u).pt = 0 := rfl
@[simp] lemma add_y (a b : Rep n u) : (a+b).y = a.y + b.y := rfl
@[simp] lemma add_pt (a b : Rep n u) : (a+b).pt = a.pt + b.pt := rfl
@[simp] lemma neg_y (a : Rep n u) : (-a).y = -a.y := rfl
@[simp] lemma neg_pt (a : Rep n u) : (-a).pt = -a.pt := rfl

instance : AddCommGroup (Rep n u) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_zero _ := by ext <;> simp
  zero_add _ := by ext <;> simp
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  add_comm _ _ := Rep.ext (add_comm ..) (add_comm ..)
  neg_add_cancel _ := by ext <;> simp

def row : Rep n u →+ Y := AddMonoidHom.mk' y add_y
def points : Rep n u →+ J := AddMonoidHom.mk' pt add_pt

@[simp] lemma sub_y (a b : Rep n u) : (a-b).y = a.y - b.y := map_sub row a b
@[simp] lemma sub_pt (a b : Rep n u) : (a-b).pt = a.pt - b.pt := map_sub points a b

end Rep

def rel : Y →+ Rep n u :=
  AddMonoidHom.mk' (fun y => ⟨n • y, u y, (map_nsmul ..).symm⟩)
    (fun _ _ => Rep.ext (smul_add ..) (map_add ..))

@[simp] lemma rel_y (y) : (rel n u y).y = n • y := rfl
@[simp] lemma rel_pt (y) : (rel n u y).pt = u y := rfl

def cell : ntors J n →+ Rep n u :=
  AddMonoidHom.mk' (fun x => ⟨0,x, by rw [map_zero,ntors.smul_val]⟩)
    (fun _ _ => Rep.ext (zero_add _).symm rfl)

@[simp] lemma cell_y (x) : (cell n u x).y = 0 := rfl
@[simp] lemma cell_pt (x) : (cell n u x).pt = (x : J) := rfl

/-- Division group W. -/
def W := Rep n u ⧸ (rel n u).range
deriving AddCommGroup

variable {n u}

lemma rel_of_rep (d : Rep n u) : n • d = rel n u d.y :=
  Rep.ext (map_nsmul Rep.row _ _) ((map_nsmul Rep.points n d).trans d.bound)

def emit : Rep n u →+ W n u := QuotientAddGroup.mk' _

lemma emit_onto : Surjective (emit (n := n) (u := u)) :=
  QuotientAddGroup.mk'_surjective _

lemma emit_zero {d : Rep n u} :
    emit d = 0 ↔ ∃ y, rel n u y = d :=
  QuotientAddGroup.eq_zero_iff _

def descend (f : Rep n u →+ J') (h : ∀ y, f (rel n u y) = 0) : W n u →+ J' :=
  QuotientAddGroup.lift _ f (by rintro _ ⟨_, rfl⟩; exact h _)

@[simp] lemma descend_emit (f : Rep n u →+ J') (h) (d) :
    descend f h (emit d) = f d := rfl

attribute [irreducible] W

@[simp] lemma emit_rel (y) : emit (rel n u y) = 0 :=
  emit_zero.mpr ⟨_, rfl⟩

lemma killed (w : W n u) : n • w = 0 := by
  obtain ⟨d,rfl⟩ := emit_onto w
  rw [← map_nsmul,rel_of_rep,emit_rel]

def leaf : W n u →+ Modn n Y :=
  descend ((Modn.mk n).comp Rep.row)
    (fun y => (Modn.mk_eq_zero ..).mpr ⟨y,rfl⟩)

@[simp] lemma leaf_emit (d : Rep n u) : leaf (emit d) = Modn.mk n d.y := by
  unfold leaf; rw [descend_emit]; rfl

lemma leaf_rep {w : W n u} {y : Y} (h : leaf w = Modn.mk n y) :
    ∃ d : Rep n u, emit d = w ∧ d.y = y := by
  obtain ⟨a,rfl⟩ := emit_onto w
  obtain ⟨z,hz⟩ := (Modn.mk_eq_mk ..).mp ((leaf_emit _).symm.trans h)
  exact ⟨a - rel n u z,by simp,by simp [hz]⟩

lemma emit_inj [NeZero n] [IsAddTorsionFree Y]
    {a b : Rep n u} (he : emit a = emit b) (h : a.y = b.y) : a = b := by
  obtain ⟨y,hy⟩ := emit_zero.mp (show emit (a-b) = 0 by simp [he])
  have : n • y = 0 := by simpa [h] using congrArg Rep.y hy
  have : y = 0 := nsmul_right_injective (NeZero.ne n) (this.trans (smul_zero _).symm)
  exact sub_eq_zero.mp (by rw [← hy,this,map_zero])

variable (n u)

/-- Inclusion of n-torsion. -/
def incl : ntors J n →+ W n u := emit.comp (cell n u)

lemma incl_injective [NeZero n] [IsAddTorsionFree Y] : Injective (incl n u) :=
  fun _ _ h => Subtype.ext (congrArg Rep.pt (emit_inj h rfl))

lemma exact_incl_leaf : Exact (incl n u) leaf := by
  intro w
  constructor
  · intro h
    obtain ⟨d,rfl,e⟩ := leaf_rep (h.trans (map_zero (Modn.mk n)).symm)
    have : d.pt ∈ ntors J n := by rw [ntors.mem_iff,d.bound,e,map_zero]
    exact ⟨⟨_,this⟩,congrArg emit (Rep.ext e.symm rfl)⟩
  · rintro ⟨_,rfl⟩
    simp [incl]

lemma leaf_onto (h : Surjective (fun x : J => n • x)) : Surjective (leaf (u := u) (n := n)) := by
  intro m
  obtain ⟨y,rfl⟩ := Modn.mk_surjective n m
  obtain ⟨p,hp⟩ := h (u y)
  exact ⟨emit ⟨y,p,hp⟩,leaf_emit _⟩

lemma card [NeZero n] [IsAddTorsionFree Y] (h : Surjective (fun x : J => n • x)) :
    Nat.card (W n u) = Nat.card (ntors J n) * Nat.card (Modn n Y) :=
  card_of_exact (exact_incl_leaf n u) (incl_injective ..) (leaf_onto n u h)

variable {u} {u' : Y →+ J'} (g : J →+ J') (hg : ∀ y, g (u y) = u' y)

def repMap (hg : ∀ y, g (u y) = u' y) : Rep n u →+ Rep n u' :=
  AddMonoidHom.mk' (fun d => ⟨d.y,g d.pt,by rw [← map_nsmul,d.bound,hg]⟩)
    (fun _ _ => Rep.ext rfl (map_add ..))

@[simp] lemma repMap_y (d) : (repMap n g hg d).y = d.y := rfl
@[simp] lemma repMap_pt (d) : (repMap n g hg d).pt = g d.pt := rfl
@[simp] lemma repMap_rel (y) : repMap n g hg (rel n u y) = rel n u' y :=
  Rep.ext rfl (hg y)

def send (hg : ∀ y, g (u y) = u' y) : W n u →+ W n u' :=
  descend (emit.comp (repMap n g hg)) (by simp)

@[simp] lemma send_emit (d) : send n g hg (emit d) = emit (repMap n g hg d) := by
  unfold send; rw [descend_emit]; rfl

@[simp] lemma send_incl (x) : send n g hg (incl n u x) = incl n u' (ntors.map n g x) :=
  send_emit _ _ _ _

@[simp] lemma leaf_send (w) : leaf (send n g hg w) = leaf w := by
  obtain ⟨d,rfl⟩ := emit_onto w
  simp

lemma send_injective (k : Injective g) : Injective (send n g hg) := by
  rw [injective_iff_map_eq_zero]
  intro w
  obtain ⟨d,rfl⟩ := emit_onto w
  rw [send_emit,emit_zero,emit_zero]
  rintro ⟨y,hy⟩
  have : Injective (repMap n g hg) := fun _ _ e => by
    have a := congrArg Rep.y e
    have b := congrArg Rep.pt e
    exact Rep.ext a (k b)
  exact ⟨y,this ((repMap_rel ..).trans hy)⟩

variable (f : J →+ J) (hf : ∀ y, f (u y) = u y)

/-- Displacement. -/
def delta (hf : ∀ y, f (u y) = u y) : W n u →+ ntors J n :=
  descend (((f - AddMonoidHom.id J).comp Rep.points).codRestrict _
    (fun d => ntors.mem_iff.mpr (show n • (f d.pt - d.pt) = 0 by
      rw [smul_sub, ← map_nsmul,d.bound,hf,sub_self])))
    (fun y => Subtype.ext (sub_eq_zero.mpr (hf y)))

lemma delta_emit (d) : (delta n f hf (emit d) : J) = f d.pt - d.pt := by
  unfold delta; rw [descend_emit]; rfl

lemma delta_incl (x) : (delta n f hf (incl n u x) : J) = f x - x :=
  delta_emit _ _ _ _

lemma incl_delta (w) : incl n u (delta n f hf w) = send n f hf w - w := by
  obtain ⟨d,rfl⟩ := emit_onto w
  rw [send_emit, ← map_sub]
  refine congrArg emit (Rep.ext ?_ ?_)
  · simp
  · simp [delta_emit]

end MarkDivision
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
