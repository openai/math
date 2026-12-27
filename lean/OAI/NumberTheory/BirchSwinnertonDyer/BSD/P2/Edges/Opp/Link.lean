module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Carrier

/-!
# Horizontal quotients: basic rank arguments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp

open H hiding Cut
open SharedCat


variable {A B : Arith}

/-- A quotient comparison in a common ambient: source diagram embedded,
target diagram embedded over the kernel `L.ker`. -/
structure Link (U V : Glass A) (B : Arith) where
  room : Glass B
  src : Lens U room
  full : src ⊥ = ⊥
  tgt : Lens V room

namespace Link
variable {U V : Glass A} (L : Link U V B)

/-- Kernel. -/
def ker := L.tgt ⊥

/-- Lift of image (preimage of image). -/
def lift (x : Cut U) := L.src x ⊔ L.ker

/-- Image rank. -/
def img (x : Cut U) := dirDist (L.src x) L.ker

/-- Corank. -/
def defc (x : Cut U) (y : Cut V) := dirDist (L.tgt y) (L.lift x)

def Sends (x : Cut U) (y : Cut V) := L.src x ≤ L.tgt y

/-- Image is y. -/
def Onto (x : Cut U) (y : Cut V) := L.lift x = L.tgt y

/-- x is preimage of y. -/
def Back (x : Cut U) (y : Cut V) := L.src x = L.tgt y

variable {x a : Cut U} {y b : Cut V}

attribute [simp] full

lemma ker_le (y) : L.ker ≤ L.tgt y := L.tgt.mono bot_le

lemma src_le (x) : L.src x ≤ L.lift x := le_sup_left

@[simp] lemma lift_bot : L.lift ⊥ = L.ker := by simp [lift]

lemma lift_mono (h : x ≤ a) : L.lift x ≤ L.lift a :=
  sup_le_sup_right (L.src.mono h) _

lemma lift_sup (x a) : L.lift (x ⊔ a) = L.lift x ⊔ L.lift a := by
  simp only [lift,L.src.sup]
  rw [sup_sup_sup_comm (L.src x) L.ker, sup_idem]

@[simp] lemma size_src (x) : size (L.src x) = size x := L.src.size_eq L.full _

@[simp] lemma room_dim : dim L.room = dim U := by simpa using L.size_src ⊤

@[simp] lemma cod_ker : cod L.ker = dim V := by simp [ker]

@[simp] lemma size_ker : size L.ker = dim U - dim V := by
  rw [← L.cod_ker, cod, L.room_dim, sub_sub_cancel]

@[simp] lemma tgt_dr (y) : dirDist (L.tgt y) L.ker = size y := by simp [ker]

lemma img_nonneg (x) : 0 ≤ L.img x := dirDist_nonneg ..

lemma img_loss (x) : L.img x = size x - size (L.src x ⊓ L.ker) := by
  rw [img,dirDist,L.size_src]

@[simp] lemma img_top : L.img ⊤ = dim V := by simp [img]

lemma img_fin {ι : Type*} (s : Finset ι) (f : ι → Cut U) :
    L.img (s.sup f) ≤ ∑ i ∈ s, L.img (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [img]
  | insert _ _ h ih =>
    rw [Finset.sup_insert,Finset.sum_insert h,img,L.src.sup]
    exact (dirDist_sup_le ..).trans (add_le_add le_rfl ih)

lemma defc_nonneg (x y) : 0 ≤ L.defc x y := dirDist_nonneg ..

lemma defc_anti (h : x ≤ a) (y) : L.defc a y ≤ L.defc x y :=
  dirDist_anti_right _ (L.lift_mono h)

lemma defc_right (x y b) : L.defc x y ≤ dirDist y b + L.defc x b := by
  rw [← L.tgt.dr]
  exact dirDist_triangle ..

lemma defc_sup (x a y b) : L.defc (x ⊔ a) (y ⊔ b) ≤ L.defc x y + L.defc a b := by
  rw [defc,L.lift_sup,L.tgt.sup]
  exact dirDist_sup ..

lemma defc_fin_sup {ι : Type*} (s : Finset ι) (f : ι → Cut U) (g : ι → Cut V) :
    L.defc (s.sup f) (s.sup g) ≤ ∑ i ∈ s, L.defc (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [defc,ker]
  | insert _ _ h ih =>
    rw [Finset.sup_insert,Finset.sup_insert,Finset.sum_insert h]
    exact (L.defc_sup ..).trans (add_le_add le_rfl ih)

@[simp] lemma sends_bot (y) : L.Sends ⊥ y := by simp [Sends]
@[simp] lemma sends_top (x) : L.Sends x ⊤ := by simp [Sends]
@[simp] lemma back_top : L.Back ⊤ ⊤ := by simp [Back]

variable {L}

namespace Sends
variable (h : L.Sends x y)
include h

lemma le : L.src x ≤ L.tgt y := h

lemma upper : L.lift x ≤ L.tgt y := sup_le h (L.ker_le _)

lemma mono (hx : a ≤ x) (hy : y ≤ b) : L.Sends a b :=
  (L.src.mono hx).trans (h.le.trans (L.tgt.mono hy))

lemma sup (g : L.Sends a b) : L.Sends (x ⊔ a) (y ⊔ b) := by
  rw [Sends,L.src.sup,L.tgt.sup]
  exact sup_le_sup h g

lemma inf (g : L.Sends a b) : L.Sends (x ⊓ a) (y ⊓ b) := by
  rw [Sends,L.src.inf,L.tgt.inf]
  exact inf_le_inf h g

lemma cod_le : cod y ≤ cod x := by simpa using cod_anti h.le

lemma img_le : L.img x ≤ size y := (dirDist_mono_left h _).trans_eq (L.tgt_dr y)

lemma defc : L.defc x y = size y - L.img x := by
  rw [Link.defc,img,dirDist_of_ge h.upper, ← L.tgt_dr,dirDist_of_ge (L.ker_le y),
    dirDist_eq_size_sup_sub,sub_sub_sub_cancel_right]
  rfl

lemma onto_iff : L.Onto x y ↔ L.defc x y = 0 := by
  rw [Link.defc,dirDist_eq_zero]
  exact ⟨fun e => e.ge, fun i => h.upper.antisymm i⟩

lemma onto (e : L.img x = size y) : L.Onto x y := by
  rw [h.onto_iff,h.defc,e,sub_self]

lemma back (e : cod x = cod y) : L.Back x y :=
  cod_eq_of_le h.le (by simp [e])

/-- Compare rank modulo x to rank modulo y if a maps onto b.
The gap is at most the excess kernel-plus-target rank over x. -/
lemma compare (e : L.Onto a b) :
    dirDist a x - dirDist b y ∈ Set.Icc 0 (cod x - cod y) := by
  change L.lift a = L.tgt b at e
  rw [← L.src.dr,← L.tgt.dr,← e,lift,dirDist_sup_of_le _ (L.ker_le y)]
  constructor
  · exact sub_nonneg.mpr (dirDist_anti_right _ h.le)
  rw [sub_le_iff_le_add', ← L.src.cod_eq, ← L.tgt.cod_eq]
  have z := dirDist_triangle (L.src a) (L.tgt y) (L.src x)
  rwa [dirDist_cod' (L.tgt y),inf_of_le_right h.le] at z

lemma budget {k} (g : L.Sends k ⊥) :
    size x ≤ size y + size (x ⊓ k) + (dim U - dim V - size k) := by
  have i := h.img_le
  rw [L.img_loss] at i
  have e := size_le_add_dirDist (L.src x ⊓ L.ker) (L.src x ⊓ L.src k)
  rw [← L.src.inf,L.size_src,L.src.inf] at e
  have d := dirDist_inf_left_le L.ker (L.src k) (L.src x)
  rw [dirDist_of_ge (show L.src k ≤ L.ker from g),L.size_ker,L.size_src] at d
  linarith only [d,i,e]

end Sends

namespace Onto
variable (h : L.Onto x y)
include h

lemma eq : L.lift x = L.tgt y := h

lemma sends : L.Sends x y := (L.src_le x).trans_eq h

lemma img : L.img x = size y := by
  rw [← L.tgt_dr,← h.eq,lift,sup_dirDist_right]; rfl

end Onto
namespace Back

variable (h : L.Back x y)
include h

lemma eq : L.src x = L.tgt y := h

lemma sends : L.Sends x y := h.eq.le

lemma cod : cod x = cod y := by simpa using congrArg Opp.cod h.eq

lemma onto : L.Onto x y := by rw [Onto,lift,h.eq,sup_of_le_left (L.ker_le y)]

lemma inf (g : L.Back a b) : L.Back (x ⊓ a) (y ⊓ b) := by
  rw [Back,L.src.inf,L.tgt.inf,h.eq,g.eq]

lemma dr (g : L.Back a b) : dirDist x a = dirDist y b := by
  rw [← L.src.dr,h.eq,g.eq,L.tgt.dr]

end Back

lemma Back.kernel_img (h : L.Back x ⊥) (a : Cut U) : L.img a = dirDist a x := by
  rw [img,ker,← h.eq,L.src.dr]

lemma Onto.back (h : L.Onto x y) (g : L.Back a ⊥) :
    L.Back (x ⊔ a) y := by rw [Back,L.src.sup,g.eq]; exact h.eq

variable (L) {ι : Type*}

theorem sends_fin_sup (s : Finset ι) (f : ι → Cut U) (g : ι → Cut V)
    (h : ∀ i ∈ s, L.Sends (f i) (g i)) : L.Sends (s.sup f) (s.sup g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact (h _ (Finset.mem_insert_self ..)).sup (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

theorem sends_iSup (f : ι → Cut U) (g : ι → Cut V) (h : ∀ i, L.Sends (f i) (g i)) :
    L.Sends (⨆ i, f i) (⨆ i, g i) := by
  classical
  exact le_of_tendsto_of_tendsto
    ((L.src.continuous.tendsto _).comp (tendsto_finset_sup f))
    ((L.tgt.continuous.tendsto _).comp (tendsto_finset_sup g))
    (Eventually.of_forall fun _ => L.sends_fin_sup _ _ _ (fun i _ => h i))

theorem sends_iSup_left (f : ι → Cut U) (h : ∀ i, L.Sends (f i) y) :
    L.Sends (⨆ i, f i) y :=
  (L.sends_iSup _ _ h).mono le_rfl (iSup_le fun _ => le_rfl)

variable {U' V' : Glass A}

/-- Commuting with width changes. -/
def Square (L' : Link U' V' B) (g : Drop U' U) (h : Drop V' V) : Prop :=
  ∃ d : Drop L'.room L.room, (∀ x, pre d (L.src x) = L'.src (pre g x)) ∧
    (∀ y, pre d (L.tgt y) = L'.tgt (pre h y))

variable {L} {L' : Link U' V' B} {g : Drop U' U} {h : Drop V' V}

lemma Square.defc {x' y'} (q : L.Square L' g h)
    (u : L.Sends x y) (u' : L'.Sends x' y')
    (ex : pre g x = x' ⊔ pre g ⊥) (ey : pre h y = y' ⊔ pre h ⊥)
    (r : size y = size y') :
    L.defc x y = L'.defc x' y' := by
  rw [u.defc,u'.defc,r]
  obtain ⟨d,i,j⟩ := q
  have zero : y' ⊓ pre h ⊥ = ⊥ := by
    rw [← size_eq_zero]
    rw [← dirDist_pre_bot h,ey,sup_dirDist_right,dirDist] at r
    exact sub_eq_self.mp r
  have sub : L'.src (pre g ⊥) ≤ L'.tgt (pre h ⊥) := by
    rw [← i,← j,L.full,pre_le_pre]
    exact bot_le
  rw [img,ker, ← dirDist_pre d,i,j,ex,L'.src.sup,dirDist_sup_of_le _ sub,
    ← dirDist_inf_of_le u'.le, ← L'.tgt.inf, inf_comm,zero]
  rfl

/-- Witness the quotient as an actual clear drop onto an amplified diagram. -/
structure Integral (L : Link U V B) : Prop where
  pure : L.src.Pure
  onto : ∃ P : Amp V B, ∃ d : Drop L.room P.room, ∀ y, pre d (P.view y) = L.tgt y

end Link

end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer
