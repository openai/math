module
public import OAI.NumberTheory.EllipticRank.Oscillator.Knuckle
public import OAI.NumberTheory.RankCircuits.NSA.RAvg
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : C.Obj}
  {I : NSA.Obj.{0}}

/-- Legal array of cuts. -/
abbrev Swatch (I : NSA.Obj.{0}) (X : C.Obj) := {x : I → X.Sub // Legal x}

namespace Swatch

section
variable (A B D : Swatch I X)

abbrev Lane (I : NSA.Obj.{0}) (X Y : C.Obj) := {f : I → (X ⟶ₕ Y) // Legal f}

def flat (I : NSA.Obj.{0}) (U : X.Sub) : Swatch I X := ⟨fun _ => U,by legal⟩
def roll (π : I ⟶ᵢ I) : Swatch I X := ⟨fun i => A.val (π i), by legal⟩
def map (f : Lane I X Y) : Swatch I Y := ⟨fun i => (f.val i).image (A.val i), by legal⟩
def act (f : X ⟶ₕ Y) : Swatch I Y := A.map ⟨fun _ => f,by legal⟩

@[legal] theorem legal_flat : Legal (flat (X:=X) I) := by unfold flat; legal
@[legal] theorem legal_roll : Legal (roll (X:=X) (I:=I)) := by unfold roll; legal
@[legal] theorem legal_map : Legal (map (X:=X) (Y:=Y) (I:=I)) := by unfold map; legal
@[legal] theorem legal_act : Legal (act (X:=X) (Y:=Y) (I:=I)) := by unfold act; legal

@[ext] theorem ext {A B : Swatch I X} (e : ∀ i, A.val i = B.val i) : A = B :=
  Subtype.ext (funext e)

@[simp] theorem flat_val (U : X.Sub) (i : I) : (flat I U).val i = U := rfl
@[simp] theorem roll_val (π : I ⟶ᵢ I) (i) : (A.roll π).val i = A.val (π i) := rfl
@[simp] theorem map_val (f : Lane I X Y) (i) : (A.map f).val i = (f.val i).image (A.val i) := rfl
@[simp] theorem act_val (f : X ⟶ₕ Y) (i) : (A.act f).val i = f.image (A.val i) := rfl

theorem act_id : A.act (Hom.id _) = A := by
  refine ext fun i => ?_
  ext
  simp [Hom.mem_image]

end

variable [HFinite I] [Nonempty I] (A B D : Swatch I X)

def loss : G.R := ravg fun i => (A.val i).leak (B.val i)
def vol : G.R := ravg fun i => (A.val i).dim
def Like : Prop := A.loss B = 0 ∧ B.loss A = 0
/-- Stable under p in average leak. -/
def Soft (p : X.End) : Prop := (A.act p).loss A = 0

variable [Testable I]

@[legal] theorem legal_loss : Legal (loss (X:=X) (I:=I)) := by unfold loss; legal
@[legal] theorem legal_vol : Legal (vol (X:=X) (I:=I)) := by unfold vol; legal

theorem lift_avg_le {f g : I → G.R}
    (e : ∀ i, f i ≤ g i) (hf : Legal f := by legal) (hg : Legal g := by legal) :
    ravg f ≤ ravg g :=
  ravg_mono hf hg e

theorem loss_nonneg : 0 ≤ A.loss B := by
  unfold loss
  rw [← ravg_const (I:=I) 0]
  exact lift_avg_le fun _ => Sub.leak_nonneg ..

@[simp] theorem loss_self : A.loss A = 0 := by simp [loss]

theorem triangle : A.loss D ≤ A.loss B + B.loss D := by
  unfold loss
  rw [← ravg_add (I:=I)] <;> try legal
  exact lift_avg_le fun _ => Sub.leak_triangle ..

theorem volume_balance : A.loss B + B.vol = B.loss A + A.vol := by
  unfold loss vol
  rw [← ravg_add (I:=I), ← ravg_add (I:=I)] <;> try legal
  congr 1
  funext i
  rw [Sub.leak,Sub.leak,inf_comm]
  abel

@[simp] theorem flat_loss (U V : X.Sub) : (flat I U).loss (flat I V) = U.leak V := by simp [loss]
@[simp] theorem flat_vol (U : X.Sub) : (flat I U).vol = U.dim := by simp [vol]

@[simp] theorem flat_like {U V : X.Sub} : (flat I U).Like (flat I V) ↔ U = V := by
  rw [Like,flat_loss,flat_loss,Sub.leak_eq_zero,Sub.leak_eq_zero]
  exact le_antisymm_iff.symm

theorem roll_loss {π : I ⟶ᵢ I} (bij : Function.Bijective π) :
    (A.roll π).loss (B.roll π) = A.loss B := by
  simp only [loss,roll_val]
  exact ravg_reindex π (f:=fun i => (A.val i).leak (B.val i)) (by legal) bij (by legal)

theorem roll_vol {π : I ⟶ᵢ I} (bij : Function.Bijective π) :
    (A.roll π).vol = A.vol := by
  simp only [vol,roll_val]
  exact ravg_reindex π (f:=fun i => (A.val i).dim) (by legal) bij (by legal)

theorem map_loss_le (f : Lane I X Y) : (A.map f).loss (B.map f) ≤ A.loss B := by
  simp only [loss,map_val]
  exact lift_avg_le fun _ => Hom.leak_image_le ..

@[refl] theorem like_refl : A.Like A := ⟨A.loss_self,A.loss_self⟩

variable {A B D}

theorem zero_trans (l : A.loss B = 0) (r : B.loss D = 0) : A.loss D = 0 :=
  le_antisymm ((triangle A B D).trans_eq (by rw [l,r,add_zero])) (loss_nonneg ..)

namespace Like

omit [Testable I] in
@[symm] theorem symm (h : A.Like B) : B.Like A := ⟨h.2,h.1⟩

theorem trans (l : A.Like B) (r : B.Like D) : A.Like D :=
  ⟨zero_trans l.1 r.1,zero_trans r.2 l.2⟩

theorem vol (h : A.Like B) : A.vol = B.vol := by
  simpa [h.1,h.2] using volume_balance B A

theorem loss {A' B' : Swatch I X} (a : A.Like A') (b : B.Like B') : A.loss B = A'.loss B' := by
  apply le_antisymm
  · simpa [a.1,b.2] using (triangle A A' B).trans (add_le_add le_rfl (triangle A' B' B))
  · simpa [a.2,b.1] using (triangle A' A B').trans (add_le_add le_rfl (triangle A B B'))

theorem map (h : A.Like B) (f : Lane I X Y) : (A.map f).Like (B.map f) :=
  ⟨le_antisymm ((map_loss_le ..).trans_eq h.1) (loss_nonneg ..),
   le_antisymm ((map_loss_le ..).trans_eq h.2) (loss_nonneg ..)⟩

theorem act (h : A.Like B) (f : X ⟶ₕ Y) : (A.act f).Like (B.act f) :=
  h.map _

theorem roll (h : A.Like B) {π : I ⟶ᵢ I} (bij : Function.Bijective π) :
    (A.roll π).Like (B.roll π) := by simp only [Like,roll_loss _ _ bij]; exact h

end Like

theorem soft_of_all {p : X.End} (h : ∀ i, p.image (A.val i) ≤ A.val i) : A.Soft p := by
  simp only [Soft,loss,act_val,fun i => Sub.leak_eq_zero.mpr (h i), ravg_const]

end Swatch
end OAI.NumberTheory.RankCircuits.HX
