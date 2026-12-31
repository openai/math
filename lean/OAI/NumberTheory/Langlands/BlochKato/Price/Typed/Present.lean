module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Typed.Stash.Action
public import OAI.NumberTheory.Langlands.BlochKato.Price.Typed.Fits.Valid

/-!
# Every panel has a stable presentation in coupon corners
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Typed
open Filter
open scoped Classical

variable {O I K : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
namespace Stash

variable {S : s → Site O} {D : Panel K S} (R : Stash D)
variable {X Y : Fmt S} {i : s} {a : (S i).R}

lemma base_ink (h : X.Holds i a) (x) :
    R.base.act i a (R.ink x) = R.ink (D.map (.slot h) x) :=
  R.act_ink h x

lemma fixed (x : D.T X) : Fixed R.base X (R.ink x) := by
  intro i
  have e : Mor.slot (X.holds_self i) = .id X := by
    ext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  rw [R.base_ink (X.holds_self i),e,D.map_id]

set_option backward.isDefEq.respectTransparency.types false in
lemma localize (p : Finset s) (a : ∀ i, (S i).R) (h : ∀ i ∈ p, X.Holds i (a i))
    (x : D.T X) :
    R.base.op p a (R.ink x) = R.ink (D.map (.patch h) x) := by
  induction p using Finset.induction_on with
  | empty =>
    have e : Mor.patch h = .id X := by ext; simp
    rw [e,D.map_id,R.base.op_empty,Module.End.one_apply]
  | @insert i p hi ih =>
    have ha := h i (Finset.mem_insert_self ..)
    have hp := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have e : (Mor.slot ha).comp (.patch hp) = .patch h := by
      ext j
      by_cases ji : j = i
      · subst j; simp [hi,ha.2]
      by_cases hj : j ∈ p
      · simp [ji,hj,(hp j hj).1]
      · simp [ji,hj]
    rw [R.base.op_insert hi,Module.End.mul_apply,ih hp,
      R.base_ink ha, ← D.map_comp,e]

lemma action (f : Mor X Y) (p : Finset s) (h : ∀ i ∉ p, f i = X i) (x) :
    R.ink (D.map f x) = R.base.op p f (R.ink x) := by
  obtain ⟨Z,hx,hy⟩ := exists_ge_ge X Y
  have hz (i) (_ : i ∈ p) : Z.Holds i (f i) :=
    ⟨by rw [← f.l i, ← mul_assoc, (hy i).1], by rw [← f.r i, mul_assoc, (hx i).2]⟩
  have e : (Mor.patch hz).comp (.incl hx) = (Mor.incl hy).comp f := by
    ext i
    by_cases hi : i ∈ p
    · simp [hi,f.r,f.l]
    · simp [hi,f.l,(hx i).1]; exact (h i hi).symm
  rw [← R.bump hx x,R.localize _ _ hz,← D.map_comp,e,D.map_comp,R.bump]

lemma full {v} (hx : Fixed R.base X v) : ∃ x : D.T X, R.ink x = v := by
  obtain ⟨Y,y,rfl⟩ := R.total v
  obtain ⟨p,hp⟩ := (Mor.meet Y X).eventually_source.exists
  refine ⟨_, (R.action _ p hp y).trans (R.base.op_fix ?_)⟩
  intro i _
  erw [Mor.meet_apply,← R.base.act_act, R.fixed y i, hx i]

def fits : Fits R.base D where
  ink := R.ink
  inj := fun e => R.inj e
  image _ _ := ⟨R.full, by rintro ⟨x,rfl⟩; exact R.fixed x⟩
  total v := by obtain ⟨X,x,rfl⟩ := R.total v; exact ⟨_,R.fixed x⟩
  action := R.action
  u := rfl
  t x y := (R.tensor_ink x y).symm

end Stash

theorem present {S : s → Site O} (D : Panel K S) :
    ∃ C : Base O K s, C.Valid ∧ ∃ h : S = C.S, Nonempty (Fits C (h ▸ D)) := by
  let R := Cache.stash D
  exact ⟨R.base,R.fits.valid,rfl,⟨R.fits⟩⟩

end Typed
end OAI.NumberTheory.Langlands.BlochKato.Price
