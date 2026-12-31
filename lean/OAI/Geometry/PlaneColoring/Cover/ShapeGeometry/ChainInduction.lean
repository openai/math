module

public import OAI.Geometry.PlaneColoring.Cover.Knot.Hairpins
public import OAI.Geometry.PlaneColoring.Cover.Ribbon
public import OAI.Geometry.PlaneColoring.Cover.WheelsAndPods

/-!
# Chain conveniences

Handling tips, root colors of stars/hairpins, and recurrence along a walk.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover}

namespace ShapeGeometry

variable {a b c : Color}

lemma pair_mem : a ∈ ({b,c}:Palette) ↔ a = b ∨ a = c := by simp

lemma pair_left (a b : Color) : a ∈ ({a,b}:Palette) := pair_mem.mpr (.inl rfl)
lemma pair_right (a b : Color) : b ∈ ({a,b}:Palette) := pair_mem.mpr (.inr rfl)

lemma pair_unique (h : ({a,b}:Palette) = {a,c}) : b = c := by
  rcases pair_mem.mp (h ▸ pair_right a b : b ∈ ({a,c}:Palette)) with rfl|e
  · have g := pair_right b c
    rw [← h] at g
    exact (or_self_iff.mp (pair_mem.mp g)).symm
  · exact e

variable {k l u v : Knot H}

/-- Exhausting a knot's neighbors by exhibiting two. -/
structure Two (k u v : Knot H) : Prop where
  left : k.Adj u
  right : k.Adj v
  ne : u ≠ v

variable [H.Knots]

namespace Two
variable (h : Two k u v)
include h

lemma only (hl : k.Adj l) : l = u ∨ l = v := by
  obtain ⟨b,rfl,rfl⟩ := k.nbr_pair h.left h.right h.ne
  obtain ⟨c,rfl⟩ := hl.exists_nbr
  cases b <;> cases c <;> first | exact .inl rfl | exact .inr rfl

lemma tips (b) : k.tip b = u.x ∨ k.tip b = v.x := by
  rw [← k.nbr_x]
  exact (h.only (k.adj_nbr b)).imp (congrArg _) (congrArg _)

lemma ne_x : u.x ≠ v.x :=
  fun g => h.ne (u.eq_of_trace g h.left.symm.mem h.right.symm.mem)

omit [H.Knots] in
lemma lt : dist u.x v.x < 1 := k.arc.dist_lt h.left.mem h.right.mem

end Two

lemma shared_unique (h : k.Adj l)
    (ak : a ∈ k.P) (al : a ∈ l.P) (bk : b ∈ k.P) (bl : b ∈ l.P) : a = b := by
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp h.ntie.n_meet
  have aux {a} (ak : a ∈ k.P) (al : a ∈ l.P) : a = c := by
    rw [← Finset.mem_singleton, ← hc]; exact Finset.mem_inter.mpr ⟨ak,al⟩
  exact (aux ak al).trans (aux bk bl).symm

private lemma pair_match (h : k.Adj l) {a b c d e f : Color}
    (k₁ : k.P = {a,b}) (l₁ : l.P = {a,c}) (k₂ : k.P = {d,e}) (l₂ : l.P = {d,f}) :
    a = d ∧ b = e ∧ c = f := by
  have : a = d := shared_unique h (k₁.symm ▸ pair_left ..) (l₁.symm ▸ pair_left ..)
    (k₂.symm ▸ pair_left ..) (l₂.symm ▸ pair_left ..)
  subst d
  exact ⟨rfl,pair_unique (k₁.symm.trans k₂),pair_unique (l₁.symm.trans l₂)⟩

lemma Two.star_R (h : Two k u v) (heq : H.NPos u.x k.x ↔ H.NPos k.x v.x)
    {a b c d : Color} (pk : k.P = {a,b}) (pu : u.P = {a,c}) (pv : v.P = {a,d}) :
    k.R = {c,d} := by
  obtain ⟨_,_,_,d',pk',r,pu',pv'⟩ := Knot.star h.left.symm h.right h.ne heq
  obtain ⟨rfl,rfl,rfl⟩ := pair_match h.left pk pu pk' pu'
  have : d = d' := pair_unique (pv.symm.trans pv')
  exact this.symm ▸ r

lemma Two.hairpin (h : Two k u v) (heq : H.NPos u.x k.x ↔ ¬H.NPos k.x v.x)
    {a b c : Color} (pk : k.P = {a,b}) (pu : u.P = {a,c}) :
    v.P = {b,c} ∧ ∃ d, k.R = {c,d} := by
  obtain ⟨_,_,_,_,pk',r,pu',pv⟩ := Knot.hairpin h.left.symm h.right h.ne heq
  obtain ⟨rfl,rfl,rfl⟩ := pair_match h.left pk pu pk' pu'
  exact ⟨pv,_,r⟩

lemma step_ind {P : ℤ → Prop} (h : ∀ i, P i ↔ P (i+1)) {i} (hi : P i) (j : ℤ) : P j := by
  induction j using Int.inductionOn' (b := i) with
  | zero => exact hi
  | succ k _ ih => exact (h _).mp ih
  | pred k _ ih =>
    apply (h _).mpr
    simpa using ih

end ShapeGeometry
end OAI.Geometry.PlaneColoring.Cover
