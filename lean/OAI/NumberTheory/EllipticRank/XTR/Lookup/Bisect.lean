module
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Factors
import Mathlib.Combinatorics.Hall.Finite

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Lookup
open Equiv
open scoped Classical

namespace Bisect
variable {X : Type}

lemma self : ∀ x : B, x + x = 0 := by decide
lemma twice (x y : B) : x+y+y = x := by rw [add_assoc,self,add_zero]
lemma cases' : ∀ x : B, x=0 ∨ x=1 := by decide

section
def toggle (z : X → B) : Perm (X × B) where
  toFun x := (x.1,x.2 + z x.1)
  invFun x := (x.1,x.2 + z x.1)
  left_inv _ := Prod.ext rfl (twice ..)
  right_inv _ := Prod.ext rfl (twice ..)

theorem toggle_twice (z : X → B) (x) : toggle z (toggle z x) = x :=
  (toggle z).left_inv _

variable [Fintype X]

/-- By Hall: can toggle before and after so as to preserve halves. -/
theorem pairing (p : Perm (X × B)) :
    ∃ l r : X → B, ∀ x, (toggle r (p (toggle l x))).2 = x.2 := by
  classical
  let U := (Finset.univ : Finset B)
  let near (x : X) := U.image fun b => (p (x,b)).1
  have hall (s : Finset X) : s.card ≤ (s.biUnion near).card := by
    have h : (s ×ˢ U).card ≤ (s.biUnion near ×ˢ U).card := by
      refine Finset.card_le_card_of_injOn p ?_ p.injective.injOn
      rintro ⟨x,b⟩ hb
      obtain ⟨hx,_⟩ := Finset.mem_product.mp hb
      exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨x,hx,
        Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩, Finset.mem_univ _⟩
    simpa [U] using h
  obtain ⟨f,i,t⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' near).mp hall
  let g := Equiv.ofBijective f (Finite.injective_iff_bijective.mp i)
  choose l _ m using fun x => Finset.mem_image.mp (t x)
  let out x := p (x,l x)
  have fst (x) : (out x).1 = g x := m x
  let r (y) := (out (g.symm y)).2
  let core := (toggle l).trans (p.trans (toggle r))
  have first (x) : core (x,0) = (g x,0) := by
    change toggle r (p (x,0 + l x)) = _
    rw [zero_add]
    change ((out x).1,(out x).2 + r (out x).1) = _
    simp [r,fst,self]
  refine ⟨l,r,?_⟩
  change ∀ x, (core x).2 = x.2

  rintro ⟨x,b⟩
  rcases cases' b with rfl|rfl
  · rw [first]
  refine (cases' _).resolve_left ?_
  intro h
  let y := (core (x,1)).1
  have : (x,(1:B)) = (g.symm y,0) := core.injective (by
    rw [first (g.symm y),apply_symm_apply]; apply Prod.ext; · rfl
    exact h)
  exact (one_ne_zero (α := B)) (congrArg Prod.snd this)
end

variable (P : X × B → Prop)

def whole (x : X) := ∀ b, P (x,b)

def mask (v : X → B) (x : X) := if whole P x then v x else 0

/-- Toggle masked to complete pairs. -/
def flap (v : X → B) : Perm (Subtype P) :=
  (toggle (mask P v)).subtypePerm (by
    rintro ⟨x,b⟩
    change P (x, b + mask P v x) ↔ _
    by_cases h : whole P x
    · exact iff_of_true (h _) (h _)
    simp [mask,h])

lemma sq (v) : flap P v * flap P v = 1 :=
  Equiv.ext fun _ => Subtype.ext (toggle_twice ..)

lemma add (v w) : flap P (v + w) = flap P v * flap P w := by
  refine Equiv.ext fun x => Subtype.ext (Prod.ext rfl ?_)
  change x.val.2 + mask P _ x.val.1 = x.val.2 + mask P w x.val.1 + mask P v x.val.1
  by_cases h : whole P x.val.1 <;> simp [mask,h]
  ac_rfl

def half (x : Subtype P) := x.val.2

variable [Finite X]

/-- Arrange that dummy stays put. -/
lemma route (gap : ∀ x y, ¬P x → ¬P y → x=y) (p : Perm (Subtype P)) :
    ∃ l r, Keeps (half P) (flap P r * (p * flap P l)) := by
  let := Fintype.ofFinite X
  let q := Perm.ofSubtype p
  obtain ⟨l,r,c⟩ := pairing q
  have edge (x) : (q x).2 + r (q x).1 = x.2 + l x.1 := by
    have h := c (toggle l x)
    rw [toggle_twice] at h
    exact h
  obtain ⟨b,h⟩ : ∃ b, ∀ x, ¬whole P x → l x = b ∧ r x = b := by
    by_cases all : ∀ x, P x
    · exact ⟨0,fun x hx => absurd (fun _ => all _) hx⟩
    obtain ⟨y,hy⟩ := not_forall.mp all
    have e : q y = y := Perm.ofSubtype_apply_of_not_mem p hy
    refine ⟨l y.1, fun x hx => ?_⟩
    obtain ⟨d,hd⟩ := not_forall.mp hx
    have hx' : x = y.1 := congrArg Prod.fst (gap _ _ hd hy)
    have f := edge y; rw [e] at f
    rw [hx']
    exact ⟨rfl, add_left_cancel f⟩

  let u x := l x + b
  let v x := r x + b
  have mu x : mask P u x = l x + b := by
    by_cases hx : whole P x
    · exact ite_eq_left hx
    rw [mask, ite_eq_right hx, (h x hx).1, self]
  have mv x : mask P v x = r x + b := by
    by_cases hx : whole P x
    · exact ite_eq_left hx
    rw [mask, ite_eq_right hx, (h x hx).2, self]
  refine ⟨u, v, fun x => ?_⟩
  let y := flap P u x
  have e : q y.val = (p y).val := Perm.ofSubtype_apply_coe p y
  change (p y).val.2 + mask P v (p y).val.1 = x.val.2
  rw [← e,mv,← add_assoc,edge,add_assoc,← mu]
  change x.val.2 + mask P u x.val.1 + mask P u x.val.1 = _
  exact twice ..

lemma card (b) : Nat.card (Bucket (half P) b) ≤ Nat.card X :=
  Nat.card_le_card_of_injective (fun x => x.val.val.1) fun x y e =>
    Subtype.ext (Subtype.ext (Prod.ext e (x.property.trans y.property.symm)))

variable {A : Type} [Finite A]

/-- Two toggle layers surrounding the two bucket recursions in parallel. -/
lemma step (gap : ∀ x y, ¬P x → ¬P y → x=y) {n}
    (small : ∀ b (q : A → Perm (Bucket (half P) b)), Factors n q)
    (p : A → Perm (Subtype P)) :
    Factors (1+n+1) p := by
  choose l r g using fun a => route P gap (p a)
  let q a := flap P (r a) * (p a * flap P (l a))
  have mid : Factors n q := (factors_bucket (half P) small q g).mono fun _ _ => trivial
  rw [show p = (fun a => flap P (r a) * q a * flap P (l a)) by
    funext a; dsimp [q]
    rw [← mul_assoc (flap P _), sq, one_mul, mul_assoc, sq, mul_one]]
  exact ((Factors.toggle (flap P) (add P) r).mul mid).mul
    (Factors.toggle (flap P) (add P) l)

end Bisect

variable {A X : Type} [Finite A] [Finite X]

open Fintype in
/-- Beneš-style factorization. -/
lemma factors {n : ℕ} (bound : Nat.card X ≤ 2^n) (p : A → Perm X) :
    Factors (2*n) p := by
  induction n generalizing X with
  | zero =>
    let := ofFinite X
    rw [Nat.card_eq_fintype_card,pow_zero] at bound
    exact Factors.nil fun _ => Equiv.ext fun _ => card_le_one_iff.mp bound _ _
  | succ n ih =>
    let := ofFinite X
    rw [Nat.card_eq_fintype_card,pow_succ] at bound
    let Y := Fin ((card X+1)/2)
    have size : card (Y × B) = ((card X+1)/2)*2 := by rw [card_prod,ZMod.card,card_fin]
    obtain ⟨e⟩ : Nonempty (X ↪ Y × B) :=
      Function.Embedding.nonempty_of_card_le (by omega)
    let P z := z ∈ Set.range e
    let u : X ≃ Subtype P := ofInjective e e.injective
    have one : card {z // ¬P z} ≤ 1 := by
      rw [card_subtype_compl, ← card_congr u]
      omega
    have gap : ∀ x y, ¬P x → ¬P y → x=y := fun x y hx hy =>
      congrArg Subtype.val (card_le_one_iff.mp one ⟨x,hx⟩ ⟨y,hy⟩)
    have by' : Nat.card Y ≤ 2^n := by rw [Nat.card_eq_fintype_card,card_fin]; omega
    have hb b := (Bisect.card P b).trans by'
    let φ := u.permCongrHom
    let q a := φ (p a)
    have f := Bisect.step P gap (fun b => ih (hb b)) q

    rw [show p = (fun a => φ.symm (q a)) from
      funext fun a => (φ.symm_apply_apply _).symm,
      show 2*(n+1) = 1+2*n+1 by omega]
    exact f.map φ.symm.toMonoidHom fun _ _ => trivial
