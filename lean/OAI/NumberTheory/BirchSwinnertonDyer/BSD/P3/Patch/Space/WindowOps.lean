module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Completion

/-!
# Window operators

A window operator along cut `a` is simply an endomorphism of the completion
`X.compAt a`. It gives an operator

* on each finite level `X.slot [n • a]`;
* on any slot complete in that direction (in particular, if the shift acts
  nilpotently); in general, on the slot's completion.

This uses only commutation with shifts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {d : T}
variable {a b : Cut T} {ps qs : List (Cut T)} {m n : ℕ}

namespace Map

theorem isUnit_iff (f : Map X X) : IsUnit f ↔ Bijective f := by
  constructor
  · rintro ⟨u, rfl⟩
    have h₁ : LeftInverse u.inv u.val := congr_fun u.inv_val
    exact ⟨h₁.injective, fun x => ⟨u.inv x, congr_fun u.val_inv x⟩⟩
  · intro h
    exact ⟨⟨f, f.inverse h, ext (f.apply_inverse h), ext (f.inverse_apply h)⟩, rfl⟩

/-- Surjective map allowing descent of every endomorphism. -/
structure Stable (f : Map X Y) : Prop where
  degree : f.Degree 0
  surjective : Surjective f
  stable (g : Map X X) (x) : f x = 0 → f (g x) = 0

namespace Stable

variable {f : Map X Y}

def descend (h : f.Stable) (g : Map X X) : Map Y Y :=
  f.desc h.surjective (f.comp g) (h.stable g)

@[simp] theorem descend_apply (h : f.Stable) (g : Map X X) (x) :
    h.descend g (f x) = f (g x) := by simp [descend]

/-- Ring map descending operators. -/
def op (h : f.Stable) : Map X X →+* Map Y Y where
  toFun := h.descend
  map_zero' := by
    ext y
    obtain ⟨x, rfl⟩ := h.surjective y
    simp
  map_one' := by
    ext y
    obtain ⟨x, rfl⟩ := h.surjective y
    simp
  map_add' _ _ := by
    ext y
    obtain ⟨x, rfl⟩ := h.surjective y
    simp
  map_mul' _ _ := by
    ext y
    obtain ⟨x, rfl⟩ := h.surjective y
    simp

@[simp] theorem op_apply (h : f.Stable) (g : Map X X) (x) :
    h.op g (f x) = f (g x) := h.descend_apply g x

theorem degree_op (h : f.Stable) {g : Map X X} (hg : g.Degree d) :
    (h.op g).Degree d := by
  apply h.degree.cancel_surjective_zero h.surjective
  rw [show (h.op g).comp f = f.comp g from ext (h.op_apply g)]
  exact h.degree.zero_comp hg

@[simp] theorem op_shift (h : f.Stable) (a) : h.op (X.shift a) = Y.shift a := by
  ext y
  obtain ⟨x, rfl⟩ := h.surjective y
  rw [op_apply, map_shift]

theorem comp {g : Map Y Z} (hg : g.Stable) (hf : f.Stable) :
    (g.comp f).Stable where
  degree := hg.degree.comp_zero hf.degree
  surjective := hg.surjective.comp hf.surjective
  stable k x hx := by
    rw [comp_apply, ← hf.op_apply]
    exact hg.stable _ _ hx

theorem of_bijective (hd : f.Degree 0) (hb : Bijective f) : f.Stable :=
  ⟨hd, hb.2, fun _ _ hx => by rw [hb.1 (hx.trans (map_zero f).symm), map_zero, map_zero]⟩

end Stable
end Map

theorem IsSlot.stable {f : Map X Y} (h : IsSlot ps f) : f.Stable where
  degree := h.degree
  surjective := h.surjective
  stable g _ hx := (h.ker _).mpr (g.rel_mem ((h.ker _).mp hx))

theorem IsSlot.stable_compAt {f : Map X Y} (h : IsSlot ps f) (a : Cut T) :
    (f.compAt a).Stable where
  degree := h.degree.compAt a
  surjective := Map.surjective_compAt h.surjective a
  stable g x hx := by
    apply comp_ext
    intro n
    let h₀ := ((h.map_slot [n • a]).comp (X.isSlot_ev a n)).stable
    have he := congrArg (Y.ev a n) hx
    rw [Map.ev_compAt, map_zero] at he
    rw [Map.ev_compAt, map_zero]
    exact h₀.stable g x he

theorem IsSlot.stable_desc {f : Map X Y} (h : IsSlot ps f) (hc : Y.Complete a) :
    (hc.desc f).Stable :=
  (Map.Stable.of_bijective ((Y.degree_toComp a).inverse_zero hc)
    (Map.bijective_inverse ..)).comp (h.stable_compAt a)

/-- Complete if the shift is nilpotent. -/
theorem complete_of_killed (hh : X.shift (n • a) = 0) : X.Complete a := by
  have hi : Injective (X.π [n • a]) := by
    intro x y he
    rw [← sub_eq_zero, ← map_sub, π_singleton_eq_zero] at he
    obtain ⟨z, hz⟩ := he
    exact sub_eq_zero.mp (hz.symm.trans (by rw [hh]; rfl))
  constructor
  · intro x y he
    exact hi (congrArg (X.ev a n) he)
  · intro u
    obtain ⟨x, hx⟩ := X.surjective_π _ (X.ev a n u)
    refine ⟨x, ?_⟩
    have he : X.ev a n (X.toComp a x - u) = 0 := by rw [map_sub, ev_toComp, hx, sub_self]
    obtain ⟨z, hz⟩ := ((X.isSlot_ev a n).ker_singleton _).mp he
    rw [← Map.compAt_shift, hh, Map.compAt_zero, Map.zero_apply] at hz
    exact sub_eq_zero.mp hz.symm

theorem IsSlot.complete {f : Map X Y} (h : IsSlot ps f) (hb : b ∈ ps) (hle : b ≤ n • a) :
    Y.Complete a := complete_of_killed (n := n) (by
  rw [← Cut.add_diff hle, shift_add, h.shift hb, zero_mul])

theorem complete_slot (X : Space C T) (a : Cut T) (n : ℕ) : (X.slot [n • a]).Complete a :=
  (X.isSlot_π _).complete (n := n) (by simp) le_rfl

/-- Window operator. -/
abbrev WOp (X : Space C T) (a : Cut T) := Map (X.compAt a) (X.compAt a)

/-- Evaluate window operators at finite level. -/
def opEv (X : Space C T) (a : Cut T) (n : ℕ) :
    X.WOp a →+* Map (X.slot [n • a]) (X.slot [n • a]) :=
  (X.isSlot_ev a n).stable.op

theorem opEv_ev (g : X.WOp a) (x) (n) :
    X.opEv a n g (X.ev a n x) = X.ev a n (g x) :=
  Map.Stable.op_apply ..

theorem opEv_π (g : X.WOp a) (x) (n) :
    X.opEv a n g (X.π _ x) = X.ev a n (g (X.toComp a x)) := opEv_ev g (X.toComp a x) n

theorem degree_opEv {g : X.WOp a} (hd : g.Degree d) (n) : (X.opEv a n g).Degree d :=
  Map.Stable.degree_op _ hd

theorem opEv_res (g : X.WOp a) (h : m ≤ n) (x) :
    X.opEv a m g (X.res (.nsmul a h) x) =
      X.res (.nsmul a h) (X.opEv a n g x) := by
  obtain ⟨x, rfl⟩ := X.surjective_ev a n x
  rw [res_ev h, opEv_ev, opEv_ev, res_ev h]

theorem opEv_ext {g h : X.WOp a} (he : ∀ n, X.opEv a n g = X.opEv a n h) : g = h :=
  Map.ext fun _ => comp_ext fun _ => by rw [← opEv_ev, ← opEv_ev, he]

@[simp] theorem opEv_compAt (f : Map X X) (a n) :
    X.opEv a n (f.compAt a) = f.slot [n • a] := by
  ext x
  obtain ⟨x, rfl⟩ := X.surjective_ev a n x
  rw [opEv_ev, Map.ev_compAt]

@[simp] theorem opEv_shift (X : Space C T) (a n b) :
    X.opEv a n ((X.compAt a).shift b) = (X.slot [n • a]).shift b :=
  Map.Stable.op_shift ..

namespace IsSlot

variable {f : Map X Y}

/-- Evaluate window operators on a complete slot. -/
def eval (h : IsSlot ps f) (hc : Y.Complete a) : X.WOp a →+* Map Y Y :=
  (h.stable_desc hc).op

theorem eval_desc (h : IsSlot ps f) (hc : Y.Complete a) (g : X.WOp a) (x) :
    h.eval hc g (hc.desc f x) = hc.desc f (g x) := Map.Stable.op_apply ..

theorem degree_eval (h : IsSlot ps f) (hc : Y.Complete a) {g : X.WOp a}
    (hd : g.Degree d) : (h.eval hc g).Degree d :=
  Map.Stable.degree_op _ hd

@[simp] theorem eval_shift (h : IsSlot ps f) (hc : Y.Complete a) (b) :
    h.eval hc ((X.compAt a).shift b) = Y.shift b :=
  Map.Stable.op_shift ..

theorem eval_apply (h : IsSlot ps f) (hc : Y.Complete a) (g : X.WOp a) (x : X) :
    h.eval hc g (f x) = hc.desc f (g (X.toComp a x)) := by
  rw [← eval_desc, Complete.desc_toComp]

/-- Intertwining descends along a square of slots. -/
theorem eval_nat {V : Space C T} {f' : Map Z V}
    (h : IsSlot ps f) (h' : IsSlot qs f')
    (hc : Y.Complete a) (hc' : V.Complete a)
    (u : Map X Z) (v : Map Y V) (hsq : ∀ x, v (f x) = f' (u x))
    (g : X.WOp a) (g' : Z.WOp a)
    (he : ∀ x, u.compAt a (g x) = g' (u.compAt a x)) (y) :
    v (h.eval hc g y) = h'.eval hc' g' (v y) := by
  have hm : v.comp (hc.desc f) = (hc'.desc f').comp (u.compAt a) :=
    hc'.separated.hom_ext fun x => by simp [hsq]
  obtain ⟨x, rfl⟩ := h.surjective y
  rw [eval_apply, hsq, eval_apply, ← Map.comp_apply, hm, Map.comp_apply, he, Map.compAt_toComp]

theorem eval_factor {f' : Map X Z} (h : IsSlot ps f) (h' : IsSlot qs f')
    (hc : Y.Complete a) (hc' : Z.Complete a)
    (v : Map Y Z) (hv : ∀ x, v (f x) = f' x) (g : X.WOp a) (y) :
    v (h.eval hc g y) = h'.eval hc' g (v y) :=
  h.eval_nat h' hc hc' (Map.id X) v hv g g (by simp) y

theorem eval_π (g : X.WOp a) (n : ℕ) :
    (X.isSlot_π _).eval (X.complete_slot a n) g = X.opEv a n g := by
  have he : (X.complete_slot a n).desc (X.π _) = X.ev a n :=
    (X.complete_slot a n).separated.hom_ext fun _ => by simp
  ext y
  obtain ⟨x, rfl⟩ := X.surjective_π _ y
  rw [eval_apply, opEv_π, he]

/-- Window operators descend along arbitrary slots. -/
def restrict (h : IsSlot ps f) (a : Cut T) : X.WOp a →+* Y.WOp a :=
  (h.stable_compAt a).op

theorem restrict_compAt (h : IsSlot ps f) (g : X.WOp a) (x) :
    h.restrict a g (f.compAt a x) = f.compAt a (g x) :=
  Map.Stable.op_apply ..

theorem degree_restrict (h : IsSlot ps f) {g : X.WOp a} (hd : g.Degree d) :
    (h.restrict a g).Degree d :=
  Map.Stable.degree_op _ hd

@[simp] theorem restrict_shift (h : IsSlot ps f) (a b) :
    h.restrict a ((X.compAt a).shift b) = (Y.compAt a).shift b :=
  Map.Stable.op_shift ..

theorem eval_restrict {f' : Map Y Z} (h : IsSlot ps f) (h' : IsSlot qs f')
    (hc : Z.Complete a) (g : X.WOp a) :
    h'.eval hc (h.restrict a g) = (h'.comp h).eval hc g :=
  (Map.ext ((h'.comp h).eval_nat h' hc hc f (Map.id Z) (fun _ => rfl) g (h.restrict a g)
    (fun x => (h.restrict_compAt g x).symm))).symm

end IsSlot

/-- Window operator from compatible finite-level operators. -/
def opMk (g : ∀ n : ℕ, Map (X.slot [n • a]) (X.slot [n • a]))
    (h : ∀ ⦃m n⦄ (h : m ≤ n) x,
      X.res (.nsmul a h) (g n x) = g m (X.res (.nsmul a h) x)) :
    X.WOp a :=
  compLift (fun n => (g n).comp (X.ev a n)) (fun _ _ hn x => by
    simp only [Map.comp_apply]
    rw [h hn, res_ev hn])

@[simp] theorem opEv_opMk (g : ∀ n : ℕ, Map (X.slot [n • a]) (X.slot [n • a]))
    (h) (n) : X.opEv a n (opMk g h) = g n := by
  ext x
  obtain ⟨x, rfl⟩ := X.surjective_ev a n x
  rw [opEv_ev]
  rfl

theorem degree_op_iff {g : X.WOp a} :
    g.Degree d ↔ ∀ n, (X.opEv a n g).Degree d := by
  refine ⟨fun h => degree_opEv h, ?_⟩
  intro h i j hle t x
  apply comp_ext
  intro n
  rw [← opEv_ev, (X.degree_ev a n).peek, h n, opEv_ev, (X.degree_ev a n).peek]

end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
