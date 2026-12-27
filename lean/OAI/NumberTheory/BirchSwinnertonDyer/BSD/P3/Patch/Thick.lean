module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Glow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.SatAdd

/-!
# Cancelling a clearance along ordinary levels

Cancellation at level `n` by going to `n+k` (with k fixed, independent
of n). Therefore compatibility with window operations can be checked
after reading cleared coordinates in a Splice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch

open _root_.CategoryTheory CategoryTheory Limits Filter SharedCat P2 QSlot
open scoped SharedCat.Cut

universe v
variable {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T U : Type}
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {P Q : Type*} [Category.{v} P] [Category.{v} Q] [Preadditive P] [Preadditive Q]
variable {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)}
variable {N : Net I T}
variable {A B : Type}
variable [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable {r : RayData I A T} {s : RayData J B U}
variable [HasVectors P] [HasVectors Q] [IsIdempotentComplete P] [IsIdempotentComplete Q]
variable {ps : List (Cut T)}

-- As in Patch.Glow, use a uniform set of ambient hypotheses.

variable {X' : Sh I T (Obj P)} {d : T}
variable {u : Skylight N X} {u' : Skylight N X'}

omit [LinearOrder I] in
theorem duct_sat [LinearOrder I]
    {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {P : Type*} [Category.{v} P] [Preadditive P] {X : Sh I T (Obj P)}
    {A : Type} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
    [HasVectors P] [IsIdempotentComplete P] {X' : Sh I T (Obj P)} {d : T}
    (f : Sat X X' d) (r : RayData I A T) (ps) :
    Duct r r f.pt (f.qslot ps).pt := by
  refine ⟨(f.qslot ps).flow _, fun v => ?_⟩
  rw [← Sat.pt_prepend, ← Sat.pt_append]
  congr 1
  exact Sat.ext (fun _ _ _ => Sat.π_qslot ..)

theorem Skylight.Respects.glow {f : Sat X X' d} (h : u.Respects u' f)
    (hx : IsPMat r X) (hx' : IsPMat r X') (i a) :
    Glow (u.wick hx i a) (u'.wick hx' i a) f.pt := by
  intro n
  refine ⟨_, duct_sat f r _, fun v => ?_⟩
  exact (Sat.pt_prepend _ _ _).symm.trans <|
    (congrArg (fun f => f.pt v) (h i n a)).trans (Sat.pt_append ..)


open Function

omit [LinearOrder I] in
private theorem inj_sat [LinearOrder I]
    {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {P : Type*} [Category.{v} P] [Preadditive P] {X : Sh I T (Obj P)}
    [HasVectors P] [IsIdempotentComplete P] {X' : Sh I T (Obj P)} {d : T}
    (f : Sat X X' d)
    (h : ∀ t, Mono (f.app t _ le_rfl)) : Function.Injective f.pt := by
  rintro ⟨x,v⟩ ⟨y,w⟩ e
  obtain rfl : x = y := add_right_cancel (congrArg Pt.deg e)
  have : Mono (f.Γ.app x _ le_rfl) := by
    rw [Sat.Γ_app]
    have := h x
    unfold sections
    apply CategoryTheory.Functor.map_mono
  exact Pt.mk_eq_mk.mpr (Vec.ext ((cancel_mono (f.Γ.app x _ le_rfl)).mp
    (congrArg Vec.hom (Pt.mk_eq_mk.mp e))))

abbrev pulse (a : Cut T) : Pt X → Pt X := ((Sat.id X).relax a.2).pt

omit [LinearOrder I] in
private theorem pulse_add [LinearOrder I]
    {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {P : Type*} [Category.{v} P] [Preadditive P] {X : Sh I T (Obj P)}
    [HasVectors P] [IsIdempotentComplete P]
    (a b : Cut T) (v : Pt X) :
    pulse (a + b) v = pulse b (pulse a v) :=
  Pt.eq_of_common (Pt.le_raise v (le_add_of_nonneg_right (a+b).2))
    ((Pt.le_raise v (le_add_of_nonneg_right a.2)).trans
      (Pt.le_raise _ (le_add_of_nonneg_right b.2))) (add_assoc ..).symm

private theorem inj_pulse {a : Cut T} (h : Reg X a) :
    Function.Injective (pulse (X := X) a) :=
  inj_sat _ fun _ => h.mono_map _ le_rfl

private theorem pulse_thick {a b c : Cut T} (h : Reg X b) (e : a + b = c)
    (hr : Restr X [c] [a]) {x y : Pt (QSlot X [c])}
    (he : pulse b x = pulse b y) :
    x.ap (res _ _ _ hr) = y.ap (res _ _ _ hr) := by
  apply inj_sat (tailTo X a b c e.ge) (fun _ => h.mono_tailTo e.ge e.le le_rfl le_rfl)
  have h' : (tailTo X a b c e.ge).prepend (res _ _ _ hr) = (Sat.id _).relax b.2 :=
    Sat.ext (fun _ _ _ => shrink_tailTo X (show a ≤ c by rw [← e]; exact le_self_add) ..)
  rw [← Sat.pt_prepend, ← Sat.pt_prepend, h']
  exact he

omit [HasVectors P] [IsIdempotentComplete P] in
theorem Skylight.reg_off [HasVectors P] [IsIdempotentComplete P]
    (u : Skylight N X) (i k) (n : ℕ) :
    Reg (QSlot X [n • N.c i]) (N.off {i} k) := by
  let := Fintype.ofFinite I
  rw [Net.off_eq, Net.subcost]
  refine Finset.sum_induction _ (Reg _) (fun _ _ => Reg.add) (reg_zero _) ?_
  intro j hj
  simp only [Finset.mem_compl, Finset.mem_singleton] at hj
  exact (u.box j [i] (by simp [hj]) (fun _ => n)).nsmul _

theorem Skylight.pulse_cost (u : Skylight N X) (i k) {n m : ℕ} (e : n + k i = m)
    (hr : Restr X [m • N.c i] [n • N.c i]) {x y : Pt (QSlot X [m • N.c i])}
    (he : pulse (N.cost k) x = pulse (N.cost k) y) :
    x.ap (res _ _ _ hr) = y.ap (res _ _ _ hr) := by
  rw [← N.one_add_off i, pulse_add, pulse_add] at he
  exact pulse_thick ((u.reg i).nsmul (k i)) (by rw [← add_nsmul, e]) hr
    (inj_pulse (u.reg_off i k _) he)

variable {ι : Type} [Fintype ι]

omit [LinearOrder I] [Fintype ι] in
private theorem eq_sum [LinearOrder I]
    {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {P : Type*} [Category.{v} P] [Preadditive P] {X : Sh I T (Obj P)}
    [HasVectors P] [IsIdempotentComplete P] {X' : Sh I T (Obj P)} {d : T}
    {ι : Type} [Fintype ι]
    (f : ι → Sat X X' d) {x y : Pt X}
    (e : x.deg = y.deg) (h : ∀ a, (f a).pt x = (f a).pt y) :
    (∑ a, f a).pt x = (∑ a, f a).pt y := by
  rcases x with ⟨x,v⟩
  rcases y with ⟨y,w⟩
  cases e
  apply Pt.mk_eq_mk.mpr
  rw [Sat.Γ_sum, Sat.sum_app, Vec.ap_sum, Vec.ap_sum]
  exact Finset.sum_congr rfl fun a _ => Pt.mk_eq_mk.mp (h a)

variable [DecidableEq ι] {D : Grid I N.P ι}
variable (η : Splice u' u D)
variable {k l : I → ℕ} (hk : D.Clears k) (hl : Grid.Clears D⁻¹ l)


include hl in
theorem Splice.cost_slot {x y : Pt (QSlot X ps)}
    (e : x.deg = y.deg)
    (he : ∀ a, ((η.out k hk a).qslot ps).pt x = ((η.out k hk a).qslot ps).pt y) :
    pulse (N.cost (k+l)) x = pulse (N.cost (k+l)) y := by
  have h := congrArg (fun f => f.qslot ps) (η.out_back k hk l hl)
  simp only [Sat.sum_qslot, Sat.relax_qslot, Sat.id_qslot, Sat.comp_qslot] at h
  rw [N.cost_add]
  change ((Sat.id (QSlot X ps)).relax (add_nonneg (N.cost k).2 (N.cost l).2)).pt x =
    ((Sat.id _).relax (add_nonneg (N.cost k).2 (N.cost l).2)).pt y
  rw [← h]
  exact eq_sum _ e (fun a => by rw [Sat.pt_comp, Sat.pt_comp, he])

variable {hx : IsPMat r X} {hx' : IsPMat r X'} {i : I} {b : N.P.A}
variable {y : Wick s Y} {f : Pt Y → Pt X}

include hl in
private theorem cost_any
    (h : ∀ a, Glow y (u'.wick hx' i b) ((η.out k hk a).pt ∘ f)) {m}
    {g : Pt (QSlot Y (y.cuts m)) → Pt (QSlot X ((u.wick hx i b).cuts m))}
    (d : Duct s r f g) (v) :
    pulse (N.cost (k+l)) (g (y.run m v)) =
      pulse (N.cost (k+l)) ((u.wick hx i b).run m (g v)) := by
  refine η.cost_slot hk hl (d.toFlow.congr_deg (show (y.run m v).deg = v.deg from rfl)) fun a => ?_
  have da := duct_sat (η.out k hk a) r ((u.wick hx i b).cuts m)
  exact ((h a).run (d.trans da) v).trans
    (((η.respects_out k hk a).glow hx hx' i b).run da (g v)).symm

/-- Glow after reading all coordinates implies glow (given level descents). -/
theorem Splice.glow (wired : Wired y (u.wick hx i b) f)
    (h : ∀ a, Glow y (u'.wick hx' i b) ((η.out k hk a).pt ∘ f)) :
    Glow y (u.wick hx i b) f := by
  let x := u.wick hx i b
  intro n
  obtain ⟨g,d⟩ := wired n
  refine ⟨g, d, d.intertwine y.pm hx (y.regular _) (x.regular _) (fun v => ?_)⟩

  change g (y.act (y.live n) (v.ap (π _ _))) = x.act (x.live n) ((f v).ap (π _ _))
  obtain ⟨l,hl⟩ := Grid.clear D⁻¹
  let m := n + (k+l) i
  obtain ⟨g',d'⟩ := wired m
  have ey : Restr Y (y.cuts m) (y.cuts n) := .level _ _ le_self_add
  have ex : Restr X (x.cuts m) (x.cuts n) := .level _ _ le_self_add
  rw [← π_res _ _ _ ey, ← π_res _ _ _ ex, Pt.ap_comp, Pt.ap_comp,
    y.act_res (y.live m), x.act_res (x.live m),
    d'.square d y.pm hx (y.regular _) (x.regular _) ey ex, ← d'.commute]
  exact u.pulse_cost i (k+l) rfl ex (cost_any η hk hl h d' _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch
