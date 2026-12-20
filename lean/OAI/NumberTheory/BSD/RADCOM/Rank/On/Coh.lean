module
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Map
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Sheet
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Charge
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic

/-!
# Length scaling on cylinders

In the generic category, also locally at fixed duration d (cylinders
using reduced spectator). Also some basic interval scale API.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Set Sheet OAI.NumberTheory.HeckeWeil.AR

section
variable {α β : Type*} [Lattice α] [Lattice β]
  {a b : α} {c d : β} {r : α → ℝ} {s : β → ℝ} {f : α → β} {k : ℝ}

theorem ScaleOn.of_sup
    (hr : IsValOn a b r) (hs : IsStrictOn c d s) (lo : f a = c) (hi : f b = d)
    (sup : ∀ ⦃x y⦄, x ∈ Icc a b → y ∈ Icc a b → f (x ⊔ y) = f x ⊔ f y)
    (hk : 0 ≤ k) (scale : ∀ ⦃x⦄, x ∈ Icc a b → s (f x) - s c = k * (r x - r a)) :
    ScaleOn a b r c d s f k := by
  refine ⟨⟨lo,hi,?_,@sup⟩, hk, @scale⟩
  subst c d
  have mono : MonotoneOn f (Icc a b) := by
    intro x hx y hy hxy
    simpa [sup_eq_right.mpr hxy] using (sup hx hy).symm
  have mem {x} (hx : x ∈ Icc a b) : f x ∈ Icc (f a) (f b) :=
    ⟨mono ⟨le_rfl,hr.le⟩ hx hx.1, mono hx ⟨hr.le,le_rfl⟩ hx.2⟩
  intro x y hx hy
  have hi := inf_mem_Icc hx hy
  apply hs.eq_of_le (mem hi) (inf_mem_Icc (mem hx) (mem hy))
    (le_inf (mono hi hx inf_le_left) (mono hi hy inf_le_right))
  have hu := scale (sup_mem_Icc hx hy)
  rw [sup hx hy] at hu
  linarith only [hu, hs.val (mem hx) (mem hy), scale hx, scale hy, scale hi,
    congrArg (k * ·) (hr.val hx hy)]

theorem ScaleOn.of_inf
    (hr : IsValOn a b r) (hs : IsStrictOn c d s) (lo : f a = c) (hi : f b = d)
    (inf : ∀ ⦃x y⦄, x ∈ Icc a b → y ∈ Icc a b → f (x ⊓ y) = f x ⊓ f y)
    (hk : 0 ≤ k) (scale : ∀ ⦃x⦄, x ∈ Icc a b → s (f x) - s c = k * (r x - r a)) :
    ScaleOn a b r c d s f k := by
  have h := ScaleOn.of_sup (f := fun x => OrderDual.toDual (f (OrderDual.ofDual x))) hr.dual hs.dual hi lo
    (fun _ _ hx hy => inf ⟨hx.2,hx.1⟩ ⟨hy.2,hy.1⟩) hk (by
      intro x hx
      change -s (f x) - -s d = k * (-r x - -r b)
      rw [← hi]
      linarith only [scale (x := x) ⟨hx.2,hx.1⟩, scale (x := b) ⟨hr.le,le_rfl⟩])
  exact ⟨h.toLatMapOn.dual, hk, @scale⟩

end

namespace Sheet
variable {C : Sheet} {f : C.Arr} {A B : C.Ob}

theorem Arr.Iso.scaleOn_charge (e : f.Iso) (t : f :ₒ A ⟶ B) (q : C.Charge) :
    ScaleOn ⊥ A.full q ⊥ B.full q f.map 1 where
  lo := f.map_bot
  hi := by rw [Arr.map_full t.src, e.epi.im, t.tgt]
  inf _ _ := e.mono.map_inf _ _
  sup _ _ := f.map_sup _ _
  nonneg := zero_le_one
  scale hx := by rw [q.map_mono_arr e.mono (t.src.symm ▸ hx.2), one_mul]

theorem Arr.Iso.scaleOn [C.Length] (e : f.Iso) (t : f :ₒ A ⟶ B) :
    ScaleOn ⊥ A.full len ⊥ B.full len f.map 1 := e.scaleOn_charge t (Length.charge C)

variable {q : C.Charge} {U V : C.Cut}

theorem Charge.Strict.isStrictOn (h : q.Strict V) (hu : U ≤ V) : IsStrictOn U V q :=
  (loc_local.mpr h).isStrictOn hu

theorem Charge.CompleteOn.isRankOn (h : q.CompleteOn V) : IsRankOn ⊥ V q :=
  h.loc.rank

end Sheet

namespace Coh
variable {W : Coh} {A B : W.C.Ob}

theorem Tor.isRankOn [W.TorComplete] (a : W.Tor A) :
    IsRankOn ⊥ A.full W.charge := (TorComplete.completeOn a).isRankOn

open Ob Cut
variable [W.Strict]

theorem scaleOn_right (W : Coh) [W.Strict] (A B : W.C.Ob) :
    ScaleOn ⊥ (W.η.ob A).full len ⊥ (W.η.ob (A*B)).full len
      (· * (W.η.ob B).full) (W.r B) := by
  refine .of_sup (.ofLen bot_le) (.ofLen bot_le) (bot_mul_cut _)
    ?_ (fun _ _ _ _ => sup_mul_cut ..) (W.r_nonneg B) ?_
  · rw [W.η.ob_mulT, full_mul]
  · intro x hx
    rw [len_mul hx.2 le_rfl, Cut.len_bot, sub_zero, sub_zero, mul_comm]
    rfl

variable {h : ℝ}

theorem Place.scaleOn_right (v : W.Place) (hh : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B) :
    ScaleOn ⊥ (v.red h A).full W.charge ⊥ (v.red h (A*B)).full W.charge
      (· * (v.red h B).full) (W.r B) := by
  refine .of_sup ((v.tor_red hh A).strict.isStrictOn bot_le).toIsValOn
    ((v.tor_red hh _).strict.isStrictOn bot_le) (bot_mul_cut _)
    ?_ (fun _ _ _ _ => sup_mul_cut ..) (W.r_nonneg B) ?_
  · rw [← full_mul, v.red_mul_red]
  · intro x hx
    rw [← v.spec_full hh b, (b.dom_full v).charge_mul' hh a hx.2,
      W.charge.zero, sub_zero, sub_zero, mul_comm]
    rfl

theorem scaleOn_left (W : Coh) [W.Strict] (A B : W.C.Ob) :
    ScaleOn ⊥ (W.η.ob A).full len ⊥ (W.η.ob (B*A)).full len
      ((W.η.ob B).full * ·) (W.r B) := by
  refine .of_sup (.ofLen bot_le) (.ofLen bot_le) (mul_bot_cut _)
    ?_ (fun _ _ _ _ => mul_sup_cut ..) (W.r_nonneg B) ?_
  · rw [W.η.ob_mulT, full_mul]
  · intro x hx
    rw [len_mul le_rfl hx.2, Cut.len_bot, sub_zero, sub_zero]
    rfl

theorem Place.scaleOn_left (v : W.Place) (hh : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B) :
    ScaleOn ⊥ (v.red h A).full W.charge ⊥ (v.red h (B*A)).full W.charge
      ((v.red h B).full * ·) (W.r B) := by
  refine .of_sup ((v.tor_red hh A).strict.isStrictOn bot_le).toIsValOn
    ((v.tor_red hh _).strict.isStrictOn bot_le) (mul_bot_cut _)
    ?_ (fun _ _ _ _ => mul_sup_cut ..) (W.r_nonneg B) ?_
  · rw [← full_mul, v.red_mul_red]
  · intro x hx
    rw [← v.spec_full hh b, (b.dom_full v).charge_mul hh a hx.2,
      W.charge.zero, sub_zero, sub_zero]
    rfl

end Coh
end OAI.NumberTheory.BSD.RADCOM
