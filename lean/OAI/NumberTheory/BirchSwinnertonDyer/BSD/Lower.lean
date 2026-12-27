module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Pilots.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LampEta

/-!
# Lowering the cost of transport

Remove an extra pin charge if the remaining fee is walkable.
On the test window of size equal to the extra pin charge,
the further-charged walk is zero. Transfer this to the pilot via the match.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat.Sat
open _root_.CategoryTheory CategoryTheory QSlot
open scoped SharedCat.Cut

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Abelian C]
variable {d e : T} {p : Cut T} {F G : T ⥤ C}

lemma refines_of_vanish {f : Sat F G d} (hr : QSlot.Reg G p)
    (hle : d ≤ e + p) (h : (f.relax hle).qslot [p] = 0) :
    ∃ g : Sat F G e, g.Refines f p := by
  refine ⟨((f.relax hle).divide hr h).relax (add_sub_cancel_right ..).le,
    Refines.ctor hle ?_⟩
  exact divide_relax _ hr h

lemma vanish_of_descend {ps qs : List (Cut T)} (hq : qs = p :: ps)
    {f : Sat (QSlot F ps) (QSlot G ps) d} {k : Restr F ps qs}
    {l : Restr G ps qs} (h : f.descend k l = 0) :
    f.qslot [p] = 0 := by
  subst qs
  rw [descend_eq_zero_iff, res_cons_pi] at h
  exact (qslot_eq_zero_iff ..).mpr h

end BSD.SharedCat.Sat

namespace BSD.P4.Sense
open P2 P3 SharedCat Surf Patch _root_.CategoryTheory CategoryTheory Limits LegTwist
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
variable [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps qs : List (Cut (SBase p I))} {rs : List (Cut (STw p I))}
variable {x y i : I} {E D : Cut Seam}

variable {S} {r : Crossing I} {bg : Option (Wrd I)} {d : Cut (SBase p I)}
variable {l : I → Leg} {s t u v : SBase p I}


omit [Finite I] [LinearOrder I] in
lemma slice_crew_ext {C : Type*} [Category* C] {F G : STw p I ⥤ C}
    {a : STw p I} {b : SBase p I} (ha : a = plain b)
    {f g : Sat F G a}
    (h : ∀ (l : I → Leg) (s t : SBase p I) (_ : s + b ≤ t)
      (hst : atLeg l s + a ≤ atLeg l t), f.app _ _ hst = g.app _ _ hst) :
    f = g := by
  subst a
  refine Sat.ext fun x y hxy => ?_
  let m := atLeg x.leg (x.twist+b)
  have hm : m = x + plain b := (LegTwist.slice x.leg).add ..
  have hz : f.app x m hm.ge = g.app x m hm.ge :=
    h x.leg x.twist _ le_rfl hm.ge
  rw [← f.post hm.ge (homOfLE (hm.le.trans hxy)), hz, g.post]

variable {f : S.Crew r bg E d} (w : r.Paid E d)
include w in
lemma Pilots.here_zero (hf : Pilots f) (c : S.Channel r.x r.y E ps)
    (hr : S.ClearView (shallow ps) r.both)
    (h : ∀ i j, S.route r E ps d i j = 0) : f.here c = 0 := by
  refine slice_crew_ext (b := d.val) rfl (fun l s u su _ => ?_)
  change f.move c l su = 0
  refine ((c.whiteY bg).map ((evaluation _ _).obj (atLeg l u))).π_ext (fun i => ?_)
  refine Eq.trans ?_ zero_comp.symm
  change f.move c l su ≫ ((c.whiteY bg).π i).app _ = 0
  refine spy_detect c.harbor hr (fun ψ t ut => ?_)
  have vt : s + ψ.cost + d.val ≤ t :=
    (add_right_comm ..).le.trans ((add_le_add_left su _).trans ut)
  rw [zero_comp,Category.assoc,hf.row w c ψ i su ut le_rfl vt]
  simp only [h,Sat.zero_app,comp_zero,Finset.sum_const_zero]

lemma Channel.route_zero (c : S.Channel r.x r.y E ps)
    (e : Cut (SBase p I)) (he : QSlot.Killed (S.pond ps) e)
    (w : r.Paid E d) (i j) :
    S.route r E ps (d+e) i j = 0 := by
  have eq := (c.rides w).walk_relax (P' := d+e) le_self_add i j
  rw [route,← eq]
  refine Sat.ext fun s t st => ?_
  have sl : s + d.val + e.val ≤ t := (add_assoc ..).le.trans st
  have le : s + d.val ≤ t := (le_add_of_nonneg_right e.2).trans sl
  rw [Sat.relax_app,← Sat.post _ le_rfl (homOfLE le),he.eq_zero _ sl,comp_zero]
  rfl


lemma vanishing {a : Cut (STw p I)} (c : S.Channel r.x r.y E ps)
    (eq : shallow ps = a :: r.seam p E) (z : f.here c = 0) :
    f.qslot [a] = 0 :=
  Sat.vanish_of_descend (f := f) (k := c.boards _) (l := c.boards _) eq z

abbrev Crew.raise (f : S.Crew r bg E d) {e} (h : d ≤ e) : S.Crew r bg E e :=
  f.relax (STw.plainCut.monotone' h)

lemma Pilots.raise (hf : Pilots f) {e} (h : d ≤ e) : Pilots (f.raise h) := by
  intro D he M hM
  rw [Crew.restrict, Crew.onSlot, Crew.raise, Sat.descend_relax]
  exact (hf he hM).relax _


lemma Pilots.lower (hi : i ∈ r.both) (hc : E.val.Compact)
    (w : r.Paid E d) (n : ℕ)
    {d' : Cut (SBase p I)} (h : d' ≤ d + n • S.unet.c i)
    {f : S.Crew r bg E d'} (hf : Pilots f) :
    ∃ (g : S.Crew r bg E d) (t : Cut (STw p I)), STw.Fog t ∧ Sat.Refines g f t := by
  let e := n • S.unet.c i
  have c := S.channel_race r.ne hc hi n
  have v : (f.raise h).qslot [STw.plainCut e] = 0 :=
    vanishing c rfl ((hf.raise h).here_zero (w.raise le_self_add) c
      (S.clearView_race r.ne hc hi n) (c.route_zero e (S.flood_race _ _ _ _ _).pond w))
  have fog : STw.Fog (STw.plainCut e) := by
    rw [show e = expPin p i n from S.nsmul_unet_c n i]
    exact STw.Fog.exp ..
  have reg := S.bright_seam r hc (r.Y.onRight bg) _ fog
  have le : (STw.plainCut (d+e)).val ≤ (STw.plainCut d).val + (STw.plainCut e).val := by
    rw [map_add]
    exact le_rfl
  obtain ⟨g,hg⟩ := Sat.refines_of_vanish (f := f.raise h) reg le
    (by rw [Sat.relax_qslot,v]; rfl)
  exact ⟨g,_,fog,hg.from_relax _⟩

lemma Pilots.lower_both (hc : E.val.Compact) {m n : ℕ}
    {f : S.Crew r bg E (d + m • S.unet.c r.x + n • S.unet.c r.src)}
    (hf : Pilots f)
    {d' : Cut (SBase p I)} (h : d ≤ d') (w : r.Paid E d') :
    ∃ (g : S.Crew r bg E d') (t : Cut (STw p I)), STw.Fog t ∧ Sat.Refines g f t := by
  obtain ⟨g,s,hs,hg⟩ := hf.lower r.src_mem hc
    (d := d' + m • S.unet.c r.x) (w.raise le_self_add) n
    (add_le_add (add_le_add h le_rfl) le_rfl)
  obtain ⟨k,t,ht,hk⟩ := (hf.of_refines hs hg).lower List.mem_cons_self hc w m le_rfl
  exact ⟨k,_,ht.add hs,hk.trans hg⟩

end BSD.P4.Sense

end OAI.NumberTheory.BirchSwinnertonDyer
