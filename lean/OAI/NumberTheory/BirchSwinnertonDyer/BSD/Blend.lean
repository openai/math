module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Etui.Liner
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Recite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mooring

/-!
# Sensor presentation of a joint cut
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Etui
open Pin P2 SharedCat Log

variable {C : Context} {W : WX C} {i : W.α}
variable {E N L : Raw C.R.A} {p : Nat.Primes}

section
variable {w : Wrd W.I} {ps : List (Cut (STw p W.I))} {z : STw p W.I}
variable {j k : Cut (STw p W.I)} {l m : Cut W.T}
variable (a : Album W i p ⟨w, ps, z⟩ E)
variable (b : Album W i p ⟨w, k :: ps, z⟩ N)
variable (d : Album W i p ⟨w, j :: ps, z⟩ L)

structure Show (d : Album W i p ⟨w, j :: ps, z⟩ L)
    (b : Album W i p ⟨w, k :: ps, z⟩ N)
    (s : Spool E N L) where
  joint : Album W i p ⟨w, (j+k) :: ps, z⟩ s.P
  leg (n) : (joint.tape n).Recites (d.tape n) ((channel C p n).map s.leg)
  band (n) : (joint.tape n).Recites (b.tape n) ((channel C p n).map s.band)

lemma stage (h : Deep a.box l m)
    (r : a.box.Refines d.box) (t : a.box.Refines b.box)
    (er : d.box = a.box.cut l) (et : b.box = a.box.cut m) :
    ∃ s : Spool E N L,
      s.stamp ≫ s.leg = send a.view d.view r ∧
      s.stamp ≫ s.band = send a.view b.view t ∧
      Nonempty (Show d b s) := by
  obtain ⟨dl,ls,ld,la⟩ := d
  obtain ⟨bn,ns,nd,na⟩ := b
  change dl = _ at er; change bn = _ at et
  subst dl bn
  obtain ⟨s,v,c,j₁,j₂⟩ := h.load ls ns a.view ld nd
  let g : Album W i p ⟨w,(j+k)::ps,z⟩ s.P := ⟨_,cut_solid ls ns,v, by
    have ej := (List.cons.inj (congrArg Beat.cuts la)).1
    have ek := (List.cons.inj (congrArg Beat.cuts na)).1
    let t := (probe W i p 0).tw W.dial
    have ea := a.address
    refine congr (congrArg₂ Beat.mk (congrArg Beat.word ea) ?_) (congrArg Beat.twist ea)
    refine congrArg₂ List.cons (?_ : t.cut (l+m) = j+k) (congrArg Beat.cuts ea)
    exact (t.cut.map_add' l m).trans (congrArg₂ (· + ·) ej ek)⟩
  refine ⟨s,?_,?_,⟨g,?_,?_⟩⟩
  · rw [c,j₁,send_comp]
  · rw [c,j₂,send_comp]
  · exact fun n => g.recites_refines _ n (roll a.box l m).snd j₁.symm
  · exact fun n => g.recites_refines _ n (last a.box l m) j₂.symm

end
end BSD.P4.Etui

namespace BSD.SharedCat.QSlot
open scoped Cut
variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Abelian C] {X Y Z : T ⥤ C}
variable {a b l m : Cut T}

lemma killed_of_exact {f : X ⟶ Y} {g : Y ⟶ Z} (h : ExactPair f g)
    (e : Killed X a) (d : Killed Z b) :
    Killed Y (a+b) := by
  intro t
  have eb : (t - ((a+b : Cut T) : T)) + (b : T) ≤ t - (a:T) :=
    (show t - ((a:T) + b) + b = t - a by abel).le
  let i := homOfLE ((le_add_of_nonneg_right b.2).trans eb)
  let j := homOfLE (sub_le_self t a.2)
  exact (Y.map_comp i j).trans <|
    (h.app _).comp_eq_zero (by rw [g.naturality,d.eq_zero _ eb]; exact Limits.comp_zero)
      (by rw [← f.naturality,e.eq_zero _ (sub_add_cancel ..).le]; exact Limits.zero_comp)

lemma killed_join (e : Killed (QSlot X [l]) a) (d : Killed (QSlot X [m]) b) :
    Killed (QSlot X [l+m]) (a+b) := by
  refine killed_of_exact (exact_tail_shrink X l m) ?_ d
  intro t
  refine e.eq_zero _ ?_
  change t - (a : T) - m + a ≤ t - m
  exact (show _ = _ by abel).le

end BSD.SharedCat.QSlot

namespace BSD.P4.Sense
open P2 SharedCat
variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {ps : List (Cut (STw p I))} {i : I} {j k : Cut (STw p I)}

lemma Moored.overlay (u : S.Moored (j::ps) i) (v : S.Moored (k::ps) i) :
    S.Moored ((j+k)::ps) i := by
  obtain ⟨a,h⟩ := u.exists_width
  obtain ⟨b,g⟩ := v.exists_width
  have t : S.Killed ((j+k)::ps) (STw.width p i (a+b)) := by
    rw [map_add]
    intro x
    exact QSlot.killed_join (X := S.slot x ps) (h x) (g x)
  exact t.moored_width

end BSD.P4.Sense

end OAI.NumberTheory.BirchSwinnertonDyer
