module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Port
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DaySlot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps

/-!
# Ports on slots

`TMap.Arranges ps qs` and similarly for `TMap₂`, compatible lists of
cuts. Regularity for both sides plus this condition ensures descent.
Thus a sensed `Port` can be restricted to slots, and any compatible
integral comparison remains compatible.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat

variable {T U V A B C : Type*}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
    [AddCommGroup A] [Preorder A] [IsOrderedAddMonoid A]
    [AddCommGroup B] [Preorder B] [IsOrderedAddMonoid B]
    [AddCommGroup C] [Preorder C] [IsOrderedAddMonoid C]
variable {ps : List (Cut T)} {qs : List (Cut U)} {rs : List (Cut V)}

private lemma pass {α β : Type*} {x y : List α} (h : ∀ i, i ∈ x ↔ i ∈ y) (f : α → β) (j) :
    j ∈ x.map f ↔ j ∈ y.map f := by simp only [List.mem_map, h]

def TMap.Arranges (τ : TMap T U) (ps : List (Cut T)) (qs : List (Cut U)) : Prop :=
  ∀ q, q ∈ qs ↔ q ∈ ps.map τ.cut

lemma TMap.Arranges.map {τ : TMap T U} {σ : TMap A B} (h : τ.Arranges ps qs)
    (f : TMap T A) (g : TMap U B) (comm : ∀ x, σ (f x) = g (τ x)) :
    σ.Arranges (ps.map f.cut) (qs.map g.cut) := by
  have e : f.trans σ = τ.trans g := TMap.ext comm
  intro q
  rw [pass h, List.map_map, List.map_map]
  change q ∈ ps.map (τ.trans g).cut ↔ q ∈ ps.map (f.trans σ).cut
  rw [e]

def TMap₂.Arranges (τ : TMap₂ T U V) (ps : List (Cut T)) (qs : List (Cut U))
    (rs : List (Cut V)) : Prop :=
  ∀ r, r ∈ rs ↔ r ∈ ps.map (τ.right 0).cut ++ qs.map (τ.left 0).cut

lemma TMap₂.Arranges.map {τ : TMap₂ T U V} {σ : TMap₂ A B C} (h : τ.Arranges ps qs rs)
    (f : TMap T A) (g : TMap U B) (i : TMap V C)
    (comm : ∀ x y, σ (f x) (g y) = i (τ x y)) :
    σ.Arranges (ps.map f.cut) (qs.map g.cut) (rs.map i.cut) := by
  have r : f.trans (σ.right (g 0)) = (τ.right 0).trans i := TMap.ext fun x => comm x 0
  have l : g.trans (σ.left (f 0)) = (τ.left 0).trans i := TMap.ext (comm 0)
  intro x
  simp only [pass h, List.map_append, List.map_map]
  change x ∈ ps.map ((τ.right 0).trans i).cut ++ qs.map ((τ.left 0).trans i).cut ↔
    x ∈ ps.map (f.trans (σ.right (g 0))).cut ++ qs.map (g.trans (σ.left (f 0))).cut
  rw [r, l]

end BSD.SharedCat

namespace BSD.P4.Scan

open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Limits

variable {R : Realization} [R.World]
variable {α β I J K : Type} [Finite I] [LinearOrder I]
    [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {a : Budget α} {b : Budget β} {A : α → AxBlock ℝ I}
variable {T U V : Type}
    [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [PartialOrder U] [IsOrderedAddMonoid U]
    [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
variable {D : Dial a I T}
variable {X : Room R A D} {X' : ∀ s : Sonde R a A, s.Room}
variable {S : Scan D X X'}
variable {ps : List (Cut T)} {qs : List (Cut U)} {rs : List (Cut V)}

structure Reg (_S : Scan D X X') (ps : List (Cut T)) : Prop where
  reg : QSlot.Regular X ps
  sense (s) : QSlot.Regular (X' s) (s.cuts D ps)

lemma reg_nil (S : Scan D X X') : S.Reg [] :=
  ⟨QSlot.regular_nil _, fun _ => QSlot.regular_nil _⟩

abbrev Reg.scan (hx : S.Reg ps) := S.qslot hx.reg hx.sense

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Slot.regScan {S : Station R A D}
    {w : α → Wrd I} (h : S.Slot ps w) : (S.scan h.valid).Reg ps :=
  ⟨h.reg, h.regSense⟩

namespace GrowPort

variable {B : β → AxBlock ℝ J} {E : Dial b J U}
    {Y : Room R B E} {Y' : ∀ t : Sonde R b B, t.Room}
variable {r : β → α} {k : ∀ i, (A (r i)).s ⊆ (B i).s} {τ : TMap T U}
variable {H : Scan E Y Y'}
    {le : (a.comp r).Le b} {f : Txn (Obj.change (House.grow r le k)) τ X Y}
variable (P : GrowPort D E r k τ X' Y')

def Descends (ps : ∀ s : Sonde R a A, List (Cut (STw s.p I)))
    (qs : ∀ t : Sonde R b B, List (Cut (STw t.p J))) : Prop :=
  ∀ t : Sonde R b B, (P.test t).Descends (ps (t.over a A r)) (qs t)

def roof (ps : ∀ s : Sonde R a A, List (Cut (STw s.p I)))
    (qs : ∀ t : Sonde R b B, List (Cut (STw t.p J)))
    (hp : P.Descends ps qs) :
    GrowPort D E r k τ (fun s => QSlot (X' s) (ps s)) (fun t => QSlot (Y' t) (qs t)) :=
  ⟨P.tw, fun t => (P.test t).qslot (hp t), P.degree, P.rays, P.rays'⟩

lemma arranges (h : τ.Arranges ps qs) (t : Sonde R b B) :
    (P.tw t).Arranges ((t.over a A r).cuts D ps) (t.cuts E qs) :=
  h.map _ _ (P.degree t)

lemma descends' (h : τ.Arranges ps qs)
    (px : ∀ s : Sonde R a A, IsPMat s.sense.rays (X' s))
    (py : ∀ t : Sonde R b B, IsPMat t.sense.rays (Y' t))
    (rx : ∀ s, QSlot.Regular (X' s) (s.cuts D ps))
    (ry : ∀ t, QSlot.Regular (Y' t) (t.cuts E qs)) :
    P.Descends (fun s => s.cuts D ps) (fun t => t.cuts E qs) :=
  fun t => (P.test t).descends (P.rays' t) (px _).toIsWeak (py _).toIsWeak
    (px _).conc_high (rx _) (ry _) (P.arranges h t)

lemma descends (hx : S.Reg ps) (hy : H.Reg qs) (h : τ.Arranges ps qs) :
    P.Descends (fun s => s.cuts D ps) (fun t => t.cuts E qs) :=
  P.descends' h S.pmSense H.pmSense hx.sense hy.sense

abbrev qslot (ps : List (Cut T)) (qs : List (Cut U)) :=
  P.roof (fun s => s.cuts D ps) (fun t => t.cuts E qs)

variable {P}

lemma Fits.descends (_hf : P.Fits S H f) (hx : S.Reg ps) (hy : H.Reg qs)
    (h : τ.Arranges ps qs) :
    f.Descends ps qs :=
  f.descends P.rays S.pm.toIsWeak H.pm.toIsWeak S.pm.conc_high hx.reg hy.reg h

lemma Fits.qslot_of (hf : P.Fits S H f) (hx : S.Reg ps) (hy : H.Reg qs)
    (df : f.Descends ps qs) (dp) :
    (P.qslot ps qs dp).Fits hx.scan hy.scan (f.qslot df) :=
  fun t => (hf t).qslot hx.reg hx.sense hy.reg hy.sense df (dp t)

lemma Fits.qslot (hf : P.Fits S H f) (hx : S.Reg ps) (hy : H.Reg qs)
    (h : τ.Arranges ps qs) :
    (P.qslot ps qs (P.descends hx hy h)).Fits hx.scan hy.scan (f.qslot (hf.descends hx hy h)) :=
  hf.qslot_of hx hy _ _

end GrowPort

namespace StackPort

variable {B : α → AxBlock ℝ J} {E : Dial a J U}
    {Y : Room R B E} {Y' : ∀ t : Sonde R a B, t.Room}
variable {C : α → AxBlock ℝ K} {F : Dial a K V}
    {Z : Room R C F} {Z' : ∀ u : Sonde R a C, u.Room}
variable {k : ∀ i, Forked (A i).s (B i).s (C i).s} {τ : TMap₂ T U V}
variable {H : Scan E Y Y'} {G : Scan F Z Z'}
    {f : Stack (House.tensor k).day τ X Y Z}
variable (P : StackPort D E F k τ X' Y' Z')

def Descends (ps : ∀ s : Sonde R a A, List (Cut (STw s.p I)))
    (qs : ∀ t : Sonde R a B, List (Cut (STw t.p J)))
    (rs : ∀ u : Sonde R a C, List (Cut (STw u.p K))) : Prop :=
  ∀ u : Sonde R a C, (P.test u).Descends (ps (u.withBlock A)) (qs (u.withBlock B)) (rs u)

def roof (ps : ∀ s : Sonde R a A, List (Cut (STw s.p I)))
    (qs : ∀ t : Sonde R a B, List (Cut (STw t.p J)))
    (rs : ∀ u : Sonde R a C, List (Cut (STw u.p K))) (hp : P.Descends ps qs rs) :
    StackPort D E F k τ (fun s => QSlot (X' s) (ps s)) (fun t => QSlot (Y' t) (qs t))
      (fun u => QSlot (Z' u) (rs u)) :=
  ⟨P.tw, fun u => (P.test u).qslot (hp u), P.degree, P.left, P.right, P.left', P.right'⟩

lemma arranges (h : τ.Arranges ps qs rs) (u : Sonde R a C) :
    (P.tw u).Arranges ((u.withBlock A).cuts D ps) ((u.withBlock B).cuts E qs) (u.cuts F rs) :=
  h.map _ _ _ (P.degree u)

lemma descends' (h : τ.Arranges ps qs rs)
    (px : ∀ s : Sonde R a A, IsPMat s.sense.rays (X' s))
    (py : ∀ t : Sonde R a B, IsPMat t.sense.rays (Y' t))
    (pz : ∀ u : Sonde R a C, IsPMat u.sense.rays (Z' u))
    (rx : ∀ s, QSlot.Regular (X' s) (s.cuts D ps))
    (ry : ∀ t, QSlot.Regular (Y' t) (t.cuts E qs))
    (rz : ∀ u, QSlot.Regular (Z' u) (u.cuts F rs)) :
    P.Descends (fun s => s.cuts D ps) (fun t => t.cuts E qs) (fun u => u.cuts F rs) :=
  fun u => (P.test u).descends_day (P.left' u) (P.right' u)
    (px _) (py _) (pz _) (rx _) (ry _) (rz _) (P.arranges h u) ((px _).qslot (rx _))

lemma descends (hx : S.Reg ps) (hy : H.Reg qs) (hz : G.Reg rs) (h : τ.Arranges ps qs rs) :
    P.Descends (fun s => s.cuts D ps) (fun t => t.cuts E qs) (fun u => u.cuts F rs) :=
  P.descends' h S.pmSense H.pmSense G.pmSense hx.sense hy.sense hz.sense

abbrev qslot (ps : List (Cut T)) (qs : List (Cut U)) (rs : List (Cut V)) :=
  P.roof (fun s => s.cuts D ps) (fun t => t.cuts E qs) (fun u => u.cuts F rs)

variable {P}

lemma Fits.descends (_hf : P.Fits S H G f) (hx : S.Reg ps) (hy : H.Reg qs) (hz : G.Reg rs)
    (h : τ.Arranges ps qs rs) :
    f.Descends ps qs rs :=
  f.descends_day P.left P.right S.pm H.pm G.pm hx.reg hy.reg hz.reg h hx.scan.pm

lemma Fits.qslot_of (hf : P.Fits S H G f) (hx : S.Reg ps) (hy : H.Reg qs) (hz : G.Reg rs)
    (df : f.Descends ps qs rs) (dp) :
    (P.qslot ps qs rs dp).Fits hx.scan hy.scan hz.scan (f.qslot df) :=
  fun u => (hf u).qslot hx.reg hx.sense hy.reg hy.sense hz.reg hz.sense df (dp u)

lemma Fits.qslot (hf : P.Fits S H G f) (hx : S.Reg ps) (hy : H.Reg qs) (hz : G.Reg rs)
    (h : τ.Arranges ps qs rs) :
    (P.qslot ps qs rs (P.descends hx hy hz h)).Fits hx.scan hy.scan hz.scan
      (f.qslot (hf.descends hx hy hz h)) :=
  hf.qslot_of hx hy hz _ _

end StackPort
end BSD.P4.Scan

end OAI.NumberTheory.BirchSwinnertonDyer
