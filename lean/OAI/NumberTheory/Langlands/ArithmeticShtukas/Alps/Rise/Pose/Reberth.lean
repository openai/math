module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sounding
public import OAI.NumberTheory.Langlands.Seat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Mirror

/-!
# Reberthing at an AE equal packet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Timbral Vista

namespace Rise

open High
variable (rd : x.RawD s r) (z : x.Pose v)

namespace Pose

variable (j : x.Season) {i : I}

abbrev panes (P : rd.gang) := fun i => z.column j rd (P i)

abbrev color {p q : rd.pk i} (g : rd.entry p q) :
    Mor (z.column j rd p) (z.column j rd q) :=
  ((z.probe i).film (j.level i)).sp g

abbrev line {P Q : rd.gang} (g : rd.Entry P Q) :=
  fun i => z.color rd j (g i)

abbrev field {P : rd.gang} (c : ∀ i, rd.cost j (P i)) : Sb (z.berth j U rd P) :=
  (z.dome j U).shard fun i => z.stain j rd (P i) (c i)

abbrev boardMove (p p' : rd.pk i) :=
  ifSame (z.column j rd p) (z.column j rd p')

variable {P Q P' Q' : rd.gang}

abbrev reberth (h : ∀ᶠ i in U.f, P i = P' i) :
    IsoA (z.berth j U rd P) (z.berth j U rd P') :=
  (z.dome j U).seatIso (X := z.panes rd j P) (Y := z.panes rd j P')
    (h.mono fun _ e => congrArg _ e)

variable {j}
variable {a : j.Vase s r U f D ι} {d : j.Sounding s r D}

set_option backward.isDefEq.respectTransparency.types false in
private lemma stain_move (y b) {p p' : rd.pk i} (h : p = p')
    (c : rd.cost j p) (hc : d y b i p c) :
    ∃ c', d y b i p' c' ∧
      (z.boardMove rd j p p').push (z.stain j rd p c) = z.stain j rd p' c' := by
  cases h
  exact ⟨c,hc,by simp [boardMove, ifSame_self]⟩

theorem reberth_field (s : a.Sound d) {q : a.Cargo} (hq : a.value q)
    (h : ∀ᶠ i in U.f, P i = q.box i)
    {b} (c : ∀ i, rd.cost j (P i)) (hc : ∀ᶠ i in U.f, d q.tag.yaw b i (P i) (c i)) :
    (z.reberth rd j h).hom.push (z.field rd j c) = (a.viewSq rd z q).rim b := by
  obtain ⟨c',hc'⟩ := stitchAE ((h.and hc).mono fun _ e => z.stain_move rd _ _ e.1 _ e.2)
  rw [s.rim rd z hq c' (hc'.mono fun _ e => e.1)]
  let n := z.dome j U
  let m := fun i => z.boardMove rd j (P i) (q.box i)
  let t := fun i => z.stain j rd (P i) (c i)
  change (n.plan.map (z.berth j U rd P) (z.berth j U rd q.box) m).push (n.plan.sub _ t) = _
  rw [← ULPlan.sub_push]
  exact n.shard_ae (hc'.mono fun _ e => e.2)

theorem reberth_hinge (s : a.Sound d) {p q : a.Cargo} (hp : a.value p) (hq : a.value q)
    (h : ∀ᶠ i in U.f, p.box i = q.box i) (yaw : p.tag.yaw = q.tag.yaw) :
    (a.viewSq rd z p).Hinge (a.viewSq rd z q) (z.reberth rd j h).hom := by
  apply Sq.MatchesOver.hinge
  intro b
  obtain ⟨c,hc⟩ := stitchAE (s.has hp b)
  rw [s.rim rd z hp c hc]
  rw [yaw] at hc
  exact z.reberth_field rd s hq h c hc

open Cart

set_option backward.isDefEq.respectTransparency.types false in
private theorem reberth_step {p p' q q' : rd.pk i} (hp : p = p') (hq : q = q')
    {f : rd.mat p q} {f' : rd.mat p' q'}
    (e : (mirror _).Matched (p' := fun _ => p') (q' := fun _ => q') f (fun _ => f'))
    {g : rd.entry p q} (b : rd.Boards v (j.level i) f g) :
    ∃ g', rd.Boards v (j.level i) f' g' ∧
      z.color rd j g ≫ₐ z.boardMove rd j q q' =
        z.boardMove rd j p p' ≫ₐ z.color rd j g' := by
  cases hp; cases hq
  rw [mirror.matched_iff] at e
  cases e
  exact ⟨g,b,by simp [boardMove, ifSame_self]⟩

theorem reberth_cast (hp : ∀ᶠ i in U.f, P i = P' i) (hq : ∀ᶠ i in U.f, Q i = Q' i)
    {f : MX (x.engine s r) P Q} {f' : MX (x.engine s r) P' Q'}
    (e : ∀ᶠ i in U.f, (mirror _).Matched
      (p' := fun _ => P' i) (q' := fun _ => Q' i) (f i ()) (fun _ => f' i ()))
    {g} (b : rd.BoardsOften v j U f g) :
    ∃ g', rd.BoardsOften v j U f' g' ∧
      z.cast j U rd g ≫ₐ (z.reberth rd j hq).hom =
        (z.reberth rd j hp).hom ≫ₐ z.cast j U rd g' := by
  obtain ⟨g',h⟩ := stitchAE ((((hp.and hq).and e).and b).mono
    fun _ t => z.reberth_step rd t.1.1.1 t.1.1.2 t.1.2 t.2)
  refine ⟨g', h.mono fun _ t => t.1, ?_⟩
  let n := z.dome j U
  exact (n.thread_seq (z.line rd j g) (fun i => z.boardMove rd j (Q i) (Q' i))).trans <|
    Eq.trans (n.thread_ae (h.mono fun _ t => t.2)) (n.thread_seq ..).symm

end Pose
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
