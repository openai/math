module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.VenueLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.SightLaw.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Chisel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Air.Gust

/-!
# Splitting in any venue

Transfer from slot CRT to packet and through supported evaluation.
Compare `Chisel`, `Gust`, `VenueLaw`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits

variable {cat : Type*} [Category* cat] [Abelian cat]
variable {C : Context}

namespace Backdrop.Air

open Log

variable (D : Backdrop C) (Y : Primary) {p q r w : Packet} {S : Set ℝ}

private lemma through
    (b : Contact Y.height p q) (c : Contact Y.height p r)
    (a : Contact Y.height p w)
    (u : q.face = p.face) (v : r.face = p.face) (l : w.face = p.face)
    (hp : Here C p.face)
    (mem : C.halo (D.foot p.face) ⊆ S)
    (F : ∀ j, j ≤ Y.height → CutThrough
      (breeze D p D q j) (breeze D p D r j) (breeze D p D w j) (C.inBlockQ (D.foot p.face))) :
    CutThrough (D.go Y b) (D.go Y c) (D.go Y a) (C.inBlockQ S) := by
  have d := Dock.one D hp
  have e := d.smaller u.le
  have g := d.smaller v.le
  have h := d.smaller l.le
  choose! x y i k A B T using F
  rw [go, go, go, d.fly_eq e Y le_rfl b, d.fly_eq g Y le_rfl c, d.fly_eq h Y le_rfl a]
  refine ⟨d.castLink d Y x, h.castLink h Y y,
    Stem.widen mem (d.over d Y (fun j _ le => i j le)),
    Stem.widen mem (h.over h Y (fun j _ le => k j le)), ?_, ?_, ?_⟩
  · rw [d.pair_cast h h Y (d.breeze_over h Y le_rfl a), d.pair_cast d h Y (fun j _ le => i j le)]
    exact d.same h Y _ _ (fun j _ le => A j le)
  · rw [d.pair_cast d e Y (fun j _ le => i j le)]
    exact d.same e Y _ _ (fun j _ le => B j le)
  · rw [d.pair_cast d g Y (fun j _ le => i j le), ← d.zero g Y]
    exact d.same g Y _ _ (fun j _ le => T j le)

private lemma cell_through
    (A : Plate) (hp : Here C A.face) (mem : C.halo (D.foot A.face) ⊆ S)
    (a : Contact Y.height (.cell A) w) (l : w.face = A.face)
    (i) (hi : i ∈ A.face) (c) :
    CutThrough (D.act Y (A.le_left i c)) (D.act Y (A.le_right i c)) (D.go Y a)
      (C.inBlockQ S) :=
  through D Y (.act (A.le_left i c)) (.act (A.le_right i c)) a rfl rfl l hp mem
    fun j le => (Gravel.plate_through D j A hp i hi c).2 (a.weaken le).spanway l.symm

end Backdrop.Air

private lemma through {x y z w : cat} {l : x ⟶ y} {r : x ⟶ z} {f : x ⟶ w}
    {R : Type} [Ring R] {S : Subring R} {F : Log.RawOver S ⥤ cat} [F.Additive]
    {X Y Z W : Log.Raw R}
    {a : Tag F x X} {b : Tag F y Y} {c : Tag F z Z} {d : Tag F w W}
    {φ : X ⟶ Y} {ψ : X ⟶ Z} {i : X ⟶ W}
    (tl : a.Travels b l φ) (tr : a.Travels c r ψ) (tf : a.Travels d f i)
    (h : CutThrough φ ψ i S) :
    ∃ (p : x ⟶ x) (q : w ⟶ w), f ≫ q = p ≫ f ∧ p ≫ l = l ∧ p ≫ r = 0 := by
  obtain ⟨_, _, hp, hq, A, B, T⟩ := h
  have tp := a.runs a hp
  have tq := d.runs d hq
  exact ⟨_, _, (tf.comp tq).eq (tp.comp tf) A, (tp.comp tl).eq tl B, (tp.comp tr).eq_zero T⟩

namespace Venue
open P3.Stars Wide

variable {p : Site} {Y : Primary}
variable {D E : Backdrop C} {A : Set ℝ}
variable {X : Raw p.cfg cat} {y : p.Admits Y} (g : Venue D E A y X)
variable {s : p.cfg.Plays} {B : Plate} (e : Gen s B)

include g

public lemma epi_skim : Epi (X.sight.skim e) := by
  by_cases h : Has A s
  · obtain ⟨_, t, o⟩ := Backdrop.Air.section_of_face D Y
      (D.contactY y (Eye.Edge.skim e)) e.face.symm (g.halo h)
    exact (g.eye_edge (Eye.Edge.skim e) h).epi t o
  · exact ⟨fun _ _ _ => (g.out_step h).eq_of_src ..⟩

private lemma skim_cut : SightLaw.CutTest (X.sight.skim e) := by
  intro i hi c
  by_cases hb : ↑B.face ⊆ A
  · have hs : Has A s := fun _ m => hb (e.face.le m)
    have any (L R : Plate) (l : D.plate B ≤ L) (r : D.plate B ≤ R)
        (hl : L = (D.plate B).left i (D.cut i c))
        (hr : R = (D.plate B).right i (D.cut i c)) :
        CutThrough (D.act Y l) (D.act Y r) (D.go Y (D.contactY y (Eye.Edge.skim e)))
          (C.inBlockQ g.S) := by
      subst L R
      exact Backdrop.Air.cell_through D Y (D.plate B) (g.here hb) (g.halo hb)
        (D.contactY y (Eye.Edge.skim e)) e.face i hi _
    exact through (g.act (B.le_left i c) hb) (g.act (B.le_right i c) hb)
      (g.eye_edge (Eye.Edge.skim e) hs) (any _ _ _ _ (D.plate_left ..) (D.plate_right ..))
  · have z := g.out_cell hb
    exact ⟨0, 0, z.eq_of_src .., z.eq_of_src .., z.eq_of_src ..⟩

public lemma split {L : Plate} (a : B ≤ L) (l : B.face = L.face) :
    ∃ k, X.sight.skim e ≫ k = X.sight.act a ≫ g.sight.inset a l ≫ X.sight.skim e :=
  g.sight.cut_test_split _ (g.skim_cut e) a l

end Venue
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
