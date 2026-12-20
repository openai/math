module
public import OAI.NumberTheory.EllipticRank.Gate.Lesson.Triangle
public import OAI.NumberTheory.EllipticRank.Gate.Hinge.Turn
public import OAI.NumberTheory.EllipticRank.Gate.Move.Free
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Part

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

lemma launch (s : Spirit (t.space r)) {D}
    (x : (t.clean r D).Track a) (g : t.Motor r) (m : g.root ∉ D)
    (small : a.vol ≤ t.I.H^2) :
    x.H ≤ H₀ (D ∪ {g.root}) (t.pass g a x.sig) + 2*(a.vol/t.N) := by
  apply (pass_high g s small x.tune (good_roots ..) x.live m).trans
  unfold H₀
  have d : Disjoint D {g.root} := by simpa
  have w := g.add_good (good_roots D 0) m 0
  have y := pass_live g x.tune (x.live.enlarge_left {g.root} _) (.le Test.snd_le)
  rw [start_enlarge] at w y ⊢
  have eq : rootsTest (D ∪ {g.root}) 0 = _ :=
    (rootsTest_union d 0).trans (congrArg _ (rootsTest_singleton _ _))
  exact add_le_add
    (H_congr w (good_roots ..) y
      (.le (by rw [eq]; exact add_le_add le_rfl (g.from_root _)))
      (.le (by rw [eq]; exact add_le_add le_rfl (g.to_root _)))).le le_rfl

namespace Pile
open Flow (Deck)

lemma display_sum (p : Pile t r a) (x y : p.Seat) (n : x.root ≠ y.root) :
    Display ({x.root} ∪ {y.root}) (x.note + y.note) (p.pile + p.pile) := by
  exact (x.display.pair y.display (by simpa)).push (fun z => z.1+z.2)

/-- Strict absorption gives coarser ordinary low doubling via
translator transfer and triangle. -/
lemma Steady.flat {p : Pile t r a} (h : p.Steady (t.I.dust^8))
    (s : Spirit (t.space r)) (small : a.vol ≤ t.I.H^2) :
    p.Flat := by
  let x : p.Seat := ⟨0⟩
  obtain ⟨y,d⟩ := Seat.fresh p {x.root}
  have xy : x.root ≠ y.root := Ne.symm (by simpa using d)
  let D : Finset _ := {x.root} ∪ {y.root}
  obtain ⟨g,m⟩ := LEX.Env.Seat.exists_fresh (t.refinery r) D
  let B := D ∪ {g.root}
  obtain ⟨z,n⟩ := Seat.fresh p B
  have xD : x.root ∈ D := by simp [D]
  have yD : y.root ∈ D := by simp [D]
  have xB : x.root ∈ B := Finset.subset_union_left xD
  have yB : y.root ∈ B := Finset.subset_union_left yD
  have gB : g.root ∈ B := by simp [B]
  let G := gears g gB
  let X := x.sing xB
  let Y := y.sing yB
  have t0 := z.over.triangle (by simpa) (G.go X).live (G.go Y).live
  let C := {z.root} ∪ B
  have inc : B ⊆ C := Finset.subset_union_right
  have k : z.root ∈ C := by simp [C]
  have x0 := h.rate x z g (inc xB) k (inc gB) (ne_of_mem_of_not_mem xB n)
    (ne_of_mem_of_not_mem xD m) (ne_of_mem_of_not_mem gB n).symm true
  have y0 := h.rate y z g (inc yB) k (inc gB) (ne_of_mem_of_not_mem yB n)
    (ne_of_mem_of_not_mem yD m) (ne_of_mem_of_not_mem gB n).symm false
  have a0 : (G.go (X+Y)).H ≤ p.e + 2*t.I.dust^8 := by
    apply (Track.change_le (G.go_add X Y)).trans
    rw [z.H] at t0
    apply (t0.trans (sub_le_sub (add_le_add x0 y0) le_rfl)).trans
    change (_+_)-p.e ≤ _
    exact le_of_eq (by ring)
  have a1 := launch s (x.sing xD + y.sing yD) g m small
  change H₀ D (x.note+y.note) ≤ (G.go (X+Y)).H + _ at a1
  rw [(p.display_sum x y xy).price] at a1
  rw [Flat,Deck.defect,sub_div, ← p.e_eq]
  have b : 2*t.I.dust^8 + 2*(a.vol/t.N) ≤ t.I.dust^4 + a.vol/t.I.G^100 := by
    exact add_le_add (by gpay t) (by gpay t [a.vol_nonneg])
  linarith only [a0,a1,b]
