module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.FormPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceMove
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatLattice

/-!
# Transporting local lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}


variable {v : ∀ i, (R i).Place} {w : S.Place} (br : PlaceBridge p v w)

include br in
theorem PlaceBridge.path (a : ℝ) :
    p.unit.FormPair (fun i => (v i).path a) (w.path a) :=
  ⟨br.line a, br.unit a⟩

include br in
theorem Bridge.FormPair.shift {q : Bridge p A B}
    {X : ∀ i, Form (A i).gen} {Y : Form B.gen} (h : q.FormPair X Y) (a : ℝ) :
    q.FormPair (fun i => (X i).shift (v i) a) (Y.shift w a) :=
  ((br.path a).tensor h).reframe q.GenMor_tLUnit

namespace PlaceBridge

/-- Pairing of lattices. Usually applied with bounded families. -/
def LatPair (_br : PlaceBridge p v w) (q : Bridge p A B)
    (x : ∀ i, (v i).Lat (A i)) (y : w.Lat B) : Prop :=
  q.FormPair (fun i => (x i).form) y.form

theorem zero (q : Bridge p A B) : br.LatPair q (fun _ => 0) 0 :=
  q.formPair

theorem scalarLat (q : Bridge p A B) (a) :
    br.LatPair q (fun i => (v i).scalarLat (A i) a) (w.scalarLat B a) :=
  q.formPair.shift br a


namespace LatPair

variable {br} {q : Bridge p A B} {x x' : ∀ i, (v i).Lat (A i)} {y y' : w.Lat B}

theorem formPair (h : br.LatPair q x y) : q.FormPair (fun i => (x i).form) y.form := h

theorem mono (h : br.LatPair q x y) (k : br.LatPair q x' y')
    (hi : ∀ᶠ i in U.f, x i ≤ x' i) : y ≤ y' :=
  h.formPair.mono k.formPair hi

theorem unique (h : br.LatPair q x y) (k : br.LatPair q x y') : y = y' :=
  Place.Lat.form_injective (h.formPair.unique k.formPair)

theorem tendsto_rk (h : br.LatPair q x y) :
    Tendsto (fun i => Ranked.rk (x i)) U.f (𝓝 (Ranked.rk y)) :=
  (h.formPair.tendsto_deg.sub q.tendsto_deg).div br.weight w.weight_pos.ne'

theorem move (h : br.LatPair q x y) (a) :
    br.LatPair q (fun i => (x i).move a) (y.move a) :=
  h.formPair.shift br a

theorem tensor {C : ∀ i, (R i).Bundle} {D : S.Bundle} {r : Bridge p C D}
    {x' : ∀ i, (v i).Lat (C i)} {y' : w.Lat D}
    (h : br.LatPair q x y) (k : br.LatPair r x' y') :
    br.LatPair (q.tensor r) (fun i => (x i).tensor (x' i)) (y.tensor y') :=
  h.formPair.tensor k.formPair

end LatPair


theorem exists_latPair (q : Bridge p A B) (x : ∀ i, (v i).Lat (A i)) {a b}
    (lo : ∀ᶠ i in U.f, (v i).scalarLat (A i) a ≤ x i)
    (hi : ∀ᶠ i in U.f, x i ≤ (v i).scalarLat (A i) b) :
    ∃ y, br.LatPair q x y := by
  have l := (br.scalarLat q a).formPair
  have r := (br.scalarLat q b).formPair
  obtain ⟨W,h⟩ := l.between r (fun i => (x i).form) lo hi
  exact ⟨⟨W,a,b,l.mono h lo,h.mono r hi⟩,h⟩


variable [GoodModelAPI]

omit [GoodModelAPI] in
private theorem integral_range (w : S.Place) (B D : S.Bundle) (f : Mor D.obj B.obj)
    (a b) (X : Sb (w.reduce a b B.obj)) :
    (w.scalarLat D b).form.Integral (w.grow a b B X).form (D.map B f) ↔
      ((w.reduce a b).map f).range ≤ X := by
  simpa using w.integral_grow_iff a b D B f ⊤ X

/-- Paired lattice via any window representation. -/
theorem grow (q : Bridge p A B) (a b) (X : ∀ i, Sb ((v i).reduce a b (A i).obj)) :
    br.LatPair q (fun i => (v i).grow a b (A i) (X i))
      (w.grow a b B (br.win q a b X)) := by
  let x := fun i => (v i).grow a b (A i) (X i)
  have lo : ∀ᶠ i in U.f, (v i).scalarLat (A i) (min a b) ≤ x i :=
    .of_forall fun i => (v i).grow_lower _ _ _ _
  have hi : ∀ᶠ i in U.f, x i ≤ (v i).scalarLat (A i) b :=
    .of_forall fun i => (v i).grow_upper _ _ _ _
  obtain ⟨y,h⟩ := br.exists_latPair q x lo hi
  obtain ⟨Y,hy⟩ := (w.growEquiv a b B).surjective
    ⟨y,(br.scalarLat q _).mono h lo,h.mono (br.scalarLat q _) hi⟩
  replace hy : w.grow a b B Y = y := congrArg Subtype.val hy
  subst y

  have le : br.win q a b X ≤ Y := by
    obtain ⟨C,u,f,rfl⟩ := br.exists_range q a b X
    rw [br.win_reduce_range _ _ _ (p.bridge u), ← integral_range]
    apply ((p.bridge u).GenMor_mor q f).through_forms (br.scalarLat _ b).formPair h.formPair
    exact .of_forall fun i => (integral_range ..).mpr le_rfl
  have t : Tendsto (fun i => Ranked.rk (x i)) U.f (𝓝 (Ranked.rk (w.grow a b B (br.win q a b X)))) := by
    simp only [x, Place.rank_grow]
    exact (q.tendsto_rank.mul_const _).add (br.tendsto_len_win q X)
  have e := eq_of_le_of_rk_ge ((w.grow_le_grow a b B ..).mpr le)
    (tendsto_nhds_unique h.tendsto_rk t).le
  rw [e]
  exact h


end PlaceBridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
