module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shield
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Console

/-! Common stage and one active entry. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith FundamentalCurve.Toric Shutter
open scoped Ac

variable {B : Base} [Venue B] {G : Type} [Finite G] {s : Spin}

structure Program (s : Spin) (B : Base) [Venue B] (G : Type) [Finite G] where
  H : HB B.R s.A
  S : SectorRay B G
  cen : Fin s.d → ℚ
  D : Drum B.R s
  lo : ℝ
  hi : ℝ
  ok : s.OK
  good : D.Good H
  pos : 0 < lo
  span : lo ≤ hi

scoped instance : Fintype s.posn := Fintype.ofFinite _

variable (P : Program s B G)

namespace Program

abbrev Z := s.shelf P.H P.S fun j => P.cen j
abbrev N := P.D.watch
abbrev W := P.D.word
abbrev R := P.D.pair
abbrev U := P.Z.tensor P.R
abbrev θ := rk P.D.x

include P
lemma up : 0 < s.u := zero_lt_two.trans_le P.ok.u

lemma time : 0 < s.T := pow_pos P.up _

lemma word : Alive P.W := ⟨P.good.word, P.good.word_one.symm ▸ zero_lt_one⟩
lemma watch : Alive P.N := ⟨P.good.watch, P.good.watch_one.symm ▸ zero_lt_one⟩

def act (a : s.posn) : Adaptor P.R P.R where
  hom := P.D.act a
  inv := P.D.act a⁻¹
  hom_inv := by rw [P.good.acts,mul_inv_cancel,P.good.act_one]; rfl
  inv_hom := by rw [P.good.acts,inv_mul_cancel,P.good.act_one]; rfl
  integral := P.good.acts_integral _
  integral_inv := P.good.acts_integral _

end Program

variable {L : ℝ} {t : Cable B L} {ι : Type} [Fintype ι] {k : Keys t ι}

/-- Settings common to all comparison shots. -/
structure Show (P : Program s B G) (k : Keys t ι) where
  z : Alive P.Z
  face : Facets P.Z.gen s.posn
  stamp a : face.part a = s.stamp P.H a
  painted : Painted face t.p
  desk : Console k (sameRow (d:=s.d) (k:=s.k))
  ceiling : ℝ
  pad : ℝ
  nn : 0 ≤ pad
  bound i : desk.R*P.hi + |desk.base i| ≤ ceiling
  ample : ceiling + 2*(desk.R*P.hi)*s.u^11 ≤ pad

/-- One active entry, with surrounding. -/
structure Scene (P : Program s B G) where
  c : ℝ
  lo : P.lo ≤ c
  hi : c ≤ P.hi
  E : B.R.Bundle
  e : Alive E
  F : s.posn → Score E.Cut
  allowed : Allowed sameRow E F
  range a : (F a).InRange (-P.hi) P.hi

variable {P} (r : Show P k) (v : Scene P)

lemma Scene.pos : 0 < v.c := P.pos.trans_le v.lo

abbrev Scene.X := v.E.tensor P.U

namespace Show

abbrev C := r.desk.R*v.c

lemma pos : 0 < r.C v := mul_pos r.desk.pos v.pos

def paint (a : s.posn) := etch P.Z P.R r.face (fun z => P.D.K (z/a))

lemma marked : r.paint 1 = P.D.marked P.H := by
  simp [paint,etch,r.stamp,Drum.marked]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Show
