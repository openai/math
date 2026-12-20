module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grade.Row
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grading
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-!
# Setup: grading a sharp packet system

All systems of the grading diagram. At each valid matrix width we
have an exact row. Here we handle the consequences of projective
naturality: generic cuts grade, regularity, preservation laws. We
leave fan geometry for other files.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grading
open Sheet Ob Arr Cut

/-- Input data and hypotheses for grading. -/
structure Setup (W : Coh) [W.Coords] (P : GoodSet) [W.RRegular P] (E : Curve) (s : Finset ℕ) where
  L : PacketRF W P E
  M : PacketRF W P E
  R : PacketRF W P E
  πL : Projections W E
  πM : Projections W E
  πR : Projections W E
  i : HMat ℕ → (W.R P).Arr
  p : HMat ℕ → (W.R P).Arr
  cL : ℝ
  cR : ℝ
  hi : πL.Hom L s πM M i
  hp : πM.Hom M s πR R p
  seq : ∀ A, (WallDom.rat s).Valid A → ShortExact (i A) (p A)
  left : Rough L πL s cL
  right : Rough R πR s cR
  sharp : Sharp M πM s (cL + cR)

namespace Setup
variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve} {s : Finset ℕ}
  (D : Setup W P E s) {A : HMat ℕ} {v : QRow ℕ}

/-- Row at a valid matrix. -/
def row (h : (WallDom.rat s).Valid A) : Row (W.R P) :=
  ⟨D.L.X A, D.M.X A, D.R.X A, D.i A, D.p A, D.hi.wall.on h, D.hp.wall.on h, D.seq A h⟩

/-- Row evaluated at a slot bundle. -/
def slot (h : (WallDom.rat s).Valid A) (B : Box) (w : ℝ) : Row W.C :=
  (D.row h).map (W.vertex P (.slot B w))

/-- Row evaluated at a generic slot. -/
def gen (h : (WallDom.rat s).Valid A) (B : Box) (w : ℝ) : Row W.G :=
  (D.slot h B w).map W.η

section Cuts
variable (h : (WallDom.rat s).Valid A) (hv : PacketRow s v)
  (B : Box) (w : ℝ) (g : E.dyadic) (b : ℝ)
include h hv

theorem vert_proj : (D.gen h B w).Vert (D.gen h B w)
    (D.πL A B w v g b) (D.πM A B w v g b) (D.πR A B w v g b) :=
  ⟨D.left.typed.on h hv B w g b,
    (D.sharp.correct.proj h hv B w g b).toOn,
    D.right.typed.on h hv B w g b,
    D.hi.comm h hv B w g b, D.hp.comm h hv B w g b⟩

theorem proj :
    (D.πL A B w v g b).ProjOn (D.L.gS A B w) (D.L.cut A B w v g b) ∧
    (D.πR A B w v g b).ProjOn (D.R.gS A B w) (D.R.cut A B w v g b) := by
  have e := (D.vert_proj h hv B w g b).proj (D.sharp.correct.proj h hv B w g b).toProj
  exact ⟨⟨e.1, D.left.typed.im h hv B w g b⟩, ⟨e.2, D.right.typed.im h hv B w g b⟩⟩

theorem gr : (D.gen h B w).Gr
    (D.L.cut A B w v g b) (D.M.cut A B w v g b) (D.R.cut A B w v g b) := by
  have p := D.sharp.correct.proj h hv B w g b
  rw [← p.im, ← D.left.typed.im h hv, ← D.right.typed.im h hv]
  exact (D.vert_proj h hv B w g b).gr_im p.toProj

theorem ker :
    (D.πL A B w v g b).ker = D.L.cut A B w v (other g) (A.span s v - b) ∧
    (D.πR A B w v g b).ker = D.R.cut A B w v (other g) (A.span s v - b) :=
  ((D.vert_proj h hv B w g b).gr_ker (D.sharp.correct.proj h hv B w g b).toProj).uniq
    (D.gr h hv B w _ _) (D.sharp.correct.ker h hv B w g b)

theorem lle : D.L.cut A B w v g b ≤ (D.L.gS A B w).full :=
  (D.gr h hv B w g b).lle

theorem rle : D.R.cut A B w v g b ≤ (D.R.gS A B w).full :=
  (D.gr h hv B w g b).rle

end Cuts

theorem correctL : D.πL.Correct D.L s :=
  ⟨fun h hv B w g b => (D.proj h hv B w g b).1, fun h hv B w g b => (D.ker h hv B w g b).1⟩

theorem correctR : D.πR.Correct D.R s :=
  ⟨fun h hv B w g b => (D.proj h hv B w g b).2, fun h hv B w g b => (D.ker h hv B w g b).2⟩

theorem bundle (q : PacketRF W P E) (A : HMat ℕ) (B : Box) (w : ℝ) :
    W.Bundle (q.S A B w) :=
  W.bundle_vertex (.slot B w) (q.X A)

theorem regL (h : (WallDom.rat s).Valid A) (hv : PacketRow s v) :
    (D.L.rf A).RFPacketRat (D.L.packet A v) := by
  intro B w g b hb
  change W.Reg (D.L.S A B w) (D.L.cut A B w v g b)
  rw [← (D.gr h hv B w g b).left]
  exact (D.sharp.basic.reg h hv B w g hb).comap (bundle D.L A B w) (D.slot h B w).ion

theorem regR (h : (WallDom.rat s).Valid A) (hv : PacketRow s v) :
    (D.R.rf A).RFPacketRat (D.R.packet A v) := by
  intro B w g b hb
  change W.Reg (D.R.S A B w) (D.R.cut A B w v g b)
  rw [← (D.gr h hv B w g b).right]
  exact (D.sharp.basic.reg h hv B w g hb).map (bundle D.R A B w) (D.slot h B w).pon

section Walls
variable {p : Wall ℤ}
  (h : (WallDom.rat s).Valid A)
  (hp : (WallDom.rat s).Step p)

theorem vert_d :
    (D.row h).Vert (D.row ((WallDom.rat_closed s).step h hp))
      (D.L.d p A) (D.M.d p A) (D.R.d p A) :=
  ⟨D.left.wall.on h hp, D.sharp.basic.wall.laws.on h hp, D.right.wall.on h hp,
    D.hi.wall.comm h hp, D.hp.wall.comm h hp⟩

theorem row_congr {A' : HMat ℕ} (h' : (WallDom.rat s).Valid A')
    (e : A = A') : D.row h = D.row h' := by
  subst A'
  rfl

theorem vert_into :
    (D.row ((WallDom.rat_closed s).back h hp)).Vert (D.row h)
      (D.L.into p A) (D.M.into p A) (D.R.into p A) := by
  have v := D.vert_d ((WallDom.rat_closed s).back h hp) hp
  rw [D.row_congr _ h (sub_add_cancel A p.wt)] at v
  exact v

include h hp in
theorem map_wall (hv : PacketRow s v) (B : Box) (w : ℝ) (g : E.dyadic) (b : ℝ) :
    ((W.gv P (.slot B w)).arr (D.L.d p A)).map (D.L.cut A B w v g b) ≤
      D.L.cut (A + p.wt) B w v g b ∧
    ((W.gv P (.slot B w)).arr (D.R.d p A)).map (D.R.cut A B w v g b) ≤
      D.R.cut (A + p.wt) B w v g b :=
  ((D.vert_d h hp).map (W.gv P (.slot B w))).map_le (D.gr h hv B w g b)
    (D.gr ((WallDom.rat_closed s).step h hp) hv B w g b)
    (D.sharp.basic.map_wall h hp hv B w g b)

end Walls

theorem rf_valid (q : PacketRF W P E) (A : HMat ℕ) : (q.rf A).Valid :=
  (W.rack P).valid (q.X A)

section Slots
variable (h : (WallDom.rat s).Valid A)

include h

theorem ihom :
    (D.L.rf A).IsHom (D.M.rf A) ((W.rack P).raw (D.i A)) :=
  (W.rack P).isHom_raw_of_on (D.hi.wall.on h)

theorem phom :
    (D.M.rf A).IsHom (D.R.rf A) ((W.rack P).raw (D.p A)) :=
  (W.rack P).isHom_raw_of_on (D.hp.wall.on h)

theorem vert_rad (B : Box) (p : Nat.Primes) (u w : ℝ) :
    (D.slot h B u).Vert (D.slot h B w)
      (((D.L.rf A).slot B).rad p u w)
      (((D.M.rf A).slot B).rad p u w)
      (((D.R.rf A).slot B).rad p u w) :=
  ⟨((rf_valid D.L A).slot B).rad p u w, ((rf_valid D.M A).slot B).rad p u w,
    ((rf_valid D.R A).slot B).rad p u w,
    ((D.ihom h).slot B).rad p u w, ((D.phom h).slot B).rad p u w⟩

theorem vert_res (B C : Box) (w : ℝ) :
    (D.slot h B w).Vert (D.slot h C w)
      ((D.L.rf A).res B C w)
      ((D.M.rf A).res B C w)
      ((D.R.rf A).res B C w) :=
  ⟨(rf_valid D.L A).res B C w, (rf_valid D.M A).res B C w, (rf_valid D.R A).res B C w,
    (D.ihom h).res B C w, (D.phom h).res B C w⟩

theorem map_rad (pd : A.PosDefOn s) (hv : PacketRow s v)
    (B : Box) (p : Nat.Primes) (u w : ℝ) (g : E.dyadic) (b : ℝ) :
    (W.η.arr (((D.L.rf A).slot B).rad p u w)).map (D.L.cut A B u v g b) ≤
      D.L.cut A B w v g b ∧
    (W.η.arr (((D.R.rf A).slot B).rad p u w)).map (D.R.cut A B u v g b) ≤
      D.R.cut A B w v g b :=
  ((D.vert_rad h B p u w).map W.η).map_le (D.gr h hv B u g b) (D.gr h hv B w g b)
    ((D.sharp.basic.packet h pd hv).map_rad B p u w g b)

theorem map_res (pd : A.PosDefOn s) (hv : PacketRow s v)
    (B C : Box) (w : ℝ) (g : E.dyadic) (b : ℝ) :
    (W.η.arr ((D.L.rf A).res B C w)).map (D.L.cut A B w v g b) ≤
      D.L.cut A C w v g b ∧
    (W.η.arr ((D.R.rf A).res B C w)).map (D.R.cut A B w v g b) ≤
      D.R.cut A C w v g b :=
  ((D.vert_res h B C w).map W.η).map_le (D.gr h hv B w g b) (D.gr h hv C w g b)
    ((D.sharp.basic.packet h pd hv).map_res B C w g b)

end Slots
end Setup
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grading
