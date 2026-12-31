module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Rel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Play

/-!
# A performance exists for every weather
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {G H : Stock K S} {t : Tie G H} {P : Desk t}
  {X Y Z : K}
  [Wires.ExtensionKit.{0,0}] {B : Cloud} {F : TFun K B.N}
  {w : Weather G H B F}

omit [Wires.ExtensionKit] in
private theorem ext_positive {f g : B.W.Mat (F X) (F Y)}
    (h : ∀ d : ℝ, 0 < d → B.W.coeff f d = B.W.coeff g d) : f = g := by
  apply B.W.coeff_ext
  intro d
  rcases lt_or_ge 0 d with hd|hd
  · exact h d hd
  · exact Eq.trans (Wires.delay_nonpos hd) (Eq.symm (Wires.delay_nonpos hd))

private theorem pulled_wr {d} (hd : 0 < d) (f : B.W.Mat (F X) (F Y)) (Z : K) :
    ((B.R.port hd).pull F).active.wr (B.W.coeff f d) Z =
      B.W.coeff (B.W.wire.map (F.mul X Z).inv ≫ₐ
        B.R.active.wr f (F Z) ≫ₐ B.W.wire.map (F.mul Y Z).hom) d := by
  have h := (B.R.port hd).pull_wr F (B.W.coeff f d) Z
  have e : (B.R.port hd).active.wr (B.W.coeff f d) (F Z) =
      (B.R.activeAt d).wr (B.W.coeff f d) (F Z) :=
    B.R.tpp_wr ..
  rw [e] at h
  rw [Wires.coeff_seq, Wires.coeff_seq, Wires.coeff_wire, Wires.coeff_wire,
    B.R.coeff_wr, h, ← Mor.seq_assoc, ← AF.map_seq, IsoA.inv_hom, AF.map_aid, Mor.aid_seq]

theorem exists_performance [G.Sound] [H.Sound] (P : Desk t) (hw : w.Laws t)
    (cl : ∀ {d} (hd : 0 < d), Closed (w.sp hd)) :
    Nonempty (Performance P w) := by
  choose play graph seed using fun {X Y} (f : P.arr X Y) => Play.exists_play hw f
  have rel {X Y} (f : P.arr X Y) {d} (hd : 0 < d) :
      Rel (w.sp hd) (P.ink.map f) (B.W.coeff (play f) d) :=
    ((graph f d).trans (w.cut_eq hd _)).symm
  refine ⟨{
    play := play
    graph := graph
    seed := seed
    mass := Play.rank w
    map := ?_
    seq := ?_
    add := ?_
    wr := ?_
  }⟩
  · intro X Y f
    refine ext_positive fun d hd => (rel _ hd).unique ?_
    rw [P.ink.map_map, Wires.coeff_wire]
    exact (cl hd).map f
  · intro X Y Z f g
    refine ext_positive fun d hd => (rel _ hd).unique ?_
    rw [P.ink.map_seq, Wires.coeff_seq]
    exact (cl hd).seq (rel f hd) (rel g hd)
  · intro X Y f g
    refine ext_positive fun d hd => (rel _ hd).unique ?_
    rw [P.ink.map_add, Wires.coeff_add]
    exact (cl hd).add (rel f hd) (rel g hd)
  · intro X Y f Z
    refine ext_positive fun d hd => (rel _ hd).unique ?_
    rw [P.wr, ← pulled_wr hd]
    exact (cl hd).wr Z (rel f hd)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
