module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Desk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Ratio
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Transfer
import OAI.NumberTheory.Langlands.Quiet
import OAI.NumberTheory.Langlands.MapWire
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Weather cuts send integral graphs to graphs, giving through matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

section

variable {K C : Ac} [Abel C] [Measured C] (F : AF K C) {X Y : K}

private theorem stats (f : Mor (F X) (F Y)) :
    (len C).sb (F.graphSb f) = len C (F X) ∧
      (len C).sb ((F.map bip.fst).push (F.graphSb f)) = len C (F X) := by
  have e : (F.map bip.inl + f ≫ₐ F.map bip.inr) ≫ₐ F.map bip.fst = aid _ := by
    rw [Mor.add_seq, Mor.seq_assoc, ← F.map_seq, ← F.map_seq]
    simp
  rw [AF.graphSb_eq_range]
  refine ⟨(len C).rk_monic (split_monic e), ?_⟩
  rw [← Mor.range_seq, e]
  exact (len C).rk_aid _

private theorem graph_of_stats (p : Sb (F (bip X Y)))
    (a : (len C).sb p = len C (F X))
    (b : len C (F X) ≤ (len C).sb ((F.map bip.fst).push p)) :
    ∃ f : Mor (F X) (F Y), F.graphSb f = p := by
  have r : (len C).rk (p.incl ≫ₐ F.map bip.fst) = len C (F X) := by
    rw [Length.rk_incl_seq]
    exact le_antisymm ((len C).sb_le _) b
  have h := (len_faithful C).monic_of_rk (r.trans a.symm)
  obtain ⟨f, e⟩ := ((len_faithful C).epic_of_rk r).exists_desc (p.incl ≫ₐ F.map bip.snd)
    (by rw [Mor.monic_iff_ker.mp h]; exact bot_le)
  refine ⟨f, ((len_faithful C).sb_eq ?_ (a.trans (stats F f).1.symm)).symm⟩
  rw [← p.range_incl]
  exact Mor.range_le_iff.mpr fun x => by
    rw [AF.mem_graphSb, ← Mor.seq_apply, ← Mor.seq_apply]
    simpa using congrArg (fun u => Mor.act u x) e

end

namespace Play

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {G H : Stock K S} {t : Tie G H} {P : Desk t}
  {X Y Z : K}
  [Wires.ExtensionKit.{0,0}] {B : Cloud} {F : TFun K B.N}
  {w : Weather G H B F}

theorem rank (w : Weather G H B F) (X : K) : B.W.rank (F X) = G.rank X :=
  (B.R.port_rank zero_lt_one (F X)).symm.trans
    (Porthole.Spec.rank_eq (w.sp zero_lt_one) X).symm

variable [G.Sound] [H.Sound]

private theorem specialized (hw : w.Laws t) (f : P.arr X Y) (d : ℝ) :
    ∃ g : Mor (B.W.eval d (F X)) (B.W.eval d (F Y)),
      (F.toAF.seq (B.W.eval d)).graphSb g =
        w.cut d (G.F.graphSb (P.ink.map f)) := by
  refine graph_of_stats (F.toAF.seq (B.W.eval d)) (X := X) (Y := Y) _ ?_ ?_
  · rw [w.size, Stock.Sound.unit, div_one, (stats G.F _).1, G.len_eq, mul_comm,
      ← rank w, ← B.W.len_eval]
    rfl
  · change len B.C (B.W.eval d (F X)) ≤ _
    rw [B.W.len_eval, rank w]
    by_cases hd : 0 < d
    · have h := projection_bound hw (G.F.graphSb (P.ink.map f)) bip.fst hd
      rw [P.spec, (stats H.F _).2, H.len_eq, Desk.rank_eq t] at h
      rwa [max_eq_left hd.le]
    · rw [max_eq_right (not_lt.mp hd), zero_mul]
      exact (len B.C).sb_nonneg _

theorem exists_play (hw : w.Laws t) (f : P.arr X Y) :
    ∃ g : B.W.Mat (F X) (F Y),
      (∀ d, (F.toAF.seq (B.W.eval d)).graphSb (B.W.coeff g d) =
        w.cut d (G.F.graphSb (P.ink.map f))) ∧
      ∀ d : ℝ, 0 < d → d * (len H.C).rk (P.res.map f) ≤ B.W.crk d g := by
  choose g hg using specialized hw f
  have down : B.W.Compatible g := by
    intro d c le
    let t : AT (F.toAF.seq (B.W.eval d)) (F.toAF.seq (B.W.eval c)) :=
      ⟨fun X => B.W.down le (F X), fun f => B.W.down_nat le (F.map f)⟩
    apply t.natural_of_graph (X := X) (Y := Y)
    rw [hg, hg]
    exact (hw.down le _).le
  refine ⟨B.W.mkMat g down, hg, fun d hd => ?_⟩
  have h := projection_bound hw (G.F.graphSb (P.ink.map f)) bip.snd hd
  rw [P.spec, snd_graph, ← hg, snd_graph] at h
  exact h

end Play

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
