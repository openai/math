module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Decision
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Quality
import OAI.NumberTheory.BSD.RADCOM.C08.Split.SlotRank

/-!
# Transferring readout quality
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Split Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
variable [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C]

variable {K L : Type} [MetricSpace K] [Group K] [Fintype L]
  {g : Grid K} {t : Tune g L}

variable {M : Contest C t} {I : Type} [LinearOrder I] {G : Web I t.d}
  {W : Arena M.input G} {η : ℝ} {S : Solution W η}

namespace Template
open Wing Tile Chart Word

variable (T : Template M S) (P : Stock S)

def cap (j : g.Tuple) :=
  (Slot.ampTest M.X T.spectator T.H).op (∑ b ∈ g.ball M.k j, M.p b)

lemma plays_cap (a : Layout) (j) :
    (T.triple P a).Plays (T.cap j) (P.cap a j) := by
  have ne := P.pin_inj.ne (show here a.v ≠ here a.u from fun h => a.ne (Wing.here.inj h))
  have d := T.layout_sep P a
  have e := T.node_adj P a.v a.c
  have f := T.node_adj P a.u a.c
  unfold node at d e f
  unfold triple node cap
  refine plays_ampTest (by wt) (by wt) d (by wt) ?_
  unfold Stock.cap
  exact plays_sum fun i _ => Contest.point_pair ne _

def ratio := ((pairHost T.V T.H).rk / (T.V*T.V*T.H).rk) / (T.pair P).word.ob.rk

lemma Vpos : 0 < T.V.rk := by rw [V, rk_mul, T.rankSpectator, mul_one]; exact M.pos

lemma triple_pos : 0 < (T.V*T.V*T.H).rk := by
  rw [rk_mul,rk_mul,T.rankAux,mul_one]
  exact mul_pos T.Vpos T.Vpos

lemma ratio_pos : 0 < T.ratio P := by
  refine div_pos (div_pos ?_ T.triple_pos) (T.pair P).word.pos
  rw [pairHost, rk_mul, rk_mul T.V T.V, rk_mul T.V (T.H*T.H), rk_mul T.H T.H, T.rankAux, one_mul, mul_one]
  exact mul_pos (mul_pos T.Vpos T.Vpos) T.Vpos

lemma rank_first {f z} (h : (T.triple P l₁).Plays f z) :
    out z P.U = len f.arr * T.ratio P := by
  rw [← T.pair_cut P, (first h).rank, Slot.len_op, ratio, mul_div_assoc]

lemma mass_ratio : mass P.U = (T.V*T.V*T.H).rk * T.ratio P := by
  rw [← T.pair_cut P, Chart.mass_cut, ratio, ← mul_div_assoc, mul_div_cancel₀ _ T.triple_pos.ne']

def value (j : g.Tuple) :=
  len ((T.test - ↑(g.code j)).arr.ker ⊓ (T.cap j).arr.im)

lemma value_score (j) : P.score l₁ j = T.value j * T.ratio P := by
  have p := T.plays_cap P l₁ j
  have q := ((T.plays_test P l₁).sub (plays_natCast _ (g.code j))).mul p
  rw [Stock.score, T.rank_first _ p, T.rank_first _ q, ← sub_mul,
    nullity_end, sub_sub_cancel, inf_comm, value]

include P in
theorem reads [Bi K] [Nonempty L] :
    Reads g.ε M.X M.p M.k g.code g.value T.spectator T.H T.test := by
  have h := P.quality l₁
  simp only [T.mass_ratio P, T.value_score P, ← Finset.sum_mul, ← mul_assoc (1-g.ε),
    mul_le_mul_iff_of_pos_right (T.ratio_pos P)] at h
  exact h

end Template
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
