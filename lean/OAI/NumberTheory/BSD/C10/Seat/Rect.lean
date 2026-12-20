module

public import OAI.NumberTheory.BSD.C10.Seat.Ops
public import OAI.NumberTheory.BSD.C10.Seat.Reads
public import OAI.NumberTheory.BSD.C10.Seat.Slice
public import OAI.NumberTheory.BSD.C10.Reactor.Good
import OAI.NumberTheory.BSD.C09.Chart.WindowTensor
import OAI.NumberTheory.BSD.C10.Seat.Transfer
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.ShaFiniteness.Flags.Push
import Mathlib.Tactic.LinearCombination

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10.Carrier.Seat
open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj MeasureTheory

variable {L M : Stage} [L.Tensor] [M.Tensor] [M.Full] [M.TensorFlat] [M.TensorVol]
  {P : Carrier L M} {I J : Idx} {X Y : M.Obj} (S : P.Seat I X) (T : P.Seat J Y)

theorem pairFolio :
    (P.blk I J S.coeff T.coeff).PairFolio (X.rect Y)
      S.sub.pull T.sub.pull (S.tens T).sub.pull :=
  S.sub.pairFolio_along T.sub _

theorem tens_pull_bot :
    (S.tens T).sub.pull ⊥ = (P.blk I J S.coeff T.coeff).corner
      (S.sub.pull ⊥) (S.sub.pull ⊤) (T.sub.pull ⊥) (T.sub.pull ⊤) :=
  (S.pairFolio T).bot

theorem tens_pull_top :
    (S.tens T).sub.pull ⊤ = (P.blk I J S.coeff T.coeff).box (S.sub.pull ⊤) (T.sub.pull ⊤) :=
  (S.pairFolio T).top

theorem tens_pull_left (a) :
    (S.tens T).sub.pull ((X.rect Y).left a) = (P.blk I J S.coeff T.coeff).corner
      (S.sub.pull a) (S.sub.pull ⊤) (T.sub.pull ⊥) (T.sub.pull ⊤) :=
  (S.pairFolio T).left a

variable [Nonempty I] [Nonempty J] {S T} {π : P.Profile}

omit [M.TensorFlat] [M.TensorVol] in
private lemma centered_probe (s : S.Ready π) (x : QCol I) :
    ((π.D I S.coeff).probe x).d (S.sub.pull ⊤) - ((π.D I S.coeff).probe x).d (S.sub.pull ⊥) =
      X.vol * S.q.eval x := by
  rw [QDegree.d_probe, QDegree.d_probe, ← QHerm.eval_sub, s.centered, QHerm.eval_smul]

variable [L.Full] [P.Good]

theorem Ready.tens (s : S.Ready π) (t : T.Ready π) (pg : π.Vertical) :
    (S.tens T).Ready π where
  bot := by
    rw [(S.pairFolio T).bot]
    exact (pg.grid I J S.coeff T.coeff 0 0).reg_corner s.bot s.top t.bot t.top
  top := by
    rw [(S.pairFolio T).top]
    exact (pg.grid I J S.coeff T.coeff 0 0).reg_box s.top t.top
  centered := QHerm.ext_eval fun z => by
    obtain ⟨x, y, rfl⟩ : ∃ (x : QCol I) (y : QCol J), Matrix.fromRows x y = z :=
      ⟨_, _, Matrix.fromRows_toRows z⟩
    rw [(S.pairFolio T).bot, (S.pairFolio T).top, QHerm.eval_sub, ← QDegree.d_probe,
      ← QDegree.d_probe, QHerm.eval_smul, S.eval_tens_q, TensorVol.vol_tens]
    have h := (pg.grid I J S.coeff T.coeff x y).d_box_sub_corner (S.sub.pull_mono bot_le)
      (T.sub.pull_mono bot_le) s.bot s.top t.bot t.top
    rw [centered_probe s, centered_probe t, S.sub.len_pull, T.sub.len_pull, X.len_top, Y.len_top] at h
    exact h.trans (by ring)

private lemma spectrum_diamond {ι : Type} [Fintype ι] {A : Type*} [RankLat A]
    {D : QDegree ι A} {W : QCol ι → ℝ → Penalty A → ℝ}
    (b : BoxBase D W) {x : QCol ι} {u v lo hi}
    (hu : D.reg u) (hv : D.reg v) (inf_eq : u ⊓ v = lo) (sup_eq : u ⊔ v = hi)
    (h : (D.probe x).d u - (D.probe x).d lo = (D.probe x).d hi - (D.probe x).d v) :
    C10.spectrum W x lo u = C10.spectrum W x v hi := by
  subst lo
  subst hi
  obtain ⟨_, _, i, H, m⟩ := b.horizontal x
  have hlo := D.reg_inf hu hv
  have hhi := D.reg_sup hu hv
  rw [← m.lawBetween hlo inf_le_left hu, ← m.lawBetween hv le_sup_right hhi,
      m.embed.inf, m.embed.sup]
  apply H.lawBetween_diamond_eq (m.agree _ hu).1 (m.agree _ hv).1
  rw [← m.embed.inf, ← m.embed.sup, (m.agree _ hu).2, (m.agree _ hv).2,
    (m.agree _ hlo).2, (m.agree _ hhi).2]
  linear_combination h

variable {D : QDegree I X.Cut} {E : QDegree J Y.Cut}
    {F : QDegree (I.sum J) (X ⊗ₒ Y).Cut}
  {V : QCol I → ℝ → Penalty X.Cut → ℝ}
  {U : QCol J → ℝ → Penalty Y.Cut → ℝ}
  {Z : QCol (I.sum J) → ℝ → Penalty (X ⊗ₒ Y).Cut → ℝ}
  (s : S.Agrees π D V) (t : T.Agrees π E U) (c : (S.tens T).Agrees π F Z)
  (pg : π.Good) (x : QCol I) (y : QCol J)

include c
omit [L.Full] [P.Good] [M.TensorVol] [Nonempty I] in
private lemma crops_joint :
    ((π.D (I.sum J) (S.coeff ⊗ₒ T.coeff)).probe (Matrix.fromRows x y)).Crops
      (S.tens T).sub.pull (F.probe (Matrix.fromRows x y)) (-S.q.eval x + -T.q.eval y) := by
  rw [← neg_add, ← S.eval_tens_q]
  exact c.crops_probe _

include s t pg

lemma Agrees.grid :
    (X.rect Y).Grid (D.probe x) (E.probe y) (F.probe (Matrix.fromRows x y)) :=
  (pg.grid I J S.coeff T.coeff x y).crops (S.pairFolio T) (s.crops_probe _)
    (t.crops_probe _) (crops_joint c ..)

lemma Agrees.law_tens {a a' b b'}
    (ha : D.reg a) (haa : a ≤ a') (ha' : D.reg a')
    (hb : E.reg b) (hbb : b ≤ b') (hb' : E.reg b') :
    (S.tens T).law π (Matrix.fromRows x y)
        ((X.rect Y).corner a a' b b') ((X.rect Y).box a' b') =
      S.law π x a a' * T.law π y b b' := by
  have g := pg.grid I J S.coeff T.coeff x y
  have cc := crops_joint c x y
  have cg := s.grid t c pg x y
  have r := spectrum_diamond (pg.box ..)
    (g.reg_box ((s.reg _).mp ha') ((t.reg _).mp hb'))
    (cc.reg (cg.reg_corner ha ha' hb hb'))
    ((S.pairFolio T).diamond_inf haa hbb) ((S.pairFolio T).diamond_sup haa hbb)
    (g.crops_diamond (S.pairFolio T) (s.crops_probe _) (t.crops_probe _) cc haa hbb ha ha' hb hb')
  have h := r.symm.trans (pg.spectrum_block I J S.coeff T.coeff x y
    (S.sub.pull_mono haa) (T.sub.pull_mono hbb)
    ((s.reg _).mp ha) ((s.reg _).mp ha') ((t.reg _).mp hb) ((t.reg _).mp hb'))
  rw [law, law, law, S.eval_tens_q]
  refine (congrArg (fun μ : Law => μ.shift _) h).trans ?_
  rw [neg_add, Law.shift, Law.dirac_add, Law.shift, Law.shift]
  exact mul_mul_mul_comm ..

lemma Agrees.pressure_tens (z : ℝ) (p : Penalty X.Cut) (hp : ∀ u ∈ p, D.reg u) :
    Z (Matrix.fromRows x y) z (p.push (X.rect Y).left) =
      ∫ v, V x (z + v) p ∂(T.law π y ⊥ ⊤).μ := by
  have cg := s.grid t c pg x y
  have hc : ∀ u ∈ p.push (X.rect Y).left, F.reg u := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := (p.mem_push ..).mp hu
    exact cg.reg_left (hp v hv)
  have pu : (p.push (X.rect Y).left).push (S.tens T).sub.pull =
      (p.push S.sub.pull).push
        (fun u => (P.blk I J S.coeff T.coeff).corner u (S.sub.pull ⊤)
          (T.sub.pull ⊥) (T.sub.pull ⊤)) := by
    rw [Penalty.push_push, Penalty.push_push]
    exact p.push_congr fun u _ => (S.pairFolio T).left u
  have emb : MeasurableEmbedding (fun v : ℝ => v + -T.q.eval y) :=
    (MeasurableEquiv.addRight _).measurableEmbedding
  have hs : ∀ u ∈ p.push S.sub.pull, u ∈ Set.Icc (S.sub.pull ⊥) (S.sub.pull ⊤) := by
    intro u hu
    obtain ⟨v, _, rfl⟩ := (p.mem_push ..).mp hu
    exact ⟨S.sub.pull_mono bot_le, S.sub.pull_mono le_top⟩
  rw [c.pressure _ _ _ hc, W, S.eval_tens_q, pu, (S.pairFolio T).bot, (S.pairFolio T).top,
    law, Law.μ_shift, emb.integral_map]
  refine (pg.WOn_block I J S.coeff T.coeff x y (S.sub.pull_mono bot_le)
    (T.sub.pull_mono bot_le) s.bot s.top t.bot t.top _ _ (s.pushed hp) hs).trans ?_
  unfold Profile.spectrum
  congr 1
  funext v
  rw [s.pressure _ _ _ hp, W,
    show z + (v + -T.q.eval y) - S.q.eval x = z - (S.q.eval x + T.q.eval y) + v by ring]

end OAI.NumberTheory.BSD.C10.Carrier.Seat
