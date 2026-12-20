module

public import OAI.NumberTheory.BSD.C10.Seat.Reads
public import OAI.NumberTheory.BSD.Prob.Crop.Basic
import OAI.NumberTheory.BSD.Prob.Crop.Subquot
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
public import OAI.NumberTheory.BSD.C11.B.QOps

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10.Carrier.Seat

open ShaFiniteness ShaFiniteness.Stage
open HeckeWeil.AR (len)

variable {L M : Stage} [L.Tensor] [M.Tensor] {P : Carrier L M}
variable [M.Full] {I : Idx} [Nonempty I] {X : M.Obj}

open Classical in
def D (S : P.Seat I X) (π : P.Profile) : QDegree I X.Cut :=
  if h : S.Ready π then
    ((π.D I S.coeff).restrict S.sub.pull h.bot h.top S.sub.pull_inf S.sub.pull_sup).shift (-S.q)
  else 0

namespace Ready

variable {S : P.Seat I X} {π : P.Profile}

lemma D_def (h : S.Ready π) :
    S.D π = ((π.D I S.coeff).restrict S.sub.pull
      h.bot h.top S.sub.pull_inf S.sub.pull_sup).shift (-S.q) := dite_eq_left h

lemma reg (h : S.Ready π) (u) :
    (S.D π).reg u ↔ (π.D I S.coeff).reg (S.sub.pull u) := by
  rw [h.D_def]
  rfl

lemma d (h : S.Ready π) {u} (hu : (S.D π).reg u) :
    (S.D π).d u = (π.D I S.coeff).d (S.sub.pull u) -
      (π.D I S.coeff).d (S.sub.pull ⊥) - len u • S.q := by
  have hu' := (h.reg _).mp hu
  rw [h.D_def, QDegree.d_shift, QDegree.d_restrict _ hu', smul_neg, ← sub_eq_add_neg]
  exact hu'

lemma top_zero (h : S.Ready π) : (S.D π).d ⊤ = 0 := by
  rw [h.d (S.D π).reg_top, h.centered, X.len_top, sub_self]

lemma closed (h : S.Ready π) (hc : (π.D I S.coeff).Closed) : (S.D π).Closed := by
  rw [h.D_def]
  exact (hc.restrict S.sub.continuous_pull).shift _

lemma agrees (h : S.Ready π) : S.Agrees π (S.D π) (S.W π) where
  toReady := h
  reg := h.reg
  d := h.d
  pressure _ _ _ _ := rfl

end Ready

namespace Agrees

open scoped RealInnerProductSpace
open HeckeWeil.AR

variable {S : P.Seat I X} {π : P.Profile}
  {D : QDegree I X.Cut} {V : QCol I → ℝ → Penalty X.Cut → ℝ}
  (k : S.Agrees π D V)
include k

lemma eq_D : D = S.D π := by
  have r := k.toReady
  have h u := (k.reg u).trans (r.reg u).symm
  exact D.ext _ h fun u hu => by rw [k.d hu, r.d ((h u).mp hu)]

lemma crops_scalar (Y : QHerm I) (hY : 0 ≤ Y) :
    ((π.D I S.coeff).scalar Y hY).Crops S.sub.pull (D.scalar Y hY) (-⟪S.q, Y⟫) where
  toFolio := S.sub.pull_folio
  reg_iff := (k.reg _).symm
  d_eq hu := by
    rw [QDegree.d_scalar, k.d hu, inner_sub_left, inner_sub_left, real_inner_smul_left,
      QDegree.d_scalar, QDegree.d_scalar, neg_mul, mul_comm, sub_eq_add_neg]

lemma crops_probe (x : QCol I) :
    ((π.D I S.coeff).probe x).Crops S.sub.pull (D.probe x) (-S.q.eval x) := by
  rw [← QHerm.inner_rankOne]
  exact k.crops_scalar _ _

lemma pushed {p : Penalty X.Cut} (hp : ∀ u ∈ p, D.reg u) :
    ∀ u ∈ p.push S.sub.pull, (π.D I S.coeff).reg u := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := (p.mem_push ..).mp hu
  exact (k.reg _).mp (hp v hv)

section

variable {N N' : Type*} [RankLat N] [RankLat N']
  {x : QCol I} {i : (P.cube I S.coeff).Cut → N} {H : Degree N}
  {j : X.Cut → N'} {f : N' → N} {G : Degree N'}
  (h : Horizontal (π.D I S.coeff) (π.W I S.coeff) x i H)
  (e : Embed 1 j) (c : H.Crops f G (-S.q.eval x))
  (sq : ∀ u, f (j u) = i (S.sub.pull u))

include h e c sq

/-- Horizontal realization on the seat by restricting a horizontal
realization on the carrier cube and applying the center shift. -/
lemma horizontal : Horizontal D V x j G := by
  have bot : j ⊥ = ⊥ := len_eq_zero.mp (by rw [e.len_eq, len_bot, mul_zero])
  have lo : f ⊥ = i (S.sub.pull ⊥) := bot ▸ sq ⊥
  have hi : f ⊤ = i (S.sub.pull ⊤) := e.top ▸ sq ⊤
  refine ⟨e, c.closed h.closed, fun u hu => ?_, fun t p hp => ?_⟩
  · obtain ⟨hr,hd⟩ := h.agree _ ((k.reg _).mp hu)
    have hr' : G.reg (j u) := by rw [← c.reg_iff, sq]; exact hr
    refine ⟨hr', ?_⟩
    rw [c.d_eq hr', sq, lo, hd, (h.agree _ k.bot).2, e.len_eq, one_mul, (k.crops_probe x).d_eq hu]
  · have push : (p.push j).push f = (p.push S.sub.pull).push i := by
      rw [Penalty.push_push, Penalty.push_push]
      exact p.push_congr fun u _ => sq u
    rw [c.pressure, push, lo, hi, k.pressure x t p hp, ← sub_eq_add_neg]
    exact h.pressureBetween k.bot (S.sub.pull_mono bot_le) k.top _ _ (k.pushed hp)

lemma lawBetween_crop {a b} (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    G.lawBetween (j a) (j b) = S.law π x a b := by
  have hor := k.horizontal h e c sq
  rw [c.lawBetween h.closed.regularUSC (hor.agree _ ha).1 (e.mono hab) (hor.agree _ hb).1, sq, sq,
      h.lawBetween ((k.reg _).mp ha) (S.sub.pull_mono hab) ((k.reg _).mp hb)]
  rfl

end

variable (box : BoxBase (π.D I S.coeff) (π.W I S.coeff))
include box

lemma exists_model (x : QCol I) :
    ∃ (N : Type 1) (_ : RankLat N) (j : X.Cut → N) (G : Degree N), Horizontal D V x j G ∧
      ∀ {a b}, D.reg a → a ≤ b → D.reg b → G.lawBetween (j a) (j b) = S.law π x a b := by
  obtain ⟨N, _, i, H, h⟩ := box.horizontal x
  let lo := i (S.sub.pull ⊥)
  let hi := i (S.sub.pull ⊤)
  let : Fact (lo ≤ hi) := ⟨h.embed.mono (S.sub.pull_mono bot_le)⟩
  let j : X.Cut → Set.Icc lo hi := fun u =>
    ⟨i (S.sub.pull u), h.embed.mono (S.sub.pull_mono bot_le), h.embed.mono (S.sub.pull_mono le_top)⟩
  have e : Embed 1 j := {
    nonneg := zero_le_one
    top := rfl
    mono := fun _ _ r => h.embed.mono (S.sub.pull_mono r)
    len_eq := fun u => by
      change len (i (S.sub.pull u)) - len (i (S.sub.pull ⊥)) = _
      rw [h.len_eq, h.len_eq, S.sub.len_pull, one_mul]
    inf := fun u v => Subtype.ext <| show
      i (S.sub.pull (u ⊓ v)) = i (S.sub.pull u) ⊓ i (S.sub.pull v)
      from by rw [S.sub.pull_inf, h.embed.inf] }
  have c := Degree.Crops.interval_shift (x := lo) (y := hi)
    (h.agree _ k.bot).1 (h.agree _ k.top).1 (-S.q.eval x)
  exact ⟨_, _, j, _, k.horizontal h e c (fun _ => rfl), fun {_ _} =>
    k.lawBetween_crop h e c (fun _ => rfl)⟩

open scoped Matrix.Norms.Frobenius in
lemma boxBase : BoxBase D V where
  closed := k.eq_D.symm ▸ k.toReady.closed box.closed
  top := k.eq_D.symm ▸ k.toReady.top_zero
  horizontal x := by
    obtain ⟨N, _, j, G, h, _⟩ := k.exists_model box x
    exact ⟨_, _, _, _, h⟩
  continuous p hp := by
    have c := box.continuous_WOn k.bot (S.sub.pull_mono bot_le) k.top _ (k.pushed hp)
    have h : Continuous (fun v : QCol I × ℝ => (S.q, v.1)) :=
      continuous_const.prodMk continuous_fst
    have e := QHerm.continuous_eval.comp h
    change Continuous (fun v : QCol I × ℝ => S.q.eval v.1) at e
    have c' : Continuous (fun v : QCol I × ℝ => (v.1, v.2 - S.q.eval v.1)) :=
      continuous_fst.prodMk (continuous_snd.sub e)
    exact (c.comp c').congr (fun v => (k.pressure _ _ _ hp).symm)
  scale x t p hp r hr := by
    rw [k.pressure _ _ _ hp, k.pressure _ _ _ (by simpa using hp), W, W, Penalty.scale_push,
      QHerm.eval_smul_vec, ← mul_sub]
    exact box.scale_WOn k.bot (S.sub.pull_mono bot_le) k.top _ _ _ (k.pushed hp) r hr

lemma law_eq_spectrum (x : QCol I) {a b} (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    S.law π x a b = C10.spectrum V x a b := by
  obtain ⟨_, _, _, _, h, m⟩ := k.exists_model box x
  exact (m ha hab hb).symm.trans (h.lawBetween ha hab hb)

lemma lawBetween {N : Type*} [RankLat N] {x : QCol I} {j : X.Cut → N} {G : Degree N}
    (h : Horizontal D V x j G)
    {a b} (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    G.lawBetween (j a) (j b) = S.law π x a b :=
  (h.lawBetween ha hab hb).trans (k.law_eq_spectrum box x ha hab hb).symm

end Agrees
end OAI.NumberTheory.BSD.C10.Carrier.Seat
