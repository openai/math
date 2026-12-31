module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Keys.Keyboard

/-! Routing sector inputs through a keyboard. The result is a comparison
operator in the form expected in `Toric.Comparison`. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open FundamentalCurve.Toric
variable [Venue B] {E D X : B.R.Bundle}

variable {t} {ι : Type} [Fintype ι] {k : Keys t ι}

lemma Keys.hasRange {u : ι → Score E.Cut}
    (e : Alive E) (f : ∀ i, Free E (u i))
    (b : ∀ i, (u i).Bounded)
    (r : ∀ i j, k.encounter i j → u i = u j) :
    ∃ y z, k.Range E u y z := by
  choose x h g using fun i => (b i).exists_inRange
  let y := ∑ i, x i
  have l (i) : x i ≤ y := Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)
  exact ⟨y,y+y,e,f,r _ _,add_nonneg (Finset.sum_nonneg (fun i _ => h i))
    (Finset.sum_nonneg (fun i _ => h i)),fun i => (g i).mono (neg_le_neg (l i)) (by linarith [l i])⟩

variable {σ : Type}

structure Console (k : Keys t ι) (rel : σ → σ → Prop) where
  d : ℝ
  R : ℝ
  dpos : 0 < d
  pos : 0 < R
  key : ι → σ
  base : ι → ℝ
  meets {i j} : k.encounter i j → rel (key i) (key j) ∧ base i = base j
  center : ∑ i, k.weight i * base i = 0
  uniform [Fintype σ] (x : σ → ℝ) :
    ∑ i, k.weight i * x (key i) = (∑ j, x j) / Fintype.card σ

namespace Console
variable {rel : σ → σ → Prop} (c : Console k rel)

def input (E : B.R.Bundle) (F : σ → Score E.Cut) (i) :=
  ((F (c.key i)).scale c.R).addConst (c.base i)

@[implicit_reducible] def booth : Booth B.R σ where
  aux := t.T c.d
  put E F := (k.out c.d E (c.input E F)).scale (c.R⁻¹)

lemma plug (F : σ → Score E.Cut) (i a) :
    (c.input E F i).ge a = (F (c.key i)).ge ((a-c.base i)/c.R) := by
  rw [input,Score.ge_addConst,Score.ge_scale _ c.pos]

lemma play (F : σ → Score E.Cut) (a) :
    (c.booth.put E F).ge a = (k.out c.d E (c.input E F)).ge (a*c.R) := by
  change ((k.out ..).scale _).ge _ = _
  rw [Score.ge_scale _ (inv_pos.mpr c.pos),div_inv_eq_mul]

variable {F : σ → Score E.Cut}

lemma admitted (e : Alive E) (f : Allowed rel E F) :
    ∃ b z, k.Range E (c.input E F) b z :=
  k.hasRange e
    (fun _ _ => by rw [plug]; exact f.free _ _)
    (fun _ => ((f.finite _).bounded.scale _).addConst _)
    (fun i j m => by rw [input,input,f.respects _ _ (c.meets m).1,(c.meets m).2])

lemma mix [Fintype σ] (f : Allowed rel E F) :
    ∑ i, k.weight i * (c.input E F i).mean =
      c.R * ((∑ i, (F i).mean) / Fintype.card σ) := by
  have g (i) : k.weight i * (c.input E F i).mean =
      c.R * (k.weight i * (F (c.key i)).mean) + k.weight i * c.base i * E.rank := by
    rw [input,((f.finite _).bounded.scale _).move_mean,Score.mean_scale _ c.pos.le]
    rw [show rk (⊤ : E.Cut) = E.rank from Sb.rk_top _]
    ring
  simp only [g,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,c.center,zero_mul,add_zero]
  rw [c.uniform (fun i => (F i).mean)]

lemma mean [Fintype σ] (e : Alive E) (f : Allowed rel E F) :
    (c.booth.put E F).nmean = (∑ i, (F i).nmean) / Fintype.card σ := by
  obtain ⟨_,_,h⟩ := c.admitted e f
  have m : 0 < (t.T c.d).rank := by rw [t.rkT c.dpos.le]; exact mul_pos t.law.c_pos c.dpos
  change ((k.out ..).scale _).nmean = _
  simp only [Score.nmean,Score.mean_scale _ (inv_pos.mpr c.pos).le,h.mean c.dpos.le,c.mix f,
    ← Finset.sum_div, Sb.rk_top]
  change _ / ((t.T c.d).tensor E).rank = _ / E.rank / _
  rw [ext_rank]
  field_simp [m.ne',c.pos.ne']

lemma lift (d : Alive D) (f : Allowed rel E F) :
    Allowed rel (E.tensor D) (fun i => (F i).cyl D.gen) where
  free i a := by
    rw [Score.ge_cyl,Sb.cyl,←Sb.tensor_top]
    exact clear_rect (f.free i a) d.neutral.isRankSub_clear.top_mem
  finite i := (f.finite i).mapScore _
  respects i j r := by rw [f.respects i j r]

lemma laws : c.booth.Laws rel where
  alive := ⟨t.neutral c.dpos.le, (t.rkT c.dpos.le).symm ▸ mul_pos t.law.c_pos c.dpos⟩
  free e f a := by
    obtain ⟨_,_,h⟩ := c.admitted e f
    rw [c.play]
    exact h.clear c.dpos.le _
  bounded e f := by
    obtain ⟨_,_,h⟩ := c.admitted e f
    exact (h.scope c.dpos.le).bounded.scale _
  mean := c.mean
  natural s e d f v i u a := by
    obtain ⟨_,_,h⟩ := c.admitted e f
    obtain ⟨_,_,j⟩ := c.admitted d v
    rw [c.play,c.play,add_mul]
    refine h.natural j c.dpos.le _ i _ ?_ _
    intro l x
    rw [c.plug,c.plug, show (x+s*c.R-c.base l)/c.R=(x-c.base l)/c.R+s by
      field_simp [c.pos.ne']; ring]
    exact u _ _
  widen {A U D} e d f a := by
    have n : Alive (A.tensor D) :=
      ⟨e.neutral.tensor d.neutral, by rw [ext_rank]; exact mul_pos e.pos d.pos⟩
    obtain ⟨_,_,h⟩ := c.admitted e f
    obtain ⟨_,_,j⟩ := c.admitted n (lift d f)
    let i := Socket.plain A D
    rw [c.play,c.play, h.widen_out j i d.neutral _ c.dpos.le]
    · change ((tAssoc ..).hom ≫ₐ aid _ ⊗ₐ aid _).push _ = _
      rw [tMap_aid,Mor.seq_aid]
      rfl
    · intro l x
      rw [plug,plug]
      change _ = (aid _).push _
      rw [Mor.aid_push]
      rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Console
