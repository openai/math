module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Melodic.Clef
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Keys
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Transpose

public import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-! A score for each letter gives the melody up to translation,
and hence a canonical comparison score in any width. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open FundamentalCurve.Toric
variable [Venue B] {E D X : B.R.Bundle}
variable {t} {ι : Type}
namespace Keys
variable (k : Keys t ι)
def music (e : Alive E) (u : ι → Score E.Cut) (b : ℝ) : (t.amp e).Tune :=
  fun a => k.finger e (fun i => (u i).ge (a-b))

structure Range (E : B.R.Bundle) (u : ι → Score E.Cut) (b z : ℝ) : Prop where
  alive : Alive E
  free (i) : Free E (u i)
  ties {i j} : k.encounter i j → u i = u j
  pos : 0 ≤ z
  spread (i) : (u i).InRange (-b) (z-b)

variable {k} {u : ι → Score E.Cut} {b z : ℝ}
namespace Range
variable (h : k.Range E u b z)
include h

lemma wider {c w} (l : b ≤ c) (r : z-b ≤ w-c) :
    k.Range E u c w :=
  ⟨h.alive,h.free,h.ties,by linarith [h.pos],
    fun i => (h.spread i).mono (neg_le_neg l) r⟩

lemma loud {a} (p : a ≤ 0) (I w) : k.music h.alive u b a I w = ⊤ := by
  unfold music finger
  have g (i) := (h.spread i).ge_eq_top (show a-b ≤ -b by linarith)
  simp only [g]
  exact Etch.top ..

variable [Fintype ι]

lemma song : Melodic (k.music h.alive u b) z where
  pos := h.pos
  anti p I w _ := Etch.mono _ _ _ (fun i => (u i).ge_antitone (sub_le_sub_right p b))
  bound {a} p I w _ := by
    unfold music finger
    have g (i) := (h.spread i).ge_eq_bot (show z-b < a-b by linarith)
    simp only [g]; exact Etch.bot ..
  notes a := ⟨_,k.smooth h.alive
    ⟨fun i => h.free i _,fun l => congrArg (fun f => f.ge (a-b)) (h.ties l)⟩⟩

lemma move {c} (l : b ≤ c) :
    Transpose (k.music h.alive u b) (k.music h.alive u c) z (c-b) where
  nonneg := sub_nonneg.mpr l
  before := h.song
  after := (h.wider l (by ring_nf; exact le_rfl)).song
  shift a := by rw [music,music,show a+(c-b)-c=a-b by ring]
  full _ p := h.loud p _ _

lemma atLevel (a) :
    level (k.music h.alive u b) a = t.c * ∑ i, k.weight i * rk ((u i).ge (a-b)) := by
  apply mul_left_cancel₀ (t.mass_pos t.home).ne'
  exact (h.song.size a _ le_rfl).symm.trans (k.size _ _ _ le_rfl)

lemma total :
    (∫ a in 0..z, level (k.music h.alive u b) a) =
      t.c * ((∑ i, k.weight i * (u i).mean) + b*E.rank) := by
  have m (i) : (∫ a in 0..z, rk ((u i).ge (a-b))) = (u i).mean + b*E.rank := by
    have v : ((u i).addConst b).InRange 0 z := by simpa using (h.spread i).addConst b
    rw [show E.rank = rk (⊤ : E.Cut) from (Sb.rk_top E.gen).symm,
      ←(h.spread i).bounded.move_mean b,v.area h.pos]
    simp [Score.ge_addConst]
  simp only [h.atLevel, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul,m,mul_add,
      Finset.sum_add_distrib,← Finset.sum_mul,k.sum,one_mul]
  · exact fun i _ => IntervalIntegrable.const_mul
      (Antitone.intervalIntegrable (fun _ _ p =>
        rk_mono ((u i).ge_antitone (sub_le_sub_right p b)))) _

end Range

variable [Fintype ι]

open Classical in
def out (k : Keys t ι) (d) (E : B.R.Bundle) (u : ι → Score E.Cut) :
    Score ((t.T d).tensor E).Cut :=
  if p : 0 ≤ d ∧ ∃ b z, k.Range E u b z then
    (p.2.choose_spec.choose_spec.song.tapeScore p.1).addConst (-p.2.choose)
  else 0

namespace Range
variable (h : k.Range E u b z) {d : ℝ}
include h

lemma level_out (p : 0 ≤ d) (a) :
    (k.out d E u).ge a = tapeNote (k.music h.alive u b) d (a+b) := by
  classical
  have q : ∃ b z, k.Range E u b z := ⟨_,_,h⟩
  rw [out,dite_eq_left (And.intro p q),Score.ge_addConst,sub_neg_eq_add]
  change tapeNote (k.music h.alive u q.choose) d (a+q.choose) = _
  rcases le_total b q.choose with l|l
  · rw [show a+q.choose=a+b+(q.choose-b) by ring]
    exact (h.move l).tape p _
  · rw [show a+b=a+q.choose+(b-q.choose) by ring]
    exact ((q.choose_spec.choose_spec.move l).tape p _).symm

lemma equals (p : 0 ≤ d) :
    k.out d E u = (h.song.tapeScore p).addConst (-b) := by
  ext a : 2
  rw [h.level_out p,Score.ge_addConst,sub_neg_eq_add]
  rfl

lemma scope (p : 0 ≤ d) :
    (k.out d E u).InRange (-b) (z-b) := by
  rw [h.equals p]
  simpa [sub_eq_add_neg] using (h.song.tapeScope p).addConst (-b)

lemma clear (p : 0 ≤ d) : Free ((t.T d).tensor E) (k.out d E u) := by
  intro a; rw [h.level_out p]; exact tape_clear (k.music h.alive u b) p _

lemma mean (p : 0 ≤ d) :
    (k.out d E u).mean = (t.T d).rank * ∑ i, k.weight i * (u i).mean := by
  rw [h.equals p,(h.song.tapeScope p).bounded.move_mean,h.song.tapeMean,h.total]
  have zt : rk (⊤ : ((t.amp h.alive).T d).Cut) = (t.T d).rank * E.rank :=
    (Sb.rk_top _).trans (ext_rank ..)
  rw [zt,t.rkT p]
  ring

variable {v : ι → Score X.Cut} {c w : ℝ}

omit [Fintype ι] in
lemma pass (j : k.Range X v c w) (g : Mor E.gen X.gen) (m : E.Integral X g)
    (f : ∀ i a, g.push ((u i).ge (a-b)) ≤ (v i).ge (a-c)) :
    Attune (k.music h.alive u b) (k.music j.alive v c) g :=
  ⟨m,fun a _ _ _ => Etch.move _ _ _ _ _ _ _ _ _ _ (fun _ => (Mor.aid_push _).le)
    (fun i => f i a)⟩

lemma natural (j : k.Range X v c w) (p : 0 ≤ d) (g : Mor E.gen X.gen)
    (m : E.Integral X g) (s : ℝ)
    (f : ∀ i a, g.push ((u i).ge a) ≤ (v i).ge (a+s)) (a) :
    (aid (t.T d).gen ⊗ₐ g).push ((k.out d E u).ge a) ≤ (k.out d X v).ge (a+s) := by
  let y := max c (b-s)
  have l : b ≤ s+y := by dsimp [y]; linarith [le_max_right c (b-s)]
  have h' := h.wider (w:=z-b+(s+y)) l (by linarith)
  have j' := j.wider (w:=w-c+y) (show c ≤ y from le_max_left ..) (by linarith)
  rw [h'.level_out p,j'.level_out p,add_assoc a]
  exact (h'.pass j' g m fun i x => by rw [show x-y=x-(s+y)+s by ring]; exact f i _).tape p _

lemma widen (j : k.Range X v b z) (i : Socket E D X) (n : D.Neutral)
    (r : ∀ l a, (v l).ge a = i.L ((u l).ge a)) :
    Broad i (k.music h.alive u b) (k.music j.alive v b) z := by
  refine ⟨h.song, j.song,n, fun a I y _ => ?_⟩
  unfold music finger etch
  erw [RankHom.map_iSup]
  exact iSup_congr fun _ => by simp only [Socket.pref_L,r]

lemma widen_out (j : k.Range X v c w) (i : Socket E D X) (n : D.Neutral)
    (r : ∀ l a, (v l).ge a = i.L ((u l).ge a)) (p : 0 ≤ d) (a) :
    (k.out d X v).ge a = (i.pref (t.T d)).L ((k.out d E u).ge a) := by
  let l := max b c
  let r' := max (z-b) (w-c) + l
  have h' := h.wider (c:=l) (w:=r') (le_max_left ..)
    (by simp [r'])
  have j' := j.wider (c:=l) (w:=r') (le_max_right ..)
    (by simp [r'])
  rw [h'.level_out p,j'.level_out p]
  exact (h'.widen j' i n r).tape p _

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Keys.Range
