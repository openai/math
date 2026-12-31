module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Duo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Program

/-! Performing a scene. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith FundamentalCurve.Toric
open scoped Ac
variable {B : Base} [Venue B] {G : Type} [Finite G] {s : Spin}
  {L : ℝ} {t : Cable B L} {ι : Type} [Fintype ι] {k : Keys t ι}
  {P : Program s B G}
namespace Show
variable (r : Show P k) (v : Scene P)


abbrev gain := r.C v*s.u^11

lemma gain_pos : 0 < r.gain v := mul_pos (r.pos v) (pow_pos P.up _)

lemma padded : r.ceiling + 2*r.gain v ≤ r.pad := by
  rw [gain,←mul_assoc]
  apply le_trans _ r.ample
  unfold C
  gcongr
  · exact (pow_pos P.up _).le
  · exact r.desk.pos.le
  · exact v.hi

lemma fits : r.ceiling + r.gain v ≤ r.pad := by linarith [r.padded v,r.gain_pos v]

abbrev fine := r.C v*(2*s.T)
lemma fine_pos : 0 < r.fine v := mul_pos (r.pos v) (mul_pos (by norm_num) P.time)

lemma fine_le : r.fine v ≤ r.gain v := by
  apply mul_le_mul_of_nonneg_left _ (r.pos v).le
  calc
    2 * s.T ≤ s.u*s.u^6 := mul_le_mul_of_nonneg_right P.ok.u P.time.le
    _ = s.u^7 := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith [P.ok.u]) (by decide)

abbrev bed := r.desk.input v.E v.F

abbrev chord (a) := (P.D.f a).scale (r.C v)
abbrev sound (i) := r.chord v (r.desk.key i)
abbrev line (a) := (r.chord v a).cyl P.N.gen
abbrev stem (i) := (r.line v (r.desk.key i)).lcyl P.Z.gen

lemma background : Center k v.E (r.bed v) r.ceiling := by
  obtain ⟨_,_,h⟩ := r.desk.admitted v.e v.allowed
  refine ⟨v.e,h.free,h.ties,fun i =>
    (((v.range _).scale r.desk.pos.le).addConst _).mono ?_ ?_⟩
  · linarith [r.bound i,neg_abs_le (r.desk.base i)]
  · linarith [r.bound i,le_abs_self (r.desk.base i)]

lemma solo : Center k P.W (r.sound v) (r.gain v) where
  alive := P.word
  free i y := by
    rw [sound,chord,Score.ge_scale _ (r.pos v)]
    exact P.good.inputs.free _ _
  ties h := by unfold sound chord; rw [P.good.inputs.respects _ _ (r.desk.meets h).1]
  spread i := by
    rw [gain,←mul_neg]
    exact (P.good.range _).scale (r.pos v).le

lemma band : Center k P.U (r.stem v) (r.gain v) :=
  ((r.solo v).left P.watch).right r.z

@[implicit_reducible]
def trio : Trio k v.E P.U where
  b := r.pad
  z := 2*r.pad
  pen := r.fine v
  ppen := (r.fine_pos v).le
  jump := 4*r.gain v
  u i := (r.bed v i).tensor (r.stem v i)
  lo i := (r.bed v i).addConst (-(2*r.gain v))
  hi i := (r.bed v i).addConst (2*r.gain v)
  live := (r.band v).alive
  range := ((r.background v).tensor (r.band v)).range r.nn (r.fits v)
  low := ((r.background v).shift _).range r.nn (by
    rw [abs_neg,abs_of_pos (mul_pos (by norm_num) (r.gain_pos v))]
    exact r.padded v)
  high := ((r.background v).shift _).range r.nn (by
    rw [abs_of_pos (mul_pos (by norm_num) (r.gain_pos v))]
    exact r.padded v)
  floor i a := by
    rw [Score.ge_addConst]
    refine le_trans ?_ (sandwich _ _ _ ((r.band v).spread i) _).1
    exact (ambL _ _).monotone (Score.ge_antitone _ (by linarith [r.fine_le v]))
  roof i a := by
    rw [Score.ge_addConst]
    refine (sandwich _ _ _ ((r.band v).spread i) _).2.trans ?_
    exact (ambL _ _).monotone (Score.ge_antitone _ (by linarith [r.gain_pos v]))
  span i := by ext1; funext y; simp only [Score.ge_addConst]; ring_nf
  mark := r.paint 1
  alt i := r.paint (r.desk.key i)
  frac := P.θ
  fee := r.C v*s.u^4
  order := r.desk.base

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Show
