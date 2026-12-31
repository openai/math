module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Show.Orchestra
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio.Gig
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-! The price estimate on a scene. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith FundamentalCurve.Toric
open scoped Ac
variable {B : Base} [Venue B] {G : Type} [Finite G] {s : Spin}
  {L : ℝ} {t : Cable B L} {ι : Type} [Fintype ι] {k : Keys t ι}
  {P : Program s B G}
namespace Show
variable (r : Show P k) (v : Scene P)


def draws (v : Scene P) (a : s.posn) : Score v.X.Cut :=
  (v.F a).tensor ((((P.D.f a).scale v.c).cyl P.N.gen).lcyl P.Z.gen)

lemma plays : r.desk.input v.X (draws v) = (r.trio v).u := by
  funext i
  rw [Console.input,draws,split_input v.E P.U]
  change (r.bed v i).tensor _ = (r.bed v i).tensor (r.stem v i)
  rw [stem,line,chord,C]
  unfold Score.lcyl Score.cyl
  rw [←RankHom.mapScore_scale,←RankHom.mapScore_scale,
    Score.scale_scale _ v.pos.le r.desk.pos.le]

abbrev mass := r.C v / s.massInv

lemma admission {I} {κ : Type} [Fintype κ] {capital budget}
    (g : (r.trio v).Gig κ r.desk.d s.T I capital budget) (m : t.mass I = r.mass v) :
    Toric.Bill P.H P.S t.p P.cen P.D r.desk.booth v.c v.E v.F ≤
      2*(capital+budget)/s.T + r.desk.d/(r.mass v) := by
  let F := (r.desk.booth.put v.X (draws v)).scale (s.massInv / v.c)
  have e : (r.trio v).acc.tape r.desk.d = Sb.tensor ⊤ (Sb.tensor ⊤ (P.D.marked P.H)) := by
    change ambR _ _ (ambR v.E P.U (r.paint 1)) = _
    rw [ambR_eq,ambR_eq,r.marked]
  rw [←m]
  refine le_trans ?_ (g.tax_bound (F:=F) ?_)

  · rw [e]
    exact le_rfl
  · intro a
    have p : 0 < s.massInv := pow_pos P.up _
    rw [m,show F.ge a = _ from Score.ge_scale _ (div_pos p v.pos) _,r.desk.play,plays,
      show a/(s.massInv/v.c)*r.desk.R = r.mass v*a by unfold mass C; rw [div_div_eq_mul_div]; ring]

lemma ahead_pale {i j} (e : r.desk.key i = r.desk.key j)
    (l : r.desk.base i < r.desk.base j) :
    (r.trio v).ahead i ((r.trio v).pale i) j := by
  refine ⟨l,fun a => ?_⟩
  simp only [Trio.pale,trio,bed,Console.input,Score.ge_addConst,e]
  exact Score.ge_antitone _ (by linarith)

lemma ahead_dark {i j} (e : r.desk.key i = r.desk.key j)
    (l : r.desk.base i + 4*r.gain v ≤ r.desk.base j) :
    (r.trio v).ahead i ((r.trio v).dark i) j := by
  refine ⟨(show r.desk.base i < r.desk.base j by linarith [r.gain_pos v]),fun a => ?_⟩
  simp only [Trio.dark,Trio.pale,trio,bed,Console.input,Score.ge_addConst,e]
  exact Score.ge_antitone _ (by linarith)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Show
