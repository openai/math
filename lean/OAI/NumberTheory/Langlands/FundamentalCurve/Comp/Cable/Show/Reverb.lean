module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Show.Orchestra
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bell
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Safety
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ThresholdSum

/-! Fitting an active scene. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith FundamentalCurve.Toric
open scoped Ac
variable {B : Base} [Venue B] {G : Type} [Finite G] {s : Spin}
  {L : ℝ} {t : Cable B L} {ι : Type} [Fintype ι] {k : Keys t ι}
  {P : Program s B G}
namespace Show
variable (r : Show P k) (v : Scene P)


variable (P)
abbrev surf : Socket P.R P.Z P.U := ⟨Adaptor.braid P.R P.Z⟩

lemma surf_R (x) : (surf P).Rr x = ambL P.Z P.R x := by
  rw [Socket.R_eq,ambL_eq]
  exact Sb.braid_push_tensor ..

lemma surf_L (x) : (surf P).L x = ambR P.Z P.R x := by
  rw [Socket.L_eq,ambR_eq]
  exact Sb.braid_push_tensor ..

abbrev stage := Tile.sock P.Z P.W P.N

variable {P}

def glass : Shield t.p s.posn P.θ P.U where
  N := P.N
  Z := P.Z
  A := P.Z.tensor P.W
  D := P.R
  wash := stage P
  glow := surf P
  act a := (Adaptor.id P.Z).tensor (P.act a)
  facet := r.face
  painted := r.painted
  x := P.D.x
  part := by
    change rk P.D.x = P.θ * P.D.watch.rank
    rw [P.good.watch_one,mul_one]
  aside i := by rw [surf_R]; exact ⟨_,Tile.base ..⟩
  fixes i j := by
    rw [surf_R,ambL_eq]
    change (aid _ ⊗ₐ _).push _ ≤ _
    rw [Sb.push_tensor,Mor.aid_push]
    exact Sb.tensor_mono le_rfl le_top

lemma mark (u) : r.glass.marker u = etch P.Z P.R r.face (fun i => P.D.K (u i)) := by
  refine iSup_congr fun i => ?_
  change (surf P).Rr _ ⊓ (aid P.Z.gen ⊗ₐ (P.act (u i)).hom).push
    ((Tile.sock P.Z P.W P.N).Rr _) = _
  erw [surf_R, ← Tile.tail,ambR_eq,ambR_eq,Sb.push_tensor,Mor.aid_push,
    ←ambR_eq P.Z P.R,amb_inf]
  rfl

lemma still (a b) : Still (P.act b) (r.line v a) := by
  intro y
  simp only [line,Score.ge_cyl,chord,Score.ge_scale _ (r.pos v)]
  exact P.good.fixes ..

private lemma single {A N} (i : Socket A N P.U) (n : N.Neutral)
    {f} (c : Center k A f (r.gain v)) (l : ∀ j, r.stem v j = i.L.mapScore (f j)) :
    (r.trio v).Simple (i.pref v.E) := by
  refine ⟨n,_,((r.background v).tensor c).range r.nn (r.fits v),fun j a => ?_⟩
  change ((r.bed v j).tensor (r.stem v j)).ge _ = _
  rw [l, ← pack]
  rfl

lemma guard : (r.trio v).Guarded (r.glass.pref v.E) where
  act i j a := ((Still.outer ((r.still v _ i).right P.Z) v.E (r.bed v j)) a).le
  glow := single r v (surf P) r.z.neutral ((r.solo v).left P.watch)
    (fun _ => Score.ext (funext fun _ => (surf_L P _).symm))

  watch := single r v (stage P) P.good.watch ((r.solo v).right r.z)
    (fun _ => Score.ext (funext fun _ => by
      change ambR P.Z P.R (ambL P.W P.N _) = (stage P).L (ambR P.Z P.W _)
      rw [Socket.L_eq,ambR_eq,ambL_eq,ambR_eq,stage,Tile.sock_rect]))

def tap (a b) := ringBell (E:=P.R) (r.line v a) (r.fine v) (P.D.K b)

lemma tap_scale (a b) : r.tap v a b = (P.D.test a b).scale (r.C v) := by
  rw [tap,ringBell,line,chord,fine,Drum.test,Score.add_scale,
    Score.scale_scale _ (mul_pos (by norm_num) P.time).le (r.pos v).le]
  exact congrArg (· + _) (RankHom.mapScore_scale ..)

lemma tap_turn (a b z y) : (P.act z).hom.push ((r.tap v a b).ge y) =
    (r.tap v a (b*z)).ge y := by
  have h : (P.act z).hom.push (P.D.K b) = P.D.K (b*z) := by
    change (P.D.act z).push _ = _
    rw [Drum.K, ← Mor.seq_push,P.good.acts]; rfl
  simp only [tap, ringBell, Score.ge_add_scale_ind _ _ (r.fine_pos v).le, Mor.push_sup,
    (P.act z).hom_monic.push_inf,h,r.still v a z _]

def hit (a b) := ringBell (E:=P.U) ((r.line v a).lcyl P.Z.gen) (r.fine v) (r.paint b)

lemma hit_cost (a) : (r.hit v a 1).d1 (r.hit v a a) ≤ P.Z.rank * (r.C v*s.u^4) := by
  have h := P.good.test a
  refine le_trans (Bell.echo P.Z r.face (r.line v a) (r.fine_pos v).le
    (fun z => P.D.K (z/1)) (fun z => P.D.K (z/a)) (r.tap v a 1) (r.tap v a a⁻¹) ?cost).le ?_
  swap
  · rw [tap_scale,tap_scale]
    change P.Z.rank * _ ≤ _
    apply mul_le_mul_of_nonneg_left _ r.z.pos.le
    rw [Bell.scaled (E:=P.R) _ _ (r.pos v)]
    exact mul_le_mul_of_nonneg_left h (r.pos v).le
  · intro z y
    change rdist ((r.tap v a (z/1)).ge y) ((r.tap v a (z/a)).ge y) = _
    rw [show z/1 = 1*z by simp,div_eq_inv_mul,←tap_turn,←tap_turn]
    unfold rdist gap
    simp only [← (P.act z).hom_monic.push_inf,kept (P.act z).hom_monic]

public lemma fitting : (r.trio v).Fitting := by
  apply (r.guard v).fits
  · change r.paint 1 = _
    simp [paint,mark]
  · intro i
    exact ⟨_,(r.mark _).symm⟩
  intro i
  let a := r.desk.key i
  refine le_trans (Bell.toll v.E (E:=P.U) ((r.line v a).lcyl P.Z.gen)
    (r.bed v i) (r.fine v) (r.paint 1) (r.paint a)).le ?_
  have e : (v.E.tensor P.U).rank = v.E.rank*P.Z.rank := by
    change (v.E.tensor (P.Z.tensor (P.D.word.tensor P.D.watch))).rank = _
    rw [ext_rank,ext_rank,ext_rank,P.good.word_one,P.good.watch_one,mul_one,mul_one]
  rw [e,mul_assoc]
  exact mul_le_mul_of_nonneg_left (r.hit_cost v a) v.e.pos.le

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Show
