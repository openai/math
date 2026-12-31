module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Tangent
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot

/-!
# Back-action symbol

[EPacket, Slice.3] Infinitesimal change of conventions, even with
spatially dependent time shift (change of slicing). The resulting action on
physical branch coordinates is needed for comparing readings, see
`Leakage`; here the symbolic construction and first two terms.

* `Back.back` from chart correction and variation of tester.
* Leading two terms (linearized phase and effective comparison).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive FastComplex

@[expose] public section
noncomputable section

open scoped Est Tester

open ER PS Pad
open scoped Matrix Matrix.Norms.Elementwise

variable {m d b : ℝ} {S : Scope} {P : Patch S}

/-! ## Back symbol

Interpret a vector change on the graph by the velocity equation; test its
data and their time derivative; subtract from variation of tester.
Use the row on all coordinates, then specialize to physical. -/

namespace Back
open scoped Price

open Packet.Frame
open BIndex (y)

def wind (W : Change) (j : Fin 4) (x : X 4) : ℂ := W.v x j

section

variable (S) [Cur] (G : Glass) (W : Change) (h : ℝ)

/-- Chart correction h·act, on displacement satisfying velocity graph. -/
def correct (z : Z4) : Mx IdS IdS :=
  (∑ i, Join.m (wind W i.succ z.1) (Glass.xi i z)) • 1 +
    wind W 0 z.1 • (vel (S := S)).fn G h z + h • cx (G.action0 W z.1)

/-- Test on displacement. -/
def test (z : Z4) : Mx (Fin 2) IdS :=
  let v := (vel (S := S)).fn G h
  let u := correct S G W h
  h • ((test0 (S := S)).tangent G W h z + S.slim.prod h ((test1 (S := S)).tangent G W h) v z) -
    (S.slim.prod h ((test0 (S := S)).fn G h) u z +
     S.slim.prod h ((test1 (S := S)).fn G h)
       (fun z => h • pd (.inl 0) u z + S.slim.prod h u v z) z)

/-- Test on branch data, all columns. -/
def row : Symbol (Fin 2) BIndex :=
  S.slim.prod h (test S G W h) ((writing (S := S)).fn G h)

/-- Restricted to physical columns. -/
def back : Symbol (Fin 2) (Fin 2) :=
  fun z => Join.m (row S G W h z) (put y)

end

lemma wind_field {R : Rig P} {W : ℋ (ℝ → Change)} (hw : R.Field m W) (j : Fin 4) :
    R.Field m (fun t => wind (W t) j) := (hw.fst.eval j).clm Complex.ofRealCLM

lemma correct_cov : S.Cov 1 m (correct S) := by
  intro P R g h W hg hw hh
  have ha : R.Bold 0 (m + P.d) (fun t z => cx ((g t).action0 (W t) z.1)) :=
    ((hg.action0 hw).clm cxL).bold
  unfold correct
  est [fun i => (wind_field hw i).bold, fun i => hg.point (Glass.xi_ofPoint i), hh.bold,
    vel.bold hg hh] <;> cash P

lemma test_cov (hm : m < S.maxChange) : S.Cov (3 / 2) m (test S) := by
  intro P R g h W hg hw hh
  have : R.Step S.outer h := hh.mono (by cash P)
  unfold test
  dsimp only
  est [hh.bold, correct_cov hg hw hh, vel.bold hg hh, test0.bold hg hh,
    test1.bold hg hh, test0.tangent_law hg hh hw hm,
    test1.tangent_law hg hh hw hm] <;> cash P

lemma row_cov (hm : m < S.maxChange) : S.Cov 1 m (row S) :=
  fun {P} _ _ _ _ hg hw hh =>
    ((test_cov hm hg hw hh).prod (writing.bold hg hh) (hh.mono (by cash P))).weaken
      (by norm_num) (by price)

lemma back_cov (hm : m < S.maxChange) : S.Cov 1 m (back S) := by
  intro P R g h W hg hw hh
  unfold back
  est [row_cov hm hg hw hh] <;> price

end Back

/-! ### Working at a node -/

namespace Drift
open scoped Pad.Q

open Packet.Frame
open BIndex (y)

variable (W : Drift P m) (N : Node P) (c : Coin P)

def wind (j : Fin 4) : Ink P.pad m ℂ where
  rep z := Back.wind W.val j z.1
  ok := (Back.wind_field W.field_id j).okPad

def action : Ink P.pad (m + P.d) (Mx IdS IdS) where
  rep z := cx (N.g.action0 W.val z.1)
  ok := Patch.Field.to_sym ((W.action0 N).clm cxL)

def correct : Mark P (m + P.ℓ) (Mx IdS IdS) where
  rep := Back.correct S N.g W.val
  disk := by simpa using Back.correct_cov.disk N.fits W.field

def test : Mark P (m + 3 / 2 * P.ℓ) (Mx (Fin 2) IdS) where
  rep := Back.test S N.g W.val
  disk := (Back.test_cov W.small).disk N.fits W.field

def row : Mark P (m + P.ℓ) (Mx (Fin 2) BIndex) where
  rep := Back.row S N.g W.val
  disk := by simpa using (Back.row_cov W.small).disk N.fits W.field

def back : Mark P (m + P.ℓ) (Mx (Fin 2) (Fin 2)) where
  rep := Back.back S N.g W.val
  disk := by simpa using (Back.back_cov W.small).disk N.fits W.field

def breeze := ∑ i : Fin 3, (W.wind i.succ).q ⋅₀ (N.xi i).q

lemma correct_eq :
    W.correct N c = W.breeze N ⋅₀ unitMx _ _ + (W.wind 0).q ⋅₀ N.vel .e c +
      c.push (W.action N).q := by
  unfold breeze; pages; exact .refl

lemma test_eq :
    W.test N c = c.push (test0.delta N W c + test1.delta N W c ⋆[c] N.vel .e c) -
      (test0.q N c ⋆[c] W.correct N c + test1.q N c ⋆[c]
        (c.push (Q.D (.inl 0) (W.correct N c)) + W.correct N c ⋆[c] N.vel .e c)) := by
  pages; exact .refl

lemma row_eq : W.row N c = W.test N c ⋆[c] writing.q N c := by
  pages; exact .refl

lemma back_eq : W.back N c = W.row N c ⋅₀ plant[y] := by
  pages; exact .refl

lemma row_read : W.row N c ⋆[c] reading.q N c = W.test N c := by
  rw [row_eq, star_assoc, write_read, star_unit]

/-! ### Linearity -/

namespace Mix

variable {U : Drift P b} {V : Drift P d} {W} {u v : ℋ ℝ}
  (h : Mix u v U V W)

lemma wind_eq (k : Fin 4) :
    (W.wind k).q = push h.left (U.wind k).q + push h.right (V.wind k).q := by
  leafwise
  simp [wind, push, Back.wind, h.eq, Change.v_mix]

lemma breeze_eq :
    W.breeze N = push h.left (U.breeze N) + push h.right (V.breeze N) := by
  simp only [breeze, h.wind_eq, Pairing.add_left, Pairing.push_left, Arr.sum,
    Finset.sum_add_distrib]

lemma correct_mixed :
    W.correct N c = push h.left (U.correct N c) + push h.right (V.correct N c) := by
  have ha : (W.action N).q = push h.left (U.action N).q + push h.right (V.action N).q := by
    pages; apply Like.of_eq
    intro z hz; evt [h.action0 N hz.1] with he
    simpa only [map_add, map_smul] using! congrArg cxL he
  simp only [correct_eq, h.breeze_eq N, h.wind_eq, ha,
    Pairing.add_left, Pairing.push_left, Arr.add, Arr.push]
  abel

lemma test_mixed :
    W.test N c = push h.left (U.test N c) + push h.right (V.test N c) := by
  simp only [test_eq, test0.delta_mix N c h, test1.delta_mix N c h,
    h.correct_mixed N c, Arr.sub, Arr.add, Pairing.add_left, Pairing.add_right,
    Pairing.push_left, Pairing.push_right, Arr.push]
  abel

lemma back_mixed :
    W.back N c = push h.left (U.back N c) + push h.right (V.back N c) := by
  rw [back_eq, back_eq, back_eq, row_eq, row_eq, row_eq, h.test_mixed N c]
  simp only [Pairing.add_left, Pairing.push_left]

end Mix

/-! ## Subprincipal computation

Only need to intertwine readings through linear order. The unknown
subleading terms of the reading cancel.
-/

/-- −i times the real phase. -/
def negPhase := -(W.breeze N + (W.wind 0).q ⋅₀ N.rho.q)

lemma correct_zero :
    W.correct N 0 = -(W.negPhase N ⋅₀ unitMx _ _) := by
  rw [correct_eq, N.vel_zero, Coin.push_zero, add_zero, Node.root, ← point_assoc,
    negPhase, Pairing.neg_left, neg_neg, Pairing.add_left]

lemma correct_prime :
    (W.correct N).prime = (W.wind 0).q ⋅₀ (N.vel .e).prime + (W.action N).q := by
  have hd := (Track.eq (by est) (by est) (fun t => W.correct_eq N (Coin.down P t))).2
  simpa only [Pairing.zero_left, Pairing.zero_right, zero_add] using hd

-- The discrepancy with a simple conjugation.

def spill :=
  c.push (test0.delta N W c + test1.delta N W c ⋆[c] N.vel .e c) -
  test1.q N c ⋆[c] (c.push (Q.D (.inl 0) (W.correct N c)) +
    W.correct N c ⋆[c] N.vel .e c - N.vel .e c ⋆[c] W.correct N c)

lemma intertwine :
    W.row N c ⋆[c] reading.q N c =
      W.spill N c + (grab[y] ⋅₀ reading.q N c) ⋆[c] (-W.correct N c) := by
  simp only [row_read, test_eq, spill, ← Coin.const_left c, Y_row,
    Pairing.neg_right, Pairing.sub_right, Pairing.add_left, star_assoc]
  abel

private lemma reindex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Pad.Ray → P.pad.Q E} {a a' b b' : P.pad.Q E}
    (h : Track f a a') (he : a = b ∧ a' = b') : Track f b b' := by
  rwa [← he.1, ← he.2]

@[est]
lemma track_spill : Track (fun r => W.spill N (Coin.down P r)) 0 (test0.delta N W 0) := by
  -- Parenthesis after test1 has vanishing principal symbol too.
  have hu : W.correct N 0 ⋅₀ N.vel .e 0 = N.vel .e 0 ⋅₀ W.correct N 0 := by
    rw [N.vel_zero, Node.root, point_scalarUnit, scalarUnit_point]
  unfold spill
  apply reindex (by est)
  simp only [test1_zero, delta1_zero, hu, leftTerm, Arr.zero,
    Pairing.zero_left, Pairing.zero_right, Finset.sum_const_zero,
    zero_add, add_zero, sub_zero, sub_self, and_self]

lemma row_left :
    leftTerm (W.negPhase N ⋅₀ grab[y]) (reading.q N 0) =
      leftTerm (W.negPhase N) (grab[y] ⋅₀ reading.q N 0) := by
  simp only [leftTerm, Q.D_point, Q.D_const, Pairing.zero_left,
    Pairing.zero_right, zero_add, add_zero, point_assoc]

-- Solve through linear order using invertibility of principal read.

lemma row_two : W.row N 0 = W.negPhase N ⋅₀ grab[y] ∧
    (W.row N).prime ⋅₀ reading.q N 0 =
      test0.delta N W 0 - test0.q N 0 ⋅₀ (W.correct N).prime +
        (leftTerm (test0.q N 0) (W.negPhase N) - leftTerm (W.negPhase N) (test0.q N 0)) := by
  obtain ⟨h, hd⟩ := Track.eq (by est) (by est) (fun t => W.intertwine N (Coin.down P t))
  simp only [correct_zero, neg_neg, zero_add, Pairing.zero_left, point_scalarUnit,
    right_scalarUnit] at h hd
  have h₀ : W.row N 0 = W.negPhase N ⋅₀ grab[y] := by
    rw [← point_unit (a := W.row N 0), ← read_write_zero N, ← point_assoc, h,
      point_assoc, point_assoc (a := grab[y]), read_write_zero, point_unit]
  refine ⟨h₀, ?_⟩

  have ht : grab[y] ⋅₀ reading.q N 0 = test0.q N 0 := by
    rw [← Coin.zero_star, Y_row, test1_zero, Pairing.zero_left, add_zero]
  -- Both occurrences of the subprincipal read now have the same coefficient.
  simp only [h₀, row_left, point_assoc, ht, Pairing.neg_right] at hd
  linear_combination (norm := abel) hd

lemma back_prime :
    (W.back N).prime = (W.row N).prime ⋅₀ plant[y] := by
  have hd := (Track.eq (by est) (by est) (fun t => W.back_eq N (Coin.down P t))).2
  simpa only [Pairing.zero_right, add_zero] using hd

lemma has_negPhase :
    (W.negPhase N).Has (fun z => -Complex.I * ↑(N.g.phase W.val z)) := by
  unfold negPhase breeze
  plates N z h
  simp only [wind, Back.wind, Node.xi, Node.rho, Glass.xi, Glass.rho, Glass.phase, dotProduct]
  rw [Fin.sum_univ_succ (n := 3)]
  change _ = -Complex.I * ↑(W.val.v z.1 0 * -N.g.ham z +
     ∑ i : Fin 3, W.val.v z.1 i.succ * z.2 i)
  push_cast
  rw [mul_add, Finset.mul_sum]
  rw [neg_add_rev]
  congr 1
  · ring
  · rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)

lemma back_zero :
    (W.back N 0).Has (root (Fin 2) (N.g.phase W.val)) := by
  rw [back_eq, (W.row_two N).1]
  plates N z h [W.has_negPhase N]
  rw [Matrix.smul_mul]
  have he : sel y * put y = 1 := by
    rw [sel_mul]
    ext
    simp [put, y, Matrix.one_apply]
  rw [he]
  rfl

end Drift

/-! ## Match to geometric phase and connection

Subprincipal terms include the phase bracket and the generator via the
velocity's subprincipal term. Together these recover (with the actual
metric variation) the reading change, including its transport for a
time shift. -/

namespace Glass.Reg
open Packet.Frame
open BIndex (y)

variable {G : Glass} {W : Change} {z : Z4} (h : G.Reg z)
  (hw : DifferentiableAt ℝ W.v z.1)
include h hw

omit h in
lemma vec_diff : DifferentiableAt ℝ (fun x : Z4 => W.v x.1) z :=
  hw.comp z differentiableAt_fst

lemma phase_diff : DifferentiableAt ℝ (G.phase W) z :=
  (((dotCLM (Fin 4)).differentiableAt.comp z (vec_diff hw)).clm_apply h.covDiff :)

lemma phase_pd (i : Fin 4 ⊕ Fin 3) :
    pd i (G.phase W) z = pd i (fun x : Z4 => W.v x.1) z ⬝ᵥ G.cov z +
      W.v z.1 ⬝ᵥ pd i G.cov z :=
  pd_bilinear (dotCLM _) i (vec_diff hw) h.covDiff

lemma phase_left (i : Fin 4) :
    pd (.inl i) (G.phase W) z = pd i W.v z.1 ⬝ᵥ G.cov z -
      W.v z.1 0 * pd (.inl i) G.ham z := by
  rw [h.phase_pd hw, pd_inl i (x := z.1) (y := z.2) (vec_diff hw), sub_eq_add_neg]
  congr 1
  rw [dotProduct, Fin.sum_univ_succ]
  simp [h.cov_pd, h.cov_left]

lemma phase_right (i : Fin 3) :
    pd (.inr i) (G.phase W) z = W.v z.1 i.succ -
      W.v z.1 0 * pd (.inr i) G.ham z := by
  rw [h.phase_pd hw, pd_inr i (x := z.2) (y := z.1) (vec_diff hw)]
  dsimp only
  rw [pd_const, zero_dotProduct, zero_add, dotProduct, Fin.sum_univ_succ]
  simp [h.cov_pd, h.cov_right, Pi.single_apply, sub_eq_add_neg, add_comm]

lemma phase_comm_tt :
    poisson (G.phase W) G.tt z =
      -(G.commTT W z + W.v z.1 0 • G.D G.tt z) := by
  rw [commTT, Fin.sum_univ_succ (n := 3), h.D_eq]
  simp only [poisson, h.phase_left hw, h.phase_right hw,
    sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_add,
    smul_sub]
  abel

omit hw in
lemma dt_tt :
    G.D G.tt z + G.tt z * Rule.e.sub G z =
      (G.turnLeft z * G.topB z).submatrix y id := by
  rw [← h.turn_left]
  unfold D
  have he : G.tt = (rows y) ∘ G.topB := rfl
  rw [he]
  have hd := (topB_ofPoint.cAt_one h).diff le_rfl
  rw [((rows y).hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
  rfl

lemma back_formula :
    (-G.varTT W z - G.tt z * (W.v z.1 0 • Rule.e.sub G z + G.action0 W z.1) +
      poisson (G.phase W) G.tt z) *
      (G.topLift z).submatrix id y = G.subLeft W z := by
  rw [h.phase_comm_tt hw, Matrix.mul_add, Matrix.mul_smul,
      eq_sub_of_add_eq' h.dt_tt]
  have e : (G.turnLeft z * G.topB z).submatrix y id *
      (G.topLift z).submatrix id y = (G.turnLeft z).submatrix y y := by
    change (G.turnLeft z * G.topB z * G.topLift z).submatrix y y = _
    rw [Matrix.mul_assoc, h.topB_topLift, Matrix.mul_one]
  simp only [smul_sub, subLeft, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul,
    Matrix.smul_mul, e]
  abel

end Glass.Reg

namespace Drift
open Packet.Frame
open BIndex (y)

variable (W : Drift P m) (N : Node P)

lemma has_correct_prime :
    (W.correct N).prime.Has (fun z =>
      cx (W.val.v z.1 0 • Rule.e.sub N.g z + N.g.action0 W.val z.1)) := by
  rw [correct_prime]
  plates N z h [N.has_vel_prime .e]
  rw [cx_add, cx_smul]
  rfl

lemma diff {z : ℋ Z4} (hz : P.box z) :
    Ev (DifferentiableAt ℝ W.val.v z.1) :=
  (W.smooth_v hz.1 1).mono fun h => h.differentiableAt (by simp)

lemma has_back_prime :
    (W.back N).prime.Has (fun z => cx (N.g.subLeft W.val z)) := by
  have hpa := W.has_negPhase N
  have hpb := test0_zero N
  have hda (z : ℋ Z4) (hz : P.box z) : Ev (DifferentiableAt ℝ (N.g.phase W.val) z) := by
    evt [N.reg hz, W.diff hz] with h hw; exact h.phase_diff hw
  have hdb (z : ℋ Z4) (hz : P.box z) : Ev (DifferentiableAt ℝ N.g.tt z) :=
    (N.reg hz).mono fun h => (Glass.tt_ofPoint.cAt_one h).diff le_rfl
  rw [back_prime, ← point_unit (a := (W.row N).prime), ← read_write_zero N,
      ← point_assoc, point_assoc (b := writing.q N 0), (W.row_two N).2]
  apply Q.Has.congr (by
    est [W.has_correct_prime N, delta0_zero N W, has_writing N,
      has_poisson hpa hpb hda hdb])
  intro z hz
  evt [N.reg hz, W.diff hz] with h hw
  wipe_page
  simp only [← h.back_formula hw, cx_mul, cx_add, cx_sub, cx_neg, mul_put]
  rfl

end Drift

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
