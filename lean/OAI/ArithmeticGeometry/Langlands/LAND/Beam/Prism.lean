module

public import OAI.ArithmeticGeometry.Langlands.LAND.BeamDefs
public import OAI.NumberTheory.Langlands.MeterScoreGrid
public import OAI.NumberTheory.Langlands.WireLabel
public import OAI.ArithmeticGeometry.Langlands.LAND.Room
public import OAI.ArithmeticGeometry.Langlands.LAND.Room.Shift
public import OAI.NumberTheory.Langlands.TFun

import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.MeterBiscore
import OAI.NumberTheory.Langlands.Biscore.BiscorePair
import OAI.ArithmeticGeometry.Langlands.LAND.Laws
import OAI.ArithmeticGeometry.Langlands.LAND.Pool.Prob
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FrameUnits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FramePush
import OAI.NumberTheory.Langlands.KraftPack
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange

/-!
# Gaussian upgrade and transfer of the slot labels
-/

noncomputable section

open OAI.NumberTheory.Langlands

/-! Label calculus of slot flats. -/

namespace OAI.ArithmeticGeometry.Langlands.LAND.Beam

open ArithmeticIntersections.Measurements
open scoped NNRat

variable {I : Type} {c : Clock I} {C : Ac.{0}} [Tensor C]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : WireSys C} [S.Complete] {F : Frame c C}
  (b : Beam F E S)

variable (t : ℚ≥0) (y z : E)

omit [InnerProductSpace ℝ E] in
public lemma energy :
    (b.x t y).pair (b.x t y) = (c.binary t).duration * ‖y‖^2 := by
  have h := b.dist_sq t y 0
  rwa [b.zero, Score2.dist_eq, Score2.toScore_zero, Score.d2_zero_sq, dist_zero_right] at h

private lemma pair :
    (b.x t y).pair (b.x t z) = (c.binary t).duration * inner ℝ y z := by
  have h := b.dist_sq t y z
  rw [Score2.dist_eq, Score.d2_sq (b.x t y).l2 (b.x t z).l2, b.energy, b.energy,
    dist_eq_norm, norm_sub_sq_real] at h
  linear_combination -h/2

public lemma add : b.x t (y+z) = b.x t y + b.x t z := by
  have h := Score.pair_add_le (b.x t y).l2 (b.x t z).l2 (b.x t (y+z)).l2
  rw [b.pair, b.pair] at h
  symm
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm ?_ (sq_nonneg _)
  rw [Score2.dist_eq, Score.d2_sq (b.x t y + b.x t z).l2 (b.x t (y+z)).l2, Score2.toScore_add,
    Score.add_pair_self (b.x t y).l2 (b.x t z).l2, b.pair, b.pair, b.pair, b.pair]
  simp only [inner_add_left, inner_add_right, real_inner_comm z y] at h ⊢
  linear_combination 2*h

private lemma scale {r : ℝ} (hr : 0 ≤ r) : b.x t (r • y) = (b.x t y).scale r := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [Score2.dist_eq, Score.d2_sq (b.x t _).l2 ((b.x t y).scale r).l2, Score2.toScore_scale,
    Score.pair_scale _ _ hr, Score.pair_comm ((b.x t y).toScore.scale r),
    Score.pair_scale _ _ hr, Score.pair_scale _ _ hr]
  simp only [b.pair, real_inner_smul_left, real_inner_smul_right]
  ring

private lemma exists_gen :
    ∃ m : S.Label (F (c.binary t)) ℝ,
      m.score = (b.x t y).toScore ∧ m.negScore = (b.x t (-y)).toScore :=
  Meter.exists_score (by rw [← Score2.toScore_add, ← b.add, add_neg_cancel, b.zero]; rfl)

public def gen : S.Label (F (c.binary t)) ℝ :=
  (b.exists_gen t y).choose

public lemma score : (b.gen t y).score = (b.x t y).toScore :=
  (b.exists_gen t y).choose_spec.1

public lemma negScore : (b.gen t y).negScore = (b.x t (-y)).toScore :=
  (b.exists_gen t y).choose_spec.2

private lemma joint_of_pair {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {m n : Meter L ℝ} {a a' c c' : Score2 L}
    (ha : m.score = a.toScore) (ha' : m.negScore = a'.toScore)
    (hc : n.score = c.toScore) (hc' : n.negScore = c'.toScore)
    (p : a.pair c + a'.pair c = 0)
    (q : a.pair c' + a'.pair c' = 0) : m.Joint n := by
  have l : m.biscore.pos.L2 := by rw [Meter.pos_biscore, ha]; exact a.l2
  have l' : m.biscore.neg.L2 := by rw [Meter.neg_biscore, ha']; exact a'.l2
  apply Meter.Commute.joint
  rw [← Meter.biscore_comm]
  constructor
  · rwa [Meter.pos_biscore, hc, Biscore.respects_iff_pair l l' c.l2, Meter.pos_biscore,
      Meter.neg_biscore, ha, ha']
  · rwa [Meter.neg_biscore, hc', Biscore.respects_iff_pair l l' c'.l2, Meter.pos_biscore,
      Meter.neg_biscore, ha, ha']

public lemma joint : (b.gen t y).Joint (b.gen t z) :=
  joint_of_pair (b.score ..) (b.negScore ..) (b.score ..) (b.negScore ..)
    (by rw [b.pair, b.pair, inner_neg_left, mul_neg, add_neg_cancel])
    (by rw [b.pair, b.pair, inner_neg_left, mul_neg, add_neg_cancel])

private lemma pair_zero {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (a c : Score2 L)
    (h : dist a c ^ 2 = dist a 0 ^ 2 + dist 0 c ^ 2) : a.pair c = 0 := by
  rw [dist_comm 0] at h
  simp only [Score2.dist_eq, Score2.toScore_zero, Score.d2_zero_sq, Score.d2_sq a.l2 c.l2] at h
  linear_combination -h/2

omit [InnerProductSpace ℝ E] in
private lemma pair_cross (s t : ℚ≥0) (y z : E) :
    ((S.rankCyl _).mapScore2 (b.x s y)).pair ((S.rankLCyl _).mapScore2 (b.x t z)).toScore = 0 := by
  let f := S.rankCyl (F (c.binary t)) (X := F (c.binary s))
  let g := S.rankLCyl (F (c.binary s)) (Y := F (c.binary t))
  have a : f.mapScore2 (b.x s 0) = 0 := Score2.toScore_injective (by simp [b.zero])
  have c : g.mapScore2 (b.x t 0) = 0 := Score2.toScore_injective (by simp [b.zero])
  apply pair_zero
  conv_rhs =>
    lhs; rw [← c]
  rw [← a]
  unfold f g
  simp [b.orth]

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

public lemma score_push (f : RankHom _ L) :
    ((b.gen t y).push f).score = (f.mapScore2 (b.x t y)).toScore := by
  rw [Meter.score_push, b.score]; rfl

public lemma negScore_push (f : RankHom _ L) :
    ((b.gen t y).push f).negScore = (f.mapScore2 (b.x t (-y))).toScore := by
  rw [Meter.negScore_push, b.negScore]; rfl

public lemma joint_cross (s t : ℚ≥0) (y z : E) :
    ((b.gen s y).cyl _).Joint ((b.gen t z).lcyl _) :=
  joint_of_pair (b.score_push ..) (b.negScore_push ..) (b.score_push ..) (b.negScore_push ..)
    (by rw [b.pair_cross, b.pair_cross, zero_add])
    (by rw [b.pair_cross, b.pair_cross, zero_add])

private lemma joint_add {m n p : Meter L ℝ} (h : m.Joint n)
    (a : m.score + n.score = p.score)
    (d : m.negScore + n.negScore = p.negScore) :
    (m.prod n).Read p (fun x => x.1 + x.2) :=
  ⟨by fun_prop, Meter.ext_score
    (by rwa [Meter.score_map_add, h.fst_prod, h.snd_prod])
    (by rwa [Meter.negScore_map_add, h.fst_prod, h.snd_prod])⟩

public lemma gen_add :
    ((b.gen t y).prod (b.gen t z)).Read (b.gen t (y+z)) (fun x => x.1 + x.2) :=
  joint_add (b.joint ..)
    (by simp only [b.score, b.add, Score2.toScore_add])
    (by simp only [b.negScore, neg_add, b.add, Score2.toScore_add])

private lemma gen_scale_pos {a : ℝ} (ha : 0 ≤ a) :
    (b.gen t y).Read (b.gen t (a • y)) (fun x => a*x) :=
  ⟨by fun_prop, Meter.ext_score
    (by rw [Meter.score_map_scale _ ha, b.score, b.score, b.scale _ _ ha]; rfl)
    (by rw [Meter.negScore_map_scale _ ha, b.negScore, b.negScore, ← smul_neg, b.scale _ _ ha]; rfl)⟩

private lemma gen_neg : (b.gen t y).Read (b.gen t (-y)) (fun x => -x) := by
  refine ⟨by fun_prop, Meter.ext_score ?_ ?_⟩
  · change (b.gen t y).negScore = _
    rw [b.negScore, b.score]
  · rw [b.negScore, neg_neg, ← b.score, Meter.negScore, Meter.map_map]
    simp

private lemma gen_scale (a : ℝ) :
    (b.gen t y).Read (b.gen t (a • y)) (fun x => a*x) := by
  rcases le_total 0 a with h|h
  · exact b.gen_scale_pos _ _ h
  · simpa using (b.gen_neg t y).trans (b.gen_scale_pos _ _ (neg_nonneg.mpr h))

public lemma gen_linear (r s : ℝ) :
    ((b.gen t y).prod (b.gen t z)).Read (b.gen t (r • y + s • z)) (fun x => r*x.1 + s*x.2) :=
  let h := b.joint t y z
  ((h.left.trans (b.gen_scale _ _ r)).prod (h.right.trans (b.gen_scale _ _ s))).trans (b.gen_add ..)

public lemma back {X Y} (e : IsoA X Y) (v : Score2 (S.pred X)) :
    (S.rankIso e.symm).mapScore2 ((S.rankIso e).mapScore2 v) = v :=
  Score2.toScore_injective (Score.ext (funext fun a => S.map_inv_hom e (v.ge a)))

public lemma gen_combine (s t : ℚ≥0) :
    ∃ e : F.Iso ((c.binary s).tensor (c.binary t)) (c.binary (s+t)), ∀ y,
      (((b.gen s y).cyl _).prod ((b.gen t y).lcyl _)).Read
        ((b.gen (s+t) y).iso ((F.mul _ _).trans e.toIsoA).symm)
        (fun x => x.1 + x.2) := by
  obtain ⟨e,h⟩ := b.combine s t
  refine ⟨e, fun y => joint_add (b.joint_cross ..) ?_ ?_⟩
  · unfold Meter.cyl Meter.lcyl Meter.iso
    rw [b.score_push, b.score_push, b.score_push, ← h, back]; rfl
  · unfold Meter.cyl Meter.lcyl Meter.iso
    rw [b.negScore_push, b.negScore_push, b.negScore_push, ← h, back]; rfl

end OAI.ArithmeticGeometry.Langlands.LAND.Beam

/-! Gaussian upgrade in the room generated by slot labels. -/

namespace OAI.ArithmeticGeometry.Langlands.LAND.Beam

open ArithmeticIntersections.Measurements
open scoped NNRat

variable {I : Type} {c : Clock I} {C : Ac.{0}} [Tensor C]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : WireSys C} [S.Complete] {F : Frame c C}
  (b : Beam F E S)

open _root_.MeasureTheory ProbabilityTheory
open scoped NNReal

private structure Scalar (R : Room S) where
  X : C
  m : S.Label X ℝ
  mem : R.Mem m

private def pool (R : Room S) : Pool (Scalar R) where
  law a := a.m.law
  prob a := by
    have := WireSys.mass_pos_iff.mp a.mem.pos
    infer_instance
  pair a d := (a.m.pair d.m).law
  map_fst a d := a.mem.pair_fst d.mem
  map_swap a d := (pair_law_swap (a.mem.sep d.mem)).symm
  duplicate a f hf _ := by
    have r := (a.m.pair a.m).read_map (fun z => (f z.1 + f z.2)/2) (by fun_prop)
    exact ⟨⟨_, _, (a.mem.pair a.mem).read r⟩, fun d =>
      ⟨_, a.mem.triple12 a.mem d.mem, a.mem.triple13 a.mem d.mem,
        a.mem.triple23 a.mem d.mem, a.mem.triple_read a.mem d.mem r⟩⟩

private inductive Slot : {X : C} → S.Label X ℝ → Prop
  | mk (t y) : Slot (b.gen t y)

variable (h : ∀ t, S.mass (F (c.binary t)) = 1)

public def room (h : ∀ t, S.mass (F (c.binary t)) = 1) : Room S where
  gen := b.Slot
  pos := by rintro _ _ ⟨_, _⟩; rw [h]; exact zero_lt_one
  sep := by rintro _ _ _ _ ⟨_, _⟩ ⟨_, _⟩; exact (b.joint_cross ..).commute

private lemma mem (t y) : (b.room h).Mem (b.gen t y) :=
  Room.mem (Slot.mk t y)

omit [S.Complete] in
public lemma measure_eq_law {X : C} {A : Type} [MeasurableSpace A]
    (m : S.Label X A) (h : S.mass X = 1) : m.measure = m.law := by
  rw [Meter.law, Meter.measure_univ_label, h, ENNReal.ofReal_one, inv_one, one_smul]

private def rays (y : E) (t : ℚ≥0) : Scalar (b.room h) := ⟨_, _, b.mem h t y⟩

private lemma sumLaw (s t : ℚ≥0) (y : E) :
    SumLaw (b.gen s y) (b.gen t y) (b.gen (s+t) y) :=
  let ⟨_,r⟩ := b.gen_combine s t
  ⟨_, r y⟩

private lemma law (t y) :
    (pool (b.room h)).law (b.rays h y t) = (b.x t y).law := by
  change (b.gen t y).law = _
  rw [← measure_eq_law _ (h t), ← Meter.law_score, b.score]

private def rate (y : E) : ℝ≥0 :=
  ⟨Real.log 2 * ‖y‖^2, mul_nonneg (Real.log_nonneg (by norm_num)) (sq_nonneg _)⟩

omit [InnerProductSpace ℝ E] in
private lemma rate_mul (c : Clock I) (y : E) (t : ℚ≥0) :
    (c.binary t).duration * ‖y‖^2 = ((rate y * t : ℝ≥0) : ℝ) := by
  rw [NNReal.coe_mul, Pool.coe_time]
  simp [rate]
  change _ = Real.log 2 * ‖y‖^2 * ↑t
  ring

private lemma wave (y : E) : (pool (b.room h)).Wave (b.rays h y) (rate y) where
  lp t := by
    rw [b.law, memLp_two_iff_integrable_sq (by fun_prop)]
    exact (b.x t y).l2
  energy t := by
    rw [b.law, ← Score.pair_self_eq_integral, b.energy, rate_mul, NNReal.coe_mul, Pool.coe_time]
  swap t := by
    change ((b.gen t y).pair (b.gen t y)).law.map _ = _
    rw [← measure_eq_law _ (by rw [S.mass_tensor, h, one_mul]), Meter.pair,
      ← (b.joint_cross t t y y).pairLaw, Meter.cyl, Meter.lcyl, b.score_push, b.score_push,
      b.swap, rate_mul, mul_assoc]
    rw [show (2 : ℝ) = ↑(2 : ℝ≥0) from rfl]
    rw [← NNReal.coe_mul, Real.toNNReal_coe]
  extend s t u := by
    have ms := b.mem h s y
    have mt := b.mem h t y
    have mu := b.mem h u y
    have r := ((b.gen s y).pair (b.gen t y)).read_map (fun z => z.1 - z.2) (by fun_prop)
    rw [add_comm s u]
    exact ⟨⟨_, _, (ms.pair mt).read r⟩,
      signed_pos ms mt mu (b.mem h (u+s) y) r (b.sumLaw ..),
      signed_neg ms mt mu (b.mem h (t+u) y) r (b.sumLaw ..)⟩

include h
public lemma gaussian (t y) :
    (b.gen t y).measure =
      gaussianReal 0 ((c.binary t).duration * ‖y‖^2).toNNReal := by
  rw [measure_eq_law _ (h t), rate_mul, Real.toNNReal_coe]
  exact (b.wave h y).gaussian t

public lemma clear (t y) : (b.room h).Clear (b.gen t y) :=
  Room.clear_of_real (b.mem h t y) fun _ _ m =>
    (b.wave h y).independent t ⟨_, _, m⟩

public lemma clear_prod (t y z) :
    (b.room h).Clear ((b.gen t y).prod (b.gen t z)) :=
  Room.clear_prod ((b.mem h t y).prod (b.mem h t z) (b.joint ..))
    (fun r s => ⟨_, b.clear h .., b.gen_linear t y z r s⟩)

end OAI.ArithmeticGeometry.Langlands.LAND.Beam

/-! Shift the clear labels of the beam. -/

namespace OAI.ArithmeticGeometry.Langlands.LAND.Beam

open ArithmeticIntersections.Measurements
open scoped NNRat

variable {I : Type} {c : Clock I} {C : Ac.{0}} [Tensor C]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : WireSys C} [S.Complete] {F : Frame c C}
  (b : Beam F E S)

open ProbabilityTheory

/-- Slot data shifted to a new wire system. -/
public structure Prism (F : Frame c C) (E : Type) [NormedAddCommGroup E]
    (T : WireSys C) [T.Complete] where
  v : (t : ℚ≥0) → E → Score2 (T.pred (F (c.binary t)))
  law t y : (v t y).law = gaussianReal 0 ((c.binary t).duration * ‖y‖^2).toNNReal
  add t y z : v t (y+z) = v t y + v t z
  combine s t :
    ∃ e : F.Iso ((c.binary s).tensor (c.binary t)) (c.binary (s+t)),
      ∀ y, (T.rankIso ((F.mul _ _).trans e.toIsoA)).mapScore2
        ((T.rankCyl _).mapScore2 (v s y) + (T.rankLCyl _).mapScore2 (v t y)) = v (s+t) y
  invariant t y a (m : (c.binary t).Mat (c.binary t)) :
    Live m → T.map (F.map _ _ m) ((v t y).ge a) ≤ (v t y).ge a

private lemma score_add {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {m n p : Meter L ℝ}
    (h : m.Joint n ∧ (m.prod n).Read p (fun x => x.1 + x.2)) :
    p.score = m.score + n.score := by
  rw [← h.2.map_eq, Meter.score_map_add, h.1.fst_prod, h.1.snd_prod]

public lemma prism {T : WireSys C} [T.Complete]
    (h : ∀ t, S.mass (F (c.binary t)) = 1)
    (σ : (b.room h).Shift T) : Nonempty (Prism F E T) := by
  choose f r using fun t y => σ.exists_rel (b.clear h t y) (h t)
  have ok t y : (f t y).score.L2 := by
    rw [Score.L2, Meter.law_score, (r t y).measure, ← Meter.law_score, b.score]
    exact (b.x t y).l2
  let v t y : Score2 (T.pred (F (c.binary t))) := ⟨_, ok t y⟩
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro t y
    unfold v
    rw [Meter.law_score, (r t y).measure]
    exact b.gaussian h t y
  · intro t y z
    apply Score2.toScore_injective
    exact score_add ((r t y).joint_read (r t z) (r t (y+z)) (b.joint ..)
      (b.clear_prod h ..) (b.gen_add ..))
  · intro s t
    obtain ⟨e,a⟩ := b.gen_combine s t
    let d := ((F.mul _ _).trans e.toIsoA).symm
    refine ⟨e, fun y => ?_⟩
    have a' := score_add ((r s y).pair_read (r t y) ((r _ y).iso d) (a y))
    rw [Meter.iso, Meter.cyl, Meter.lcyl, Meter.score_push, Meter.score_push, Meter.score_push] at a'
    have eq : (T.rankIso d).mapScore2 (v (s+t) y) =
        (T.rankCyl _).mapScore2 (v s y) + (T.rankLCyl _).mapScore2 (v t y) :=
      Score2.toScore_injective a'
    rw [← eq]
    exact back d _
  · intro t y a m hm
    unfold v
    rw [Meter.ge_score]
    apply (r t y).sends (r t y)
    rw [← Meter.ge_score, b.score]
    exact b.invariant _ _ _ _ hm

/-! Transport to slot pieces, including naturality upgrade. -/

namespace Prism

variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [LengthComplete D] [TensorMeasured D]

private lemma live {X : PureWire c} [∀ i, Fintype (X.idx i)] [∀ i, DecidableEq (X.idx i)]
    (u : (i : I) → (Matrix (X.idx i) (X.idx i) ℚ)ˣ) :
    Live (W := X) (fun i => u i) :=
  ⟨fun i => ↑(u i)⁻¹,
    funext fun i => by rw [Frame.seq_apply, Units.inv_mul, PureWire.idMat, moveMatrix_id],
    funext fun i => by rw [Frame.seq_apply, Units.mul_inv, PureWire.idMat, moveMatrix_id]⟩

private lemma fixed {P : Frame c D} (h : P.Law) {X} (x : P.Flag X)
    (inv : ∀ a (m : X.Mat X), Live m → (P.map _ _ m).push (x.ge a) ≤ x.ge a)
    (e : P.Iso X X) : carry e.toIsoA x = x := by
  classical
  let (i : I) := Fintype.ofFinite (X.idx i)
  refine Score2.toScore_injective (Score.ext <| funext fun a => eq_of_le_of_rk_ge ?_ ?_)
  · obtain ⟨u,v,p⟩ := h.add_units e.has_hom
    rw [carry_ge, p]
    exact ((WireSys.ofCategory D).map_add_le _ _ (x.ge a)).trans
      (sup_le (inv a _ (live u)) (inv a _ (live v)))
  · change _ ≤ rk (carryRank e.toIsoA (x.ge a))
    rw [RankHom.rk_apply]
    exact le_of_eq (one_mul _).symm

private lemma any_iso {P : Frame c D} (h : P.Law) {X Y} (x : P.Flag X) (y : P.Flag Y)
    (inv : ∀ a (m : Y.Mat Y), Live m → (P.map _ _ m).push (y.ge a) ≤ y.ge a)
    (e : P.Iso X Y) (ok : carry e.toIsoA x = y) (e' : P.Iso X Y) : carry e'.toIsoA x = y := by
  subst y
  have hy := fixed h _ inv (h.trans e.symm e')
  change carry (e.toIsoA.symm.trans e'.toIsoA) _ = _ at hy
  rwa [carry_trans, carry_symm_carry] at hy

variable (G : TFun C D)

private lemma carry_iso {X Y} (e : IsoA X Y) (x : Score2 (Sb (G X))) :
    carry (G.iso e) x = (G.wireSys.rankIso e).mapScore2 x := rfl

private lemma carry_cyl {X} (Y) (x : Score2 (Sb (G X))) :
    carry (G.mul X Y) (x.cyl (G Y)) = (G.wireSys.rankCyl Y).mapScore2 x := rfl

private lemma carry_lcyl (X) {Y} (y : Score2 (Sb (G Y))) :
    carry (G.mul X Y) (y.lcyl (G X)) = (G.wireSys.rankLCyl X).mapScore2 y := by
  refine Score2.toScore_injective (Score.ext <| funext fun a => Eq.symm ?_)
  refine ((WireSys.ofCategory D).pull_lcyl G X (y.ge a)).trans ?_
  exact congrArg (G.mul X Y).hom.push (TensorPP.ofCategory_lcyl D (G X) (y.ge a))

private lemma carry_pack {X Y Z} (e : F.Iso (X.tensor Y) Z)
    (x : Score2 (Sb (G (F X)))) (y : Score2 (Sb (G (F Y)))) :
    carry (e.push G).toIsoA ((F.push G).pack X Y x y) =
      (G.wireSys.rankIso ((F.mul X Y).trans e.toIsoA)).mapScore2
        ((G.wireSys.rankCyl _).mapScore2 x + (G.wireSys.rankLCyl _).mapScore2 y) := by
  change carry (G.iso e.toIsoA)
    (carry ((G.mul _ _).trans (G.iso (F.mul _ _))) (x.tensor y)) = _
  rw [carry_trans, ← carry_trans, Score2.tensor_def, carry_add, carry_cyl, carry_lcyl]
  have p : G.iso ((F.mul X Y).trans e.toIsoA) =
      (G.iso (F.mul X Y)).trans (G.iso e.toIsoA) :=
    IsoA.ext (G.map_seq _ _)
  rw [← p]
  exact carry_iso ..

variable {G}

omit [InnerProductSpace ℝ E] in
public lemma pieces (p : Prism F E G.wireSys) (h : F.Law) :
    Nonempty (SlotPieces (F.push G) E) := by
  refine ⟨fun y t => p.v t y, fun y t => p.law t y, ?_, fun y z => p.add 1 y z⟩
  rintro y s t _ rfl
  obtain ⟨e,eq⟩ := p.combine s t
  exact any_iso (h.push G) _ _ (p.invariant _ _) (e.push G)
    ((carry_pack G e _ _).trans (eq y))

end Prism
end OAI.ArithmeticGeometry.Langlands.LAND.Beam
