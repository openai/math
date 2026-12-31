module

public import OAI.NumberTheory.Langlands.EN.Patchbay.Writes
public import OAI.NumberTheory.Langlands.EN.Socket.Pole
public import OAI.NumberTheory.Langlands.PassiveLine
import OAI.NumberTheory.Langlands.EN.ReadCap
import OAI.NumberTheory.Langlands.EN.Emit
import OAI.NumberTheory.Langlands.PassiveSmooth

/-!
# Reading horizontal poles by micro pieces

For a written horizontal idempotent, suppose a micro piece refines the
literal writing function, and the complementary piece refines a writing
of the complementary idempotent. Then both pole rays are represented
by readings of the piece. Uses the double saturation in `pair_of_low`;
no advance rate estimate needed.
-/

public section

namespace OAI.NumberTheory.Langlands.EN.Patchbay

open _root_.Filter Lab
open scoped Topology

variable {I : Type} {F : LabelFamily I} {s : ULScale I}
variable (B : Patchbay F s) (X : B.C)
variable {C : ∀ i, Lab (F.K i)}
variable (p : ∀ i, Piece (X.rep.seq i).lab (C i))

private lemma sq_read (t i) :
    (dist (readLine (B.Gs i) (p i) (t * s.T i)) 0 / s.D i)^2 =
      t^2 * (rate (B.Gs i) (C i) / s.R i) := by
  rw [← readLine_zero _ (p i), dist_readLine, sub_zero,
    div_pow, mul_pow, sq_abs, Real.sq_sqrt (rate_nonneg ..),
    mul_pow, s.D_sq, ULScale.H]
  rw [mul_comm (t^2), mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ (s.T_pos i).ne'),
    mul_div_assoc]

private lemma lim_sq {t} {x : State B.G X.rep.obj.lab}
    (hx : B.L.Rep (fun i => readLine (B.Gs i) (p i) (t * s.T i)) x) :
    Tendsto (fun i => t^2 * (rate (B.Gs i) (C i) / s.R i)) F.U.f
      (𝓝 (dist x 0 ^ 2)) :=
  ((GeoUL.RepAt.dist hx (B.L.zero _)).pow 2).congr (B.sq_read X p t)

private lemma lim_exists (t) :
    ∃ x : State B.G X.rep.obj.lab,
      B.L.Rep (fun i => readLine (B.Gs i) (p i) (t * s.T i)) x := by
  apply B.L.exists_lim
  let k := t^2 * rate B.G X.rep.obj.lab
  refine ⟨√(k+1), ?_⟩
  filter_upwards [((B.L.rate X.rep.obj.lab).const_mul (t^2)).eventually_le_const
    (show k < k+1 by simp)] with i hi
  apply Real.le_sqrt_of_sq_le
  rw [sq_read]
  exact (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (rate_piece_le _ (p i)) (s.R_pos i).le) (sq_nonneg _)).trans hi

variable {g g' : ∀ i, X.rep.seq i → X.rep.seq i}

private lemma low {e : Map X.rep.obj.lab X.rep.obj.lab} (he : X.rep.Reps X.rep e g)
    (hp : ∀ᶠ i in F.U.f, ∀ x y, p i x = p i y → g i x = g i y)
    {x : State B.G X.rep.obj.lab} {t : ℝ} (ht : 0 ≤ t)
    (hx : B.L.Rep (fun i => readLine (B.Gs i) (p i) (t * s.T i)) x) :
    Low X.rep.obj (.id _) x 0 ∧ Low X.rep.obj e x t := by
  have nn (i) := mul_nonneg ht (s.T_pos i).le
  constructor
  · have tz : Tendsto (fun i => 0 / s.T i) F.U.f (𝓝 0) := by simp
    exact GeoUL.RepAt.low X.rep.addCursor hx _ (fun _ => .id _) (fun _ => rfl) tz
      (.of_forall fun i => low_readLine _ _ _ _ (nn i))
  · have tl : Tendsto (fun i => (t * s.T i) / s.T i) F.U.f (𝓝 t) :=
      tendsto_const_nhds.congr fun i => (mul_div_cancel_right₀ _ (s.T_pos i).ne').symm
    refine GeoUL.RepAt.low X.rep.addCursor hx e e.seq e.reps_seq tl ?_
    filter_upwards [(e.reps_seq.eq_iff he).mp rfl, hp] with i heq hp
    exact low_value_readLine _ _ _ _ (fun x y h =>
      (congrFun heq x).trans ((hp x y h).trans (congrFun heq y).symm)) (nn i)

variable [Env] {f : Mor (B.tgt X) (B.tgt X)}

lemma rep_poles_chart (hf : IsIdempotentElem f)
    (h : B.Writes X X g f) (h' : B.Writes X X g' (1 - f))
    (hp : ∀ᶠ i in F.U.f, ∀ x y, p i x = p i y → g i x = g i y)
    (hc : ∀ᶠ i in F.U.f, ∀ x y, (p i).compl x = (p i).compl y → g' i x = g' i y)
    (a : Polarity) {t : ℝ} (ht : 0 ≤ t) :
    B.L.Rep (fun i => readLine (B.Gs i) (p i) (a.time (t * s.T i)))
      ((B.S.poles X.tgt).pt a f t) := by
  obtain ⟨e, we, ef⟩ := h
  obtain ⟨e', we', ef'⟩ := h'
  let q i := (p i).compl
  obtain ⟨x, hx⟩ := B.lim_exists X p t
  obtain ⟨y, hy⟩ := B.lim_exists X q t
  obtain ⟨lx, kx⟩ := B.low X p (e := e.toMap) we hp ht hx
  obtain ⟨ly, ky⟩ := B.low X q (e := e'.toMap) we' hc ht hy
  have cost : dist x 0 ^ 2 + dist y 0 ^ 2 = t ^ 2 * rate B.G X.rep.obj.lab := by
    apply tendsto_nhds_unique ((B.lim_sq X p hx).add (B.lim_sq X q hy))
    refine ((B.L.rate X.rep.obj.lab).const_mul _).congr fun i => ?_
    rw [← mul_add, ← add_div, ← rate_piece _ (p i)]
  obtain ⟨ex, ey⟩ := B.S.pair_of_low X.tgt hf ht ef ef' lx kx ly ky cost.le
  cases a with
  | pos =>
    rw [ex]
    exact hx
  | neg =>
    rw [B.S.neg_eq_warm_pos X.tgt hf, ey]
    have hw : Tendsto (fun i => -(t * s.T i) / s.T i) F.U.f (𝓝 (-t)) :=
      tendsto_const_nhds.congr fun i => by
        rw [neg_div, mul_div_cancel_right₀ _ (s.T_pos i).ne']
    refine GeoUL.RepAt.congr (GeoUL.RepAt.warm hy hw) (.of_forall fun i => ?_)
    dsimp only [q, Polarity.time]
    rw [readLine_compl, ← push_warm, warm_tens, warm_anchor]
    simp [readLine]
    rfl

lemma lim_chart {f} (hf : VReg f)
    (h : B.L.Rep (fun i => readLine (B.Gs i) (p i) (1 * s.T i))
      ((B.S.poles X.tgt).pt .pos f 1)) :
    Tendsto (fun i => rate (B.Gs i) (C i) / s.R i) F.U.f
      (𝓝 ((B.S.poles X.tgt).weight f)) := by
  simpa only [one_pow, one_mul, (B.S.poles_valid X.tgt).norm_one _ hf]
    using B.lim_sq X p h

end OAI.NumberTheory.Langlands.EN.Patchbay
