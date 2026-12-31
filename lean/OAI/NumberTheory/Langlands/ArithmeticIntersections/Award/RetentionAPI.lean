module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cheap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Junction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry.Enamel
public import OAI.NumberTheory.Langlands.Drawing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleRow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScaleBudget
public import OAI.NumberTheory.Langlands.RowFun.RowSGFunctor
import OAI.NumberTheory.Langlands.EN.Print.PrintPull
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Rays
import OAI.NumberTheory.Langlands.ArithmeticIntersections.JunctionOps
import OAI.NumberTheory.Langlands.GaussianPair
import OAI.NumberTheory.Langlands.Budget
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.Row.GenericMetric
import OAI.NumberTheory.Langlands.RankedScoreGrid
import OAI.NumberTheory.Langlands.DiffLaw
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.GaussianPair.PairLim

/-! # Generic retention after restoring scores

P1 fixed:retention. A retained display of geometry `G` is an isometric
print, with the centered Gaussian pair laws prescribed by the cone pairing,
and with all cuts of height zero.

* Given a Gaussian lift and **any** time, the whole cheap geometry has
  such a display, by restoring (dividing out) the dilation. It uses the
  very same whole registers there.
* Given a passage (with one place) and a family of retained displays (of one fixed geometry),
  there's a retained display at the other end. It's compatible on all cuts,
  under monoidal register bridges.
* Changing units maintains a display — again, after restoring the scores.
* By repetition this applies at rate one on finite alphabets.

Thus in particular, keeping the original states and not requiring any new
ones, we retain their split projection with regrouping, speeds, control,
and prediction estimates. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open EN Lab Arith Selection _root_.MeasureTheory ProbabilityTheory

variable {K : LabelKit} {R : Arith}

structure Award [Coherent R] (G : Geo K) (F : Regs K.groupoid R) where
  pic : Print G R.generic F.toSGFun 1
  joint {A} (x y : State G A) :
    GaussianPair
      (((F.row A).toScore (pic x)).toScore.pairLaw ((F.row A).toScore (pic y)))
      (dist x 0 ^ 2) (dist y 0 ^ 2) (pairing x y)
  free {A} (x : State G A) : R.rowCost (pic x) = 0

namespace Award

variable {G : Geo K}

section
variable [Coherent R] {F : Regs K.groupoid R} (D : Award G F) {A : Lab K}

def score (x : State G A) : Score2 (F.row A).bdl.Cut := (F.row A).toScore (D.pic x)

theorem dist_eq (x y : State G A) : dist (D.pic x) (D.pic y) = dist x y := by
  simpa using D.pic.dist_sq x y

theorem marginal (x : State G A) :
    (D.score x).law = gaussianReal 0 (dist x 0 ^ 2).toNNReal := by
  apply Eq.trans _ (D.joint x x).map_fst
  rw [((D.score x).toScore.realizes_fst (D.score x)).law, Score.law_pairGrid]
  rfl

private theorem level (x : State G A) : LevelBudget (D.pic x) 0 :=
  level_zero (F.dim _) (F.neutral _) (D.free _)

theorem clear (x : State G A) (s) : (F.row A).bdl.d ((D.score x).ge s) = 0 := by
  refine le_antisymm ((F.neutral _).nonpos _) ?_
  simpa [score] using EReal.neg_le.mp (D.level x s)

theorem pulled {L : LabelKit} (f : KitFun L K) :
    ∃ d : Award (G.pull f) (F.pull f.sg),
      ∀ A (x : State (G.pull f) A), d.pic x = D.pic (repeated x) :=
  ⟨⟨D.pic.pull f,
    fun x y => D.joint (repeated x) (repeated y),
    fun x => D.free (repeated x)⟩, fun _ _ => rfl⟩
end

/-- Take all the whole free registers with their **restored** scores. -/
theorem original [HaveSys] [Coherent R] {N : Sky K R} [N.Good]
    (L : GLift N) [L.Sound] (t : PosReal) :
    ∃ D : Award N.cheap (L.regs t),
      ∀ A (x : State N.cheap A),
        D.score x = (L.flag t (N.saved x)).scale (√t.val)⁻¹ := by
  let r := (√t.val)⁻¹
  have hr : 0 ≤ r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h : t.val * r^2 = 1 := by
    rw [show r = (√t.val)⁻¹ from rfl, inv_pow, Real.sq_sqrt t.prop.le, mul_inv_cancel₀ t.prop.ne']
  let p := (L.gen t).precomp N.saved
  let q : Print N.cheap R.generic (L.regs t).toSGFun 1 := {
    app x := p (dilate r x)
    dist_sq x y := by
      rw [p.dist_sq, dist_dilate x y hr, mul_pow, ← mul_assoc, h]
      rfl
    map_zero _ := by rw [dilate_zero, p.map_zero]
    centered _ := p.centered _
    map_push _ _ := by rw [← push_dilate, p.map_push]
    map_tens _ _ := by rw [dilate_tens, p.map_tens] }
  have hj {A} (x y : State N.cheap A) :
      GaussianPair
        (((L.row t A).toScore (q x)).toScore.pairLaw ((L.row t A).toScore (q y)))
        (dist x 0 ^ 2) (dist y 0 ^ 2) (pairing x y) := by
    let a := dilate r x
    let b := dilate r y
    have hv (z : State N.cheap A) :
        t.val * dist (dilate r z) 0 ^ 2 = dist z 0 ^ 2 := by
      rw [dist_dilate_zero _ hr, mul_pow, ← mul_assoc, h, one_mul]
    have hp : t.val * pairing (dilate r x) (dilate r y) = pairing x y := by
      rw [pairing_dilate _ _ hr, pairing_comm, pairing_dilate _ _ hr, pairing_comm,
        ← mul_assoc r, ← sq, ← mul_assoc, h, one_mul]
    rw [← hv x, ← hv y, ← hp]
    exact GLift.Sound.pairLaw (G := L) t (N.saved a) (N.saved b)
  have hk {A} (x : State N.cheap A) : R.rowCost (q x) = 0 := by
    change R.rowCost (L.gen t (N.saved (dilate r x))) = 0
    rw [GLift.Sound.height, N.height_saved, mul_zero]
  refine ⟨⟨q, hj, hk⟩, fun A x => ?_⟩
  change (L.row t A).toScore (p (dilate r x)) = _
  rw [p.map_dilate, Row.toScore_dilate, Score2.dilate_eq]
  rfl

@[implicit_reducible] def rescaled (c : PosReal) (F : Regs K.groupoid R) :
    Regs K.groupoid (R.scale c) where
  toSGFun := F.toSGFun.seq (R.scaleRow c).asSGFun
  neutral A := (F.neutral A).scale c
  dim A := F.dim A

/-- After a unit change, the exact same scores still give a display. -/
theorem resize [Coherent R] {F : Regs K.groupoid R} (D : Award G F)
    (c : PosReal) [Coherent (R.scale c)] :
    ∃ E : Award G (rescaled c F), ∀ A (x : State G A), E.score x = D.score x := by
  let F' := rescaled c F
  let q : Print G (R.scale c).generic F'.toSGFun 1 := {
    app x := D.pic x
    map_zero := D.pic.map_zero
    centered := D.pic.centered
    dist_sq := D.pic.dist_sq
    map_push := D.pic.map_push
    map_tens {A B} x y := by
      show _ = (R.scale c).generic.act
        ((Row.Iso.refl _).trans ((R.scaleRow c).rowIso (F.mulIso A B))) _
      rw [Row.Iso.refl_trans]
      exact D.pic.map_tens x y }
  have h {A} (x : State G A) : LevelBudget (q x) 0 := by
    intro s
    rw [mul_zero, EReal.coe_zero]
    change -((F.row A).bdl.scale c).d ((D.score x).ge s) ≤ _
    rw [Bundle.d_scale, D.clear, mul_zero, neg_zero]
  refine ⟨⟨q, D.joint, ?_⟩, fun _ _ => rfl⟩
  intro A x
  apply le_antisymm _ ((R.scale c).rowCost_nonneg (F'.neutral _) _)
  simpa using (h x).cost (F'.dim _) (F'.neutral _) le_rfl

open Carry _root_.Filter

variable {I : Type} {U : UFrame I} {V : I → Arith} {p : Passage U V R}

/-- Hence we may fix any junction to display on its transported rows. -/
theorem junction (p : Passage U V R) (F : ∀ i, Regs K.groupoid (V i)) :
    ∃ F' : Regs K.groupoid R, Nonempty (Junction p F F') :=
  exists_junction ..

variable [∀ i, Full (V i)] [Full R]
  {F : ∀ i, Regs K.groupoid (V i)} {F' : Regs K.groupoid R}

section
variable {Gs : I → Geo K} (D : ∀ i, Award (Gs i) (F i)) (j : Junction p F F')

open scoped _root_.Topology

/-- Varying-source version through a system of norm-preserving representatives. -/
theorem cross [HaveSun] [Enamel]
    (Rep : ∀ {A : Lab K}, (∀ i, State (Gs i) A) → State G A → Prop)
    (exists_rep : ∀ A (x : State G A), ∃ s, Rep s x)
    (push_rep : ∀ {A B} (e : Gate A B) {s} {x : State G A},
      Rep s x → Rep (fun i => push e (s i)) (push e x))
    (tensor_rep : ∀ {A B} {s t} {x : State G A} {y : State G B},
      Rep s x → Rep t y → Rep (fun i => tens (s i) (t i)) (tens x y))
    (size : ∀ {A s} {x : State G A}, Rep s x → ∀ i, dist (s i) 0 = dist x 0)
    (metric : ∀ {A s t} {x y : State G A}, Rep s x → Rep t y →
      Tendsto (fun i => dist (s i) (t i)) U.f (𝓝 (dist x y)))
    {v : ∀ i, (V i).Place} {w : R.Place} (br : PlaceBridge p v w) :
    ∃ E : Award G F', ∀ A s (x : State G A), Rep s x →
      (j.row A).Drawing (fun i => (D i).pic (s i)) (E.pic x) := by
  let Shows {A} (x : State G A) (z : R.generic (F'.row A)) :=
    ∃ s, Rep s x ∧ (j.row A).Drawing (fun i => (D i).pic (s i)) z
  -- With exact squared norm, all marginals coincide; transport cuts in full.
  have draw {A s} {x : State G A} (hx : Rep s x) :
      ∃ z, (j.row A).Drawing (fun i => (D i).pic (s i)) z := by
    have disp (i) : displacement 0 ((D i).pic (s i)) =
        gaussianReal 0 (dist x 0 ^ 2).toNNReal := by
      rw [← Row.diffLaw_toScore_of_dim_one _ ((F i).dim A), Row.toScore_zero, ← size hx i]
      exact (Score.diffLaw_zero _).trans ((D i).marginal _)
    refine (j.row A).draw (fun i => (F i).dim A) (F'.dim A)
      (c := dist x 0 ^ 2) disp (fun i => ?_) (.inl fun i => (D i).level _)
    nth_rw 1 [← (D i).pic.map_zero A]
    rw [(D i).dist_eq, size hx]
  -- Read survival rectangles off these transported cuts.
  have joint {A} {x y : State G A} {z z'} (hx : Shows x z) (hy : Shows y z') :
      GaussianPair (((F'.row A).toScore z).toScore.pairLaw ((F'.row A).toScore z'))
        (dist x 0 ^ 2) (dist y 0 ^ 2) (pairing x y) := by
    obtain ⟨s, hs, hz⟩ := hx
    obtain ⟨t, ht, hz'⟩ := hy
    have hc : Tendsto (fun i => pairing (s i) (t i)) U.f (𝓝 (pairing x y)) := by
      simp_rw [pairing, size hs, size ht]
      exact (tendsto_const_nhds.sub ((metric hs ht).pow 2)).div_const 2
    have hp (i) := (D i).joint (s i) (t i)
    simp_rw [size hs, size ht] at hp
    refine GaussianPair.limit_rectangles (U := U.ultra) hp hc (fun a b => ?_)
    simp_rw [Score.pairLaw_real_Ici_prod_Ici]
    exact ((hz.levels a).inf (hz'.levels b)).tendsto_rk
  have pair {A} {x y : State G A} {z z'} (hx : Shows x z) (hy : Shows y z') :
      pairing z z' = pairing x y := by
    have h : pairing ((F'.row A).toScore z) ((F'.row A).toScore z') = pairing x y := by
      rw [Score2.pairing_eq]
      exact (joint hx hy).cross
    rwa [Row.pairing_toScore, F'.dim, one_mul] at h
  have dis {A} {x y : State G A} {z z'} (hx : Shows x z) (hy : Shows y z') :
      dist z z' ^ 2 = dist x y ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq x y, pair hx hy]
    simp_rw [← pairing_self, pair hx hx, pair hy hy]
  have showable (A) (x : State G A) : ∃ z, Shows x z := by
    obtain ⟨s, hs⟩ := exists_rep _ x
    obtain ⟨z, h⟩ := draw hs
    exact ⟨z, s, hs, h⟩
  -- Hence a drawing is independent of representative.
  choose u hu using showable
  have draws {A s} {x : State G A} (hx : Rep s x) :
      (j.row A).Drawing (fun i => (D i).pic (s i)) (u A x) := by
    obtain ⟨z, hz⟩ := draw hx
    have he : z = u A x := by simpa using dis (show Shows x z from ⟨s, hx, hz⟩) (hu A x)
    rwa [he] at hz
  -- Gates and products pass by testing through one place at all dilations.
  have rays {A s} {x : State G A} (hx : Rep s x) := br.rays (draws hx)
  choose r hr using exists_rep
  obtain ⟨i₀⟩ := NeBot.nonempty U.f
  let q : Print G R.generic F'.toSGFun 1 := {
    app := u _
    dist_sq x y := by simpa using dis (hu _ x) (hu _ y)
    map_zero A := by
      have h := pair (hu A 0) (hu A 0)
      rw [pairing_self, pairing_self] at h
      simpa using h
    centered x := by
      rw [LMS.centered_iff_rk, ← (draws (hr _ x)).rank i₀, ← LMS.centered_iff_rk]
      exact (D i₀).pic.centered _
    map_push e x :=
      (rays (push_rep e (hr _ x))).agree ((rays (hr _ x)).act (j.iso e))
        (.of_forall fun i => (D i).pic.map_push e _)
    map_tens x y :=
      (rays (tensor_rep (hr _ x) (hr _ y))).agree
        (((rays (hr _ x)).mul (rays (hr _ y))).act (j.mul _ _))
        (.of_forall fun i => (D i).pic.map_tens _ _) }
  refine ⟨⟨q, fun x y => joint (hu _ x) (hu _ y), ?_⟩, fun _ _ _ => draws⟩
  intro A x
  apply le_antisymm _ (R.rowCost_nonneg (F'.neutral A) _)
  change R.rowCost (u A x) ≤ 0
  simpa using ((draws (hr A x)).budget (fun i => (D i).level _)).cost
    (F'.dim A) (F'.neutral A) le_rfl

end

variable (D : ∀ i, Award G (F i)) (j : Junction p F F')

/-- Display transported through any passage with one place transported
(in particular, any Relay). -/
theorem onward [HaveSun] [Enamel]
    {v : ∀ i, (V i).Place} {w : R.Place} (br : PlaceBridge p v w) :
    ∃ E : Award G F', ∀ A (x : State G A),
      (j.row A).Drawing (fun i => (D i).pic x) (E.pic x) := by
  obtain ⟨E, h⟩ := cross D j (G := G) (fun s x => s = fun _ => x)
    (fun _ _ => ⟨_, rfl⟩)
    (by rintro _ _ _ _ _ rfl; rfl)
    (by rintro _ _ _ _ _ _ rfl rfl; rfl)
    (by rintro _ _ _ rfl _; rfl)
    (by rintro _ _ _ _ _ rfl rfl; exact tendsto_const_nhds)
    br
  exact ⟨E, fun _ _ => h _ _ _ rfl⟩

end Award

end OAI.NumberTheory.Langlands.ArithmeticIntersections
