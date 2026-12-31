module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CueAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Dynamic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Gig
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.House
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.CueEcho

/-!
# Tape input from installed high/low scenes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Period
open Real _root_.MeasureTheory Filter _root_.Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {E : GField}

open Arith ProbabilityTheory Dub
open scoped Arena

namespace Gig
variable {B : Base} [HaveSun] [Full B.R] {N : Sky finiteKit B.R}
variable {H : House B N E} (u : Gig H.D ι κ) (G : GLift N)

abbrev audio : Loop B (Dice κ) where
  V := (G.row 1 u.A).bdl
  S := u.scale
  line y r := (G.flag 1 (u.seed y r)).ge 0

omit [HaveSun] in
private lemma gauss_half (σ : NNReal) (h : σ ≠ 0) :
    (gaussianReal 0 σ).real (Set.Ici 0) = 1/2 := by
  have := nullSingletonClass_gaussianReal (μ := 0) h
  have k : (gaussianReal 0 σ).real (Set.Ici 0) = (gaussianReal 0 σ).real (Set.Iic 0) := by
    conv_lhs => rw [show gaussianReal 0 σ = Measure.map (fun x => -x) (gaussianReal 0 σ)
                      by rw [gaussianReal_map_neg,neg_zero]]
    rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Ici]
    congr 2
    ext x
    simp
  have g := measureReal_union_add_inter (μ := gaussianReal 0 σ)
    (s := Set.Iic 0) (t := Set.Ici 0) measurableSet_Ici
  rw [Set.Iic_union_Ici,Set.Iic_inter_Ici,Set.Icc_self,probReal_univ,
    measureReal_def, measure_singleton, ENNReal.toReal_zero] at g
  linarith only [g,k]

variable [Panel] [H.D.Good] [G.Good] {y : ℝ}

private lemma clean (live : u.Live y) {z} (le : max u.scale (exp y) ≤ z) :
    (u.audio G).Clean y z := by
  have := Arena.Good.world (D := H.D)
  let σ := H.D.radius u.s
  have hp : 0 < σ := u.pos
  let f r := H.D.W.height (u.seed y r)
  have nn (r) : 0 ≤ f r := WorldLaw.height_nonneg _
  have m : Measurable f :=
    ((WorldLaw.height_lsc u.A).comp (u.continuous_seed live)).measurable
  let p := gaussianPDFReal 0 (σ^2).toNNReal 0
  have val (r) : -(u.audio G).V.d ((u.audio G).line y r) = p * f r := by
    have e := G.level 1 (u.seed y r) (dist_pos.mp ((u.seed_norm live r).trans_gt hp)) 0
    rw [show (1 : PosReal).val = 1 by rfl, one_mul,EReal.coe_one,one_mul,u.seed_norm live] at e
    exact e
  obtain ⟨cost,fin⟩ := Mean.enn (mul_nonneg hp.le (le_max_of_le_right (exp_pos y).le))
    m.ereal_toENNReal.aemeasurable (u.height live)
  constructor
  · filter_upwards [fin] with r hr
    have eq := val r
    rw [← EReal.coe_toReal (mt EReal.toENNReal_eq_top_iff.mpr hr.ne)
      (ne_of_gt (lt_of_lt_of_le (by simp) (nn r))), ← EReal.coe_mul] at eq
    rw [← Bundle.d_ne_bot, ← neg_neg ((u.audio G).V.d _), eq, ← EReal.coe_neg]
    exact EReal.coe_ne_bot _
  · have pp : 0 ≤ p := gaussianPDFReal_nonneg ..
    refine ((cost.mul pp).mono (Eventually.of_forall fun r => ?_)).trans ?_
    swap
    · have low : p*σ ≤ 1 := by
        simp only [p,gaussianPDFReal,coe_toNNReal _ (sq_nonneg _),sub_self,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
          zero_div, exp_zero,mul_one]
        rw [inv_mul_le_iff₀ (by positivity),mul_one]
        exact le_sqrt_of_sq_le (le_mul_of_one_le_left (sq_nonneg _)
          (by linarith [two_le_pi]))
      rw [← mul_assoc]
      exact (mul_le_of_le_one_left (le_max_of_le_right (exp_pos y).le) low).trans le
    · dsimp only
      rw [Bundle.rd, ← EReal.toReal_neg_eq,val,EReal.toReal_mul,EReal.toReal_coe,
        EReal.toReal_toENNReal (nn r)]
  · apply Eventually.of_forall
    intro r
    change rk ((G.flag 1 _).ge 0) ≤ _
    rw [← Score.law_real_Ici,G.law_flag,u.seed_norm live, gauss_half]
    rw [show (1 : PosReal).val = 1 by rfl, one_mul]
    exact (toNNReal_pos.mpr (pow_pos hp 2)).ne'

end Gig

def post (v : FinPlace E) : Post E := ⟨v.p, v, rfl⟩

lemma post_inj : Function.Injective (post (E := E)) :=
  fun _ _ h => congrArg (fun j : Post E => j.2.val) h

namespace Gig
variable {B : Base} [HaveSun] [Full B.R] {N : Sky finiteKit B.R}
variable {H : House B N E} (u : Gig H.D ι κ) (G : GLift N)
variable [Panel] [H.D.Good] [G.Good] [GLift.CueAPI]

private lemma transmits {x} (live : u.Live x)
    {r : Dice κ} {c ε ε' : ℝ} (cp : 0 < c)
    (bound : c⁻¹ / H.D.radius u.s + c * ε' ≤ ε)
    {y : ℝ} {v : FinPlace E} {d : ℝ} (dp : 0 < d)
    (h : dist (H.D.send (post v) (c*d) (u.seed x r))
        (H.D.send (post v) (c*d) (u.seed y r)) ≤ c*d*ε') :
    (u.audio G).Heard ε r x y v d := by
  have z := cue_echo_unit G (pl B v) (u.seed x r) (u.seed y r)
    (θ := 0) dp cp u.pos (u.seed_norm live r)
  dsimp only at z
  rw [sub_zero] at z
  unfold Loop.Heard
  rw [mul_assoc,← div_le_iff₀' (pl B v).weight_pos]
  apply (z.trans (add_le_add le_rfl h)).trans
  linarith only [mul_le_mul_of_nonneg_left bound dp.le]

lemma dynamic (sound : H.D.Acoustic) : (u.audio G).Dynamic E where
  pos := u.scale_pos
  rank := G.dim ..
  neutral := G.neutral ..
  high := by
    filter_upwards [u.high,tendsto_exp_atTop.eventually (eventually_ge_atTop u.scale)]
      with y live le
    exact u.clean G live (max_le (by linarith [exp_pos y]) (by linarith [exp_pos y]))
  low := by
    filter_upwards [u.low,tendsto_exp_atBot.eventually (ge_mem_nhds u.scale_pos)]
      with y live le
    exact u.clean G live ((max_le le_rfl le).trans
      (show u.scale ≤ 2 * u.scale by linarith [u.scale_pos]))
  echo := by
    intro ε ep
    obtain ⟨c,cp,s⟩ := ((eventually_gt_atTop 1).and
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).eventually (ge_mem_nhds (mul_pos (half_pos ep) u.pos)))).exists
    have p := zero_lt_one.trans cp
    have price : c⁻¹ / H.D.radius u.s + c * (ε / 2 / c) ≤ ε := by
      rw [mul_div_cancel₀ _ p.ne']
      linarith only [(div_le_iff₀ u.pos).mpr s]
    obtain ⟨δ,d,broad⟩ := u.echo sound (div_pos (half_pos ep) p)
    refine ⟨δ/c,div_pos d p,?_⟩
    filter_upwards [u.low,broad] with x lx a
    intro r η t
    filter_upwards [a r η t,u.high] with y h ly
    intro s f misses
    refine le_trans (Finset.sum_le_sum ?_)
      (h.via s post (post_inj.injOn) (fun v => c*f v) ?_)
    · intro v hv
      apply mul_le_mul_of_nonneg_right _ (misses v hv).1.pos.le
      change H.D.W.wt (post v) ≤ c
      rw [Arena.Good.weight]
      refine le_trans (inv_le_one_of_one_le₀ ?_) cp.le
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(post v).snd⟩)
    · intro v hv
      obtain ⟨probe,m⟩ := misses v hv
      refine ⟨mul_pos p probe.pos,fun e => ?_⟩
      have narrow : c*f v ≤ δ * exp x * logPrime v.p := by
        calc
          _ ≤ c * _ := mul_le_mul_of_nonneg_left probe.narrow p.le
          _ = _ := by field_simp
      have near := e probe.split (probe.near.trans (div_le_self d.le cp.le)) narrow
      exact m ⟨u.transmits G lx p price probe.pos near,
        u.transmits G ly p price probe.pos ((dist_comm ..).trans_le near)⟩

end Gig

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Single-site chamber contract
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Period
open Real _root_.MeasureTheory Filter _root_.Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {E : GField}

open Arith ProbabilityTheory Dub
open scoped Arena

namespace Gig
variable {B : Base} [HaveSun] [Full B.R] {N : Sky finiteKit B.R}
variable {H : House B N E} (u : Gig H.D ι κ) (G : GLift N)

variable (D : Deck B E)

open Classical

/-- Reference duration for a color g. -/
def talk (g : E.G) := if g = 1 then u.t else 0

/-- Regret reference. On a nonidentity color, the voice at time zero (i.e. zero). -/
def listener (r : Dice κ) (y : ℝ) (j : Post E) (g : E.G) :=
  H.D.voice (u.band r y) u.z (u.talk g) j

/-- The single-site chamber estimate.
Here T is the large physical duration at center (our strategy needs no uniformity).
Aperture allowed since height ramps can be grown at arbitrary height.
-/
def Spot : Prop :=
  ∀ (j : Post E), u.s.Monitor u.z j.2 →
  ∀ (g : E.G), (g = 1 ∨ g = (j.2.val.arFrob ℚ)⁻¹) →
  ∀ (b : Bar) (y : ℝ) (f : Profile E.G),
    b.len < logPrime j.1 → b.mass E < 1/2 → f.Step →
    (f + b.tile y g).mass ≤ D.w - 1 →
    ∃ seq : ℕ → ℝ, Tendsto seq atTop atTop ∧
      let L := u.audio G
      let v := pl B j.2.val
      ∀ (r : Dice κ) (a : ℝ), 0 < a →
      ∀ (U : (L.T D).Cut), (L.T D).Rational U →
      ∀ (p : ℝ), L.Remote D b seq r U p →
      ∀ ε > 0, ∀ᶠ T : ℝ in atTop,
        ∃ (z : v.system (G.row 1 u.A)) (q : v.Lat (G.row 1 u.A).bdl),
          displacement 0 z = gaussianReal 0 (dist z 0 ^ 2).toNNReal ∧
          G.loc 1 v (u.listener r y j g) = interp 0 z (u.talk g / T) ∧
          q.pt = chop 0 z a ∧ v.scalarLat _ (-a) ≤ q ∧ q ≤ v.scalarLat _ a ∧
          L.test D f (f + b.tile y g) U a j.2.val q ≤ 2 * a * (p + ε)

end Gig

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
