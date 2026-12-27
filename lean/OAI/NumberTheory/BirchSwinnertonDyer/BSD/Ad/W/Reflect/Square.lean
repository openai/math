module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Reflect.Tent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.RSMirror
import Mathlib.MeasureTheory.Group.Integral

/-!
# Translation and sign averages on square torus

Raw sign-sum (not divided by four), Haar normalized translation integral.
On straight runs this probes a field and its mirror. Thus computing
the limit of the integral on straight runs gives their reflection identity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate


namespace W
namespace Reflect
open RS.Torus

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]

section
variable (s : Sample Torus) (f : Torus → X)

def shift (u : Run) (z : Torus) := s.cost (fun t => f (z + u t))

def four (u v : Run) (z : Torus) :=
  (shift s f (u+v) z + shift s f (-u+v) z) +
  (shift s f (u+ -v) z + shift s f (-u+ -v) z)

def mass (runs : Bool → Run) := ∫ z, four s f (runs false) (runs true) z

def row (u v : Run) := ∫ z, shift s f (u+v) z + shift s f (-u+v) z

variable {f}

lemma continuous_shift (hf : Continuous f) (u : Run) :
    Continuous (shift s f u) := by
  refine (j_continuous s.H).comp (continuous_pi fun i => ?_)
  exact hf.comp (continuous_id.add continuous_const)

lemma continuous_four (hf : Continuous f) (u v : Run) :
    Continuous (four s f u v) := by
  unfold four
  have := continuous_shift s hf
  fun_prop

lemma tor_int {h : Torus → ℝ} (hh : Continuous h) : Integrable h :=
  hh.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma shift_same {u v : Run} (c : Torus) (e : ∀ t, u t = c + v t) :
    (∫ z, shift s f u z) = ∫ z, shift s f v z := by
  simpa only [shift,e, ← add_assoc] using
    (integral_add_right_eq_self (μ := volume) (shift s f v) c)

lemma row_same (hf : Continuous f) {u u' : Run} (v : Run)
    (c : Torus) (e : ∀ t, u t = c + u' t) :
    row s f u v = row s f u' v := by
  have hi w := tor_int (continuous_shift s hf w)
  rw [row,row,integral_add (hi _) (hi _),integral_add (hi _) (hi _)]
  exact congrArg₂ _ (shift_same s c fun _ => by simp [e,add_assoc])
    (shift_same s (-c) fun _ => by simp only [Pi.add_apply,Pi.neg_apply,e,neg_add,add_assoc])

lemma four_comm (u v : Run) : four s f u v = four s f v u := by
  funext z
  rw [four,four,add_comm u v,add_comm u (-v),add_comm (-u) v, add_comm (-u) (-v)]
  ring

lemma row_sum (hf : Continuous f) (u v : Run) :
    (∫ z, four s f u v z) = row s f u v + row s f u (-v) := by
  have hi w := tor_int (continuous_shift s hf w)
  exact integral_add ((hi _).add (hi _)) ((hi _).add (hi _))

end

lemma mass_dbl (a k : ℕ) (f : Torus → X) (u : Bool → Run) :
    mass (tray a (k+1)) f (fun b => u b ∘ dbl) = 4 * mass (tray a k) f u := by
  rw [mass,mass, ← integral_const_mul]
  congr 1
  funext z
  unfold four shift
  simp_rw [mul_add, ← cost_dbl]
  rfl

lemma tor_le {g : Torus → ℝ} (hi : Integrable g) {C : ℝ} (h : ∀ z, g z ≤ C) :
    (∫ z, g z) ≤ C := by
  have := probability
  simpa using integral_mono hi (integrable_const C) h

lemma tor_ge {g : Torus → ℝ} (hi : Integrable g) {C : ℝ} (h : ∀ z, C ≤ g z) :
    C ≤ ∫ z, g z := by
  have := probability
  simpa using integral_mono (integrable_const C) hi h

lemma tor_sub {g g' : Torus → ℝ} (hi : Integrable g) (hi' : Integrable g')
    {C : ℝ} (h : ∀ z, |g z - g' z| ≤ C) :
    |(∫ z, g z) - ∫ z, g' z| ≤ C := by
  rw [← integral_sub hi hi']
  exact abs_integral_le_integral_abs.trans (tor_le (hi.sub hi').abs h)

/-! ## Straight runs -/

def rev (x : Torus) : Torus := (x.1,-x.2)

lemma motion_add (z : Torus) : Motion (z + ·) :=
  ⟨isometry_add_left _,fun y => ⟨-z+y,by simp⟩,ét_add z⟩

lemma motion_neg : Motion (fun x : Torus => -x) := by
  refine ⟨Isometry.of_dist_eq dist_neg_neg,fun y => ⟨-y,neg_neg _⟩,fun x => ?_⟩
  obtain ⟨w,rfl⟩ := surjective_proj x
  rw [← (ét_proj _).étAt_comp_iff]
  have h : ÉtAt (fun z => -z) w := étAt_complex.mpr
    ⟨analyticAt_id.neg,by simp⟩
  exact ((ét_proj _).comp h).congr (Eventually.of_forall proj_neg)

lemma motion_rev (z : Torus) : Motion (fun x => toMirror (z + rev x)) := by
  have he (x) : rev (rev x) = x := by simp [rev]
  refine ⟨Isometry.of_dist_eq fun x y => ?_,
    fun y => ⟨rev (-z + ofMirror y),by simp [he]⟩,fun x => ?_⟩
  · rw [Mirror.dist_to,dist_add_left,Prod.dist_eq,Prod.dist_eq (x:=x)]
    simp [rev]
  · have hx := (chart x).étAt (x:=0) (by simp)
    have hy := (chart (z+rev x)).mirror.étAt (x:=0) (by simp)
    rw [show x = chart x 0 by simp, ← hx.étAt_comp_iff]
    refine hy.congr (Eventually.of_forall fun w => ?_)
    simp [rev,add_assoc]
    congr 2
    ext <;> simp [add_comm]

variable {f : Torus → X}

/-- Split the four terms: two motion-transforms, two more with target mirrored. -/
lemma straight_tests {P P' Q : ℝ → Prop}
    (h : ∀ᶠ s in feed Torus, P (s.cost f))
    (h' : ∀ᶠ s in feed (Mirror Torus), P' (s.cost (f ∘ ofMirror)))
    (hr : ∀ a b c d, P a → P' b → P' c → P d → Q ((a+b)+(c+d))) :
    ∀ᶠ s in feed Torus, ∀ z, Q (four s f (straight false) (straight true) z) := by
  filter_upwards [feed_motion h, feed_motion h'] with s hs hs' z
  have e₀ : straight false + straight true = id := by
    ext <;> simp [straight,coord,embed]
  have e₁ : -straight false + straight true = fun x => rev (-x) := by
    ext <;> simp [straight,coord,embed,rev]
  have e₂ : straight false + -straight true = rev := by
    ext <;> simp [straight,coord,embed,rev]
  have e₃ : -straight false + -straight true = fun x => -x := by rw [← neg_add,e₀]; rfl
  rw [four,e₀,e₁,e₂,e₃]
  exact hr _ _ _ _ (hs _ (motion_add z)) (hs' _ ((motion_rev z).comp motion_neg))
    (hs' _ (motion_rev z)) (hs _ ((motion_add z).comp motion_neg))

lemma straight_lim (hf : Continuous f) {d d'}
    (h : Tendsto (fun s => s.cost f) (feed Torus) (𝓝 d))
    (h' : Tendsto (fun s => s.cost (f ∘ ofMirror)) (feed (Mirror Torus)) (𝓝 d')) :
    Tendsto (fun s => mass s f straight) (feed Torus) (𝓝 (2 * (d+d'))) := by
  rw [tendsto_order]
  constructor
  · intro c hc
    obtain ⟨r,hr,h₁⟩ := exists_between hc
    have ha : r/4 + (d-d')/2 < d := by linarith
    have hb : r/4 - (d-d')/2 < d' := by linarith
    filter_upwards [straight_tests (Q:=fun x => r ≤ x)
      ((tendsto_order.mp h).1 _ ha) ((tendsto_order.mp h').1 _ hb)
      (by intros; linarith)] with s hs
    exact hr.trans_le (tor_ge (tor_int (continuous_four s hf ..)) hs)
  · intro c hc
    obtain ⟨r,h₁,hr⟩ := exists_between hc
    have ha : d < r/4 + (d-d')/2 := by linarith
    have hb : d' < r/4 - (d-d')/2 := by linarith
    filter_upwards [straight_tests (Q:=fun x => x ≤ r)
      (P:=fun x => x < _) (P':=fun x => x < _)
      ((tendsto_order.mp h).2 _ ha) ((tendsto_order.mp h').2 _ hb)
      (by intros; linarith)] with s hs
    exact (tor_le (tor_int (continuous_four s hf ..)) hs).trans_lt hr

lemma reflect_of_mass (hf : ∀ z, NiceAt f z)
    (h : Lower f) (h' : Lower (f ∘ ofMirror))
    {I : Type*} {l : Filter I} [l.NeBot] {s : I → Sample Torus}
    (hs : Tendsto s l (feed Torus)) {d : ℝ}
    (hd : Tendsto (fun i => mass (s i) f straight) l (𝓝 (4*d))) :
    FiniteEnergy f ∧ FiniteEnergy (f ∘ ofMirror) ∧
      energy f + energy (f ∘ ofMirror) = 2*d := by
  have hc := continuous_of_nice hf
  have bound {a b} (ha : Certifies f a) (hb : Certifies (f ∘ ofMirror) b) :
      a + b ≤ 2*d + 2 := by
    have he : 2*(a+b-2) ≤ 4*d := by
      refine ge_of_tendsto hd ?_
      filter_upwards [hs.eventually (straight_tests (Q:=fun x => 2*(a+b-2) ≤ x)
        (h ha (sub_one_lt _)) (h' hb (sub_one_lt _))
        (by intros; linarith))] with i hi
      exact tor_ge (tor_int (continuous_four _ hc ..)) hi
    linarith
  have hi : FiniteEnergy f := ⟨_, fun _ ha => (add_zero _).symm.trans_le (bound ha .zero)⟩
  have hj : FiniteEnergy (f ∘ ofMirror) :=
    ⟨_, fun _ hb => (zero_add _).symm.trans_le (bound .zero hb)⟩
  refine ⟨hi,hj,?_⟩
  have e := tendsto_nhds_unique hd ((straight_lim hc (h.tendsto hf hi)
    (h'.tendsto (fun _ => (niceAt_ofMirror ..).mpr (hf _)) hj)).comp hs)
  linarith

end Reflect
end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
