module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est.Box

/-!
# Response bounds

At the level of orders in X we can neglect derivative leakage.
Construct the dual tests; their signals are those of the moment model,
up to that leakage. This supplies the input for the wage allocation.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est

open scoped ContDiff
open Sums Real MeasureTheory Filter

open Classical

namespace Data
variable (D : Data) (k : ℕ)

/-- Project to the real or imaginary part if needed. -/
def proj : ℂ →L[ℝ] ℂ :=
  if D.real then
    Complex.ofRealCLM.comp (if k%2 = 0 then Complex.reCLM else Complex.imCLM)
  else ContinuousLinearMap.id ℝ ℂ

lemma proj_real (r : D.real) (z) : (D.proj k z).im = 0 := by rw [proj, _root_.ite_eq_left r]; rfl

lemma proj_le (z) : ‖D.proj k z‖ ≤ ‖z‖ := by
  unfold proj
  split
  · rw [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      Complex.norm_real, Real.norm_eq_abs]
    split
    · exact Complex.abs_re_le_norm z
    · exact Complex.abs_im_le_norm z
  · exact le_rfl

lemma tilt_proj (p : Box) {ψ : ℝ → ℂ} (hp : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (j : ℕ) :
    tilt D.c p.X ((D.proj k) ∘ ψ) j = D.proj k (tilt D.c p.X ψ j) := by
  by_cases r : D.real
  · exact tilt_map _ (D.im r) p.xpos hc (subset_tsupport ψ) hp j
  · rw [proj, _root_.ite_eq_right r]; rfl

lemma proj_phase (j : ℕ) : ‖D.proj k ((-Complex.I)^j)‖ =
    if (D.real → j%2 = k%2) then (1:ℝ) else 0 := by
  have hk : k%2 = 0 ∨ k%2 = 1 := by omega
  induction j using Nat.twoStepInduction with
  | zero | one => by_cases r : D.real <;> rcases hk with hk|hk <;> simp [proj, r, hk]
  | more j ih _ =>
    rw [pow_add, neg_sq, Complex.I_sq, mul_neg_one, map_neg, norm_neg, ih]
    simp

lemma proj_signal (p : Box) (f : Smooth) (u : C(ℝ, ℝ)) (hm : 0 < p.M D f) (j : ℕ) :
    ‖D.proj k (p.lead D f (p.kern D f u) j)‖ =
      p.Y ^ j * p.M D f * signal (p.E D f) D.real k j u := by
  rw [p.lead_kern D f u hm, mul_comm, ← Complex.real_smul, map_smul, norm_smul,
    Real.norm_eq_abs, proj_phase, abs_mul, abs_mul, abs_pow,
    p.abs_z, abs_of_pos hm, signal]
  split <;> ring

end Data

namespace Box

/-- Our dual test. -/
def psi (p : Box) (D : Data) (f : Smooth) (k : ℕ) (u : C(ℝ, ℝ)) :=
  D.proj k ∘ packet f p.I (p.kern D f u)

lemma supp_psi (p : Box) (D : Data) (f : Smooth) (k : ℕ) (u : C(ℝ, ℝ)) :
    Function.support (p.psi D f k u) ⊆ tsupport f :=
  supp_map (D.proj k) (packet_support.trans (subset_tsupport f))

lemma psi_ready (D : Data) (f : Smooth) (k n : ℕ) :
    ∃ C > (0:ℝ), ∀ (p : Box) (u : C(ℝ, ℝ)), p.E D f (u ^ 2) ≤ 2 →
      Ready D.real n C p.Y (p.psi D f k u) := by
  obtain ⟨L,hL⟩ := IsCompact.bddBelow f.compact
  obtain ⟨R,hR⟩ := IsCompact.bddAbove f.compact
  obtain ⟨A,hA,h⟩ := packet_bounds f.smooth f.compact n
  let C := max (2*A) (max (-L) R)
  have hC : 2*A ≤ C := le_max_left ..
  refine ⟨C, lt_of_lt_of_le (by positivity) hC, ?_⟩
  intro p u hu
  specialize h p.Y p.hy p.I p.zone _ (p.kern_cont D f u)
  have hl := p.kern_bound D f u hu
  have hp := packet_contDiff f.smooth p.zone.compact (p.kern_cont D f u)
  refine ⟨(D.proj k).contDiff.comp hp, (p.supp_psi D f k u).trans ?_,
    fun r _ => D.proj_real k r _, ?_, ?_⟩
  · intro t ht
    exact ⟨le_trans (neg_le.mp (le_max_of_le_right (le_max_left ..))) (hL ht),
      (hR ht).trans (le_max_of_le_right (le_max_right ..))⟩
  · refine (l2_mono (hp.continuous.memLp_of_hasCompactSupport (packet_compact f.compact))
      (Eventually.of_forall fun _ => D.proj_le k _)).trans ?_
    have lo := (h 0 (Nat.zero_le _)).1
    rw [iteratedDeriv_zero, pow_zero, mul_one] at lo
    exact lo.trans ((mul_le_mul_of_nonneg_left hl hA.le).trans
      (by rw [mul_comm]; exact hC))
  · intro j hj t
    rw [psi, D_map _ hp]
    refine (D.proj_le _ _).trans (((h j hj).2 t).trans ?_)
    have := p.ypos
    calc
      _ ≤ √p.Y * (A * p.Y ^ j * 2) := by gcongr
      _ = (2*A) * p.Y ^ (j+1/2 : ℝ) := by
        rw [rpow_add p.ypos, rpow_natCast, ← sqrt_eq_rpow]
        ring
      _ ≤ _ := by gcongr

variable (p : Box) (D : Data) (f : Smooth)

lemma psi_bound (k : ℕ) (u : C(ℝ, ℝ)) (hm : 0 < p.M D f) (j : ℕ) :
    abs (‖tilt D.c p.X (p.psi D f k u) j‖ -
      p.Y ^ j * p.M D f * signal (p.E D f) D.real k j u) ≤
    ‖p.out D f (p.kern D f u) j - p.lead D f (p.kern D f u) j‖ := by
  rw [psi, D.tilt_proj k p
      (packet_contDiff f.smooth p.zone.compact (p.kern_cont D f u)) (packet_compact f.compact),
    ← D.proj_signal k p f u hm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← map_sub]
  exact D.proj_le _ _

lemma psi_mass (hm : 0 < p.M D f) :
    ‖test D.c p.X (p.psi D f 0 1)‖ = p.M D f := by
  have h := p.psi_bound D f 0 1 hm 0
  rw [out_zero _ _ _ (p.kern_cont D f _)] at h
  simpa [signal, p.E_one D f hm, tilt, sub_eq_zero] using h

end Box

/-- A series of bands, indexed along our ultrafilter. -/
structure Tape (ι : Type) where
  ultra : Ultrafilter ι
  p : ι → Box
  goes : Tendsto (fun i => (p i).X) ultra atTop

namespace Tape
variable {ι : Type} (t : Tape ι)

def s : Scale ι := ⟨t.ultra, fun i => (t.p i).X, t.goes⟩
def Y i := (t.p i).Y

def mass (D : Data) (f : Smooth) (i) := (t.p i).M D f
def tax (D : Data) (f : Smooth) (i) := (t.p i).tax D f
def load (D : Data) (f : Smooth) (i) := (t.p i).load D f

variable {a b : ℝ} {D : Data}

/-- Main analytic accounting: proof by derivative induction. If output
bands (also under differentiation of f) have exponent ≤ b, the error
when replacing the response by its no-leakage term saves a full frequency
factor compared with the nominal main-term order using b. -/
lemma leakage (ha : 0 ≤ a) (hY : t.s.Level t.Y a)
    (hm : ∀ f, t.s.Up (t.mass D f) b)
    (j : ℕ) (f : Smooth)
    (g : ι → ℝ → ℂ) (hg : ∀ i, Continuous (g i))
    (v : ℝ) (h : t.s.Up (fun i => l2 (g i) (t.p i).μ) v) :
    t.s.Up (fun i => ‖(t.p i).out D f (g i) j‖) (b + v + j*a) ∧
    t.s.Up (fun i => ‖(t.p i).out D f (g i) j - (t.p i).lead D f (g i) j‖)
      (b + v - a + j*a) := by
  induction j generalizing f g v with
  | zero =>
    simp only [Box.out_zero _ _ _ (hg _), Nat.cast_zero, zero_mul, add_zero,
      sub_self, norm_zero]
    refine ⟨?_, t.s.up_zero _⟩
    exact ((hm f).mul h (Eventually.of_forall (fun i => (t.p i).M_nonneg _ _))).mono
      (Eventually.of_forall fun i => (t.p i).lead_bound D f (hg i))
  | succ j ih =>
    have hs : t.s.Up (fun i => l2 (Box.hit (g i)) (t.p i).μ) (a+v) :=
      ((hY.mul_up h).const_mul (by norm_num : (0:ℝ) ≤ 2)).mono
        (Eventually.of_forall fun i => (t.p i).hit_le (hg i))
    obtain ⟨lead,err⟩ := ih f _ (fun i => Box.hit_cont (hg i)) _ hs
    have diff := (ih f.diff g hg v h).1
    rw [Nat.cast_add, Nat.cast_one]
    constructor
    · refine ((diff.weaken ?_).add (lead.weaken ?_)).mono
        (Eventually.of_forall fun i => ?_)
      · linarith
      · linarith
      · rw [Box.out_succ _ _ _ (hg i)]; exact norm_add_le _ _
    · refine ((diff.weaken ?_).add (err.weaken ?_)).mono
        (Eventually.of_forall fun i => ?_)
      · linarith
      · linarith
      · rw [Box.out_succ _ _ _ (hg i), Box.lead_succ, add_sub_assoc]
        exact norm_add_le _ _

lemma dual {f : Smooth} {m : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hz : D.Z * a < 1)
    (hY : t.s.Level t.Y a) (hb : ∀ g, t.s.Up (t.mass D g) b)
    (hm : t.s.Level (t.mass D f) m) :
    Dual D t.s (fun i => (t.p i).E D f) t.Y (t.mass D f) a m (b-a) := by
  refine ⟨ha, ha', hz, ?_, hY, hm, ?_⟩
  · filter_upwards [hm.down.pos, (t.s.up_const 1).lt hY.down ha] with i hi hy
    exact (t.p i).law D f hy hi
  intro k u hu
  refine ⟨fun i => (t.p i).psi D f k (u i), fun n => ?_, fun j => ?_⟩
  · obtain ⟨C,hC,h⟩ := Box.psi_ready D f k n
    exact ⟨C,hC,hu.mono fun i hi => h _ _ hi⟩
  · have h : t.s.Up (fun i => l2 ((t.p i).kern D f (u i)) (t.p i).μ) 0 :=
      (t.s.up_const 2).mono (hu.mono fun i hi => (t.p i).kern_bound D f (u i) hi)
    have up := (t.leakage ha.le hY hb j f _ (fun i => (t.p i).kern_cont D f (u i)) 0 h).2
    rw [add_zero] at up
    exact up.mono (hm.down.pos.mono fun i hi => (t.p i).psi_bound D f k (u i) hi j)

lemma tax_up (D : Data) (f : Smooth) (hY : t.s.Level t.Y a) :
    t.s.Up (t.tax D f) (maxBeta D.Z * a / 2) :=
  (((hY.rpow (maxBeta D.Z / 2)).up.const_mul (show (0:ℝ) ≤ 3 by norm_num)).mono
    (Eventually.of_forall fun i => (t.p i).tax_ub D f)).weaken (by linarith)

/-- Central step. Suppose 0 < a < 1 with Za < 1. Take any crude
upper power bound. Then actually α - 1/2 + aB is an upper power bound
for every f. -/
theorem improve
    (ha : 0 < a) (ha' : a < 1) (hz : D.Z * a < 1)
    (hY : t.s.Level t.Y a) (hb : ∀ g, t.s.Up (t.load D g) b) (f₀ : Smooth) :
    t.s.Up (t.load D f₀) (D.α - 1/2 + a * B D.Z) := by
  intro r hr
  obtain ⟨r',hr',hr''⟩ := exists_between hr
  rcases t.s.up_or_down (t.load D f₀) r' with h|h
  · exact h hr''
  exfalso
  obtain ⟨η,he,hη⟩ := exists_between
    (lt_min (show (0:ℝ) < a/2 by positivity) (sub_pos.mpr hr'))
  obtain ⟨f,w,rw',hw,hmax⟩ := Scale.exists_near hb h he
  have hu := t.tax_up D f hY
  have td : t.s.Down (t.tax D f) 0 :=
    (t.s.level_const zero_lt_one).down.mono (Eventually.of_forall fun i => (t.p i).tax_lb D f)
  obtain ⟨c,hc⟩ := td.exists_level hu
  have hm : t.s.Level (t.mass D f) (w-c) := by
    refine (hw.div hc).congr ?_
    filter_upwards [td.pos] with i hi using mul_div_cancel_left₀ _ hi.ne'
  have global (g) : t.s.Up (t.mass D g) (w+η) :=
    (hmax g).mono (Eventually.of_forall fun i => (t.p i).M_load D g)
  have d := t.dual ha ha' hz hY global hm
  have := d.taxed (fun i => (t.p i).δ D f) (t.tax D f)
    (hm.down.pos.mono fun i hi => (t.p i).variance D f hi)
    (Eventually.of_forall fun i => (t.p i).tax_sq D f) hc (hc.down.le hu)
    he (lt_min_iff.mp hη).1 (by linarith)
  linarith [(lt_min_iff.mp hη).2]

end Tape
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est
