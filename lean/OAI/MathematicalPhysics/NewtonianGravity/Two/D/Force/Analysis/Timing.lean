module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Score
public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Scripts
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.CompDiff
public import OAI.MathematicalPhysics.NewtonianGravity.Trop.Tactic
public import OAI.MathematicalPhysics.NewtonianGravity.Est
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Analysis

open Set hiding pi
open Metric
open Real (pi)
open scoped ContDiff ComplexConjugate OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

section Scales
open Filter

lemma cast_M (s : Setting) : (s.M : ℝ) = 2 ^ s.b := by
  rw [Setting.M, Nat.cast_pow, Nat.cast_ofNat]

lemma M_large {s : Setting} (hs : s.Valid) : s.N ^ (1000 : ℕ) ≤ (s.M : ℝ) := by
  rw [cast_M, Setting.N, ← pow_mul']
  exact pow_le_pow_right₀ (by est) hs.lo

lemma tiny_eq (s : Setting) : s.tiny = (s.M : ℝ)⁻¹ := by rw [cast_M]; rfl

lemma m_pos (s : Setting) : 0 < s.m := Nat.pow_pos (by decide)

lemma cast_m (s : Setting) : (s.m : ℝ) = s.N ^ (300 : ℕ) := by
  rw [Setting.m, Nat.cast_pow, Nat.cast_ofNat, Setting.N, pow_mul']

lemma beat_pos (s : Setting) : 0 < s.beat := Nat.succ_pos _

lemma h_eq (s : Setting) : s.h = (s.N ^ (100 : ℕ))⁻¹ := by
  rw [Setting.h, zpow_neg]; rfl

def refining : Filter Setting :=
  comap Setting.w atTop ⊓ principal {s | s.Valid}

lemma refining_iff {p : Setting → Prop} :
    (∀ᶠ s in refining, p s) ↔ ∃ w₀, ∀ s : Setting, s.Valid → w₀ ≤ s.w → p s := by
  rw [refining, eventually_inf_principal, eventually_comap, eventually_atTop]
  refine exists_congr fun _ => ⟨fun h s hs hws => h _ hws s rfl hs, ?_⟩
  rintro h _ hw s rfl hs
  exact h s hs hw

lemma refining_valid : ∀ᶠ s in refining, s.Valid :=
  refining_iff.mpr ⟨0, fun _ h _ => h⟩

lemma large (z : ℝ) : ∀ᶠ s in refining, z ≤ s.N := by
  obtain ⟨w, hw⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by est : (1 : ℝ) < 2)).eventually (eventually_ge_atTop z))
  exact refining_iff.mpr ⟨w, fun s _ => hw s.w⟩

/-- Some initial cutoff conditions. -/
structure Wide (r : ℕ) (l : Script) (p : Program) (s : Setting) : Prop where
  big : 1024 ≤ s.N
  rad : p.radius ≤ s.N
  len : l.length ≤ s.N
  times : ∀ c ∈ l, |c.2| ≤ s.N
  sep : ∀ g ∈ p.gates, ∀ g' ∈ p.gates, ∀ u ∈ g.dom, ∀ v ∈ g'.dom,
    dist u v ≤ 4 * s.tiny → g = g'
  fact : ((r + 2).factorial : ℝ) ≤ s.N
  two : 2 ^ (r + 2) ≤ s.N
  lip : lipCoeff (r + 1) 1 ≤ s.N

lemma eventually_wide (r : ℕ) (l : Script) {p : Program} (hp : p.Valid) :
    ∀ᶠ s in refining, Wide r l p s := by
  have sep : ∀ᶠ s in refining, ∀ g ∈ p.gates, ∀ g' ∈ p.gates,
      ∀ u ∈ g.dom, ∀ v ∈ g'.dom, dist u v ≤ 4 * s.tiny → g = g' := by
    refine hp.finite.eventually_all.mpr fun g hg =>
      hp.finite.eventually_all.mpr fun g' hg' => ?_
    by_cases h : g = g'
    · exact Eventually.of_forall fun _ _ _ _ _ _ => h
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hm⟩ := ((hp.compact g hg).prod (hp.compact g' hg')).exists_isMinOn
      ((hp.nonempty g hg).prod (hp.nonempty g' hg')) continuous_dist.continuousOn
    have hd : 0 < dist x y := dist_pos.mpr fun he =>
      disjoint_left.mp (hp.inputs hg hg' h) hx (he ▸ hy)
    filter_upwards [large (8 / dist x y), refining_valid] with s hs hv u hu v hv' huv
    have : dist x y ≤ dist u v := hm (show (u, v) ∈ g.dom ×ˢ g'.dom from ⟨hu, hv'⟩)
    exfalso
    trop [hs, this, hd, huv, tiny_eq s, M_large hv, s.one_le_N]
  have times : ∀ᶠ s in refining, ∀ c ∈ l, |c.2| ≤ s.N :=
    (List.finite_toSet l).eventually_all.mpr fun _ _ => large _
  filter_upwards [large 1024, large p.radius, large l.length, times, sep,
    large (r + 2).factorial, large (2 ^ (r + 2)), large (lipCoeff (r + 1) 1)]
    using fun _ => Wide.mk

end Scales

/-- All data up to the point where we select a frequency. -/
structure Lab where
  r : ℕ
  l : Script
  p : Program
  s : Setting
  b : Beacon
  m : Model
  pv : p.Valid
  sv : s.Valid
  good : b.Good (p.env s)
  works : Model.Works r p s m
  wide : Wide r l p s

namespace Lab

variable (x : Lab)

abbrev E := x.p.env x.s

lemma beat_le : x.s.beat ≤ x.s.N ^ (2 : ℕ) := by
  rw [Setting.beat, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  trop [x.sv.hi, x.wide.big, Nat.cast_nonneg (α := ℝ) x.s.b]

lemma tiny_bounds : 0 < x.s.tiny ∧ x.s.tiny ≤ (x.s.N ^ (1000 : ℕ))⁻¹ := by
  trop [tiny_eq x.s, M_large x.sv, x.wide.big]

lemma tiny_le_h : x.s.tiny ≤ x.s.h := by
  trop [x.tiny_bounds, h_eq x.s, x.wide.big]

/-- Properties of the frames during a pulse. -/
structure Sample (l : ℕ) (neg : Bool) (f : ℕ → Frame) : Prop where
  here : x.b.Here x.s l (f 0)
  path : IsWire x.E x.E.mask (Exposed x.s neg |(f 0).diag.1 1|)
    x.s.beat (f 0) (f x.s.beat) f

variable {x} {l i : ℕ} {neg neg' : Bool} {f g : ℕ → Frame}

lemma sample_pulse {u v : Frame} (hp : Pulse x.E x.b neg l u v) :
    ∃ f, f 0 = u ∧ f x.s.beat = v ∧ Sample x l neg f := by
  obtain ⟨here, f, path⟩ := hp
  cases path.start
  cases path.finish
  exact ⟨f, rfl, rfl, here, path⟩

private lemma put_center (u : Frame) : u.put 0 = u.center := by
  rw [Frame.put, mul_zero, add_zero]

lemma Sample.step (hf : Sample x l neg f) (hi : i < x.s.beat) :
    ∃ a ∈ x.p.gates, (f i).center ∈ a.dom ∧ a.go ∘ (f i).put = (f (i + 1)).put ∧
      MapsTo (f i).put x.E.mask a.dom := by
  obtain ⟨a, ha, he, hm⟩ := hop_id_iff.mp (hf.path.step i hi)
  have h0 : (0 : Plane) ∈ x.E.mask :=
    show ‖(0 : Plane)‖ ≤ x.p.radius by rw [norm_zero]; exact x.pv.radius.le
  exact ⟨a, ha, put_center _ ▸ hm h0, he, hm⟩

private lemma mul_pos_one (x : Plane) (t : ℝ) :
    x * pos 1 t = pos 1 (x.1 1 * t) := by
  refine Prod.ext (funext fun j => ?_) (mul_zero _)
  change x.1 j * (Pi.single 1 t : Rn 2) j = (Pi.single 1 (x.1 1 * t) : Rn 2) j
  by_cases h : j = 1
  · rw [h, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]

lemma Sample.start (hf : Sample x l neg f) (hl : l < x.s.m) :
    dist (f 0).center x.b.base ≤ 2 * x.s.tiny := by
  obtain ⟨d, hd, he⟩ := hf.here
  rw [he]
  refine (dist_triangle _ (x.b.pt l) _).trans ?_
  rw [dist_eq_norm, add_sub_cancel_left, pos_norm]
  have hc : dist (x.b.pt l) x.b.base ≤ x.s.tiny := x.good.close l hl
  est [hd, hc]

/-- At the same index, centers stay together through the pulse:
one can compare even readings deep inside a burst against the pilot. -/
lemma Sample.compare (hf : Sample x l neg f) (hg : Sample x l neg' g)
    (hi : i ≤ x.s.beat) :
    dist (f i).center (g i).center ≤ 4 * x.s.tiny := by
  obtain ⟨d, hd, he⟩ := hf.here
  obtain ⟨d', hd', he'⟩ := hg.here
  have hn := ((hf.path.valid _ (Nat.zero_le _)).factor_ne
    (x.p.sigma_pos x.s).ne' 1).1
  obtain ⟨t, ht⟩ : ∃ t, (f 0).diag.1 1 * t = d' - d :=
    ⟨_, mul_div_cancel₀ _ hn⟩
  -- Compare on a formal offset input. This need not be in the availability mask;
  -- the frame-matching equality itself is global.
  let z := pos 1 t
  have bound (i : ℕ) (hi : i ≤ x.s.beat) :
      dist (f i).center ((f i).put z) ≤ 4 * x.s.tiny := by
    rw [dist_comm, Frame.put, dist_eq_norm, add_sub_cancel_left, mul_pos_one, pos_norm]
    trop [ht, hd, hd', (hf.path.inv i hi).ratio]
  suffices (f i).put z = (g i).center by rw [← this]; exact bound i hi
  induction i with
  | zero =>
    rw [Frame.put, mul_pos_one, ht, he, he', add_assoc, ← pos_add, add_sub_cancel]
  | succ i ih =>
    have eq := ih (Nat.le_of_succ_le hi)
    obtain ⟨a, ha, hu, e, -⟩ := hf.step hi
    obtain ⟨b, hb, hv, e', -⟩ := hg.step hi
    obtain rfl := x.wide.sep a ha b hb _ hu _ hv (eq ▸ bound i (Nat.le_of_succ_le hi))
    rw [← e, Function.comp_apply, eq, ← put_center, ← Function.comp_apply (f := a.go), e',
        put_center]

/-- Reference points for sampling. We use a single point for
the first period of every pulse. -/
structure Calibrated (x : Lab) (y : ℕ → ℕ → Plane) : Prop where
  common : ∀ l, y l 0 = y 0 0
  gate : ∀ l < x.s.m, ∀ i < x.s.beat, ∃ a ∈ x.p.gates, y l i ∈ a.dom
  close : ∀ {l neg f}, l < x.s.m → Sample x l neg f → ∀ i < x.s.beat,
    dist (f i).center (y l i) ≤ 4 * x.s.tiny

lemma calibrate (x : Lab) : ∃ y, x.Calibrated y := by
  have h : ∀ l < x.s.m, ∃ n f, x.Sample l n f := by
    intro l hl
    obtain ⟨n, u, v, hp⟩ := x.good.pilot _ hl
    obtain ⟨f, -, -, hf⟩ := sample_pulse hp
    exact ⟨n, f, hf⟩
  let : Nonempty Frame := ⟨⟨0, 0⟩⟩
  choose! n f hf using h
  let j (l i : ℕ) := if i = 0 then 0 else l
  have hm := m_pos x.s
  refine ⟨fun l i => (f (j l i) i).center, fun _ => rfl, ?_, ?_⟩
  · intro l hl i hi
    have hj : j l i < x.s.m := by unfold j; split <;> assumption
    obtain ⟨a, h, h', -⟩ := (hf _ hj).step hi
    exact ⟨a, h, h'⟩
  · intro l neg g hl hg i hi
    unfold j
    split
    · subst i
      refine (dist_triangle_right _ _ x.b.base).trans ?_
      est [hg.start hl, (hf _ hm).start hm]
    · exact hg.compare (hf _ hl) hi.le

variable (x)

def refPt := (calibrate x).choose

lemma calibrated : x.Calibrated x.refPt := (calibrate x).choose_spec

def intercept (l i t : ℕ) : ℝ := x.m.read t (x.refPt l i)

def slope (l i t : ℕ) : ℝ :=
  x.s.h * fderiv ℝ (x.m.read t) (x.refPt l i) (pos 0 1)

lemma slope_common (l t : ℕ) : x.slope l 0 t = x.slope 0 0 t := by
  unfold slope
  rw [x.calibrated.common]

lemma slope_large : ∃ t < x.m.T, (x.s.N ^ (101 : ℕ))⁻¹ ≤ |x.slope 0 0 t| := by
  obtain ⟨a, ha, h⟩ := x.calibrated.gate 0 (m_pos _) 0 (beat_pos _)
  obtain ⟨t, ht, H⟩ := x.works.detects _ ha _ h
  refine ⟨t, ht, ?_⟩
  unfold slope
  trop [H, h_eq x.s, x.s.N_pos]

lemma slope_le (hl : l < x.s.m) (hi : i < x.s.beat) {t : ℕ} (ht : t < x.m.T) :
    |x.slope l i t| ≤ (x.s.N ^ (99 : ℕ))⁻¹ := by
  obtain ⟨a, ha, h⟩ := x.calibrated.gate l hl i hi
  let A := fderiv ℝ (x.m.read t) (x.refPt l i)
  have hA : ‖A‖ ≤ x.s.N :=
    (x.works.reads _ ha _ h _ ht).norm_fderiv_le (by omega)
  have H : |A (pos 0 1)| ≤ x.s.N := (A.le_opNorm _).trans (by rwa [pos_norm, abs_one, mul_one])
  change |x.s.h * A (pos 0 1)| ≤ _
  trop [H, h_eq x.s, x.s.N_pos]

variable {x} {u : Frame} {z : Space}

lemma put_cb (hu : u.Valid x.E.σ) (k : ℕ) (z : Space) :
    CBound k (fun w => u.put w.1 - u.put z.1) z 1 :=
  ((CBound.sub_id.fst.clm (diagL u.diag)).mono (by rw [mul_one]; exact hu.norm_diagL)).congr
    (Filter.Eventually.of_forall fun _ => Frame.put_sub ..)

lemma read_cb (hu : u.Valid x.E.σ) {a : Gate} (ha : a ∈ x.p.gates)
    (hz : u.put z.1 ∈ a.dom) {t : ℕ} (ht : t < x.m.T) :
    CBound (x.r + 2) (fun w => x.m.read t (u.put w.1)) z (x.s.N ^ (2 : ℕ)) := by
  refine (((x.works.reads _ ha _ hz t ht).of_le (Nat.le_succ _)).comp'
    (f := fun w : Space => u.put w.1) (put_cb hu _ z)).mono ?_
  rw [max_self, one_pow, mul_one]
  trop [x.wide.fact, x.s.N_pos]

private lemma pos_mul_left (r : ℝ) (z : Plane) :
    pos 0 r * z = (r * xCoord z) • pos 0 1 := by
  rw [← pos_mul, mul_one]
  refine Prod.ext (funext fun j => ?_) (zero_mul _)
  change (Pi.single 0 r : Rn 2) j * z.1 j = (Pi.single 0 (r * xCoord z) : Rn 2) j
  by_cases h : j = 0
  · rw [h, Pi.single_eq_same, Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, zero_mul]

private lemma diag_bounds {b : ℝ} (hu : Exposed x.s neg b u) :
    ‖u.diag‖ ≤ x.s.h ∧ ‖u.diag - pos 0 (polarity neg * x.s.h)‖ ≤ x.s.tiny := by
  rw [plane_norm_le_iff, plane_norm_le_iff, ← hu.x]
  have hx : |u.diag.1 0| ≤ x.s.h := by
    rw [hu.x, abs_mul, show |polarity neg| = 1 by cases neg <;> simp [polarity],
      one_mul, abs_of_pos (x.tiny_bounds.1.trans_le x.tiny_le_h)]
  have hpq : ∀ i, |u.diag.2 i| ≤ x.s.tiny := Fin.forall_fin_two.mpr ⟨hu.p, hu.q⟩
  refine ⟨⟨Fin.forall_fin_two.mpr ⟨hx, hu.y.trans x.tiny_le_h⟩,
    fun i => (hpq i).trans x.tiny_le_h⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩, fun i => ?_⟩
  · simpa only [pos, Prod.fst_sub, Pi.sub_apply, Pi.single_eq_same, sub_self,
      abs_zero] using x.tiny_bounds.1.le
  · simpa only [pos, Prod.fst_sub, Pi.sub_apply,
      Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 from one_ne_zero), sub_zero] using hu.y
  · simpa only [pos, Prod.snd_sub, sub_zero] using hpq i

/-- First-order reading at every soft-step offset. Cf. (D2). -/
lemma Sample.reading (hf : Sample x l neg f) (hl : l < x.s.m)
    (hi : i < x.s.beat) {t : ℕ} (ht : t < x.m.T)
    (hz : ‖z‖ ≤ x.p.radius) :
    CBound (x.r + 1)
      (fun w : Space => x.m.read t ((f i).put w.1) -
        (x.intercept l i t + polarity neg * x.slope l i t * xCoord w.1))
      z (x.s.N ^ (188 : ℕ))⁻¹ := by
  let u := f i
  let y := x.refPt l i
  have hc : ‖u.center - y‖ ≤ 4 * x.s.tiny :=
    dist_eq_norm u.center y ▸ x.calibrated.close hl hf _ hi
  obtain ⟨a, ha, hy⟩ := x.calibrated.gate _ hl _ hi
  obtain ⟨a', ha', hu, -, hm⟩ := hf.step hi
  obtain rfl := x.wide.sep _ ha' _ ha _ hu _ hy (x.calibrated.close hl hf _ hi)
  have hz' := hm (show z.1 ∈ x.E.mask from (norm_fst_le z).trans hz)
  let p := polarity neg * x.s.h
  have hd : ‖u.diag‖ ≤ x.s.h ∧ ‖u.diag - pos 0 p‖ ≤ x.s.tiny :=
    diag_bounds (hf.path.inv i hi.le)
  have H (d : Plane) : CBound (x.r + 1)
      (fun w => u.center - y + d * w.1) z (4 * x.s.tiny + ‖d‖ * x.s.N) :=
    ((CBound.const _).mono hc).add ((CBound.id.fst.clm (diagL d)).mono
      (by est [hz, norm_diagL_le d, x.wide.rad, x.s.one_le_N]))
  have H₁ : CBound (x.r + 1) (fun w => u.put w.1 - y) z (x.s.N ^ (98 : ℕ))⁻¹ :=
    ((H u.diag).mono (by trop [hd.1, h_eq x.s, x.tiny_bounds, x.wide.big])).congr
      (Filter.Eventually.of_forall fun _ => add_sub_right_comm ..)
  have H₂ : CBound (x.r + 1)
      (fun w => (u.put w.1 - y) - (p * xCoord w.1) • pos 0 1) z (x.s.N ^ (900 : ℕ))⁻¹ := by
    refine ((H (u.diag - pos 0 p)).mono ?_).congr
      (Filter.Eventually.of_forall fun w => ?_)
    · trop [hd.2, norm_nonneg (u.diag - pos 0 p), x.tiny_bounds, x.wide.big]
    · dsimp only
      rw [Frame.put, add_sub_right_comm u.center, sub_mul, pos_mul_left, add_sub_assoc]
  have c0 : CBound (x.r + 1) (fun _ => y - y) z 1 :=
    (CBound.const _).mono (by rw [sub_self, norm_zero]; exact zero_le_one)
  have he := CBound.comp_sub_quad (a := fun w : Space => u.put w.1) (b := fun _ => y)
    (fun _ hw => x.works.reads _ ha _ ((x.pv.convex _ ha).segment_subset hz' hy hw) _ ht)
    (put_cb (hf.path.valid i hi.le) _ z) c0 H₁
  let A := fderiv ℝ (x.m.read t) y
  have hA : ‖A‖ ≤ x.s.N := (x.works.reads _ ha _ hy _ ht).norm_fderiv_le (by omega)
  refine ((he.add (H₂.clm A)).mono ?_).congr (Filter.Eventually.of_forall fun w => ?_)
  · have : (2 : ℝ) ^ (x.r + 1) ≤ x.s.N :=
      (pow_le_pow_right₀ (by est) (Nat.le_succ _)).trans x.wide.two
    trop [this, x.wide.lip, lipCoeff_pos (x.r + 1) 1, x.wide.big, hA]
  · dsimp only
    rw [map_sub A (_ - _), map_smul, smul_eq_mul, intercept, slope]
    est +zeta

end Lab

/-! ## Frequency selection

Although the slopes here can vary with pulse index, we have a detected
offset where they are identical. The Fourier-inversion argument first
isolates this offset. Phase variation across pulses is in a quarter arc,
so the corresponding terms add coherently.
-/

lemma norm_range {f : ℕ → ℂ} {n : ℕ} {A : ℝ} (h : ∀ i < n, ‖f i‖ ≤ A) :
    ‖∑ i ∈ Finset.range n, f i‖ ≤ n * A := by
  refine (norm_sum_le_of_le _ fun i hi => h i (Finset.mem_range.mp hi)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma cis_int (n : ℤ) : cis (n * (2 * pi)) = 1 := by
  rw [cis, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_ofNat,
    mul_assoc, Complex.exp_int_mul_two_pi_mul_I]

lemma cis_nat (n : ℕ) : cis (n * (2 * pi)) = 1 :=
  Int.cast_natCast (R := ℝ) n ▸ cis_int n

lemma cis_mul (n : ℕ) (t : ℝ) : cis (n * t) = cis t ^ n := by
  unfold cis
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]

private lemma cis_one {t : ℝ} (ht : |t| < 2 * pi) (he : cis t = 1) : t = 0 := by
  obtain ⟨n, h⟩ := Complex.exp_eq_one_iff.mp he
  have h' : t = n * (2 * pi) := Complex.ofReal_injective (by
    rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact mul_right_cancel₀ Complex.I_ne_zero (h.trans (mul_assoc ..).symm))
  have hn : |n| < 1 := by
    rw [← Int.cast_lt (R := ℝ), Int.cast_abs, Int.cast_one]
    trop [h', ht]
  have : n = 0 := by rw [abs_lt] at hn; omega
  rwa [this, Int.cast_zero, zero_mul] at h'

namespace Lab

variable (x : Lab)

def S := 8 * (x.s.m + 2) + 2
def Δ : ℝ := 2 * pi / (x.S + 1)
def L := x.s.beat * x.m.T
def target (k : ℕ) : ℝ := (k * pi + x.Δ) / x.L

lemma S_cast : (x.S : ℝ) = 8 * (x.s.m + 2 : ℝ) + 2 := by
  unfold S; push_cast; rfl

lemma Δ_id : (x.S + 1) * x.Δ = 2 * pi := by
  unfold Δ
  exact mul_div_cancel₀ _ (by est)

lemma Δ_small : 0 < x.Δ ∧ x.Δ ≤ pi / 2 := by
  constructor
  · est [x.Δ_id, Real.pi_pos]
  · est [x.Δ_id, x.S_cast, Real.pi_pos]

lemma Δ_rate : (x.s.N ^ (301 : ℕ))⁻¹ ≤ x.Δ ∧ x.Δ ≤ (x.s.N ^ (299 : ℕ))⁻¹ := by
  trop [x.Δ_id, x.S_cast, cast_m x.s, x.wide.big, Real.two_le_pi, Real.pi_le_four]

lemma L_pos : 0 < x.L := Nat.mul_pos (beat_pos _) x.works.long
lemma L_pos' : 0 < (x.L : ℝ) := Nat.cast_pos.mpr x.L_pos

lemma L_le : x.L ≤ x.s.N ^ (3 : ℕ) := by
  rw [L, Nat.cast_mul]
  trop [x.beat_le, x.works.size, x.s.N_pos, Nat.cast_nonneg (α := ℝ) x.m.T]

lemma target_eq (k : ℕ) : x.target k * x.L = k * pi + x.Δ :=
  div_mul_cancel₀ _ x.L_pos'.ne'

private def start := (x.L + 1) / 2

private lemma target_ok {j : ℕ} (hj : j < x.L) : TargetOK x.s (x.target (x.start + j)) := by
  set k := x.start + j
  have ha : (x.L : ℝ) ≤ 2 * k := by
    exact_mod_cast show x.L ≤ 2 * k by unfold k start; omega
  have hb : 2 * (k : ℝ) + 1 ≤ 3 * x.L := by
    exact_mod_cast show 2 * k + 1 ≤ 3 * x.L by unfold k start; omega
  have lo : pi / 2 ≤ x.target k := by
    est [ha, x.target_eq k, x.L_pos', x.Δ_small, Real.pi_pos]
  have hi : x.target k ≤ 3 * pi / 2 := by
    est [hb, x.target_eq k, x.L_pos', x.Δ_small, Real.pi_pos]
  refine ⟨lo, hi, ?_⟩
  have hd : x.Δ ≤ x.L * |x.target k - pi| := by
    rcases lt_or_ge k x.L with h | h
    · have : (k : ℝ) + 1 ≤ x.L := by exact_mod_cast h
      est [x.target_eq k, this, x.Δ_small, Real.pi_pos]
    · have := (Nat.cast_le (α := ℝ)).mpr h
      est [x.target_eq k, this, Real.pi_pos]
  have hs := Real.mul_abs_le_abs_sin (x := x.target k - pi) (by est [lo, hi])
  rw [Real.sin_sub_pi, abs_neg] at hs
  change (x.s.N ^ (400 : ℕ))⁻¹ ≤ _
  trop [hs, hd, x.Δ_rate, x.L_le, x.wide.big, Real.pi_pos, Real.pi_le_four]

/-- Phase factor at pulse index `l` and soft-step offset `t`. -/
def wave (k l t : ℕ) : ℂ :=
  cis (-2 * (x.Δ * l + x.target k * t))

/-- Complex amplitude; includes the sum over pulses. -/
def amplitude (k : ℕ) : ℂ :=
  ∑ l ∈ Finset.range x.s.m,
    ∑ i ∈ Finset.range x.s.beat,
      ∑ t ∈ Finset.range x.m.T, x.slope l i t • x.wave k l (i * x.m.T + t)

open Finset (range)

private lemma ortho (l : ℕ) {u v : ℕ} (hu : u < x.L) (hv : v < x.L) :
    ∑ j ∈ range x.L,
        cis (2 * x.target (x.start + j) * v) * x.wave (x.start + j) l u =
      if u = v then (x.L : ℝ) • cis (-2 * (x.Δ * l)) else 0 := by
  unfold wave
  simp_rw [← cis_add]
  split
  · subst v
    calc
      _ = ∑ _ ∈ range x.L, cis (-2 * (x.Δ * l)) :=
          Finset.sum_congr rfl fun _ _ => congrArg cis (by est)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  rename_i hne
  let w := 2 * pi * ((v : ℝ) - u) / x.L
  let b := 2 * x.target x.start * v + -2 * (x.Δ * l + x.target x.start * u)
  have hw : |w| < 2 * pi := by
    have : |(v : ℝ) - u| < x.L := by
      est [Nat.cast_lt (α := ℝ) |>.mpr hu, Nat.cast_lt (α := ℝ) |>.mpr hv]
    unfold w; est [this, x.L_pos', Real.pi_pos]
  have hc : cis w ≠ 1 := by
    intro he
    have he0 := cis_one hw he
    unfold w at he0
    exact hne (Nat.cast_injective (R := ℝ) (by est [he0, x.L_pos', Real.pi_pos]))
  have hp : cis w ^ x.L = 1 := by
    rw [← cis_mul, ← cis_int ((v : ℤ) - u)]
    push_cast
    congr 1
    unfold w
    rw [mul_div_cancel₀ _ x.L_pos'.ne', mul_comm]
  calc
    _ = cis b * ∑ j ∈ range x.L, cis w ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← cis_mul, ← cis_add]
      apply congrArg cis
      unfold b w target
      rw [Nat.cast_add]
      est
    _ = _ := by rw [geom_sum_eq hc, hp, sub_self, zero_div, mul_zero]

lemma offset_lt {i t : ℕ} (hi : i < x.s.beat) (ht : t < x.m.T) :
    i * x.m.T + t < x.L :=
  (Nat.add_lt_add_left ht _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi)

private def arc : ℂ := ∑ l ∈ range x.s.m, cis (-2 * (x.Δ * l))

private lemma inversion {v : ℕ} (hv : v < x.m.T) :
    ∑ j ∈ range x.L,
        cis (2 * x.target (x.start + j) * v) * x.amplitude (x.start + j)
      = x.slope 0 0 v • ((x.L : ℝ) • x.arc) := by
  have hv' : v < x.L := by
    simpa only [Nat.zero_mul, Nat.zero_add] using x.offset_lt (beat_pos _) hv
  unfold amplitude arc
  simp_rw [Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (beat_pos _))]
  · rw [Finset.sum_comm, Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hv)]
    · rw [← Finset.smul_sum, x.ortho _ (x.offset_lt (beat_pos _) hv) hv', Nat.zero_mul,
          Nat.zero_add, ite_eq_left rfl, x.slope_common]
    · intro t ht hne
      rw [← Finset.smul_sum, x.ortho _ (x.offset_lt (beat_pos _) (Finset.mem_range.mp ht)) hv',
          Nat.zero_mul, Nat.zero_add, ite_eq_right hne, smul_zero]
  · intro i hi hne
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t ht => ?_
    have := x.offset_lt (Finset.mem_range.mp hi) (Finset.mem_range.mp ht)
    have hn : i * x.m.T + t ≠ v := by
      have : x.m.T ≤ i * x.m.T := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
      omega
    rw [← Finset.smul_sum, x.ortho _ this hv', ite_eq_right hn, smul_zero]

private lemma arc_le : x.s.m * (1 / 2 : ℝ) ≤ ‖x.arc‖ := by
  rw [← norm_cis_mul (pi / 4)]
  refine le_trans ?_ (Complex.re_le_norm _)
  change _ ≤ Complex.reCLM _
  rw [arc, Finset.mul_sum, map_sum]
  calc
    _ = ∑ _ ∈ range x.s.m, (1 / 2 : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [← Real.cos_pi_div_three, ← cis_add]
      change _ ≤ (cis _).re
      rw [cis, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs (_ + _)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by est [Real.pi_pos]) ?_
      have hl' := (Nat.cast_lt (α := ℝ)).mpr (Finset.mem_range.mp hl)
      est [hl', x.Δ_id, x.S_cast, x.Δ_small, Real.pi_pos]

/-- Frequency detection. -/
lemma pick : ∃ k, TargetOK x.s (x.target k) ∧ x.s.N ^ (198 : ℕ) ≤ ‖x.amplitude k‖ := by
  obtain ⟨t, ht, h⟩ := x.slope_large
  obtain ⟨j, hj, H⟩ := (range x.L).exists_max_image
    (fun i => ‖x.amplitude (x.start + i)‖) ⟨0, Finset.mem_range.mpr x.L_pos⟩
  refine ⟨_, x.target_ok (Finset.mem_range.mp hj), ?_⟩
  have : ‖x.slope 0 0 t • ((x.L : ℝ) • x.arc)‖ ≤
      x.L * ‖x.amplitude (x.start + j)‖ := by
    rw [← x.inversion ht]
    refine norm_range fun i hi => ?_
    rw [norm_cis_mul]
    exact H _ (Finset.mem_range.mpr hi)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at this
  trop [this, x.arc_le, cast_m x.s, h, x.wide.big, x.L_pos']

lemma amplitude_le (k : ℕ) : ‖x.amplitude k‖ ≤ x.s.N ^ (204 : ℕ) := by
  calc
    _ ≤ x.s.m * (x.s.beat * (x.m.T * (x.s.N ^ (99 : ℕ))⁻¹)) := by
      refine norm_range fun l hl => norm_range fun i hi => norm_range fun t ht => ?_
      rw [norm_smul, wave, norm_cis, mul_one]
      exact x.slope_le hl hi ht
    _ ≤ _ := by
      rw [← mul_assoc (x.s.beat : ℝ), ← Nat.cast_mul]
      change (x.s.m : ℝ) * (x.L * _) ≤ _
      trop [cast_m x.s, x.L_le, x.wide.big]

end Lab

/-- The actual angle, detuning, etc. are now available. -/
structure Trial extends Lab where
  k : ℕ
  signal : s.N ^ (198 : ℕ) ≤ ‖toLab.amplitude k‖
  e : Engine
  worksE : Engine.Works r l p s m (toLab.target k) e

def sign (t : ℝ) : ℝ := if t < 0 then -1 else 1

lemma sign_abs (t : ℝ) : |sign t| = 1 := by
  unfold sign
  split <;> simp

lemma sign_mul_abs (t : ℝ) : sign t * |t| = t := by
  unfold sign
  split
  · est [‹t < 0›]
  · est [‹¬ t < 0›]

namespace Trial

variable (x : Trial)

def gain := 2 * ‖x.amplitude x.k‖

def μ := x.e.ε * x.gain

def stepTime (t : ℝ) := sign t * x.μ

def φ := (x.e.a * x.amplitude x.k).arg / 2

lemma calibrated_phase :
    x.e.a * cis (-2 * x.φ) * x.amplitude x.k = ↑‖x.amplitude x.k‖ := by
  let z := x.e.a * x.amplitude x.k
  have hz : z = ↑‖x.amplitude x.k‖ * cis z.arg := by
    have h : ‖z‖ = ‖x.amplitude x.k‖ := by unfold z; rw [norm_mul, x.worksE.unit, one_mul]
    rw [← h]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  rw [mul_right_comm]
  change z * _ = _
  rw [hz, mul_assoc, ← cis_add, show z.arg + -2 * x.φ = 0 by unfold φ z; est, cis_zero, mul_one]

lemma M_gt : 1 < (x.s.M : ℝ) := by trop [x.wide.big, M_large x.sv]

lemma ε_lo : (x.s.M : ℝ)⁻¹ ≤ x.e.ε := by rw [cast_M]; exact x.worksE.lower

lemma ε_pos : 0 < x.e.ε := (inv_pos_of_pos (one_pos.trans x.M_gt)).trans_le x.ε_lo

lemma ε_hi : x.e.ε ≤ (x.s.N ^ (1000 : ℕ))⁻¹ := x.worksE.upper

lemma gain_lo : x.s.N ^ (198 : ℕ) ≤ x.gain := by
  unfold gain
  trop [x.signal, x.wide.big]

lemma μ_pos : 0 < x.μ :=
  mul_pos x.ε_pos ((pow_pos x.s.N_pos _).trans_le x.gain_lo)

lemma μ_hi : x.μ ≤ (x.s.N ^ (795 : ℕ))⁻¹ := by
  unfold μ gain
  trop [x.amplitude_le x.k, x.ε_hi, x.ε_pos, x.wide.big]

lemma μ_lt : x.μ < 1 := by trop [x.μ_hi, x.wide.big]

lemma abs_step (t : ℝ) : |x.stepTime t| = x.μ := by
  rw [stepTime, abs_mul, sign_abs, one_mul, abs_of_pos x.μ_pos]

/-- Detuning per beat, measured. -/
def d := x.L * x.e.θ - x.k * pi

lemma angle : |x.e.θ - x.target x.k| ≤ (x.s.N ^ (1000 : ℕ))⁻¹ := x.worksE.angle

lemma detune : |x.d - x.Δ| ≤ (x.s.N ^ (997 : ℕ))⁻¹ := by
  have : x.d - x.Δ = x.L * (x.e.θ - x.target x.k) := by unfold d; est [x.target_eq x.k]
  rw [this]
  trop [x.angle, x.L_le, x.L_pos', x.s.N_pos]

lemma d_rate : (x.s.N ^ (302 : ℕ))⁻¹ ≤ x.d ∧ x.d ≤ (x.s.N ^ (298 : ℕ))⁻¹ := by
  trop [x.detune, x.Δ_rate, x.wide.big]

def idealExtra := (2 * pi / x.d - x.S) / 2

lemma idealExtra_mem : 0 < x.idealExtra ∧ x.idealExtra < 1 := by
  have hd : 0 < x.d := by trop [x.d_rate, x.wide.big]
  have h : 2 * x.idealExtra - 1 = -(x.S + 1 : ℝ) * (x.d - x.Δ) / x.d := by
    unfold idealExtra
    est [hd, x.Δ_id]
  have : |2 * x.idealExtra - 1| < 1 := by
    rw [h]
    trop [x.detune, x.d_rate, x.S_cast, cast_m x.s, x.wide.big]
  exact ⟨by est [this], by est [this]⟩

def count (t : ℝ) := if |t| ≤ x.s.N then ⌊|t| / x.μ⌋₊ + 1 else 1

def demand : Demand :=
  ⟨⌊x.s.M * x.idealExtra⌋₊, fun _ => x.count⟩

lemma rounding {t : ℝ} (ht : |t| ≤ x.s.N) :
    |t| ≤ x.count t * x.μ ∧ x.count t * x.μ ≤ |t| + x.μ := by
  have h := Nat.lt_floor_add_one (|t| / x.μ)
  have h' := Nat.floor_le (div_nonneg (abs_nonneg t) x.μ_pos.le)
  rw [count, ite_eq_left ht, Nat.cast_add, Nat.cast_one]
  exact ⟨by est [h, x.μ_pos], by est [h', x.μ_pos]⟩

lemma leftover {t : ℝ} (ht : |t| ≤ x.s.N) :
    |t - x.count t * x.stepTime t| ≤ x.μ := by
  rw [stepTime]
  est [x.rounding ht, sign_mul_abs t, sign_abs t]

lemma elapsed {t : ℝ} (ht : |t| ≤ x.s.N) {i : ℕ} (hi : i ≤ x.count t) :
    |i * x.stepTime t| ≤ |t| + 1 := by
  rw [abs_mul, x.abs_step]
  est [x.rounding ht, x.μ_pos, x.μ_lt, (Nat.cast_le (α := ℝ)).mpr hi]

lemma repetitions {t : ℝ} (ht : |t| ≤ x.s.N) :
    x.count t * x.μ ≤ x.s.N ^ (2 : ℕ) := by
  trop [ht, x.rounding ht, x.μ_lt, x.wide.big]

lemma count_lt (t : ℝ) : x.count t < x.s.M := by
  by_cases ht : |t| ≤ x.s.N
  · have h := x.repetitions ht
    rw [μ] at h
    apply (Nat.cast_lt (α := ℝ)).mp
    trop [h, x.wide.big, x.gain_lo, x.M_gt, x.ε_lo]
  · rw [count, ite_eq_right ht]
    exact_mod_cast x.M_gt

lemma valid : Demand.Valid x.s x.demand where
  add := (Nat.floor_lt (by est [x.idealExtra_mem])).mpr (by est [x.idealExtra_mem, x.M_gt])
  pos _ t := by
    change 0 < x.count t
    rw [count]
    split <;> exact Nat.succ_pos _
  lt _ := x.count_lt

/-! ## Beat counts and drift -/

/-- Phase after n full periods starting at q. -/
def tick (q : ℝ) (n : ℕ) := q + n * (x.m.T * x.e.θ)

lemma tick_zero (q : ℝ) : x.tick q 0 = q := by rw [tick, Nat.cast_zero, zero_mul, add_zero]
lemma tick_one (q : ℝ) : x.tick q 1 = q + x.m.T * x.e.θ := by rw [tick, Nat.cast_one, one_mul]
lemma tick_add (q : ℝ) (a b : ℕ) : x.tick q (a + b) = x.tick (x.tick q a) b := by
  unfold tick
  rw [Nat.cast_add, add_mul, add_assoc]

lemma tick_beats (q : ℝ) (a : ℕ) :
    x.tick q (a * x.s.beat) = q + a * (x.k * pi + x.d) := by
  unfold tick d Lab.L
  rw [Nat.cast_mul, Nat.cast_mul]
  est

/-- Total extra beat-pairs by accumulator after i octets. -/
def extra (i : ℕ) := i * x.demand.add / x.s.M
def beats (i : ℕ) := i * x.S + 2 * x.extra i

/-- Length in periods. -/
def octLen (i : ℕ) := (x.S + 2 * x.s.delay x.demand.add i) * x.s.beat

def phase (i : ℕ) := x.tick x.φ (x.beats i * x.s.beat)

lemma phase_zero : x.phase 0 = x.φ := by
  simp only [phase, beats, extra, zero_mul, Nat.zero_div, mul_zero, zero_add, tick_zero]

lemma M_pos : 0 < x.s.M := Nat.cast_pos.mp (one_pos.trans x.M_gt)

lemma delay_le (i : ℕ) : x.s.delay x.demand.add i ≤ 1 := by
  rw [Setting.delay, Nat.succ_mul, Nat.add_div x.M_pos, Nat.div_eq_of_lt x.valid.add]
  split <;> omega

lemma phase_succ (i : ℕ) : x.phase (i + 1) = x.tick (x.phase i) (x.octLen i) := by
  have : x.beats (i + 1) = x.beats i + (x.S + 2 * x.s.delay x.demand.add i) := by
    have he : x.extra i ≤ x.extra (i + 1) :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ i))
    unfold beats
    rw [Nat.succ_mul]
    change _ = _ + (_ + 2 * (x.extra (i + 1) - x.extra i))
    omega
  unfold phase octLen
  rw [this, Nat.add_mul, x.tick_add]

lemma octLen_le (i : ℕ) : x.octLen i ≤ x.s.N ^ (303 : ℕ) := by
  have hd : (x.s.delay x.demand.add i : ℝ) ≤ 1 := by exact_mod_cast x.delay_le i
  rw [octLen, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  trop [x.S_cast, cast_m x.s, x.beat_le, x.wide.big, hd, Nat.cast_nonneg (α := ℝ) x.s.beat]

private lemma extra_error {i : ℕ} (hi : i ≤ x.s.M) :
    |x.extra i - i * x.idealExtra| ≤ 2 := by
  have ha : (x.demand.add : ℝ) ≤ x.s.M * x.idealExtra :=
    Nat.floor_le (by est [x.idealExtra_mem])
  have hb : x.s.M * x.idealExtra < x.demand.add + 1 := Nat.lt_floor_add_one _
  let r := i * x.demand.add % x.s.M
  have hc : x.s.M * (x.extra i : ℝ) + r = i * (x.demand.add : ℝ) := by
    exact_mod_cast Nat.div_add_mod (i * x.demand.add) x.s.M
  have hd : (r : ℝ) < x.s.M := Nat.cast_lt.mpr (Nat.mod_lt _ x.M_pos)
  est [ha, hb, hc, hd, (Nat.cast_le (α := ℝ)).mpr hi]

def drift (i : ℕ) := x.beats i * x.d - i * (2 * pi)

lemma drift_le {i : ℕ} (hi : i ≤ x.s.M) :
    |x.drift i| ≤ (x.s.N ^ (297 : ℕ))⁻¹ := by
  have he : (x.S + 2 * x.idealExtra) * x.d = 2 * pi := by
    have : 0 < x.d := by trop [x.d_rate, x.wide.big]
    unfold idealExtra
    est [this]
  have : x.drift i = 2 * (x.extra i - i * x.idealExtra) * x.d := by
    rw [drift, beats, ← he]
    push_cast
    est
  rw [this]
  trop [x.extra_error hi, x.d_rate, x.wide.big]

private lemma phase_exact (i : ℕ) :
    ∃ n : ℕ, x.phase i = x.φ + x.drift i + n * (2 * pi) := by
  let half := i * (4 * (x.s.m + 2) + 1) + x.extra i
  have hb : x.beats i = 2 * half := by
    unfold half beats Lab.S
    rw [Nat.mul_add 2, Nat.mul_left_comm 2 i, Nat.mul_add 2, ← Nat.mul_assoc]
  refine ⟨half * x.k + i, ?_⟩
  rw [phase, x.tick_beats, drift, hb]
  push_cast
  est

private lemma cis_near (a : ℝ) : ‖cis a - 1‖ ≤ |a| := by
  rw [cis, mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma reset_two :
    ‖cis (x.tick x.φ (2 * x.s.beat) - x.φ) - 1‖ ≤ (x.s.N ^ (297 : ℕ))⁻¹ := by
  have : x.tick x.φ (2 * x.s.beat) - x.φ = 2 * x.d + x.k * (2 * pi) := by
    rw [x.tick_beats, Nat.cast_ofNat]
    est
  rw [this, cis_add, cis_nat, mul_one]
  exact (cis_near _).trans (by trop [x.d_rate, x.wide.big])

lemma reset_loop {i : ℕ} (hi : i ≤ x.s.M) :
    ‖cis (x.phase i - x.φ) - 1‖ ≤ (x.s.N ^ (297 : ℕ))⁻¹ := by
  obtain ⟨n, hn⟩ := x.phase_exact i
  rw [hn, add_assoc, add_sub_cancel_left, cis_add, cis_nat, mul_one]
  exact (cis_near _).trans (x.drift_le hi)

/-! ## Phases in an octet -/

def factor (j : ℕ) := x.e.a * cis (-2 * x.φ) * (-Complex.I) ^ j

def ideal (j l t : ℕ) := x.factor j * x.wave x.k l t

lemma ideal_norm (j l t : ℕ) : ‖x.ideal j l t‖ = 1 := by
  rw [ideal, factor, Lab.wave]
  simp only [norm_mul, norm_pow, norm_neg, x.worksE.unit, norm_cis, Complex.norm_I, one_pow,
    one_mul]

def weight (q : ℝ) (t : ℕ) := x.e.a * cis (-2 * (q + t * x.e.θ))

lemma weight_norm (q : ℝ) (t : ℕ) : ‖x.weight q t‖ = 1 := by
  rw [weight, norm_mul, x.worksE.unit, norm_cis, one_mul]

def pulseStart (j l : ℕ) := j * (x.s.m + 2) + 1 + l
def pulsePhase (i j l : ℕ) := x.tick (x.phase i) (x.pulseStart j l * x.s.beat)

lemma weight_tick (q : ℝ) (n t : ℕ) :
    x.weight (x.tick q n) t = x.weight q (n * x.m.T + t) := by
  unfold weight
  rw [tick, Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc (n : ℝ), add_assoc]

private def idealPhase (j l t : ℕ) :=
  -2 * x.φ + j * (-pi / 2) + -2 * (x.Δ * l + x.target x.k * t)

private def correction (i j l t : ℕ) :=
  -2 * (x.drift i + x.pulseStart j l * (x.d - x.Δ) +
    (1 - j * (3 / 8 : ℝ)) * x.Δ + (x.e.θ - x.target x.k) * t)

private lemma angle_eq (i j l t : ℕ) :
    ∃ n : ℤ, -2 * (x.pulsePhase i j l + t * x.e.θ) =
      x.idealPhase j l t + x.correction i j l t + n * (2 * pi) := by
  obtain ⟨n, hn⟩ := x.phase_exact i
  refine ⟨-(2 * n + (x.pulseStart j l : ℤ) * x.k), ?_⟩
  rw [pulsePhase, x.tick_beats, hn]
  have hpi : pi = (x.S + 1) * x.Δ / 2 := by est [x.Δ_id]
  unfold idealPhase correction pulseStart
  rw [hpi, x.S_cast]
  push_cast
  est

lemma phase_approx {i j l t : ℕ} (hi : i ≤ x.s.M) (hj : j < 8)
    (hl : l < x.s.m) (ht : t < x.L) :
    ‖x.weight (x.pulsePhase i j l) t - x.ideal j l t‖ ≤ (x.s.N ^ (290 : ℕ))⁻¹ := by
  have hi₀ : x.e.a * cis (x.idealPhase j l t) = x.ideal j l t := by
    have : cis (-pi / 2) = -Complex.I := by
      unfold cis
      push_cast
      exact Complex.exp_neg_pi_div_two_mul_I
    rw [idealPhase, cis_add, cis_add, cis_mul, this, ← mul_assoc, ← mul_assoc]
    rfl
  obtain ⟨n, hn⟩ := x.angle_eq i j l t
  rw [weight, hn, cis_add, cis_int, mul_one, cis_add, ← mul_assoc, hi₀, ← mul_sub_one,
      norm_mul, x.ideal_norm, one_mul]
  refine (cis_near _).trans ?_
  have hz (a : ℕ) : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  have hj' : (j : ℝ) < 8 := by exact_mod_cast hj
  have hp : x.pulseStart j l ≤ x.s.N ^ (301 : ℕ) := by
    unfold pulseStart
    push_cast
    trop [hj', (Nat.cast_lt (α := ℝ)).mpr hl, cast_m x.s, x.wide.big, hz j]
  have ht' : (t : ℝ) ≤ x.s.N ^ (3 : ℕ) := (Nat.cast_lt.mpr ht).le.trans x.L_le
  unfold correction
  trop [x.drift_le hi, hp, hz (x.pulseStart j l), hj', hz j, x.detune, x.Δ_rate, x.angle,
    ht', hz t, x.wide.big]

/-! ## Cancellation of ideal packets -/

open Finset (range)
open Complex (I)

/-- Recording from one pulse assuming ideal weights, constant plus
linear readings at every soft step t of every period n. -/
def prediction (neg : Bool) (j l : ℕ) (z : Space) : ℂ :=
  ∑ n ∈ range x.s.beat,
    ∑ t ∈ range x.m.T,
      (x.intercept l n t + polarity neg * x.slope l n t * xCoord z.1) •
        x.ideal j l (n * x.m.T + t)

def predictionBurst (neg : Bool) (j : ℕ) (z : Space) : ℂ :=
  ∑ l ∈ range x.s.m, x.prediction neg j l z

private def base : ℂ :=
  ∑ l ∈ range x.s.m,
    ∑ n ∈ range x.s.beat,
      ∑ t ∈ range x.m.T, x.intercept l n t • x.wave x.k l (n * x.m.T + t)

private lemma predictionBurst_eq (neg : Bool) (j : ℕ) (z : Space) :
    x.predictionBurst neg j z = x.factor j * x.base +
      xCoord z.1 • ((polarity neg • x.factor j) * x.amplitude x.k) := by
  unfold predictionBurst prediction base Lab.amplitude
  simp only [Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  rw [ideal, add_smul, mul_smul_comm, mul_smul_comm, smul_mul_assoc]
  rw [smul_smul, smul_smul]
  congr 2
  est

private lemma rotate_zero : ∑ j ∈ range 8, (-I) ^ j = 0 := by
  rw [geom_sum_eq]
  · have h : (-I) ^ 8 = 1 := by
      rw [show 8 = 2 * 4 from rfl, pow_mul, neg_sq, Complex.I_sq]
      norm_num
    rw [h, sub_self, zero_div]
  · intro h
    have := congrArg Complex.re h
    simp at this

private def flip (a : Axis) (t : ℝ) : ℕ :=
  match a with
  | .re => if t < 0 then 0 else 2
  | .im => if t < 0 then 3 else 1

private lemma rotate_sign (a : Axis) (t : ℝ) :
    ∑ j ∈ range 8, polarity (burstSign a t j) • (-I) ^ j =
      sign t • (2 * a.coeff) := by
  let e := flip a t
  have he : e < 8 := by unfold e flip; split <;> split <;> decide
  have h : -((-I) ^ e) = sign t • a.coeff := by
    cases a <;> unfold e flip sign Axis.coeff <;> dsimp only <;> split <;>
      simp [pow_succ, Complex.I_mul_I]
  calc
    _ = ∑ j ∈ range 8, ((-I) ^ j - if j = e then 2 * (-I) ^ j else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      change polarity (j == e) • _ = _
      by_cases hje : j = e
      · subst j
        rw [BEq.rfl, ite_eq_left rfl, two_mul, ← sub_sub, sub_self, zero_sub]
        exact neg_one_smul _ _
      · rw [beq_eq_false_iff_ne.mpr hje, ite_eq_right hje, sub_zero]
        exact one_smul _ _
    _ = _ := by
      rw [Finset.sum_sub_distrib, rotate_zero, zero_sub, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_range.mpr he), ← mul_neg, h, mul_smul_comm]

/-- Packet resulting from exact cancellation. -/
def objective (a : Axis) (t : ℝ) (z : Space) :=
  (sign t * x.gain) • (xCoord z.1 • a.coeff)

lemma cancel (a : Axis) (t : ℝ) (z : Space) :
    ∑ j ∈ range 8, x.predictionBurst (burstSign a t j) j z = x.objective a t z := by
  simp_rw [predictionBurst_eq, factor]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, rotate_zero, mul_zero,
      zero_mul, zero_add, ← Finset.smul_sum, ← Finset.sum_mul]
  simp_rw [← mul_smul_comm (α := ℝ) _ (x.e.a * cis (-2 * x.φ))]
  rw [← Finset.mul_sum, rotate_sign, mul_right_comm, x.calibrated_phase, mul_smul_comm,
      ← Complex.real_smul, objective, gain]
  rw [two_mul a.coeff, ← two_smul ℝ a.coeff]
  simp only [smul_smul]
  congr 1
  est

end Trial

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Analysis
