module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraGlobal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGlideAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Single.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.GalaxyWindowScalar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# From smooth calculus to single-scale kernels

The estimates of every order at scale p imply sharp uniform kernel
bounds via Sobolev synthesis twice. Off-diagonal decay follows by
commuting with separating scalar functions. This applies also to
compositions through a rough operator.

For a ZoomPDO we get Snap. We normalize its symbol and recognize
the left quantization as a Snap quantization. Subtracting this
leaves smooth estimates with a gain; repeating with an extracted
symbol buys a second gain.

Also treats the particular case with support, Focus. We prove
algebraic properties, including composition with an operator with
homogeneous principal. And we get Focus for certain spacetime
spectral multipliers by checking symbol estimates at all orders.

Finally, a product trick yields spatial analogues for some spectral
multipliers. See ADS XLocal and `Caps.Glide.API` for context.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Auction
open Micro Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped FastInstances.Normed
open Filter MeasureTheory

open scoped Topology

namespace Annulus
open scoped Ultra.Grow
variable {I J K : Type}

/-! ## Sobolev estimates imply kernel bounds -/

section
variable [Period]

/-- Row for output at x in component j, in the pairing convention. -/
def test (X : COp I J) (x : ESU) (j : J) : CField I :=
  fun i => conj (toFn (X.col i) x j)

lemma pair_test (X : COp I J) (x j) {u : CField I} (hu : FinSupp u) :
    pair (test X x j) u = toFn (X u) x j := by
  rw [← hu.sum_unit]
  simp only [pair_sum_right, pair_smul_right, pair_unit_right, test,
    starRingEnd_self_apply, map_sum, map_smul, MatOp.ap_unit,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma kernel_entry (X : COp I J) (x y : ESU) (j i) :
    kernel .cyl X x y j i = conj (toFn (test X x j) y i) := by
  unfold kernel
  rw [toFn, Modes.fn_def]
  rfl

variable [Fintype I] [Fintype J] [BaseAPI]

omit [Fintype I] in
lemma ball_test {X : COp I J} {w : Wt (CIdx × I)} {p a d : ℝ} (hp : 1 ≤ p)
    (h : MBd (w⁻¹) 1 X a) (g : MBd (w⁻¹) (full 3) X d) (x : ESU) (j : J) :
    Ball w (test X x j) (16 * p^2 * (a + d/p^3)) := by
  have pp : 0 < p := zero_lt_one.trans_le hp
  apply Ball.of_dual'
  intro u hu bu
  rw [pair_test _ _ _ hu]
  refine (norm_le_pi_norm _ _).trans (norm_toFn_scaled hp
    ((h.ap bu).mono ?_) ((g.ap bu).mono ?_) x)
  · rw [mul_one]
    exact le_add_of_nonneg_right (div_nonneg g.nonneg (by positivity))
  · rw [mul_one, mul_add, mul_div_cancel₀ _ (pow_ne_zero _ pp.ne')]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) h.nonneg)

lemma synth_pair {X : COp I J} (hf : ∀ i, Fits 1 (X.col i))
    (ht : ∀ x j, Fits 1 (test X x j)) :
    kernelOp .cyl (kernel .cyl X) = X := by
  apply MatOp.ext
  intro q p
  unfold kernelOp
  change cylWaves.cf₀ (fun x => conj (cylWaves.cf₀ (fun y => conj
    (kernel .cyl X x y q.2 p.2)) p.1)) q.1 = _
  have e (x) :
      conj (cylWaves.cf₀ (fun y => conj (kernel .cyl X x y q.2 p.2)) p.1) =
        toFn (X.col p) x q.2 := by
    simp only [kernel_entry, starRingEnd_self_apply]
    rw [← cylWaves.cf_def _ p, ← coeff, coeff_toFn (ht ..), test, starRingEnd_self_apply]
  simp_rw [e]
  rw [← cylWaves.cf_def _ q, ← coeff, coeff_toFn (hf _)]
  rfl

lemma joint_toFn {S : Type} [TopologicalSpace S] {f : S → CField I} {c : ℝ}
    (hf : Continuous f) (hb : ∀ x, Ball (full 4) (f x) c) :
    Continuous (fun q : S × ESU => toFn (f q.1) q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have g := (compactWt_full (by norm_num : (3:ℝ) < 4)).tendsto
    ((hf.comp continuous_fst).tendsto z) (.of_forall fun q => hb q.1)
  have i := ((continuous_toFn ((hb z.1).fits.wmono (full.mono (by norm_num))))
    |>.comp continuous_snd).tendsto z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [g (ε/32) (by positivity), Metric.tendsto_nhds.mp i _ (half_pos hε)]
    with q hq h
  refine (dist_triangle _ (toFn (f z.1) q.2) _).trans_lt ((add_lt_add_of_le_of_lt
    (show _ ≤ ε/2 from ?_) h).trans_eq (add_halves ε))
  rw [dist_eq_norm, ← Pi.sub_apply, ← map_sub]
  exact (norm_toFn_le hq.fits _).trans
    ((mul_le_mul_of_nonneg_left hq.wnorm_le (by norm_num)).trans_eq (by ring))

lemma regular {X : COp I J} (h : MMaps (full (-4)) (full 3) X) :
    RegularKernel .cyl X := by
  rw [full.neg] at h
  have col := h.col
  obtain ⟨d, hd⟩ := h
  have w : (1 : Wt (CIdx × J)) ≤ full 3 := full.one_le (by norm_num)
  have hb := ball_test (p := 1) le_rfl (hd.wmono le_rfl w) hd
  refine ⟨continuous_matrix fun j i => ?_, synth_pair
    (fun p => (col p).wmono w) (fun x j => (hb x j).fits.wmono (full.one_le (by norm_num)))⟩
  simp only [Function.uncurry, kernel_entry]
  have c : Continuous (fun x => test X x j) :=
    continuous_pi fun p => ((continuous_apply j).comp (continuous_toFn (col p))).star
  exact ((continuous_apply i).comp (joint_toFn c (fun x => hb x j))).star

lemma kernel_norm {X : COp I J} {p a b c d : ℝ} (hp : 1 ≤ p)
    (h : MBd 1 1 X a) (i : MBd 1 (full 3) X b)
    (g : MBd (full (-3)) 1 X c) (k : MBd (full (-3)) (full 3) X d)
    (x y : ESU) :
    ‖kernel .cyl X x y‖ ≤
      16*p^2*(16*p^2*(a+b/p^3) + (16*p^2*(c+d/p^3))/p^3) := by
  have pp : 0 < p := zero_lt_one.trans_le hp
  have nn : 0 ≤ 16*p^2*(a+b/p^3) := by
    have := h.nonneg; have := i.nonneg; positivity
  have mm : 0 ≤ 16*p^2*(c+d/p^3) := by
    have := g.nonneg; have := k.nonneg; positivity
  rw [full.neg] at g k
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro j l
  have e := ball_test (w := 1) hp (by rw [inv_one]; exact h)
    (by rw [inv_one]; exact i) x j
  have f := ball_test hp g k x j
  rw [kernel_entry, Complex.norm_conj]
  refine (norm_le_pi_norm _ _).trans (norm_toFn_scaled hp
    (e.mono (le_add_of_nonneg_right (by positivity))) (f.mono ?_) y)
  rw [mul_add (p^3), mul_div_cancel₀ _ (pow_ne_zero _ pp.ne')]
  exact le_add_of_nonneg_left (by positivity)

end

variable {b : Budget} {A B p : Hy ℝ} {n : ℕ}
variable [Fintype I] [Fintype J] [Fintype K]

section
variable [HPeriod] {X : Hy (COp I J)}

lemma swift_zero [BaseAPI] (hp : Ev (1 ≤ p))
    (h : ∀ i j : ℕ, OMB b (full (-(i:ℝ))) (full j) X (A*p^i*p^j)) :
    Swift .cyl b A p 0 X := by
  constructor
  · exact (h 4 3).maps.mono regular
  intro x y
  obtain ⟨a,h₀,b₀⟩ := h 0 0
  obtain ⟨d,h₁,b₁⟩ := h 0 3
  obtain ⟨c,h₂,b₂⟩ := h 3 0
  obtain ⟨e,h₃,b₃⟩ := h 3 3
  simp only [Nat.cast_zero, neg_zero, SobWt.zero] at h₀ h₁ h₂
  simp only [Page.dim, pow_zero, div_one]
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (((hp.and h₀).and h₁).and (h₂.and h₃) |>.mono fun
      ⟨⟨⟨g,a⟩,d⟩,c,e⟩ => kernel_norm g a d c e x y)).trans ?_
  ugrow [hp,b₀,b₁,b₂,b₃]

end

/-! ## Commuting for off-diagonal decay -/

section
variable [Period]

lemma kernel_comm [KernelAPI] {X : COp I J} (h : RegularKernel .cyl X)
    {f : ESU → ℂ} (hp : Per f) (hc : Continuous f) (x y : ESU) :
    kernel .cyl (scalarOp f ⊚ X - X ⊚ scalarOp f) x y =
      (f x - f y) • kernel .cyl X x y := by
  classical
  let F (I : Type) := fun x => scalarMat (I := I) (f x)
  have g (I) : Page.cyl.Per (F I) := fun z => congrArg (fun a => scalarMat a) (hp z)
  have c (I) : Continuous (F I) :=
    continuous_matrix (fun _ _ => hc.mul continuous_const)
  change kernel .cyl (Page.cyl.waves.mop (F J) ⊚ X - X ⊚ Page.cyl.waves.mop (F I)) x y = _
  rw [kernel_sub, Pi.sub_apply, Pi.sub_apply,
    h.kernel_mop_mul (g J) (c J), h.kernel_mul_mop (g I) (c I)]
  simp [F, scalarMat_eq, sub_smul]

def separator : Option (Fin 4) → ESU → ℂ
  | none => clockFn true
  | some i => fun x => x.2.val i

lemma clock (x y : ESU) :
    arc x.1 y.1 ≤ 2 * ‖clockFn true x - clockFn true y‖ := by
  have h := (WindowScalar.chord (x.1-y.1)).1
  rw [arc, sub_zero] at h
  apply h.trans
  change _ ≤ 2 * ‖(Period.rad:ℂ) * tchar 1 x.1 - _‖
  simp only [clockFn, ↓reduceIte]
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg Period.rad_pos.le]
  have e : tchar 1 x.1 - tchar 1 y.1 = (tchar 1 (x.1-y.1) - 1) * tchar 1 y.1 := by
    rw [sub_mul, ← tchar_add, sub_add_cancel, one_mul]
  rw [e, norm_mul, norm_tchar, mul_one, mul_comm Period.rad]

lemma separates (x y : ESU) : ∃ i, Page.cyl.cdist x y ≤ 2 * ‖separator i x - separator i y‖ := by
  rcases le_total (dist x.2 y.2) (arc x.1 y.1) with h|h
  · exact ⟨none, (max_eq_left h).le.trans (clock x y)⟩
  obtain ⟨i,g⟩ := Finite.exists_max (fun i => ‖(x.2.val - y.2.val) i‖)
  refine ⟨some i, (max_eq_right h).le.trans ?_⟩
  apply le_trans _ (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))
  rw [separator, ← Complex.ofReal_sub, Complex.norm_real]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr g

end

section
variable [HPeriod] {X : Hy (COp I J)}

lemma separator_exists (x y : Hy ESU) :
    ∃ i : Option (Fin 4), Ev (Page.cyl.cdist x y ≤ 2 * ‖separator i x - separator i y‖) := by
  by_contra g
  have h : Ev (∀ i, ¬ Page.cyl.cdist x y ≤ 2 * ‖separator i x - separator i y‖) :=
    eventually_all.mpr fun i => ev_not.mpr (fun e => g ⟨i,e⟩)
  exact ev_const.mp (h.mono fun f => (separates x y).elim (fun i k => f i k))

def sepOp : Option (Fin 4) → Probe
  | none => .clock true
  | some i => .scalar (separator (some i))

lemma sep_gain (i) : (sepOp i).gain = 1 := by cases i <;> rfl

omit [Fintype I] in
lemma sep_op [UIdx] (i) :
    (sepOp i).op = scalarOp (I := I) (separator i) := by cases i <;> rfl

variable [RoughAPI]

lemma sep_valid (t : Bool) (b : Budget) (i) : (sepOp i).Valid t b := by
  cases i with
  | none => exact True.intro
  | some i => exact (coeff_coord i).ofReal

lemma sep_coeff (b : Budget) (i) : ∃ A, Coeff b A (separator i) := by
  cases i with
  | none => exact ⟨_, coeff_clockFn true⟩
  | some i => exact ⟨_, (coeff_coord i).ofReal⟩

lemma swift_step [KernelAPI] (hp : Ev (1 ≤ p)) (h : Swift .cyl b A p n X)
    (had : ∀ i, Swift .cyl b (A/p) p n ((sepOp i).ad X)) :
    Swift .cyl b A p (n+1) X := by
  refine ⟨h.reg, fun x y => ?_⟩
  obtain ⟨i,hi⟩ := separator_exists x y
  obtain ⟨_,f⟩ := sep_coeff b i
  have e : Ev (‖kernel .cyl ((sepOp i).ad X) x y‖ =
      ‖separator i x - separator i y‖ * ‖kernel .cyl X x y‖) := by
    filter_upwards [h.reg, f.per, f.cm 0] with _ hx hp hc
    rw [Probe.ad, sep_op, sep_op, kernel_comm hx hp hc.continuous, norm_smul]
  have nn : Ev (0 ≤ Page.cyl.cdist x y) :=
    .of_forall (dist_nonneg.trans (le_max_right _ _))
  simp only [pow_succ _ n]
  ugrow [hp,h.bound x y,(had i).bound x y,e,hi,nn]

/-- The same range of orders as for ZoomSmooth, in the two-lane calculus. -/
def Spray (b : Budget) (A p : Hy ℝ) (i j : Lane) (X : Hy (COp I J)) : Prop :=
  ∀ m : ℝ, Rough b (A/p^m) m i j X

variable {i j : Lane}

lemma spray (h : ZoomSmooth b A p X) : Spray b A p .F .F X :=
  fun m => (h m).rough

lemma Spray.ad (h : Spray b A p i j X) (hp : Ev (1 ≤ p)) (k) :
    Spray b (A/p) p i j ((sepOp k).ad X) := by
  intro m
  have f := (h (m+1)).ad (sep_valid true b k)
  rw [sep_gain, add_sub_cancel_right] at f
  exact f.mono (by aprice [hp])

lemma Spray.sob (h : Spray b A p i j X) (hp : Ev (1 ≤ p)) (u v : ℕ) :
    OMB b (i.wt (-(u:ℝ))) (j.wt v) X (A*p^u*p^v) :=
  ((h (-(u:ℝ)-v)).shift.omb (by rw [add_sub_cancel])).trans (by aprice [hp])

lemma Spray.maps (h : Spray b A p i j X) :
    Ev (MMaps 1 1 X) := by
  simpa only [add_zero, Lane.wt_zero] using ((h 0).shift.bound 0).maps

lemma sep_maps (I : Type) [Fintype I] (k) :
    Ev (MMaps 1 1 ((sepOp k).op (I := I))) := by
  obtain ⟨_,h⟩ := sep_coeff .base k
  simpa only [sep_op, add_zero, Lane.wt_zero] using
    ((h.smooth_scalarOp (I := I)).shift.bound 0).maps

variable [BaseAPI] [KernelAPI]

lemma Spray.swift (h : Spray b A p .F .F X) (hp : Ev (1 ≤ p)) (n : ℕ) :
    Swift .cyl b A p n X := by
  induction n generalizing A X with
  | zero => exact swift_zero hp (h.sob hp)
  | succ _ ih => exact swift_step hp (ih h) (fun k => ih (h.ad hp k))

lemma zoom_swift (h : ZoomSmooth b A p X) (hp : Ev (1 ≤ p)) (n : ℕ) :
    Swift .cyl b A p n X := (spray h).swift hp n

/-- Source and target can each be in either lane. No need to align:
we can always meet at index zero. -/
lemma swift_meet {Y : Hy (COp K I)} (h : Spray b A p i .F X)
    (g : Spray b B p .F j Y) (hp : Ev (1 ≤ p)) (n : ℕ) :
    Swift .cyl b (A*B) p n (X ⊚ Y) := by
  induction n generalizing A B X Y with
  | zero =>
    apply swift_zero hp
    intro u v
    have f := h.sob hp 0 v
    have t := g.sob hp u 0
    simp only [Nat.cast_zero, neg_zero, Lane.wt_zero, pow_zero] at f t
    exact (f.mul t).trans (by ugrow [])
  | succ _ ih =>
    apply swift_step hp (ih h g)
    intro k
    refine ((ih (h.ad hp k) g).mono (by ugrow []) |>.add
      ((ih h (g.ad hp k)).mono (by ugrow []))).congr ?_
    filter_upwards [h.maps,g.maps,sep_maps I k, sep_maps J k, sep_maps K k] with _ h g i j l
    rw [Probe.ad, Probe.ad, Probe.ad, MatOp.sub_mul, MatOp.mul_sub, h.mul_assoc i g,
      j.mul_assoc h g, h.mul_assoc g l, sub_add_sub_cancel]

end

/-! ## Normalizing a zoom symbol -/

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma jet_comp {x : Hy E} {f : Hy (E → F)} {g : Hy (F → G)}
    (i : JetAt b n B f x) (h : JetAt b n A g (f x)) (hb : 1 ≲[b] B) :
    JetAt b n (A * B^n) (fun z => g (f z)) x := by
  apply JetAt.of_bound ((Budget.Bound.mul_left (.const _) h.bound).mul
    ((hb.max i.bound).pow n))
  filter_upwards [h.cd,i.cd] with _ g f
  exact ⟨g.comp _ f, jnorm_comp g f⟩

lemma shift_id (b : Budget) (x : Hy E) :
    AllJetAt b 1 (fun z => z - x) x :=
  ((AllJetAt.id (x := -x + x) (by simp only [neg_add_cancel, norm_zero]; ugrow []))
    |>.comp_add_left (-x)).congr (.of_forall (Eventually.of_forall fun _ => sub_eq_neg_add ..))

lemma jet_scaled {m : ℝ} {a : Hy (PS 4 → E)} {x ξ : Hy (V 4)}
    (h : SymbolAt b A m a x (p • ξ)) (hb : 1 ≲[b] B) (hr : p/brk (p • ξ) ≲[b] B) (n : ℕ) :
    JetAt b n (A * brk (p • ξ)^m * B^n) (fun z : PS 4 => a (z.1, p • z.2)) (x,ξ) := by
  have s := shift_id b (x,ξ) n
  have f := (s.fst.mono hb).prodMk ((s.snd.const_smul hr).mono (by ugrow []))
  unfold SymbolAt at h
  refine (jet_comp f ((h n).congr_point ?_) hb).congr ?_
  · exact .of_forall (by intro; simp; rfl)
  · refine .of_forall ?_; intro; refine Eventually.of_forall fun z => ?_
    simp only [smul_smul, mul_div_cancel₀ _ (brk_pos _).ne', Prod.fst_sub, Prod.snd_sub,
      ← smul_add, add_sub_cancel]

lemma jet_expand {a : Hy (PS 4 → E)} {x ξ : Hy (V 4)}
    (h : ∀ m : ℝ, SymbolAt b (A/p^m) m a x (p • ξ)) (hp : Ev (1 ≤ p)) (n k : ℕ) :
    JetAt b k (A / (1 + ‖ξ‖)^n) (fun z : PS 4 => a (z.1, p • z.2)) (x,ξ) := by
  have pos : Ev (0 < brk (p • ξ)) := .of_forall (brk_pos _)
  have lo : Ev (p * ‖ξ‖ ≤ brk (p • ξ)) := by
    filter_upwards [hp] with _ hp
    simpa only [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hp)] using norm_le_brk (p • ξ)
  by_cases g : Ev (p ≤ brk (p • ξ))
  · exact (jet_scaled (h (-n)) .rfl (by ugrow [hp,g]) k).mono (by aprice [hp,g,lo])
  · have g' := ev_not.mpr g |>.mono (le_of_not_ge)
    exact (jet_scaled (h k) (by ugrow [hp,pos,g']) .rfl k).mono (by aprice [hp,pos,g',lo])

end

variable [HPeriod] {X : Hy (COp I J)} {a : Hy (FSym I J)}

section
variable [GlobalAlg] [SnapAPI]

lemma profile_expand (h : ZoomPDO b A p X a) (hp : Ev (1 ≤ p)) (n k : ℕ) :
    Profile .cyl b A 1 n k (expand p (cutLow a)) := by
  have g (m) := (h m).symbol.cutLow
  apply Profile.of_jet
  · filter_upwards [(g 0).per] with _ f
    intro x
    exact funext fun ξ => f (p • ξ) x
  intro s x hx ξ
  exact jet_expand (fun m => (g m).jet s x _ (hx.mono fun t => t.trans (by norm_num))) hp _ _

lemma snap_left (h : ZoomPDO b A p X a) (hp : Ev (1 ≤ p)) (n k : ℕ) :
    Snap .cyl b A p 1 n k (leftOp a) (expand p (cutLow a)) := by
  refine (Snap.quant (profile_expand h hp _ _) (.one hp)).congr ?_ (.of_forall rfl)
  filter_upwards [hp] with _ hp
  rw [snapQuant, leftOp_eq]
  refine congrArg (leftRaw) ?_
  exact funext fun x => funext fun ξ => congrArg (cutLow a x)
    (smul_inv_smul₀ (zero_lt_one.trans_le hp).ne' ξ)
end

/-! ## Two subtractions -/

section
variable [SymbolAPI] [RoughAPI]

lemma lower_zoom (h : ZoomPDO b A p X a) (hp : Ev (1 ≤ p)) :
    ZoomSmooth b (A*(1/p)) p (X - leftOp a) := by
  intro m
  have s := (h (m+1)).smooth_sub_leftOp
  rw [add_sub_cancel_right] at s
  exact s.mono (by aprice [hp])

variable [BaseAPI] [KernelAPI] [GlobalAlg] [SnapAPI]

lemma snap_lower (h : ZoomSmooth b (A*(1/p)) p X) (hp : Ev (1 ≤ p)) (hn : 5 ≤ n) (k : ℕ) :
    Snap .cyl b A p 1 n k X 0 := by
  have t : ZoomPDO b (A*(1/p)) p X (extractSym X) := fun m => (h m).principal_extract
  have s := snap_left t hp (n+32) k
  have l := zoom_swift (lower_zoom t hp) hp n
  exact (Snap.add (Snap.of_swift (l.mono (by ugrow [])) (.one hp))
    ((s.mono (by ugrow [hp])).revise (Profile.zero.sub s.profile) (.one hp)) hn).congr
    (.of_forall (sub_add_cancel ..)) (.of_forall (add_zero _))

lemma zoom_snap (h : ZoomPDO b A p X a) (hp : Ev (1 ≤ p)) (n k : ℕ) :
    Snap .cyl b A p 1 n k X (expand p (cutLow a)) :=
  (((snap_lower (lower_zoom h hp) hp (by omega) k).add (snap_left h hp (n+5) k)
    (by omega)).congr (.of_forall (sub_add_cancel ..)) (.of_forall (zero_add _))).lower
    hp (by omega)

end

/-! ## Support bookkeeping for Focus -/

def Matches (L p q : ℝ) := p ≤ L*q ∧ q ≤ L*p

def Ringed {E : Type} [Zero E] (p : Hy ℝ) (a : Hy (ESU → V 4 → E)) : Prop :=
  ∃ L : ℝ, 1 ≤ L ∧ Ev (∀ x ξ, a x ξ ≠ 0 → Matches L p (rad ξ))

omit [HPeriod] in
lemma Matches.trans {L M p q r : ℝ} (h : Matches L p q) (g : Matches M q r)
    (hl : 1 ≤ L) (hm : 1 ≤ M) : Matches (L*M) p r := by
  constructor
  · rw [mul_assoc]
    exact h.1.trans (mul_le_mul_of_nonneg_left g.1 (zero_le_one.trans hl))
  · rw [mul_comm L, mul_assoc]
    exact g.2.trans (mul_le_mul_of_nonneg_left h.2 (zero_le_one.trans hm))

omit [HPeriod] in
lemma Matches.mono {L M p q : ℝ} (h : Matches L p q)
    (hl : 1 ≤ L) (hm : L ≤ M) (hq : 0 ≤ q) : Matches M p q := by
  have hp : 0 ≤ p := nonneg_of_mul_nonneg_right (hq.trans h.2) (zero_lt_one.trans_le hl)
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hm hq),
    h.2.trans (mul_le_mul_of_nonneg_right hm hp)⟩

lemma ringed (h : Focus b A p X a) : Ringed p a := h.supp

section
omit [HPeriod]
variable {E F : Type}
lemma Ringed.narrow [Zero E] [Zero F] {f : Hy (ESU → V 4 → E)} {g : Hy (ESU → V 4 → F)}
    (h : Ringed p f) (he : Ev (∀ x ξ, f x ξ = 0 → g x ξ = 0)) : Ringed p g := by
  obtain ⟨L,l,h⟩ := h
  refine ⟨L,l,?_⟩
  filter_upwards [h,he] with _ h e x ξ hz
  exact h x ξ (mt (e x ξ) hz)

lemma Ringed.add [AddZeroClass E] {f g : Hy (ESU → V 4 → E)}
    (h : Ringed p f) (i : Ringed p g) : Ringed p (f + g) := by
  obtain ⟨L,l,h⟩ := h
  obtain ⟨M,m,i⟩ := i
  refine ⟨max L M,l.trans (le_max_left ..),?_⟩
  filter_upwards [h,i] with _ h i x ξ hz
  by_cases e : f x ξ = 0
  · simp only [Pi.add_apply,e,zero_add] at hz
    exact (i x ξ hz).mono m (le_max_right ..) (rad_nonneg _)
  exact (h x ξ e).mono l (le_max_left ..) (rad_nonneg _)

lemma Ringed.scale [Zero E] {q : Hy ℝ} {f : Hy (ESU → V 4 → E)} (h : Ringed p f)
    (hp : Ev (1 ≤ p)) (hq : Ev (1 ≤ q)) (hpq : p ≲[.base] q) (hqp : q ≲[.base] p) :
    Ringed q f := by
  obtain ⟨L,l,h⟩ := h
  obtain ⟨C,_,c⟩ := Budget.bound_base.mp hpq
  obtain ⟨D,_,d⟩ := Budget.bound_base.mp hqp
  have m : 1 ≤ max 1 (max C D) := le_max_left ..
  refine ⟨_, one_le_mul_of_one_le_of_one_le m l,?_⟩
  filter_upwards [h,hp,hq,c,d] with _ h hp hq c d x ξ hz
  replace hp := zero_le_one.trans hp
  replace hq := zero_le_one.trans hq
  simp only [abs_of_nonneg hp, abs_of_nonneg hq] at c d
  refine Matches.trans ⟨d.trans (mul_le_mul_of_nonneg_right ?_ hp),
    c.trans (mul_le_mul_of_nonneg_right ?_ hq)⟩ (h x ξ hz) m l
  · exact le_max_of_le_right (le_max_right ..)
  · exact le_max_of_le_right (le_max_left ..)

def belt (L : ℝ) : Set (V 4) := {ξ | 1 ≤ L * rad ξ ∧ rad ξ ≤ L}

lemma belt_mem (L) (ξ : V 4) {r : ℝ} (hr : 0 < r) :
    ξ ∈ belt L ↔ Matches L r (rad (r • ξ)) := by
  change _ ∧ _ ↔ _ ∧ _
  rw [rad_smul, abs_of_pos hr, mul_left_comm L r, mul_comm L r,
    mul_le_mul_iff_right₀ hr, ← one_le_div₀ hr, mul_div_cancel_left₀ _ hr.ne']

lemma Ringed.normalize [Zero E] {f : Hy (ESU → V 4 → E)} (h : Ringed p f) (hp : Ev (1 ≤ p)) :
    ∃ L : ℝ, 1 ≤ L ∧ Ev (∀ x ξ, expand p f x ξ ≠ 0 → ξ ∈ belt L) := by
  obtain ⟨L,l,h⟩ := h
  refine ⟨L,l,?_⟩
  filter_upwards [hp,h] with _ hp h x ξ hz
  exact (belt_mem _ _ (zero_lt_one.trans_le hp)).mpr (h x _ hz)

lemma belt_closed (L) : IsClosed (belt L) := by
  exact (isClosed_le continuous_const (continuous_const.mul continuous_rad)).inter
    (isClosed_le continuous_rad continuous_const)

lemma belt_ne {L} {ξ} (h : ξ ∈ belt L) : ξ ≠ 0 := by
  rintro rfl
  exact not_le_of_gt zero_lt_one (by simpa using h.1 : (1:ℝ) ≤ 0)

lemma belt_local [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (PS 4 → E)}
    {x ξ : Hy (V 4)} {L}
    (hs : Ev (∀ z, f z ≠ 0 → z.2 ∈ belt L))
    (h : Ev (ξ ∈ belt L) → AllJetAt b A f (x, ξ)) : AllJetAt b A f (x, ξ) := by
  by_cases g : Ev (ξ ∈ belt L)
  · exact h g
  refine AllJetAt.zero.congr ?_
  filter_upwards [hs, ev_not.mpr g] with _ s g
  filter_upwards [(continuous_snd.tendsto (x,ξ)) ((belt_closed L).isOpen_compl.mem_nhds g)]
    with z hz
  exact not_ne_iff.mp (mt (s z) hz)

end

lemma profile_focus [SnapAPI] (h : Focus b A p X a) (hp : Ev (1 ≤ p)) (n k : ℕ) :
    Profile .cyl b A 1 n k (expand p a) := by
  apply Profile.of_jet
  · filter_upwards [h.per] with _ f; intro x; exact funext fun _ => f _ x
  intro s x hx ξ
  obtain ⟨L,-,hs⟩ := (ringed h).normalize hp
  refine belt_local (L := L) ?_ (fun t => (h.jet s x ξ
    (hx.mono fun r => r.trans (by norm_num))).mono ?_) _
  · exact hs.mono fun r z => r _ _
  · have u : Ev (‖ξ‖ ≤ L) := t.mono fun r => (norm_le_rad _).trans r.2
    have : L ≲[b] 1 := .const L
    aprice [u,this]

lemma focus_snap [Glide.ZoomTheory] [SnapAPI] (h : Focus b A p X a) (hp : Ev (1 ≤ p)) (n k : ℕ) :
    Snap .cyl b A p 1 n k X (expand p a) := by
  obtain ⟨L,l,hs⟩ := h.supp
  by_cases g : Ev (p ≤ L*3)
  · have s := h.zoom.snap hp (n+32) k
    exact s.revise (((profile_focus h hp _ _).sub s.profile).mono
      (by ugrow [g,hp,(show L ≲[b] 1 from .const L)])) (.one hp)
  refine (h.zoom.snap hp n k).congr (.of_forall rfl) ?_
  filter_upwards [hs, ev_not.mpr g] with _ hs g
  refine congrArg (expand p) (funext fun x => funext fun ξ => ?_)
  rw [cutLow]
  by_cases hz : a x ξ = 0
  · rw [hz, smul_zero]
  have r : 3 < rad ξ := lt_of_not_ge fun e =>
    g ((hs x ξ hz).1.trans (mul_le_mul_of_nonneg_left e (zero_le_one.trans l)))
  rw [freqCap, ← rad_sq, Real.smoothTransition.one_of_one_le, one_smul]
  nlinarith only [r]

/-! ## Focus algebra -/

section
variable [SymbolAPI] {X' : Hy (COp I J)} {a' : Hy (FSym I J)}

lemma focus_adjust {b' : Budget} (h : Focus b A p X a) (hb : b ≤ b') (hA : A ≲[b'] B) :
    Focus b' B p X a :=
  ⟨fun m => ((h.zoom m).mono_budget hb).adjust (by ugrow [hA]) le_rfl, h.supp, h.per,
    fun s x ξ hx => ((h.jet s x ξ hx).mono_budget hb).mono hA⟩

lemma focus_mono (h : Focus b A p X a) (hA : A ≲[b] B) : Focus b B p X a :=
  focus_adjust h le_rfl hA

lemma focus_congr (h : Focus b A p X a) (hx : Ev (X = X')) (ha : Ev (a = a')) :
    Focus b A p X' a' where
  zoom m := (h.zoom m).congr hx (ha.mono fun e _ _ _ => by rw [e])
  supp := (ringed h).narrow (ha.mono fun e => by rw [e]; exact fun _ _ => id)
  per := by filter_upwards [ha,h.per] with _ e; rw [e]; exact id
  jet s x ξ hx := (h.jet s x ξ hx).congr (ha.mono fun e => by rw [e])

lemma focus_zero : Focus (I:=I) (J:=J) b A p 0 0 :=
  ⟨fun _ => Principal.zero, ⟨1,le_rfl,.of_forall fun _ _ h => (h rfl).elim⟩,
    .of_forall fun _ _ => rfl, fun _ _ _ _ => AllJetAt.zero⟩

lemma focus_add (h : Focus b A p X a) (g : Focus b A p X' a') :
    Focus b A p (X + X') (a + a') where
  zoom m := (h.zoom m).add (g.zoom m)
  supp := (ringed h).add (ringed g)
  per := by
    filter_upwards [h.per,g.per] with _ f t ξ x
    exact congrArg₂ (· + ·) (f ξ x) (t ξ x)
  jet s x ξ hx := (h.jet s x ξ hx).add (g.jet s x ξ hx)

lemma focus_neg (h : Focus b A p X a) : Focus b A p (-X) (-a) where
  zoom m := (h.zoom m).neg
  supp := (ringed h).narrow (.of_forall fun _ _ => neg_eq_zero.mpr)
  per := h.per.mono fun f ξ x => congrArg Neg.neg (f ξ x)
  jet s x ξ hx := (h.jet s x ξ hx).neg

lemma focus_sub (h : Focus b A p X a) (g : Focus b A p X' a') :
    Focus b A p (X - X') (a - a') := by
  simpa only [sub_eq_add_neg] using focus_add h (focus_neg g)

lemma focus_smul (h : Focus b A p X a) (c : Hy ℂ) :
    Focus b (‖c‖ * A) p (c • X) (c • a) where
  zoom m := ((h.zoom m).smul c).adjust (by ugrow []) le_rfl
  supp := (ringed h).narrow (.of_forall fun _ _ e => by simp only [Pi.smul_apply,e,smul_zero])
  per := h.per.mono fun f ξ x => congrArg (c • ·) (f ξ x)
  jet s x ξ hx := AllJetAt.bilinear (ContinuousLinearMap.lsmul ℝ ℂ) (.const .rfl)
    (h.jet s x ξ hx)

lemma focus_dag (h : Focus b A p X a) : Focus b A p X† (fun x ξ => (a x ξ)ᴴ) where
  zoom m := (h.zoom m).dag
  supp := (ringed h).narrow (.of_forall fun _ _ e => by rw [e, Matrix.conjTranspose_zero])
  per := h.per.mono fun f ξ x => congrArg _ (f ξ x)
  jet s x ξ hx := by
    simpa only [Single.adj_eq] using! (h.jet s x ξ hx).map Single.adj

variable {Y : Hy (COp K I)} {v : Hy (FSym K I)}

lemma focus_mul (h : Focus b A p X a) (g : Focus b B p Y v) :
    Focus b (A*B) p (X ⊚ Y) (fun x ξ => a x ξ * v x ξ) where
  zoom m := by
    have i := (h.zoom m).mul (g.zoom 0)
    simp only [Real.rpow_zero, div_one, add_zero] at i
    exact i.adjust (by ugrow []) le_rfl
  supp := (ringed h).narrow (.of_forall fun _ _ e => by rw [e, Matrix.zero_mul])
  per := by
    filter_upwards [h.per,g.per] with _ f t ξ x
    exact congrArg₂ _ (f ξ x) (t ξ x)
  jet s x ξ hx := by
    simpa only [Single.mm_real] using! (h.jet s x ξ hx).bilinear (Single.mm ℝ) (g.jet s x ξ hx)

lemma focus_scale {q : Hy ℝ} (h : Focus b A p X a) (hp : Ev (1 ≤ p)) (hq : Ev (1 ≤ q))
    (hpq : p ≲[.base] q) (hqp : q ≲[.base] p) :
    Focus b A q X a where
  zoom m := (h.zoom m).adjust
    (by aprice [hp,hq,hpq.mono b.base_le,hqp.mono b.base_le]) le_rfl
  supp := (ringed h).scale hp hq hpq hqp
  per := h.per
  jet s x ξ hx := by
    refine (AllJetAt.comp_centered (f := fun z : PS 4 => (z.1, (q/p) • z.2))
      (h.jet s x _ hx) ?_).congr ?_
    · have i := shift_id b (x,ξ)
      simpa only [Prod.snd_sub, smul_sub] using!
        i.fst.prodMk ((i.snd.const_smul (show q/p ≲[b] 1 by ugrow [hp,hqp.mono b.base_le])).mono
          (by ugrow []))
    · filter_upwards [hp] with _ hp
      refine Eventually.of_forall fun z => ?_
      simp only [expand, smul_smul, mul_div_cancel₀ _ (zero_lt_one.trans_le hp).ne']

/-! ## Multiplication by a homogeneous symbol -/

variable {m : ℝ}

section
omit [SymbolAPI]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (ESU → V 4 → E)}

lemma per_homog (h : Symbol b A m f) (hh : Ev (FrameHomog m f)) :
    Ev (∀ ξ, ξ ≠ 0 → Per (fun x => f x ξ)) := by
  filter_upwards [h.per, hh] with _ h hh ξ hz x
  let t := 2/‖ξ‖
  have hp : 0 < t := div_pos (by norm_num) (norm_pos_iff.mpr hz)
  have ht : 1 < ‖t • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg hp.le, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
    norm_num
  apply smul_right_injective E (Real.rpow_pos_of_pos hp m).ne'
  dsimp only
  rw [← hh _ _ hz _ hp, ← hh _ _ hz _ hp]
  exact h _ ht x

omit [HPeriod] in
lemma belt_high {L} {ξ} (l : 1 ≤ L) (h : ξ ∈ belt L) :
    1 < ‖(4*L) • ξ‖ ∧ brk ((4*L) • ξ) ≤ 1 + 4 * ((4*L)*L) := by
  have u := brk_le ((4*L) • ξ)
  rw [Fintype.card_fin] at u
  have n := rad_le ξ
  norm_num at n u
  rw [show Real.sqrt 4 = 2 from (Real.sqrt_eq_rpow _).trans (by norm_num)] at n
  have t : 0 ≤ L := zero_le_one.trans l
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at u ⊢
  have : ‖ξ‖ ≤ L := (norm_le_rad ξ).trans h.2
  constructor <;> nlinarith only [t,h.1,this,u,n]

lemma jet_homog (h : Symbol b A m f) (hh : Ev (FrameHomog m f)) (hp : Ev (1 ≤ p))
    (s : Hy Patch) (x ξ : Hy (V 4)) (hx : Ev (‖x‖ ≤ 1/4))
    {L} (l : 1 ≤ L) (hb : Ev (ξ ∈ belt L)) :
    AllJetAt b (A*p^m) (fun z : PS 4 => expand p f (s.pt z.1) z.2) (x,ξ) := by
  let r := 4*L
  have hr : 0 < r := mul_pos (by norm_num) (zero_lt_one.trans_le l)
  have low : Ev (1 ≤ brk (r • ξ)) := .of_forall (one_le_brk _)
  have up : brk (r • ξ) ≲[b] 1 :=
    (Budget.Bound.of_le (.of_forall (brk_nonneg _))
      (hb.mono fun t => (belt_high l t).2)).trans (.const _)
  have i : AllJetAt b A (fun z : PS 4 => expand r f (s.pt z.1) z.2) (x,ξ) := fun n =>
    (jet_scaled (p := r) (h.jet s x _ hx (hb.mono fun t => (belt_high l t).1))
      .rfl (by ugrow [low,(show r ≲[b] 1 from .const r)]) n).mono (by aprice [low,up])
  have t : (p/r)^m ≲[b] p^m := by aprice [hp,hr]
  refine ((i.const_smul t).mono (by ugrow [])).congr ?_
  filter_upwards [hh,hp,hb] with _ h hp hb
  filter_upwards [(continuous_snd.tendsto (x,ξ)).eventually (eventually_ne_nhds (belt_ne hb))]
    with z hz
  rw [expand, expand, ← h _ _ (smul_ne_zero hr.ne' hz) _ (by positivity), smul_smul,
    div_mul_cancel₀ _ hr.ne']

end

omit [SymbolAPI] in
lemma focus_origin (h : Focus b A p X a) (hp : Ev (1 ≤ p)) : Ev (∀ x, a x 0 = 0) := by
  obtain ⟨_,_,hs⟩ := h.supp
  filter_upwards [hp,hs] with _ hp hs x
  by_contra e
  apply (zero_lt_one.trans_le hp).not_ge
  simpa using (hs _ _ e).1

lemma focus_mul_principal (h : Focus b A p X a) (g : Principal b B m Y v)
    (hh : Ev (FrameHomog m v)) (hp : Ev (1 ≤ p)) :
    Focus b (A*B*p^m) p (X ⊚ Y) (fun x ξ => a x ξ * v x ξ) where
  zoom t := ((h.zoom (t-m)).mul g).adjust (by aprice [hp]) (sub_add_cancel ..).le
  supp := (ringed h).narrow (.of_forall fun _ _ e => by rw [e, Matrix.zero_mul])
  per := by
    filter_upwards [h.per,per_homog g.symbol hh,focus_origin h hp] with _ f t e ξ x
    by_cases hz : ξ = 0
    · subst ξ
      simp only [e, Matrix.zero_mul]
    exact congrArg₂ _ (f ξ x) (t ξ hz x)
  jet s x ξ hx := by
    obtain ⟨L,l,hs⟩ := (ringed h).normalize hp
    refine belt_local (L := L) ?_ fun hb => ?_
    · exact hs.mono fun t z hz => t (s.pt z.1) _ fun e => hz (by
        dsimp only [expand] at e ⊢; rw [e, Matrix.zero_mul])
    simpa only [Single.mm_real, mul_assoc] using!
      (h.jet s x ξ hx).bilinear (Single.mm ℝ) (jet_homog g.symbol hh hp s x ξ hx l hb)

lemma principal_mul_focus (h : Principal b A m X a) (hh : Ev (FrameHomog m a))
    (g : Focus b B p Y v) (hp : Ev (1 ≤ p)) :
    Focus b (A*B*p^m) p (X ⊚ Y) (fun x ξ => a x ξ * v x ξ) := by
  refine focus_congr (focus_mono
    (focus_dag (focus_mul_principal (focus_dag g) h.dag ?_ hp)) (by ugrow [])) ?_ ?_
  · refine hh.mono fun e x ξ hz r hr => ?_
    dsimp only
    rw [e x ξ hz r hr, Matrix.conjTranspose_smul, star_trivial]
  · exact .of_forall (by intro; rw [MatOp.dag_mul, MatOp.dag_dag, MatOp.dag_dag])
  · exact .of_forall fun {_} => funext fun _ => funext fun _ => by simp

end

/-! ## Focused spectral multipliers

We check jets of multiplier symbols by a change of scale (so that
they live entirely in the high region of ordinary symbol estimates).
-/

/-- The zoom conclusion is available at all scales, with symbol
independent of scale after expansion. -/
lemma focus_of_template {a : ℝ → V 4 → Matrix J I ℂ}
    (hp : Ev (1 ≤ p))
    (hz : ZoomPDO b 1 p X (fun _ => a p))
    (hi : ∀ r : ℝ, 1 ≤ r → Symbol b (1/r^(0:ℝ)) 0 (fun _ => a r))
    {f : V 4 → Matrix J I ℂ} (he : ∀ r : ℝ, 0 < r → ∀ ξ, a r (r • ξ) = f ξ)
    {L : ℝ} (l : 1 ≤ L) (hs : ∀ ξ, f ξ ≠ 0 → ξ ∈ belt L) :
    Focus b 1 p X (fun _ => a p) := by
  refine ⟨hz, ⟨L,l,?_⟩, .of_forall fun _ _ => rfl, ?_⟩
  · filter_upwards [hp] with _ hp _ ξ
    have h := zero_lt_one.trans_le hp
    rw [← smul_inv_smul₀ h.ne' ξ, he p h]
    exact fun g => (belt_mem _ _ h).mp (hs _ g)
  intro s x ξ hx
  let r := 4*L
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le (by norm_num) l
  have pos := zero_lt_one.trans_le hr
  apply belt_local (L := L)
  · filter_upwards [hp] with _ hp z
    dsimp only [expand]
    rw [he p (zero_lt_one.trans_le hp)]
    exact hs _
  intro t n
  have g := (hi r hr).jet s x (r • ξ) hx (t.mono fun t => (belt_high l t).1)
  have low : Ev (1 ≤ brk (r • ξ)) := .of_forall (one_le_brk _)
  have i := jet_scaled (p := r) g .rfl (by ugrow [low, (show r ≲[b] 1 from .const r)]) n
  simp only [Real.rpow_zero, div_one, mul_one, one_pow] at i
  refine i.congr ?_
  filter_upwards [hp] with _ hp
  refine Eventually.of_forall fun z => ?_
  dsimp only [expand]
  rw [he p (zero_lt_one.trans_le hp), he r pos]

inductive Shape
  | lap | wave

namespace Shape

def tail : Shape → ℝ → ℝ
  | lap => abs
  | wave => fun z => z^2

def wt : Shape → ℕ
  | lap => 2
  | wave => 1

def energy (d : Shape) (x : ℝ × ℝ) := x.1^2 + d.tail x.2

def size (d : Shape) (t z : ℝ) := Real.sqrt (1 + t^2 + d.tail z)

def region (d : Shape) (l u : ℝ) := {x | d.energy x ∈ Set.Icc l u}

def Template (d : Shape) (l u : ℝ) (f : ℝ → ℝ → ℂ) : Prop :=
  0 < l ∧ ContDiff ℝ ∞ (Function.uncurry f) ∧
  ∀ t z, f t z ≠ 0 → (t,z) ∈ d.region l u

end Shape

section
omit [HPeriod]
open Shape
variable {d : Shape} {l u : ℝ}

lemma tail_nonneg (d : Shape) (z : ℝ) : 0 ≤ d.tail z := by
  cases d <;> unfold tail <;> positivity

lemma size_pos (d : Shape) (t z : ℝ) : 0 < d.size t z := by
  have := tail_nonneg d z
  unfold size; positivity

lemma region_compact (d : Shape) (l u : ℝ) : IsCompact (d.region l u) := by
  apply (isCompact_closedBall 0 (1+u)).of_isClosed_subset
  · exact isClosed_Icc.preimage (show Continuous d.energy by
      cases d <;> unfold energy tail <;> fun_prop)
  rintro ⟨t,z⟩ ⟨-,h⟩
  simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
    max_le_iff]
  change t^2 + d.tail z ≤ u at h
  have w (x : ℝ) : |x| ≤ 1+x^2 := by nlinarith only [sq_abs x]
  refine ⟨(w t).trans (by linarith only [h,tail_nonneg d z]),?_⟩
  cases d <;> unfold tail at h <;> linarith only [w z,h,sq_nonneg t]

lemma region_scale {p t z : ℝ} (hp : 1 ≤ p) (h : (t/p,z/p^d.wt) ∈ d.region l u) :
    l ≤ (d.size t z / p)^2 ∧ (d.size t z / p)^2 ≤ 1 + u := by
  have e : d.tail (z/p^d.wt) = d.tail z / p^2 := by
    cases d
    · rw [wt, tail, abs_div, abs_of_nonneg (sq_nonneg p)]
    · simp only [wt, pow_one, tail, div_pow]
  have nn := tail_nonneg d z
  simp only [region, Set.mem_ofPred_eq, Set.mem_Icc, energy] at h
  rw [e, div_pow, ← add_div] at h
  rw [size, div_pow, Real.sq_sqrt (by positivity), add_assoc, add_div]
  exact ⟨h.1.trans (le_add_of_nonneg_left (by positivity)), add_le_add
    (div_le_self zero_le_one (one_le_pow₀ hp)) h.2⟩

lemma template_jet {f : ℝ → ℝ → ℂ} (hf : d.Template l u f)
    (hp : Ev (1 ≤ p)) (t z : Hy ℝ) (m : ℝ) :
    AllJetAt b (1/p^m * d.size t z ^ m)
      (fun h : ℝ × ℝ => f ((t + d.size t z * h.1)/p) ((z + d.size t z ^ d.wt * h.2)/p^d.wt)) 0 := by
  let F : Hy ((ℝ × ℝ) → ℝ × ℝ) := fun h =>
    ((t + d.size t z * h.1)/p, (z + d.size t z ^ d.wt * h.2)/p^d.wt)
  by_cases hr : Ev (F 0 ∈ d.region l u)
  swap
  · refine AllJetAt.zero.congr ?_
    filter_upwards [ev_not.mpr hr] with _ hr
    have hc : Continuous F := by unfold F; fun_prop
    filter_upwards [(hc.tendsto 0).eventually
      ((region_compact d l u).isClosed.isOpen_compl.mem_nhds hr)] with x hx
    exact not_ne_iff.mp (mt (hf.2.2 _ _) hx)
  have i : AllJetAt b 1 (Function.uncurry f) (F 0) :=
    .of_compact (region_compact ..) (fun _ _ => hf.2.1.contDiffAt) hr
  simp only [F, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at hr
  have h := (hp.and hr).mono fun ⟨hp,t⟩ => region_scale hp t
  have pos : Ev (0 < d.size t z) := .of_forall (size_pos ..)
  have ub := h.mono And.right
  have lb := h.mono And.left
  have small : d.size t z / p ≲[b] 1 := by aprice [ub,pos,hp]
  refine (AllJetAt.comp_centered (f := F) i ?_).mono (by aprice [small,lb,hf.1,pos,hp])
  have j : AllJetAt b 1 (fun x : ℝ × ℝ => x) 0 := .id (.const _)
  have j₁ := j.fst.const_smul small
  have j₂ := j.snd.const_smul (small.pow d.wt)
  simp only [one_pow, mul_one, smul_eq_mul, div_pow] at j₁ j₂
  refine (j₁.prodMk j₂).congr (.of_forall ?_)
  intro
  refine Eventually.of_forall fun x => ?_
  simp only [F, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

lemma region_belt (hl : 0 < l) (u : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ ξ : V 4, rad ξ ^ 2 ∈ Set.Icc l u → ξ ∈ belt L := by
  refine ⟨max 1 (max (Real.sqrt l)⁻¹ (Real.sqrt u)),le_max_left ..,?_⟩
  rintro ξ ⟨t,g⟩
  have i := Real.sqrt_le_sqrt t
  have j := Real.sqrt_le_sqrt g
  rw [Real.sqrt_sq (rad_nonneg _)] at i j
  refine ⟨?_,j.trans (le_max_of_le_right (le_max_right ..))⟩
  nth_rw 1 [← inv_mul_cancel₀ (Real.sqrt_pos.mpr hl).ne']
  exact mul_le_mul (le_max_of_le_right (le_max_left ..)) i (by positivity)
    (zero_le_one.trans (le_max_left ..))

lemma rad_split (ξ : V 4) : rad ξ ^ 2 = (-ξ 0)^2 + rad (space ξ)^2 := by
  rw [rad_sq, rad_sq, dotProduct, Fin.sum_univ_succ, neg_sq, sq]
  rfl

end

open Shape
variable {l u : ℝ}

omit [HPeriod] in
lemma space_smul (p : ℝ) (ξ : V 4) : space (p • ξ) = p • space ξ := rfl

omit [HPeriod] in
lemma norm_rad {p : ℝ} (hp : 0 < p) (ξ : V 4) :
    -(p • ξ) 0 / p = -ξ 0 ∧ rad (space (p • ξ)) / p = rad (space ξ) := by
  simp only [Pi.smul_apply, smul_eq_mul, space_smul, rad_smul, abs_of_pos hp,
    neg_div, mul_div_cancel_left₀ _ hp.ne', and_self]

lemma focus_lap [SpectralAPI] [DecidableEq I] {f : ℝ → ℝ → ℂ}
    (hf : lap.Template l u f) (hp : Ev (1 ≤ p)) :
    Focus b 1 p (lapOp (I := I) (fun t z => f (t/p) (z/p^2)))
      (fun _ ξ => f (-ξ 0 / p) ((space ξ ⬝ᵥ space ξ)/p^2) • 1) := by
  let a : ℝ → V 4 → Matrix I I ℂ := fun p ξ =>
    f (-ξ 0 / p) ((space ξ ⬝ᵥ space ξ)/p^2) • 1
  have hz {q : Hy ℝ} (hq : Ev (1 ≤ q)) :
      ZoomPDO b 1 q (lapOp (fun t z => f (t/q) (z/q^2))) (fun _ => a q) :=
    fun m => principal_lapOp (fun t z => template_jet hf hq t z m)
  obtain ⟨L,g,h⟩ := region_belt hf.1 u
  refine focus_of_template (a := a) (f := fun ξ => f (-ξ 0) (rad (space ξ)^2) • 1)
    hp (hz hp) (fun r hr => (hz (.of_forall hr) _).symbol) ?_ g ?_
  · intro r hr ξ
    simp only [a, ← rad_sq, ← div_pow, (norm_rad hr ξ).1, (norm_rad hr ξ).2]
  · intro ξ hv
    have hf := hf.2.2 (-ξ 0) (rad (space ξ)^2) (by intro e; rw [e, zero_smul] at hv; exact hv rfl)
    apply h
    simpa only [region, energy, tail, Set.mem_ofPred_eq, abs_pow, sq_abs,
      rad_split ξ] using hf

section
variable {χ g : ℝ → ℝ}

omit [HPeriod] in
lemma ring_sqrt (hχ : RingCut χ) : ContDiff ℝ ∞ (fun z => χ (Real.sqrt z)) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z = 0
  · obtain ⟨L,l,s⟩ := hχ.supp
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    have i : Real.sqrt z < L⁻¹ := by
      rw [hz, Real.sqrt_zero]
      exact inv_pos.mpr (zero_lt_one.trans_le l)
    filter_upwards [(Real.continuous_sqrt.tendsto z).eventually (gt_mem_nhds i)] with x hx
    exact not_ne_iff.mp (fun g => hx.not_ge (s _ g).1)
  exact hχ.smooth.contDiffAt.comp _ (contDiffAt_id.sqrt hz)

omit [HPeriod] in
lemma lap_ring (hχ : RingCut χ) (hg : ContDiff ℝ ∞ g)
    {C : ℝ} (hs : ∀ t, g t ≠ 0 → |t| ≤ C) {e : ℝ} (he : e ∈ Set.Icc (0:ℝ) 1) :
    ∃ l u, lap.Template l u (fun t z => ↑(χ (Real.sqrt (e*t^2 + z)) * g t : ℝ)) := by
  obtain ⟨L,k,s⟩ := hχ.supp
  have i := inv_pos.mpr (zero_lt_one.trans_le k)
  refine ⟨(L⁻¹)^2,2*C^2 + L^2,pow_pos i _,?_,?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (((ring_sqrt hχ).comp
      ((contDiff_const.mul (contDiff_fst.pow 2)).add contDiff_snd)).mul
      (hg.comp contDiff_fst))
  intro t z h
  rw [Ne, Complex.ofReal_eq_zero, mul_eq_zero, not_or] at h
  obtain ⟨a,b⟩ := s _ h.1
  have p := Real.sqrt_pos.mp (i.trans_le a)
  have lo := pow_le_pow_left₀ i.le a 2
  have up := pow_le_pow_left₀ (Real.sqrt_nonneg _) b 2
  have tt := pow_le_pow_left₀ (abs_nonneg _) (hs _ h.2) 2
  rw [sq_abs] at tt
  rw [Real.sq_sqrt p.le] at lo up
  change t^2 + |z| ∈ Set.Icc _ _
  have em := mul_nonneg he.1 (sq_nonneg t)
  have eb := mul_le_mul_of_nonneg_right he.2 (sq_nonneg t)
  constructor
  · linarith only [lo,eb, le_abs_self z]
  · rw [← le_sub_iff_add_le', abs_le]
    constructor <;> linarith only [up,em,eb,tt,p,sq_nonneg C,sq_nonneg L]
omit [HPeriod] in
lemma lap_lam (hχ : RingCut χ) (hg : ContDiff ℝ ∞ g) :
    ∃ l u f, lap.Template l u f ∧
      ∀ (p t z r : ℝ), 0 < p → 0 ≤ z → 0 ≤ r → r^2 = t^2+z →
        f (t/p) (z/p^2) = ↑(χ (r/p) * g (t/p) : ℝ) := by
  obtain ⟨L,k,s⟩ := hχ.supp
  let g' := fun t => Real.smoothTransition (1 + L^2 - t^2) * g t
  have h : ContDiff ℝ ∞ g' :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))).mul hg
  have hs (t) (hz : g' t ≠ 0) : |t| ≤ L+1 := by
    by_contra! e
    have : 1 + L^2 - t^2 ≤ 0 := by
      nlinarith only [e,k,sq_abs t]
    exact hz (by unfold g'; rw [Real.smoothTransition.zero_of_nonpos this, zero_mul])
  obtain ⟨l,u,hf⟩ := lap_ring hχ h hs (e := 1) ⟨zero_le_one,le_rfl⟩
  refine ⟨l,u,_,hf,?_⟩
  intro p t z r hp hz hr he
  rw [one_mul, div_pow, ← add_div, ← he, ← div_pow, Real.sqrt_sq (by positivity)]
  by_cases eq : χ (r/p) = 0
  · rw [eq, zero_mul, zero_mul]
  unfold g'
  rw [Real.smoothTransition.one_of_one_le, one_mul]
  have le : (t/p)^2 ≤ L^2 := calc
    _ ≤ (r/p)^2 := by
      rw [div_pow,div_pow,he]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hz) (by positivity)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (s _ eq).2 2
  linarith only [le]

variable [SpectralAPI] [SymbolAPI] [DecidableEq I]

lemma focus_lam_mul (hχ : RingCut χ) (hg : ContDiff ℝ ∞ g) (hp : Ev (1 ≤ p)) :
    Focus b 1 p
      (MatOp.diag (fun i : CIdx × I => ((χ (lam i.1 / p) * g (tau i.1.1 / p) : ℝ) : ℂ)))
      (fun _ ξ => (χ (rad ξ / p) * g (-ξ 0 / p)) • 1) := by
  obtain ⟨_,_,_,hf,he⟩ := lap_lam hχ hg
  refine focus_congr (focus_lap hf hp) ?_ ?_
  · filter_upwards [hp] with _ hp
    exact congrArg MatOp.diag (funext fun i =>
      he _ _ _ _ (zero_lt_one.trans_le hp) (sq_nonneg _) (lam_pos _).le (lam_sq i.1))
  · filter_upwards [hp] with _ hp
    funext x ξ
    rw [← rad_sq, he _ _ _ _ (zero_lt_one.trans_le hp) (sq_nonneg _) (rad_nonneg _)
      (rad_split ξ), Complex.coe_smul]

lemma focus_lam (hχ : RingCut χ) (hp : Ev (1 ≤ p)) :
    Focus b 1 p (MatOp.diag (fun i : CIdx × I => χ (lam i.1 / p)))
      (fun _ ξ => χ (rad ξ / p) • 1) := by
  simpa only [mul_one] using
    focus_lam_mul (b := b) (I := I) hχ (contDiff_const (c := 1)) hp

end

section
variable {L : ℝ}

omit [HPeriod] in
lemma wave_symbol {f : ℝ → ℝ → ℂ} (hf : wave.Template l u f)
    (hs : ∀ t z, f t z ≠ 0 → L ≤ z) (hl : 0 < L)
    (hp : Ev (1 ≤ p)) (m : ℝ) :
    WaveSymbol b (1/p^m) m (fun t z => f (t/p) (z/p)) := by
  constructor
  · let C := Real.sqrt (1+u) + 1
    have hc : 0 < C := by unfold C; positivity
    refine ⟨L/C,div_pos hl hc,?_⟩
    filter_upwards [hp] with _ hp t z h
    by_contra hz
    have hi := (region_scale (d := wave) hp
      (by simpa only [wt,pow_one] using hf.2.2 _ _ hz)).2
    have pp : 0 < p := zero_lt_one.trans_le hp
    have ub : waveSize t z / p ≤ C :=
      (Real.le_sqrt_of_sq_le hi).trans (le_add_of_nonneg_right zero_le_one)
    apply (div_lt_div_of_pos_right h pp).not_ge
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left ub (by positivity)).trans ?_
    rw [div_mul_cancel₀ _ hc.ne']
    exact hs _ _ hz
  · intro t z
    simpa only [wt, pow_one] using! template_jet (b := b) hf hp t z m

omit [HPeriod] in
lemma wave_template {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hl : 1 ≤ L) (hs : ∀ t z, f t z ≠ 0 → |t| ≤ L ∧ L⁻¹ ≤ z ∧ z ≤ L) :
    wave.Template (L⁻¹^2) (L^2+L^2) f := by
  have hp := inv_pos.mpr (zero_lt_one.trans_le hl)
  refine ⟨pow_pos hp _, hf, fun t z h => ?_⟩
  obtain ⟨ht,hz,g⟩ := hs t z h
  have i := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at i
  exact ⟨(pow_le_pow_left₀ hp.le hz 2).trans (le_add_of_nonneg_left (sq_nonneg t)),
    add_le_add i (pow_le_pow_left₀ (hp.le.trans hz) g _)⟩

variable {f : Sense → ℝ → ℝ → ℂ}

omit [HPeriod] in
lemma wave_mem (hf : ∀ s, wave.Template l u (f s))
    (ξ : V 4) (h : waveMat f ξ ≠ 0) :
    rad ξ ^ 2 ∈ Set.Icc l u := by
  rw [rad_split]
  by_contra e
  have z (s) : f s (-ξ 0) (rad (space ξ)) = 0 := by
    by_contra g
    exact e ((hf s).2.2 _ _ g)
  apply h
  unfold waveMat
  change senseDiag (fun s => f s _ (rad (space ξ))) = _
  simp [senseDiag, z]

omit [HPeriod] in
lemma wave_expand (f : Sense → ℝ → ℝ → ℂ) (r : ℝ) (hr : 0 < r) (ξ : V 4) :
    waveMat (fun s t z => f s (t/r) (z/r)) (r • ξ) = waveMat f ξ := by
  unfold waveMat
  refine congrArg senseDiag (funext fun s => ?_)
  exact congrArg₂ (f s) (norm_rad hr ξ).1 (norm_rad hr ξ).2

variable [SpectralAPI]

lemma focus_csp
    (hf : ∀ s, ContDiff ℝ ∞ (Function.uncurry (f s)))
    (hs : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ s t r, f s t r ≠ 0 → |t| ≤ L₀ ∧ L₀⁻¹ ≤ r ∧ r ≤ L₀)
    (hp : Ev (1 ≤ p)) :
    Focus b 1 p (csp fun s i n => f s (tau i/p) (n/p))
      (fun _ => waveMat (fun s t r => f s (t/p) (r/p))) ∧
    Focus b 1 p (projectTT ⊚ csp fun s i n => f s (tau i/p) (n/p))
      (fun _ ξ => ttMat (space ξ) * waveMat (fun s t r => f s (t/p) (r/p)) ξ) := by
  obtain ⟨L,k,hs⟩ := hs
  have pos := inv_pos.mpr (zero_lt_one.trans_le k)
  have h (s) := wave_template (hf s) k (hs s)
  have cal {q : Hy ℝ} (hq : Ev (1 ≤ q)) (m) := waveCal_of_symbol (b := b) (fun s =>
    wave_symbol (h s) (fun t z e => (hs s t z e).2.1) pos hq m)
  obtain ⟨C,g,i⟩ := region_belt (pow_pos pos 2) (L^2+L^2)
  let w := fun r => waveMat (fun s t z => f s (t/r) (z/r))
  constructor
  · exact focus_of_template (a := w) hp (fun m => (cal hp m).main)
      (fun r hr => (cal (.of_forall hr) 0).main.symbol) (wave_expand f) g
      (fun ξ hz => i ξ (wave_mem h ξ hz))
  · refine focus_of_template (a := fun r ξ => ttMat (space ξ) * w r ξ)
      (f := fun ξ => ttMat (space ξ) * waveMat f ξ) hp (fun m => (cal hp m).tt)
      (fun r hr => (cal (.of_forall hr) 0).tt.symbol) ?_ g ?_
    · intro r hr ξ
      unfold w
      rw [wave_expand f r hr, space_smul, ttMat_smul _ hr]
    · exact fun ξ hz => i ξ (wave_mem h ξ (by intro e; rw [e, Matrix.mul_zero] at hz; exact hz rfl))

end

end Annulus

/-! ## Providers for the smooth part -/

open Annulus in
theorem zoom_theory [SymbolAPI] [RoughAPI] [BaseAPI] [KernelAPI] [GlobalAlg] [SnapAPI] :
    Glide.ZoomTheory where
  swift := zoom_swift
  snap := zoom_snap

open Annulus in
theorem focus_theory [SymbolAPI] [Glide.ZoomTheory] [SnapAPI] [SpectralAPI] :
    Glide.FocusTheory where
  snap := focus_snap
  adjust := focus_adjust
  mono := focus_mono
  congr := focus_congr
  scale := focus_scale
  zero := focus_zero
  add := focus_add
  sub := focus_sub
  smul := focus_smul
  dag := focus_dag
  mul h g _ := focus_mul h g
  mul_principal := focus_mul_principal
  mul_focus := principal_mul_focus
  focus_lam := Annulus.focus_lam
  focus_lam_mul := Annulus.focus_lam_mul
  focus_csp := Annulus.focus_csp

/-!
# Spatial spectral profiles via time restriction

We tensor with a fixed normalized temporal symbol, using
a period chosen so the temporal samples have an exact sum.
At time zero, both actual and principal kernels for the tensor
then recover the spatial ones, up to explicit factors. Thus we
can read a spatial single-scale expansion directly from a spacetime
one.
-/

namespace Annulus
variable {I J : Type}

/-! ## Tensor kernel -/

def stest (X : SOp I J) (x : S3) (j : J) : SField I :=
  fun i => conj (stoFn (X.col i) x j)

/-- Tensor with a temporal spectral multiplier. -/
def tensor (f : ℤ → ℝ) (X : SOp I J) : COp I J :=
  fiberOp (fun k => (f k : ℂ) • X)

section
variable [Period]

lemma skernel_entry (X : SOp I J) (x y : S3) (j i) :
    kernel .space X x y j i = conj (stoFn (stest X x j) y i) := by
  unfold kernel
  rw [stoFn, Modes.fn_def]
  rfl

def pref := (Real.sqrt Period.len)⁻¹

variable [Fintype I] [Fintype J] [BaseAPI]

lemma slice_fn {u : CField I} (h : Fits (full 3) u) (x : S3) (i : I) :
    HasSum (fun k => (pref : ℂ) * stoFn (fiber k u) x i) (toFn u (0,x) i) := by
  refine (hasSum_toFn_apply h ..).prod_fiberwise fun k => ?_
  have f := fits_fiber h k
  rw [wfiber_full] at f
  have t : Fits (spat 2) (fiber k u) :=
    (f.wmono (spat_le_slice _ (by norm_num))).wmono (spat.mono (by norm_num))
  simpa [cmode,tmode,pref,mul_assoc,fiber_apply] using
    (hasSum_stoFn_apply t x i).mul_left (pref : ℂ)

lemma slice_single {u : SField I} {k : ℤ} (h : Fits (full 3) (inject k u)) (x : S3) (i : I) :
    toFn (inject k u) (0,x) i = (pref : ℂ) * stoFn u x i := by
  rw [← (slice_fn h x i).tsum_eq, tsum_eq_single k, fiber_inject]
  intro l hl
  rw [fiber_inject_ne hl, map_zero]
  simp

variable {f : ℤ → ℝ} {X : SOp I J}

omit [Fintype I] in
lemma fiber_test (h : MMaps (full (-3)) (full 3) (tensor f X)) (x : S3) (j k) :
    fiber k (test (tensor f X) (0,x) j) =
      ((pref : ℂ) * f k) • stest X x j := by
  funext i
  have c := h.col ((k,i.1),i.2)
  rw [tensor, fiberOp_col, MatOp.smul_col] at c
  rw [fiber_apply, test, tensor, fiberOp_col, MatOp.smul_col, slice_single c,
    map_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, stest, smul_eq_mul, smul_eq_mul]
  simp only [map_mul, Complex.conj_ofReal, mul_assoc]

omit [Fintype I] in
lemma fits_test {X : COp I J} (h : MMaps (full (-3)) (full 3) X) (x j) :
    Fits (full 3) (test X x j) := by
  rw [full.neg] at h
  obtain ⟨_,h⟩ := h
  exact (ball_test (p := 1) le_rfl (h.wmono le_rfl (full.one_le (by norm_num))) h x j).fits

lemma kernel_tensor {s : ℝ} (h : MMaps (full (-3)) (full 3) (tensor f X))
    (hs : HasSum f s) (x y : S3) :
    kernel .cyl (tensor f X) (0,x) (0,y) =
      (s / Period.len) • kernel .space X x y := by
  ext j i
  rw [kernel_entry, Matrix.smul_apply, skernel_entry]
  have t := slice_fn (fits_test h (0,x) j) y i
  simp only [fiber_test h, map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc] at t
  rw [t.unique (((Complex.hasSum_ofReal.mpr hs).mul_left _).mul_right _)]
  simp only [map_mul, Complex.conj_ofReal]
  have e : pref * pref = Period.len⁻¹ := by
    rw [← sq, pref, inv_pow, Real.sq_sqrt Period.len_pos.le]
  rw [← Complex.ofReal_mul, e, Complex.real_smul, ← Complex.ofReal_mul, div_eq_inv_mul]

lemma space_synth {X : SOp I J} (hf : ∀ i, Fits 1 (X.col i))
    (ht : ∀ x j, Fits 1 (stest X x j)) :
    kernelOp .space (kernel .space X) = X := by
  apply MatOp.ext
  intro q p
  unfold kernelOp
  change spaceWaves.cf₀ (fun x => conj (spaceWaves.cf₀ (fun y => conj
    (kernel .space X x y q.2 p.2)) p.1)) q.1 = _
  have e (x) :
      conj (spaceWaves.cf₀ (fun y => conj (kernel .space X x y q.2 p.2)) p.1) =
        stoFn (X.col p) x q.2 := by
    simp only [skernel_entry, starRingEnd_self_apply]
    rw [← spaceWaves.cf_def _ p, ← scoeff, scoeff_stoFn (ht ..), stest, starRingEnd_self_apply]
  simp_rw [e]
  rw [← spaceWaves.cf_def _ q, ← scoeff, scoeff_stoFn (hf _)]
  rfl

omit [Fintype I] in
lemma slice_fits {u : CField I} (h : Fits (full 3) u) : Fits 1 (fiber 0 u) :=
  fits_fiber (h.wmono (full.one_le (by norm_num))) 0

lemma slice_regular {s : ℝ} (h : MMaps (full (-3)) (full 3) (tensor f X))
    (hs : HasSum f s) (h0 : f 0 = 1) (hz : s ≠ 0) (hr : RegularKernel .cyl (tensor f X)) :
    RegularKernel .space X := by
  constructor
  · have e x y : kernel .space X x y = (s/Period.len)⁻¹ • kernel .cyl (tensor f X) (0,x) (0,y) :=
      by rw [kernel_tensor h hs, inv_smul_smul₀ (div_ne_zero hz Period.len_pos.ne')]
    rw [funext fun x => funext (e x)]
    exact (hr.cont.comp ((continuous_const.prodMk continuous_fst).prodMk
      (continuous_const.prodMk continuous_snd))).const_smul (s/Period.len)⁻¹
  apply space_synth
  · rintro ⟨k,i⟩
    have t := slice_fits (h.col ((0,k),i))
    rwa [tensor, fiberOp_col, h0, Complex.ofReal_one, one_smul, fiber_inject] at t
  · intro x j
    have t := (slice_fits (fits_test h (0,x) j)).smul (pref : ℂ)⁻¹
    have hp : 0 < pref := inv_pos.mpr (Real.sqrt_pos.mpr Period.len_pos)
    rwa [fiber_test h, h0, Complex.ofReal_one, mul_one,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne')] at t

end

/-! ## A temporal profile -/

def dye (t : ℝ) : ℝ := Real.smoothTransition (t+1) - Real.smoothTransition t

lemma dye_smooth : ContDiff ℝ ∞ dye :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

lemma dye_zero : dye 0 = 1 := by simp [dye]

lemma dye_supp (t) (h : dye t ≠ 0) : |t| < 1 := by
  apply abs_lt.mpr
  constructor
  · by_contra! e
    apply h
    rw [dye, Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.zero_of_nonpos,
      sub_self] <;> linarith
  · by_contra! e
    apply h
    rw [dye, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le e,
      sub_self]
    linarith

lemma dye_pair (t) (a : 0 ≤ t) (b : t ≤ 1) : dye (t-1) + dye t = 1 := by
  rw [dye, dye, sub_add_cancel, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr b),
    Real.smoothTransition.one_of_one_le (le_add_of_nonneg_left a)]
  ring

lemma dye_integral : ∫ t, dye t = 1 := by
  have hd := dye_smooth.continuous
  have hc : Continuous (fun t => dye (t-1)) := hd.comp (continuous_id.sub continuous_const)
  have e : (∫ t in (0:ℝ)..1, dye (t-1)+dye t) = ∫ _ in (0:ℝ)..1, (1:ℝ) := by
    refine intervalIntegral.integral_congr fun t h => ?_
    rw [Set.uIcc_of_le zero_le_one] at h
    exact dye_pair _ h.1 h.2
  rw [intervalIntegral.integral_add (hc.intervalIntegrable ..) (hd.intervalIntegrable ..),
    intervalIntegral.integral_comp_sub_right, sub_self, zero_sub,
    intervalIntegral.integral_add_adjacent_intervals
      (hd.intervalIntegrable ..) (hd.intervalIntegrable ..),
    intervalIntegral.integral_of_le (by norm_num),
    setIntegral_eq_integral_of_forall_compl_eq_zero, intervalIntegral.integral_const] at e
  · simpa only [sub_zero, one_smul] using e
  · intro t h
    by_contra! g
    obtain ⟨a,b⟩ := abs_lt.mp (dye_supp t g)
    exact h ⟨a,b.le⟩

lemma dye_sum {n : ℤ} (hn : 0 < n) : HasSum (fun k : ℤ => dye (-(k:ℝ)/n)) (n:ℝ) := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  let f := fun k : ℤ => dye (-(k:ℝ) / n)
  have pair k (hk : k ∈ Finset.Ico (-n) 0) : f (n+k) + f k = 1 := by
    unfold f
    have e : -((n+k : ℤ):ℝ)/n = -(k:ℝ)/n - 1 := by
      rw [Int.cast_add]; field_simp; ring
    rw [e]
    obtain ⟨a,b⟩ := Finset.mem_Ico.mp hk
    exact dye_pair _ (div_nonneg (neg_nonneg.mpr (by exact_mod_cast b.le)) pos.le)
      ((div_le_one pos).mpr (neg_le.mpr (by exact_mod_cast a)))
  have s : ∑ k ∈ Finset.Ico (-n) n, f k = (n:ℝ) := by
    have e := Finset.sum_Ico_add f (-n) 0 n
    rw [neg_add_cancel, zero_add] at e
    rw [← Finset.Ico_union_Ico_eq_Ico (neg_nonpos.mpr hn.le) hn.le,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive ..), add_comm, ← e,
      ← Finset.sum_add_distrib, Finset.sum_congr rfl pair]
    simp
    exact_mod_cast Int.toNat_of_nonneg hn.le
  change HasSum f _
  rw [← s]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  by_contra h
  have t := dye_supp _ h
  rw [abs_div, abs_of_pos pos, abs_neg, div_lt_one pos, abs_lt] at t
  exact hk (Finset.mem_Ico.mpr ⟨by exact_mod_cast t.1.le, by exact_mod_cast t.2⟩)

def tint [Period] (p : ℝ) (k : ℤ) := dye (tau k / p)

open scoped Real

def Ticket [Period] (p : ℝ) : Prop :=
  1 ≤ p ∧ HasSum (tint p) (p / (2*π) * Period.len)

lemma get_ticket {p : ℝ} (hp : 1 ≤ p) : ∃ _ : Period, Ticket p := by
  let n := ⌈p⌉
  have le : p ≤ (n : ℝ) := Int.le_ceil p
  have pp : 0 < p := zero_lt_one.trans_le hp
  let : Period := ⟨n/p,(one_le_div pp).mpr le⟩
  refine ⟨inferInstance,hp,?_⟩
  have a : tint p = fun k : ℤ => dye (-(k:ℝ)/n) := by
    funext k
    change dye (-_ / ((n:ℝ)/p) / p) = _
    rw [div_div_eq_mul_div, div_right_comm, mul_div_cancel_right₀ _ pp.ne']
  have e : p / (2*π) * Period.len = n := by
    change _ * (2*π * ((n:ℝ)/p)) = _
    field_simp
  rw [a, e]
  exact dye_sum (by exact_mod_cast pp.trans_le le)

/-! ## Tensor pullback -/

def line : V 3 →ₗᵢ[ℝ] V 4 where
  toFun x := vecT 0 x
  map_add' x y := by
    funext i
    cases i using Fin.cases <;> simp [vecT_succ]
  map_smul' c x := by
    funext i
    cases i using Fin.cases <;> simp [vecT_succ]
  norm_map' x := by
    change ‖vecT 0 x‖ = ‖x‖
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_
      cases i using Fin.cases
      · simp
      · rw [vecT_succ]; exact norm_le_pi_norm _ _
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
        rw [← vecT_succ 0 x i]
        exact norm_le_pi_norm _ _

lemma dot_time (t : ℝ) (x : V 3) (ξ : V 4) :
    vecT t x ⬝ᵥ ξ = t * ξ 0 + x ⬝ᵥ space ξ := by
  rw [dotProduct, Fin.sum_univ_succ, vecT_zero]
  simp only [vecT_succ]
  rfl

lemma block (a : ℝ) (M : Mat 3 3) (ξ : V 4) :
    Patch.block a M *ᵥ ξ = vecT (a * ξ 0) (M *ᵥ space ξ) := by
  funext i
  cases i using Fin.cases <;> simp [Matrix.mulVec, Patch.block, vecT_succ, dot_time]

lemma split_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ) (g : V 3 → E) :
    (∫ ξ : V 4, f (ξ 0) • g (space ξ)) = (∫ t, f t) • ∫ ξ, g ξ := by
  rw [← integral_prod_smul]
  exact (volume_preserving_piFinSuccAbove (n := 3) (fun _ => ℝ) 0).integral_comp'
    (fun z => f z.1 • g z.2)

def paper (s : SPatch) : Patch := ⟨s,0⟩

def tintSym (a : V 3 → Matrix J I ℂ) (ξ : V 4) :=
  dye (-ξ 0) • a (space ξ)

def factor : ℝ := 8/(2*π)

lemma line_space (x : V 3) : space (line x) = x := space_vecT ..

lemma plus_line (ξ : V 4) (z : V 3) :
    plusExp ξ (line z) = plusExp (space ξ) z := by
  simp only [plusExp]
  change Complex.exp (_ * ↑(ξ ⬝ᵥ vecT 0 z)) = _
  rw [dotProduct_comm, dot_time, zero_mul, zero_add, dotProduct_comm]

variable [Fintype I] [Fintype J]

lemma paper_ift (s : SPatch) (a : V 3 → Matrix J I ℂ) (x z : V 3) :
    kernelIFT (Page.cyl.chartSym (paper s) (fun _ => tintSym a) (line x)) (line z) =
      factor • kernelIFT (Page.space.chartSym s (fun _ => a) x) z := by
  have d : (∫ t, dye (-8⁻¹ * t)) = 8 := by
    rw [Measure.integral_comp_mul_left, dye_integral]
    norm_num
  simp only [kernelIFT, Page.chartSym, Page.freq, Patch.freq, paper, tintSym,
    block, line_space, plus_line, space_vecT, vecT_zero, ← neg_mul,
    smul_comm (plusExp _ _) (dye _)]
  rw [split_integral (fun t => dye (-8⁻¹*t)) (fun ξ => plusExp ξ z • a (s.freq x *ᵥ ξ)), d]
  rw [← Complex.coe_smul (8:ℝ), ← Complex.coe_smul factor, smul_smul, smul_smul]
  refine congrArg (fun z : ℂ => z • _) ?_
  simp only [Page.dim, factor, Complex.ofReal_div]
  ring

section
variable [Period] [BaseAPI] {p : ℝ} {X : SOp I J}

lemma ticket_reg (h : Ticket p)
    (m : MMaps (full (-3)) (full 3) (tensor (tint p) X))
    (hr : RegularKernel .cyl (tensor (tint p) X)) : RegularKernel .space X :=
  slice_regular m h.2 (by simp [tint, dye_zero])
    (by have := h.1; have := Period.len_pos; positivity) hr

lemma ticket_eq (h : Ticket p)
    (m : MMaps (full (-3)) (full 3) (tensor (tint p) X)) (x y : S3) :
    kernel .cyl (tensor (tint p) X) (0,x) (0,y) =
      (p / (2*π)) • kernel .space X x y := by
  rw [kernel_tensor m h.2, mul_div_cancel_right₀ _ Period.len_pos.ne']

lemma ticket_error (h : Ticket p)
    (m : MMaps (full (-3)) (full 3) (tensor (tint p) X))
    (s : SPatch) (a : V 3 → Matrix J I ℂ) (x y : V 3) :
    chartError .cyl (paper s) p (tensor (tint p) X) (fun _ => tintSym a) (line x) (line y) =
      factor • chartError .space s p X (fun _ => a) x y := by
  have zero r : (line r) 0 = 0 := rfl
  rw [chartError, chartError, ← map_sub, ← map_smul, paper_ift, smul_sub factor]
  simp only [chartKernel, Page.dim, Page.half, Page.pt, Patch.pt, Patch.half, paper,
    line_space, zero, mul_zero, add_zero, ticket_eq h m, smul_smul]
  congr 2
  have pp := (zero_lt_one.trans_le h.1)
  have e : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  unfold factor
  field_simp
  rw [e]
  ring

end

variable {p : Hy ℝ} {b : Budget} {n k : ℕ}
variable {a : Hy (V 3 → Matrix J I ℂ)} {X : Hy (SOp I J)}

lemma section_profile [HPeriod]
    (h : Profile .cyl b 1 1 n k (fun _ => tintSym a)) :
    Profile .space b 1 1 n k (fun _ => a) where
  fleet _ ξ := by
    have i := JetAt.comp_centered (f := fun x => line x) (h.fleet (0,1) (line ξ))
      (by simpa only [← map_sub] using!
        (shift_id b ξ n).map line.toContinuousLinearMap) (.const _)
    simpa only [tintSym, line_space, show ∀ x, line x 0 = 0 from fun _ => rfl, neg_zero,
      dye_zero, one_smul, line.norm_map] using i
  lip _ _ := by simp only [sub_self]; exact Fleet.zero
  quad _ _ _ _ _ _ := by
    simp only [sub_self, fderiv_fun_const, Pi.zero_apply, zero_apply]
    exact Fleet.zero
  diff _ := .of_forall fun _ _ _ _ => differentiableAt_const _

lemma cancel {F G : Hy (Matrix J I ℂ)} {B : Hy ℝ}
    (h : ‖G‖ ≲[b] B) (he : Ev (G = factor • F)) : ‖F‖ ≲[b] B := by
  have hp : 0 < factor := by unfold factor; positivity
  have e : Ev (‖G‖ = factor * ‖F‖) := by
    filter_upwards [he] with _ e
    rw [e,norm_smul,Real.norm_of_nonneg hp.le]
  aprice [h,hp,e]

lemma section_snap [HPeriod] [BaseAPI] (ht : Ev (Ticket p))
    (m : Ev (MMaps (full (-3)) (full 3) (tensor (tint p) X)))
    (h : Snap .cyl b 1 p 1 n k (tensor (tint p) X) (fun _ => tintSym a)) :
    Snap .space b 1 p 1 n k X (fun _ => a) where
  profile := section_profile h.profile
  swift := by
    constructor
    · filter_upwards [ht,m,h.swift.reg] with _ t d r using ticket_reg t d r
    intro x y
    have hp := ht.mono And.left
    have e : Ev (‖kernel .cyl (tensor (tint p) X) (0,x) (0,y)‖ =
        (p / (2*π)) * ‖kernel .space X x y‖) := by
      filter_upwards [ht,m,hp] with _ t d hp
      rw [ticket_eq t d,norm_smul,Real.norm_of_nonneg (by positivity)]
    have u := h.swift.bound (0,x) (0,y)
    simp only [Page.cdist,cdist,Page.dim,arc_self,max_eq_right dist_nonneg] at u ⊢
    aprice [u,hp,e,Real.pi_pos]
  lead s c hc x y hx hy := by
    have t := h.lead (paper s) c hc (line x) (line y) (by simpa using hx) (by simpa using hy)
    simp only [← map_sub, line.norm_map] at t
    exact cancel t ((ht.and m).mono fun ⟨t,d⟩ => ticket_error t d ..)
  jet hk s c hc x y v hx hy hxv hyv := by
    have t := h.jet hk (paper s) c hc (line x) (line y) (line v)
      (by simpa using hx) (by simpa using hy)
      (by simpa only [← map_add,line.norm_map] using hxv)
      (by simpa only [← map_add,line.norm_map] using hyv)
    simp only [← map_sub, ← map_add, line.norm_map] at t
    apply cancel t
    filter_upwards [ht,m] with _ t d
    rw [ticket_error t d,ticket_error t d, ← smul_sub]

section
attribute [local semireducible] kernel kernelOp chartError

lemma snap_change (P : HPeriod) [Q : HPeriod]
    (h : @Snap I J P _ _ .space b 1 p 1 n k X (fun _ => a)) :
    @Snap I J Q _ _ .space b 1 p 1 n k X (fun _ => a) := by
  rcases h with ⟨⟨r,u⟩,⟨v,w,q,d⟩,l,j⟩
  refine ⟨⟨r.mono ?_,u⟩,⟨v,w,q,d⟩,l,j⟩
  rintro _ ⟨c,e⟩
  exact ⟨c,e⟩

lemma snap_ticket [P : HPeriod] (hp : Ev (1 ≤ p))
    (h : ∀ [HPeriod], Ev (Ticket p) → Snap .space b 1 p 1 n k X (fun _ => a)) :
    Snap .space b 1 p 1 n k X (fun _ => a) := by
  classical
  let Q : HPeriod := ⟨if g : 1 ≤ p then (get_ticket g).choose else inferInstance⟩
  refine snap_change (P := Q) (Q := P) (@h Q ?_)
  filter_upwards [hp] with _ hp
  change @Ticket (if g : 1 ≤ p then (get_ticket g).choose else P.period) p
  rw [dite_eq_left hp]
  exact (get_ticket hp).choose_spec

end

variable [RoughAPI] [BaseAPI] [Glide.FocusTheory] [SnapAPI]

lemma section_focus [HPeriod] {Y : Hy (COp I J)} {c : Hy (FSym I J)}
    (ht : Ev (Ticket p)) (h : Focus b 1 p Y c)
    (hy : Ev (Y = tensor (tint p) X))
    (ha : Ev (expand p c = fun _ => tintSym a)) :
    Snap .space b 1 p 1 n k X (fun _ => a) := by
  have hp := ht.mono And.left
  refine section_snap ht ?_ ((h.snap hp n k).congr hy ha)
  have u := ((spray (fun m => (h.zoom m).smooth)).sob hp 3 3).maps
  filter_upwards [hy,u] with _ e g
  rw [← e]
  exact g

variable [SpectralAPI]

lemma snap_ring [HPeriod] [DecidableEq I] {χ : ℝ → ℝ}
    (hχ : RingCut χ) (hp : Ev (1 ≤ p)) (n : ℕ) :
    Snap .space b 1 p 1 n k (ringOp (I:=I) χ p) (fun _ ξ => χ (rad ξ) • 1) := by
  obtain ⟨_,_,t⟩ := lap_ring hχ dye_smooth (fun x h => (dye_supp x h).le)
    (e := 0) ⟨le_rfl,zero_le_one⟩
  simp only [zero_mul,zero_add] at t
  apply snap_ticket hp
  intro _ ht
  refine section_focus ht (focus_lap t hp) ?_ ?_
  · filter_upwards [hp] with _ hp
    rw [lapOp,tensor,ringOp]
    simp only [← map_smul, fiberOp_diag]
    refine congrArg _ (funext fun i => ?_)
    rw [Pi.smul_apply, smul_eq_mul, ← div_pow,
      Real.sqrt_sq (div_nonneg (slam_pos _).le (zero_le_one.trans hp)), tint]
    rw [Complex.ofReal_mul, mul_comm]
  · filter_upwards [hp] with _ hp
    have pp := zero_lt_one.trans_le hp
    funext x ξ
    simp only [expand, tintSym, ← rad_sq, ← div_pow, (norm_rad pp ξ).1, (norm_rad pp ξ).2,
      Real.sqrt_sq (rad_nonneg _), Complex.coe_smul, smul_smul]
    rw [mul_comm]

lemma snap_sp_ticket [HPeriod] [JointAPI] {f : Sense → ℝ → ℂ}
    (hf : ∀ s, ContDiff ℝ ∞ (f s))
    (hs : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ s r, f s r ≠ 0 → L₀⁻¹ ≤ r ∧ r ≤ L₀)
    (ht : Ev (Ticket p)) (n : ℕ) :
    Snap .space b 1 p 1 n k (sp fun s l => f s (l / p))
      (fun _ ξ => senseDiag (fun s => f s (rad ξ))) ∧
    Snap .space b 1 p 1 n k (sprojectTT ⊚ sp fun s l => f s (l / p))
      (fun _ ξ => ttMat ξ * senseDiag (fun s => f s (rad ξ))) := by
  obtain ⟨L,l,s⟩ := hs
  let g := fun s t r => (dye t : ℂ) * f s r
  have hg (s) : ContDiff ℝ ∞ (Function.uncurry (g s)) :=
    (Complex.ofRealCLM.contDiff.comp (dye_smooth.comp contDiff_fst)).mul
      ((hf s).comp contDiff_snd)
  have hs i t r (h : g i t r ≠ 0) : |t| ≤ L ∧ L⁻¹ ≤ r ∧ r ≤ L := by
    unfold g at h
    rw [mul_ne_zero_iff, Complex.ofReal_ne_zero] at h
    exact ⟨(dye_supp _ h.1).le.trans l, s i r h.2⟩
  have hp := ht.mono And.left
  obtain ⟨u,v⟩ := Annulus.focus_csp (b := b) hg ⟨L,l,hs⟩ hp
  have e (q : ℝ) (hq : 0 < q) (ξ : V 4) :
      waveMat (fun s t z => g s (t/q) (z/q)) (q • ξ) =
        dye (-ξ 0) • senseDiag (fun s => f s (rad (space ξ))) := by
    rw [wave_expand g q hq, waveMat]
    ext i j
    simp only [senseDiag, Matrix.diagonal_apply, g, Matrix.smul_apply]
    split
    · rfl
    · simp
  refine ⟨section_focus ht u ?_ ?_, section_focus ht v ?_ ?_⟩
  · refine .of_forall ?_
    intro
    simp only [tensor,csp_eq,sp_eq,cjoint_def,jointDegree_smul,tint,g]
  · filter_upwards [hp] with _ hp
    exact funext fun _ => funext (e p (zero_lt_one.trans_le hp))
  · refine .of_forall ?_
    intro
    rw [csp_eq,projectTT_eq,cjoint_mul]
    simp only [tensor,cjoint_def,sp_eq,sprojectTT,
      jointDegree_mul,jointDegree_smul,tint,g]
    congr 1
    funext i
    exact jointDegree_congr fun _ _ _ _ => mul_left_comm _ _ _
  · filter_upwards [hp] with _ hp
    funext x ξ
    have pp := zero_lt_one.trans_le hp
    simp only [expand, tintSym, e p pp, space_smul, ttMat_smul _ pp, Matrix.mul_smul]

end Annulus

open Annulus in
theorem spatial_theory [RoughAPI] [BaseAPI] [Glide.FocusTheory] [SnapAPI] [SpectralAPI] [JointAPI] :
    Glide.SpatialTheory where
  snap_ring := snap_ring
  snap_sp hf hs hp n :=
    ⟨snap_ticket hp (fun ht => (snap_sp_ticket hf hs ht n).1),
     snap_ticket hp (fun ht => (snap_sp_ticket hf hs ht n).2)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
