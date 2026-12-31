module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth.Crystal.Height
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth.Chime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBEEZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced.Trace

/-!
# Screen data across the price-field boundary

Data in the stationary square problem. Transfer of the spherical data
and their measured sizes goes both ways; in realizing these we project
for symmetries and the trace-free constraint, so that the admissibility
conditions hold exactly even in families.

This completes the proof of the Schwarzschild `AxisTheory`. In the
main argument we use `Reflects`, the assertion that the screen outputs
correspond. Its proof by the round identities concludes this file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth.Crystal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open ZoomCalc AxK Ext Ext.Ell
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Zoom]

open Ultra Filter

/-! ## Real door data matching price-field data -/

variable {k : Rank} {w q : ℝ}
variable {A : Type}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Reps A E]
  {f : KS2 → A} {g : Hy (S2 → E)}

def Shade (f : KS2 → A) (g : Hy (S2 → E)) : Prop :=
  ∀ n : KS2, DrawsAt (f ∘ KSph.toSph) (g ∘ sph.toSph) n.val

structure Mirror (p : Port k) (d : Hy (Face.Door k)) : Prop where
  low : Shade p.1 d.1
  high : Shade p.2.1 d.2.1
  gauge : Shade p.2.2.1 d.2.2.1
  pad : Reads p.2.2.2 d.2.2.2

theorem Shade.models (h : Shade f g) : ModelsOn f g Set.univ := by
  intro n _ x hx
  simpa only [Function.comp_apply, KSph.toSph_val_self, Face.Frame.to_val]
    using (h n).reads (x := x.val) hx

theorem Shade.eq {f' : KS2 → A} {g' : Hy (S2 → E)}
    (h : Shade f g) (h' : Shade f' g') (he : Ev (g = g')) : f = f' :=
  funext fun n => (h.models (Set.mem_univ n) (.rep n)).eq (h'.models (Set.mem_univ n) (.rep n))
    (he.mono (fun e => congrFun e _))

theorem Mirror.eq {p p' : Port k} {d d' : Hy (Face.Door k)}
    (h : Mirror p d) (h' : Mirror p' d') (he : Ev (d = d')) : p = p' :=
  Prod.ext (h.low.eq h'.low (he.mono (fun e => by rw [e])))
    (Prod.ext (h.high.eq h'.high (he.mono (fun e => by rw [e])))
      (Prod.ext (h.gauge.eq h'.gauge (he.mono (fun e => by rw [e])))
        (h.pad.eq h'.pad (he.mono (fun e => by rw [e])))))

theorem Shade.cd (h : Shade f g) (j : ℕ) : Ev (Face.Frame.On j g) :=
  ev_forall.mpr fun x => by
    obtain ⟨_, hn, _, ht⟩ := h (KSph.of x)
    exact (ht hn.mem (KSph.reads_val_of x) j).1

open MeasureTheory in
theorem Shade.integrable (h : Shade f g) : Ev (Integrable g area2) :=
  (h.cd 0).mono fun h => h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [RepsCart A E]

theorem Shade.integral [KAreaRender] (h : Shade f g) :
    Reads (integralZ kArea2 f) (∫ n, g n ∂area2) :=
  reads_kArea h.models h.integrable

/-! ## Hölder data estimates -/

section

omit [Zoom] in
theorem punch {x : V 3} {n : S2} (h : dist x n.val ≤ 1/64) : 1/2 ≤ rad x := by
  have b := rad_sub_rad_le n.val x
  rw [show rad n.val = 1 from sph.rad_incl n] at b
  rw [dist_comm, dist_eq_norm_sub] at h
  have c := mul_le_mul (show √(↑(3:ℕ) : ℝ) ≤ 2 by norm_num [Real.sqrt_le_iff])
    h (norm_nonneg _) (by norm_num)
  linarith only [b.trans ((rad_le _).trans c)]

omit [Zoom] in
theorem pulse {x : V 3} (h : 1/2 ≤ rad x) (u : S2 → E) (j : ℕ) :
    let d := iteratedFDeriv ℝ j (u ∘ sph.toSph)
    ‖d x‖ ≤ 2^j * ‖d (sph.toSph x).val‖ := by
  intro d
  have p : 0 < rad x := by linarith
  have t := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := u ∘ sph.toSph) j (sph.toSph x).val 0
  have he : (fun y => (u ∘ sph.toSph) ((sph.toSph x).val + y)) =
      fun y => (u ∘ sph.toSph) (x + rad x • y) := by
    funext y
    simp only [Function.comp_apply]
    rw [← sph.toSph_smul p, smul_add, show rad x • (sph.toSph x).val = x from sph.rad_smul_incl_toSph x]
  rw [he, Stat.iter_rescale _ _ _ p.ne', add_zero] at t
  unfold d
  rw [← t, norm_smul_of_nonneg (pow_nonneg p.le _), ← mul_assoc, ← mul_pow]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith))

variable [TransferTheory] {i j : ℕ}

theorem Shade.rate (h : Shade f g) (b : BoundS i q f) (hj : j ≤ i) (x : Hy S2) :
    ‖iteratedFDeriv ℝ j (g ∘ sph.toSph) x.val‖ ≲[thin] stepR q := by
  obtain ⟨_, hn, hm, ht⟩ := h (KSph.of x)
  exact (hm.price_iter_iff ht hn (KSph.reads_val_of x)).mpr (b _ _ hj)

theorem Shade.close (h : Shade f g) (b : BoundS i q f) (hj : j+1 ≤ i)
    {x : Hy (V 3)} (hx : Ev (1/2 ≤ rad x)) :
    let u : Hy (V 3 → _) := iteratedFDeriv ℝ j (g ∘ sph.toSph)
    Ev (DifferentiableAt ℝ u x) ∧ ‖fderiv ℝ u x‖ ≲[thin] stepR q := by
  intro u
  constructor
  · filter_upwards [hx, h.cd (j+1)] with _ hx hd
    have hn : x ≠ 0 := by rintro e; rw [e, rad_zero] at hx; linarith
    exact (hd.cd hn).differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j)
  · simp only [u, norm_fderiv_iteratedFDeriv]
    have p := hx.mono fun hx => pulse hx g (j+1)
    dsimp only at p
    eprice [p, h.rate b hj (sph.toSph x)]

omit [Zoom] [TransferTheory] in
theorem through {P : Hy (ℕ → Prop)} (h : ∀ j ≤ i, Ev (P j)) : Ev (∀ j ≤ i, P j) :=
  (eventually_all_finite (p := fun j k => @P k j) (Set.finite_Iic i)).mpr h

variable [KinToolsTheory] {α b : ℝ}

theorem Shade.norm (h : Shade f g) (hw : 0 ≤ w) (reg : RegularZ w f Set.univ)
    (hb : BoundS i q f) (ha : Engine.Goodα α) (hq : b < q-α*(w+1)) :
    Ev (Face.NormLE i α (stepR b) g) := by
  have t : BoundS (i+1) (q-w) f := by simpa using hb.more reg hw 1
  refine through (fun j hj => ev_forall.mpr (fun y => ?_))
  refine (step_ev (h.rate hb hj y) (hq.trans (sub_lt_self _ (mul_pos ha.1 (by linarith)))))
    |>.and (ev_forall.mpr (fun x => move_test ?_ (.of_forall (Real.rpow_nonneg (norm_nonneg _) _)) hq))
  have p := holder (f := iteratedFDeriv ℝ j (g ∘ sph.toSph)) (x := x.val) (y := y.val)
    (w := w) (q := q) ha (.of_forall one_pos) (.of_forall one_pos)
  simp only [one_mul, mul_one, div_one] at p
  simp only [← dist_eq_norm_sub (E := V 3)]
  refine p (h.rate hb hj x) (h.rate hb hj y) (fun z hz => h.close t (by omega) ?_)
  exact (hz.and (tiny hw)).mono (fun h => punch (h.1.trans h.2))

theorem Shade.lace (h : Shade f g) (hw : 0 ≤ w) (reg : RegularZ w f Set.univ)
    (hb : BoundS i q f) (hs : Ev (Face.Smooth g)) (ha : Engine.Goodα α)
    {m : ℕ} (hq : b < q-m*w-α*(w+1)) :
    Face.Frame.Lace α (m+i) g (stepR b) := by
  rw [add_comm]
  exact Face.Frame.lace_norm ha hs (h.norm hw reg (hb.more reg hw m) ha hq)

theorem Mirror.pack {f : Bundle k} {p : Port k} {d : Hy (Face.Door k)}
    (h : Mirror p d) (hw : 0 ≤ w) (v : Valid w q f p)
    (hd : Ev (Face.Polished d)) : Pack w q d where
  door _ ha _ hq := (h.low.norm hw v.low v.bound_low ha hq).and <|
    (h.high.norm hw v.high v.bound_high ha hq).and <|
    (h.gauge.norm hw v.gauge v.bound_gauge ha hq).and <|
    step_ev (h.pad.price_norm_iff.mp v.price)
      (hq.trans (sub_lt_self _ (mul_pos ha.1 (by linarith))))
  casing _ ha _ _ hq := ⟨h.low.lace hw v.low v.bound_low hd.left ha hq, fun hn =>
    (h.high.lace hw v.high v.bound_high hd.right.left ha hq hn).prodMk
      (h.gauge.lace hw v.gauge v.bound_gauge hd.right.right ha hq hn)⟩

end

/-! ## Radial models -/

theorem disc_sph [KGeom] (n : KS2) (hw : 0 ≤ w) {x} (hx : x ∈ disc w n.val) : x ≠ 0 := by
  have h := (exactPrice_ksph_val n).add (High.mono hx hw)
  rw [add_sub_cancel] at h
  exact h.ne_zero

theorem shade_val [KGeom] : Shade (fun n => n.val) (fun n => n.val) := by
  intro n
  have e : DrawsAt (fun x => x) (fun x => x) n.val := .id
  have t : DrawsAt (fun x => x ⬝ᵥ x) (fun x => x ⬝ᵥ x) n.val :=
    .sum fun i _ => (e.apply i).mul (e.apply i)
  have k : DrawsAt krad rad n.val := by
    obtain ⟨_, hn, _, ht⟩ := t.sqrt (by rw [n.property]; norm_num)
    exact ⟨_, hn, fun _ _ _ hx => hx.krad, ht⟩
  have d : DrawsAt (fun x => (krad x)⁻¹ • x) dir n.val :=
    (k.inv (KSph.krad_ne (KSph.val_ne_zero _))).smul e
  refine (d.congr_raw (g' := fun x => (sph.toSph x).val) ?_).congr ?_
  · intro x hx
    have h : Ev (x ≠ 0) := ev_not.mpr (fun k => KSph.val_ne_zero n (hx.eq .zero k))
    exact h.mono sph.incl_toSph
  · filter_upwards [disc_mem_nhdsZ 0] with x hx
    exact KSph.val_toSph (disc_sph n le_rfl hx)

section
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Reps B F] [RepsCart B F]

omit [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [RepsCart A E] in
theorem Shade.through {f : KS2 → B} {g : Hy (S2 → F)} {u : B → A} {v : Hy (F → E)}
    (h : Shade f g) (d : ∀ n, DrawsAt u v (f n)) : Shade (u ∘ f) (v ∘ g) := by
  intro n
  exact DrawsAt.comp (f := f ∘ KSph.toSph) (g := g ∘ sph.toSph) (d _) (h n)

end

theorem shade_realize [FilterTheory] [KGeom]
    (hw : 0 ≤ w) (hf : RegularZ w f Set.univ) (h : ModelsOn f g Set.univ) :
    Shade f (realizeR (stepR (w+1)) g) := by
  have d (n : KS2) : DrawsAt (f ∘ KSph.toSph)
      (realizeRaw (stepR (w+1)) (g ∘ sph.toSph)) n.val := by
    have m : ModelsOn (f ∘ KSph.toSph) (g ∘ sph.toSph) (disc w n.val) :=
      fun _ hx _ hy => h (Set.mem_univ _) (hy.toSph (disc_sph n hw hx))
    obtain ⟨m, t⟩ := m.realized ((hf.hol _ (Set.mem_univ n)).pull_ksph hw)
      (by rw [max_eq_left hw]; exact lt_add_one _)
      (.of_forall (stepR_pos (w+1))) ⟨.rfl, .rfl⟩
    exact m.drawsAt t (disc_mem_nhdsZ _)
  simpa only [Function.comp_def, KSph.toSph_val_self] using! shade_val.through d

omit [Zoom] in
theorem smooth_realize [FilterTheory] [FiniteDimensional ℝ E] (s : ℝ) (u : S2 → E) :
    Face.Smooth (realizeR s u) :=
  fun n => (realizeRaw_spec _ _).1.contDiffAt.comp _ (Face.Frame.incl_on n)

/-! ## Operations on shades -/

namespace Shade

theorem const {a : A} {a' : Hy E} (h : Reads a a') : Shade (fun _ => a) (fun _ => a') :=
  fun _ => .const h

theorem zero : Shade (fun _ => (0:A)) (fun _ => 0) :=
  const .zero

variable {f' : KS2 → A} {g' : Hy (S2 → E)}

theorem add (h : Shade f g) (h' : Shade f' g') :
    Shade (fun x => f x + f' x) (fun x => g x + g' x) :=
  fun n => without_expected_type (h n).add (h' n)

theorem sub (h : Shade f g) (h' : Shade f' g') :
    Shade (fun x => f x - f' x) (fun x => g x - g' x) :=
  fun n => without_expected_type (h n).sub (h' n)

theorem neg (h : Shade f g) : Shade (fun x => -f x) (fun x => -g x) :=
  fun n => without_expected_type (h n).neg

theorem sum {ι : Type*} {s : Finset ι} {f : KS2 → ι → A} {g : Hy (S2 → ι → E)}
    (h : ∀ i ∈ s, Shade (fun x => f x i) (fun x => g x i)) :
    Shade (fun x => ∑ i ∈ s, f x i) (fun x => ∑ i ∈ s, g x i) :=
  fun n => DrawsAt.sum (f := fun x => f (KSph.toSph x)) (g := fun x => g (sph.toSph x))
    (fun i hi => h i hi n)

omit [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [RepsCart A E] in
theorem antipode [KGeom] (h : Shade f g) :
    Shade (fun n => f (-n)) (fun n => g (-n)) := by
  have t := shade_val.neg.through (u := f ∘ KSph.toSph) (v := g ∘ sph.toSph) (fun n => h (-n))
  change Shade (fun n => f (KSph.toSph (-n).val)) (fun n => g (sph.toSph (-n).val)) at t
  simpa only [KSph.toSph_val_self, Face.Frame.to_val] using t

variable {a b : KS2 → K} {c d : Hy (S2 → ℝ)}

theorem smul (h : Shade a c) (h' : Shade f g) :
    Shade (fun n => a n • f n) (fun n => c n • g n) :=
  fun n => without_expected_type (h n).smul (h' n)

theorem mul (h : Shade a c) (h' : Shade b d) :
    Shade (fun n => a n * b n) (fun n => c n * d n) :=
  smul h h'

theorem div (h : Shade a c) (h' : Shade b d) (hb : ∀ n, b n ≠ 0) :
    Shade (fun n => a n / b n) (fun n => c n / d n) :=
  fun n => without_expected_type (h n).div (h' n) (hb _)

section
omit [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [RepsCart A E]
variable {ι : Type} [Fintype ι] {f : KS2 → ι → A} {g : Hy (S2 → ι → E)}

theorem apply (h : Shade f g) (i) : Shade (fun n => f n i) (fun n => g n i) :=
  fun n => without_expected_type (h n).apply i

theorem pi (h : ∀ i, Shade (fun n => f n i) (fun n => g n i)) : Shade f g :=
  fun n => .pi (fun i => h i n)

end

section
variable {m : ℕ} {f f' : KS2 → KMat m m} {g g' : Hy (S2 → Mat m m)}
  {v v' : KS2 → KV m} {u u' : Hy (S2 → V m)}

theorem mat (h : ∀ i j, Shade (fun n => f n i j) (fun n => g n i j)) :
    Shade f g :=
  fun n => .matrix (fun i j => h i j n)

theorem entry (h : Shade f g) (i j) : Shade (fun n => f n i j) (fun n => g n i j) :=
  fun n => without_expected_type (h n).entry i j

theorem transpose (h : Shade f g) : Shade (fun n => (f n)ᵀ) (fun n => (g n)ᵀ) :=
  fun n => without_expected_type (h n).transpose

theorem mm (h : Shade f g) (h' : Shade f' g') :
    Shade (fun n => f n * f' n) (fun n => g n * g' n) :=
  fun n => without_expected_type (h n).matrix_mul (h' n)

theorem mulVec (h : Shade f g) (hv : Shade v u) :
    Shade (fun n => f n *ᵥ v n) (fun n => g n *ᵥ u n) :=
  fun n => without_expected_type (h n).mulVec (hv n)

theorem pair (h : Shade f g) (h' : Shade f' g') :
    Shade (fun n => EE.pair (f n) (f' n)) (fun n => EE.pair (g n) (g' n)) :=
  .sum fun i _ => .sum fun j _ => (h.entry i j).mul (h'.entry i j)

theorem outer (h : Shade v u) (h' : Shade v' u') :
    Shade (fun n => Matrix.vecMulVec (v n) (v' n)) (fun n => Matrix.vecMulVec (u n) (u' n)) :=
  .mat fun i j => (h.apply i).mul (h'.apply j)

theorem dot (h : Shade v u) (h' : Shade v' u') :
    Shade (fun n => v n ⬝ᵥ v' n) (fun n => u n ⬝ᵥ u' n) :=
  .sum fun i _ => (h.apply i).mul (h'.apply i)

theorem ktx (ha : Shade a c) (hv : Shade v u) :
    Shade (fun n => ktx (a n) (v n)) (fun n => tx (c n) (u n)) :=
  .pi fun i => Fin.cases ha hv.apply i

end

end Shade

theorem shade_dt : Shade (fun _ => dt) (fun _ => Ax.dt) :=
  .const (fun i => by
    fin_cases i
    · exact .one
    all_goals exact .zero)

section
variable [KGeom] {f : KS2 → KMat 4 4} {g : Hy (S2 → Mat 4 4)}

theorem shade_pt : Shade (ring 3) Face.pt :=
  .ktx .zero ((Shade.const (.ofNat 3)).smul shade_val)

theorem shade_rad : Shade (fun n => ktx 0 n.val) Face.radV :=
  .ktx .zero shade_val

theorem shade_tang : Shade Kin.tang Face.tang :=
  (Shade.const .one).sub (shade_rad.outer shade_rad)

theorem shade_gam : Shade gam Face.gam :=
  shade_tang.sub ((Shade.const ((Reads.ofNat 4).div (.ofNat 3) (by norm_num))).smul
    (shade_dt.outer shade_dt))

theorem Shade.cut (h : Shade f g) :
    Shade (fun n => Kin.cut n (f n)) (fun n => Face.cut n (g n)) :=
  (shade_tang.mm h).mm shade_tang

theorem Shade.tr (h : Shade f g) :
    Shade (fun n => tr n (f n)) (fun n => Face.tr n (g n)) :=
  (shade_tang.sub ((Shade.const (.ofNat 4)).smul (shade_dt.outer shade_dt))).pair h

theorem Shade.tf (h : Shade f g) :
    Shade (fun n => tf n (f n)) (fun n => Face.tf n (g n)) :=
  h.cut.sub ((h.tr.div (.const (.ofNat 3)) (fun _ => by norm_num)).smul shade_gam)

end

/-! ## Symmetry projection on the door -/

open Ext.Ell.Engine Ext.Ell.Face.Frame

def balance (τ : E →L[ℝ] E) (u : S2 → E) (n : S2) :=
  (2:ℝ)⁻¹ • (u n + τ (u (-n)))

omit [Zoom] in
theorem balance_smooth (τ : E →L[ℝ] E) {u : S2 → E} (h : Face.Smooth u) :
    Face.Smooth (balance τ u) :=
  fun n => contDiffAt_const.smul ((h n).add
    (τ.contDiff.contDiffAt.comp _ (On.comp h (incl_on n).neg)))

omit [Zoom] in
theorem balance_even {τ : E →L[ℝ] E} (h : Function.Involutive τ) (u : S2 → E) (n) :
    balance τ u (-n) = τ (balance τ u n) := by
  rw [balance, balance, show - -n = n from Subtype.ext (neg_neg n.val), map_smul, map_add, h, add_comm]

theorem Shade.balance [KGeom] (h : Shade f g) {T : A → A} {τ : E →L[ℝ] E}
    (l : ∀ ⦃a⦄ ⦃e : Hy E⦄, Reads a e → Reads (T a) (τ e))
    (hf : ∀ n, f (-n) = T (f n)) :
    Shade f (balance τ g) := by
  have back : Shade (fun n => T (f (-n))) (fun n => τ (g (-n))) :=
    fun n => without_expected_type (h.antipode n).map T τ l
  have e : (fun n => (2:K)⁻¹ • (f n + T (f (-n)))) = f := by
    funext n
    rw [← hf, show - -n = n from Subtype.ext (neg_neg n.val),
      ← two_smul K, inv_smul_smul₀ (by norm_num : (2:K) ≠ 0)]
  rw [← e]
  exact (Shade.const half_reads).smul (h.add back)

def back (k : Rank) : k.R →L[ℝ] k.R :=
  (k.pullL inversion).toContinuousLinearMap

omit [Zoom] in
theorem back_inv (k : Rank) : Function.Involutive (back k) := by
  intro z
  change k.pull _ (k.pull _ _) = _
  rw [← Rank.pull_mul, inversion_sq, Rank.pull_one]

omit [Zoom] in
theorem back_v (z) : back .v z = Face.parityM *ᵥ z := by
  change inversionᵀ *ᵥ _ = _
  rw [inversion, Matrix.diagonal_transpose]; rfl

omit [Zoom] in
theorem back_m (z) : back .m z = Face.parityM * z * Face.parityM := by
  change inversionᵀ * _ * _ = _
  rw [inversion, Matrix.diagonal_transpose]; rfl

omit [Zoom] in
theorem tf_polish_back (n) (z) :
    Face.tf (-n) (polish .m (back .m z)) = back .m (Face.tf n (polish .m z)) := by
  have hp : polish .m (back .m z) = back .m (polish .m z) := by
    change (2:ℝ)⁻¹ • (back .m z + (back .m z)ᵀ) = back .m ((2:ℝ)⁻¹ • (z + zᵀ))
    rw [map_smul, map_add, back_m, back_m, Matrix.transpose_mul, Matrix.transpose_mul,
      Face.parityM, Matrix.diagonal_transpose, Matrix.mul_assoc _ zᵀ]
  rw [hp]
  have e := Shoot.G.parity.tf_conj (-n) (polish .m z)
  rw [show Shoot.G.parity.onS (-n) = n from
    Subtype.ext ((Shoot.G.parity_onS (-n)).trans (neg_neg n.val))] at e
  exact e

def mint (s : ℝ) : (k : Rank) → Face.Door k → Face.Door k
  | .v, d =>
    (balance (back .v) (realizeR s d.1), 0, 0, d.2.2.2)
  | .m, d =>
    ((fun n => Face.tf n (polish .m (balance (back .m) (realizeR s d.1) n))),
      balance (.id ℝ _) (realizeR s d.2.1), balance (back .v) (realizeR s d.2.2.1), d.2.2.2)

omit [Zoom] in
theorem mint_ok [FilterTheory] (s : ℝ) (d : Face.Door k) : Face.OK k (mint s k d) := by
  cases k with
  | v =>
    exact ⟨balance_smooth _ (smooth_realize _ _), fun _ => contDiffAt_const, fun _ => contDiffAt_const,
      (fun n => (balance_even (back_inv .v) _ n).trans (back_v _)), rfl, rfl⟩
  | m =>
    refine ⟨?_, balance_smooth _ (smooth_realize _ _), balance_smooth _ (smooth_realize _ _), ?_,
      fun n => ⟨(projections n).tf_symm (symm_polish (k := .m) _), (projections n).tf_idem _⟩,
      balance_even (fun _ => rfl) _, fun n => (balance_even (back_inv .v) _ n).trans (back_v _)⟩
    · intro n
      exact cd_tf (incl_on n) ((polish .m).contDiff.contDiffAt.comp _
        (balance_smooth _ (smooth_realize _ _) n))
    · intro n
      dsimp only
      rw [balance_even (back_inv .m), tf_polish_back, back_m]

structure Sketch (p : Port k) (d : Hy (Face.Door k)) : Prop where
  low : ModelsOn p.1 d.1 Set.univ
  high : ModelsOn p.2.1 d.2.1 Set.univ
  gauge : ModelsOn p.2.2.1 d.2.2.1 Set.univ
  pad : Reads p.2.2.2 d.2.2.2

theorem Shade.polish {f : KS2 → KMat 4 4} {g : Hy (S2 → Mat 4 4)}
    (h : Shade f g) (e : ∀ n, (f n).IsSymm) :
    Shade f (fun n => polish .m (g n)) := by
  have he : (fun n => (2:K)⁻¹ • (f n + (f n)ᵀ)) = f :=
    funext fun n => by rw [(e n).eq]; exact half_double (k := .m) _
  rw [← he]
  exact (Shade.const half_reads).smul (h.add h.transpose)

theorem Shade.back [AxK.Theory] [KGeom] {f : KS2 → Z k} {g : Hy (S2 → k.R)}
    (h : Shade f g) (e : ∀ n, f (-n) = turnBack k (f n)) :
    Shade f (Booth.Crystal.balance (back k) g) :=
  h.balance (fun _ _ => turnBack_reads) e

theorem Sketch.mirror [AxK.Theory] [FilterTheory] [KGeom] {p : Port k} {d : Hy (Face.Door k)}
    {f : Bundle k} (h : Sketch p d) (hw : 0 ≤ w) (v : Valid w q f p) :
    Mirror p (mint (stepR (w+1)) k d) := by
  have l := shade_realize hw v.low h.low
  cases k with
  | v =>
    obtain ⟨e, e₁, e₂⟩ := v.fair
    refine ⟨l.back e, ?_, ?_, h.pad⟩
    · rw [e₁]
      exact .zero
    · rw [e₂]
      exact .zero
  | m =>
    obtain ⟨e, s, a, b⟩ := v.fair
    have t := ((l.back e).polish (fun n => (s n).1)).tf
    rw [show (fun n => tf n (p.1 n)) = p.1 from funext (fun n => (s n).2)] at t
    exact ⟨t, (shade_realize hw v.high h.high).balance (T := id) (fun _ _ k => k) a,
      (shade_realize hw v.gauge h.gauge).back (k := .v) b, h.pad⟩

end

/-!
# Reading the Schwarzschild solve

Assuming the local door dictionary (`Reflects`), we now have the
ingredients to read off the solution. We also get sharp estimates on
its price. The real data are arranged so that the solve also lifts in
families.
-/
section

open ZoomCalc AxK Ext Ext.Ell
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Zoom]

open Ultra Filter Ext.Ell.Engine
open Ext.Ell.Face (Aux Door bc)

variable {k : Rank} {w q : ℝ} {f u : Bundle k} {p : Port k} {a : Pad}
  {g v : Hy (V 4 → k.R)} {d : Hy (Door k)} {b : Hy Aux}

def Reflects : Prop :=
  ∀ {k : Rank} {w : ℝ} {u : Bundle k} {v : Hy (V 4 → k.R)} {a : Pad} {b : Hy Aux},
    0 ≤ w → Good w k u → Veil w u v → Reads a b →
    Mirror (output k u a) (bc k v b)

/-! ## Tapering with crude data estimates -/

omit [Zoom] in
theorem Clean.shade {u : V 4 → k.R} (h : Clean u) (d C : ℝ) :
    Clean (shade d C u) where
  cd := (taper_cd _).smul h.cd
  sta x t := by rw [Booth.Crystal.shade, shear, h.sta]; rfl
  symm x := (h.symm x).smul _
  inv x := by
    rw [Booth.Crystal.shade, shear, shear, Rank.pull_smul, h.inv, taper, taper, inversion_srad]

def pour (d s c : ℝ) (u : V 4 → k.R) := shade d c (raw s u)

omit [Zoom] in
theorem pour_clean [FilterTheory] (d s c) (u : V 4 → k.R) : Clean (pour d s c u) :=
  (raw_clean _ _).shade _ _

omit [Zoom] in
theorem pour_fade (s c) (hc : 0 ≤ c) (u : V 4 → k.R) :
    Fades 0.8 (pour 0.8 s c u) :=
  ⟨c, fun _ hx => shear_decay hc _ (by linarith)⟩

omit [Zoom] in
theorem still_schwarz [Kerr.BLTheory] (h : Still v) :
    Still (schwarzOp k v) := by
  filter_upwards [h] with _ h x t
  have e := L_zoom (Kerr.bl 0) v (t • Ax.dt) 1 x
  simp only [one_smul, one_pow, add_comm (t • Ax.dt), ← Ax.shiftT_eq_add_smul] at e
  rw [funext (fun y => (Chart.both_bl 0 y).time t), funext (fun y => h y t)] at e
  exact e.symm

variable [AxK.Theory] [AFTheory]

theorem veil_pour [TransferTheory] [FilterTheory] {d : ℝ}
    (hw : 0 ≤ w) (hu : Good w k u) (hb : BoundAF w 0 d q u)
    (hv : ModelsOn u v (extAF w)) :
    Veil w u (pour d (stepR (w+1)) (stepR (q-4*w-1)) v) := by
  have h := veil_raw hw hu hv
  have b : BoundAF w 4 d (q-4*w) u := by simpa using hb.more hu.reg hw 4
  exact h.shear (h.flat hw b (.of_forall (raw_clean _ _).sta) (sub_one_lt _))

/-! ## Identification after reading -/

theorem Veil.eq_cut [ArcTheory]
    (vf : Veil w f g) (vu : Veil w u v) (hw : 0 ≤ w)
    (hf : ∀ x ∈ extAF w, Hol f (discAF w x))
    (hu : ∀ x ∈ extAF w, Hol u (discAF w x))
    (h : Ev (Set.EqOn g v (screenDom 0))) :
    Set.EqOn f u (extAF w) := by
  refine above_continue hw hf hu fun x hx => ?_
  have he : x ∈ extAF w := .inl hx.le
  obtain ⟨y, r⟩ := exists_reads x
  have hy : Ev (3 ≤ Ax.srad y) := by
    by_contra l
    exact hx.not_ge ((model_srad (Set.mem_univ x) r).le (.ofNat 3)
      ((ev_not.mpr l).mono fun t => le_of_not_ge t))
  exact ((vf x he).reads r).eq ((vu x he).reads r) ((h.and hy).mono fun t => t.1 (dome t.2))

variable [TransferTheory] [KerrK.Theory] [ToolsTheory] [GaugeTheory] [Cal.ZoomTheory]

omit [AxK.Theory] in
theorem Veil.bulk (vu : Veil w u v) (hw : 0 ≤ w) (hu : Good w k u) :
    Veil w (bulk schwarzPilot k u) (schwarzOp k v) :=
  fun _ hx => draws_bulk (schwarz_okay hw) hu hx (veil_schwarz hw _ hx) (vu _ hx)

/-! ## Reading back -/

structure Echo (w q : ℝ) (f : Bundle k) (p : Port k) (u : Bundle k) (a : Pad)
    (v : Hy (V 4 → k.R)) (b : Hy Aux) : Prop extends Gate w f p u a where
  bound : BoundAF w 2 0.8 q u
  pad : Price q a
  veil : Veil w u v
  reads : Reads a b

variable [GlobalTheory] [InteriorTheory] [Seeley.Theory] [Kerr.BLTheory]
  [RegTheory] [ReductionTheory] [ArcTheory]

theorem Kit.echo (h : Kit w q g d v b) (bridge : Reflects)
    (hw : 0 ≤ w) (hf : RegAF w f) (vf : Veil w f g) (mp : Mirror p d) :
    ∃ u a, Echo w q f p u a v b := by
  obtain ⟨u, r, vu, bound⟩ := h.measured.read (Z k) hw
  obtain ⟨a, rp⟩ := (exists_reading_iff (A := Pad)).mpr (Moderate.of_thin h.aux)
  have good := vu.good r (h.answer.mono fun t => t.clean)
  refine ⟨u, a, ⟨good, ⟨_, bound.order (by decide)⟩, ?_, ?_⟩, bound,
    rp.price_norm_iff.mpr h.aux, vu, rp⟩
  · have hp := schwarz_okay hw
    refine (vu.bulk hw good).eq_cut vf hw ?_ hf.hol (h.answer.mono fun t => t.eq)
    exact fun x hx => flip_hol hp (discAF_subset hw hx) ((pilot_ten hp).hol x hx)
      ((op_reg hp r).hol x hx)
  · exact (bridge hw good vu rp).eq mp (h.answer.mono fun t => t.door)

/-! ## Sharp estimate -/

variable [KinToolsTheory]

theorem estimate_of_veil (gate : Gate w f p u a) (bridge : Reflects)
    (hw : 0 ≤ w) (h : Valid w q f p) (vu : Veil w u v)
    (cl : Ev (Clean v)) (fade : Ev (Fades 0.8 v)) (away : Away (schwarzOp k v)) :
    BoundAF w 2 0.8 q u ∧ Price q a := by
  obtain ⟨b, rp⟩ := exists_reads a
  have vf : Veil w f (schwarzOp k v) := fun _ hx =>
    (vu.bulk hw gate.good _ hx).congr
      (mem_of_superset (extAF_mem hw hx) (fun _ h => gate.eq.symm h))
  have mp : Mirror p (bc k v b) := gate.output ▸ bridge hw gate.good vu rp
  have kit : Kit w q (schwarzOp k v) (bc k v b) (Face.Frame.patch v) b := by
    refine ⟨vf.stuff hw h.good.reg h.bound (still_schwarz (cl.mono fun t => t.sta)) away,
      mp.pack hw h (cl.mono fun t => Face.Frame.polished (.inl rfl) t.ok), ?_⟩
    exact (cl.and fade).mono fun t => Answer.make t.1.ok t.2 (fun _ _ => rfl) rfl
  obtain ⟨u', reg, vu', hb⟩ := kit.measured.read (Z k) hw
  have eq := vu'.eq_cut vu hw reg.hol gate.good.reg.hol
    (cl.mono fun t => Face.Frame.patch_eq t.ok.time)
  exact ⟨hb.congr reg hw eq, rp.price_norm_iff.mpr kit.aux⟩

variable [FilterTheory]

theorem estimate (bridge : Reflects) (hw : 0 ≤ w) (h : Valid w q f p) (gate : Gate w f p u a) :
    BoundAF w 2 0.8 q u ∧ Price q a := by
  obtain ⟨_, hb⟩ := gate.decay
  obtain ⟨_, hv⟩ := gate.good.reg.lifts
  exact estimate_of_veil gate bridge hw h (veil_pour hw gate.good hb hv)
    (.of_forall (pour_clean _ _ _ _)) (.of_forall (pour_fade _ _ (stepR_pos _).le _))
    (away_schwarz (.of_forall (raw_clean _ _).cd))

/-! ## Solve -/

def mintPair (s c : ℝ) (g : V 4 → k.R) (d : Door k) : (V 4 → k.R) × Aux :=
  returnPair (pour 2.8 s c g) (mint s k d)

variable [KGeom] [ShootTheory]

theorem draft (bridge : Reflects) (hw : 0 ≤ w) (h : Valid w q f p)
    (vf : ModelsOn f g (extAF w)) (mp : Sketch p d) :
    let z : Hy ((V 4 → k.R) × Aux) := mintPair (stepR (w+1)) (stepR (q-4*w-1)) g d
    ∃ u a, Echo w q f p u a z.1 z.2 := by
  have vg := veil_pour hw h.good h.bound vf
  have md := mp.mirror hw h
  have stuff := vg.stuff hw h.good.reg h.bound (.of_forall (pour_clean _ _ _ _).sta)
    (away_shade (.of_forall (raw_clean _ _).cd))
  refine Kit.echo ?_ bridge hw h.good.reg vg md
  have hd : Ev (Face.OK k (mint (stepR (w+1)) k d)) := .of_forall (mint_ok _ _)
  exact ⟨stuff, md.pack hw h (hd.mono fun t => ⟨t.1, t.2.1, t.2.2.1⟩),
    stuff.answer (.of_forall (pour_clean _ _ _ _).ok) hd⟩

theorem solve (bridge : Reflects) (hw : 0 ≤ w) (h : Valid w q f p) :
    ∃ u a, Gate w f p u a := by
  obtain ⟨_, vg⟩ := h.good.reg.lifts
  obtain ⟨l, hl⟩ := h.low.lifts
  obtain ⟨m, hm⟩ := h.high.lifts
  obtain ⟨n, hn⟩ := h.gauge.lifts
  have sk : Sketch p (l, m, n, rep p.2.2.2) :=
    ⟨fun x hx => hl ⟨_, hx, mem_kBall⟩, fun x hx => hm ⟨_, hx, mem_kBall⟩,
      fun x hx => hn ⟨_, hx, mem_kBall⟩, .rep _⟩
  obtain ⟨_, _, e⟩ := draft bridge hw h vg sk
  exact ⟨_, _, e.toGate⟩

theorem lifts (bridge : Reflects) {I R : Type} [Reps I R] {s : Set I}
    {f : I → Bundle k} {d : I → Port k} {u : I → Bundle k} {a : I → Pad} :
  0 ≤ w → (∀ i ∈ s, Valid w q (f i) (d i)) →
  (∀ i ∈ s, ∀ v b, Gate w (f i) (d i) v b → Set.EqOn (u i) v (extAF w) ∧ a i = b) →
  LiftsOn (Function.uncurry f) (s ×ˢ extAF w) →
  LiftsOn (fun x => (d x.1).1 x.2) (s ×ˢ Set.univ) →
  LiftsOn (fun x => (d x.1).2.1 x.2) (s ×ˢ Set.univ) →
  LiftsOn (fun x => (d x.1).2.2.1 x.2) (s ×ˢ Set.univ) →
  LiftsOn (fun i => (d i).2.2.2) s →
  LiftsOn (Function.uncurry u) (s ×ˢ extAF w) ∧ LiftsOn a s := by
  rintro hw h sol ⟨g, vg⟩ ⟨l, hl⟩ ⟨m, hm⟩ ⟨n, hn⟩ ⟨b, hb⟩
  let z : Hy (R → (V 4 → k.R) × Aux) := fun j =>
    mintPair (stepR (w+1)) (stepR (q-4*w-1)) (fun x => g (j, x))
      ((fun x => l (j, x)), (fun x => m (j, x)), (fun x => n (j, x)), b j)
  have good {i} (hi : i ∈ s) {j : Hy R} (r : Reads i j) :
      ModelsOn (u i) (z j).1 (extAF w) ∧ Reads (a i) (z j).2 := by
    obtain ⟨v, c, e⟩ : ∃ v c, Echo w q (f i) (d i) v c (z j).1 (z j).2 :=
      draft bridge hw (h i hi) (fun x hx _ rx => vg ⟨hi, hx⟩ (r.pair rx))
        ⟨fun x hx _ rx => hl ⟨hi, hx⟩ (r.pair rx),
         fun x hx _ rx => hm ⟨hi, hx⟩ (r.pair rx),
         fun x hx _ rx => hn ⟨hi, hx⟩ (r.pair rx), hb hi r⟩
    obtain ⟨eq, rfl⟩ := sol i hi v c e.toGate
    exact ⟨fun x hx _ rx => eq hx ▸ (e.veil x hx).reads rx, e.reads⟩
  exact ⟨⟨fun x => (z x.1).1 x.2, fun _ h _ r => (good h.1 r.fst).1 h.2 r.snd⟩,
         ⟨fun j => (z j).2, fun _ hi _ r => (good hi r).2⟩⟩

end

/-!
# Four homogeneous Dirichlet columns

For the exceptional columns use individual, fixed real solutions.
Nondegeneracy of their flux matrix therefore transfers directly.
-/

section

open ZoomCalc AxK Ext Ext.Ell Ext.Ell.Engine Ultra MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

def ringlet (h : V 4 → Mat 4 4) (i : Fin 4) (n : S2) : ℝ :=
  Face.radV n ⬝ᵥ (h (Face.pt n) *ᵥ Face.kill (Pi.single i 1) (Face.pt n))

section
variable [Zoom]

theorem Shade.ksp {x : KS2 → KV 4} {y : Hy (S2 → V 4)} (h : Shade x y) :
    Shade (fun n => ksp (x n)) (fun n => sp (y n)) :=
  .pi (fun i => h.apply i.succ)

theorem Shade.cross {f g : KS2 → KV 3} {u v : Hy (S2 → V 3)}
    (hf : Shade f u) (hg : Shade g v) :
    Shade (fun n => cross3 (f n) (g n)) (fun n => cross3 (u n) (v n)) := by
  have h := fun i j => ((hf.apply i).mul (hg.apply j)).sub ((hf.apply j).mul (hg.apply i))
  refine .pi fun i => ?_
  fin_cases i
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

theorem shade_kill [KGeom] {c : KV 4} {d : Hy (V 4)} (h : Reads c d) :
    Shade (fun n => kill c (ring 3 n)) (fun n => Face.kill d (Face.pt n)) :=
  .ktx (.const (h 0)) ((Shade.const h).ksp.cross shade_pt.ksp)

theorem reads_single (i : Fin 4) :
    Reads (Pi.single i 1 : KV 4) (Pi.single i 1) := by
  intro j
  by_cases h : j = i
  · subst j; simp only [Pi.single_eq_same]; exact .one
  · simp only [Pi.single_eq_of_ne h]; exact .zero

variable [KGeom] {f : Ten} {g : Hy (V 4 → Mat 4 4)}

theorem shade_ringlet (h : Shade (f ∘ ring 3) (g ∘ Face.pt)) (i : Fin 4) :
    Shade (fun n => ktx 0 n.val ⬝ᵥ (f (ring 3 n) *ᵥ kill (Pi.single i 1) (ring 3 n)))
      (ringlet g i) :=
  shade_rad.dot (h.mulVec (shade_kill (reads_single i)))

theorem reads_dial [KAreaRender] (h : Shade (f ∘ ring 3) (g ∘ Face.pt)) :
    Reads (dial f) (Face.dial g) :=
  fun i => (shade_ringlet h i).integral

end

namespace Notes
open Ext.Ell.Face.Frame

abbrev Field := V 4 → V 4

theorem post_even (c n) : Face.post c (-n) = Face.parityM *ᵥ Face.post c n := by
  have h : Face.kill c (Face.pt (-n)) = inversion *ᵥ Face.kill c (Face.pt n) := by
    rw [← tx_sp (inversion *ᵥ _), inversion_time, inversion_sp]
    change tx _ (cross3 _ ((3:ℝ) • -n.val)) = _
    rw [smul_neg, cross3_neg]
    rfl
  rw [Face.post, h, Face.post]
  have e : back .m (Face.gam (-n)) = Face.gam n := by
    rw [show -n = Shoot.G.parity.onS n from Subtype.ext (Shoot.G.parity_onS n).symm]
    exact Shoot.G.parity.conj_gam n
  rw [← e, back_m, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  change _ = (inversion * (inversion * _ * _)) *ᵥ _
  rw [← mul_assoc, ← mul_assoc, inversion_sq, one_mul]
  rfl

def tap (c : V 4) : Face.Door .v := (Face.post c, 0, 0, 0)

theorem tap_ok (c) : Face.OK .v (tap c) :=
  ⟨post_on c, fun _ => contDiffAt_const, fun _ => contDiffAt_const, post_even c, rfl, rfl⟩

def knock [Zoom] (c : KV 4) : Port .v :=
  (fun n => gam n *ᵥ kill c (ring 3 n), 0, 0, 0)

theorem knock_mirror [Zoom] [KGeom] {c : KV 4} {d : Hy (V 4)} (h : Reads c d) :
    Mirror (knock c) (tap d) :=
  ⟨shade_gam.mulVec (shade_kill h), .zero, .zero, .zero⟩

def twist (u : Field) : V 4 → Mat 4 4 :=
  (2:ℝ) • SymD (Kerr.bl 0) u

/-- Real chord is the measured flux of a homogeneous vector solution. -/
def Chord (c z : V 4) : Prop :=
  ∃ u : Field, SOK .v 0 u ∧ SEq .v 0 u 0 ∧ Fades 0.8 u ∧
    (∀ n, u (Face.pt n) = Face.post c n) ∧
    (∀ i, Integrable (ringlet (twist u) i) area2) ∧
    Face.dial (twist u) = z

variable {c c' z z' : V 4}

theorem Chord.add (h : Chord c z) (h' : Chord c' z') : Chord (c+c') (z+z') := by
  obtain ⟨u, a, b, ⟨C, e⟩, r, int, rfl⟩ := h
  obtain ⟨v, a', b', ⟨C', e'⟩, r', int', rfl⟩ := h'
  have t (i) : ringlet (twist (u+v)) i = ringlet (twist u) i + ringlet (twist v) i := by
    funext n
    have hd := pt_mem (.inl rfl) n
    simp only [Pi.add_apply, ringlet, twist, Pi.smul_apply, SymD]
    rw [jetTwo_add (a.weak.cd _ hd) (a'.weak.cd _ hd), (Reduced.linear_symForm _).map_add,
      smul_add, Matrix.add_mulVec, dotProduct_add]
  refine ⟨u+v, a.add a', by simpa using b.add b' a.weak a'.weak, ⟨C+C', fun x hx => ?_⟩, ?_, ?_, ?_⟩
  · rw [Pi.add_apply, add_mul]
    exact (norm_add_le ..).trans (add_le_add (e _ hx) (e' _ hx))
  · intro n
    rw [Pi.add_apply, r, r', (Face.Frame.post_linear n).map_add]
  · intro i; rw [t]; exact (int i).add (int' i)
  · funext i
    rw [Pi.add_apply]
    exact (congrArg (fun f => ∫ n, f n ∂area2) (t i)).trans (integral_add (int i) (int' i))

theorem Chord.smul (h : Chord c z) (k : ℝ) : Chord (k • c) (k • z) := by
  obtain ⟨u, a, b, ⟨C, e⟩, r, int, rfl⟩ := h
  have t (i) : ringlet (twist (k • u)) i = k • ringlet (twist u) i := by
    funext n
    simp only [Pi.smul_apply, ringlet, twist, SymD]
    rw [jetTwo_smul, (Reduced.linear_symForm _).map_smul, smul_comm (2:ℝ) k,
      Matrix.smul_mulVec, dotProduct_smul]
  refine ⟨k • u, a.smul k, by simpa using b.smul k, ⟨‖k‖*C, fun x hx => ?_⟩, ?_, ?_, ?_⟩
  · rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (e _ hx) (norm_nonneg _)
  · intro n; rw [Pi.smul_apply, r, (Face.Frame.post_linear n).map_smul]
  · intro i; rw [t]; exact (int i).smul k
  · funext i
    rw [Pi.smul_apply]
    exact (congrArg (fun f => ∫ n, f n ∂area2) (t i)).trans (integral_smul k (ringlet (twist u) i))

section
variable [Kerr.BLTheory] [BoundaryAlgebra] [GlobalTheory] [KernelTheory]

theorem Chord.mute (h : Chord c 0) : c = 0 := by
  obtain ⟨u, a, b, e, r, _, hz⟩ := h
  have ha : Goodα 0.01 := by constructor <;> norm_num
  obtain ⟨_, _, g⟩ := GlobalTheory.screen_full .v ha (p := 0.8) (by constructor <;> norm_num)
  obtain ⟨C, bound⟩ := (Face.bc_polished (.inl rfl) a 0).exists_bound ha
  have x := (g (le_max_left 0 C) a e b (Zone.BdY.zero.mono (le_max_left ..))
    (bound.mono (le_max_right ..))).1
  refine KernelTheory.flux (by norm_num : (0:ℝ) < 0.8) a b (SBdX.faded x) r ?_
  rw [← hz]
  funext i
  unfold Face.dial
  refine integral_congr_ae (.of_forall fun n => ?_)
  have nice := a.near_cd _ (pt_mem (.inl rfl) n)
  have m := (bl_metric n).contDiffAt.eventually (by decide)
  simp only [Pi.smul_apply, twist]
  rw [symD_eq (Cal.niceM_real.mpr (m.mono (fun _ t => t.of_le le_top))) (Cal.niceV_real.mpr nice)]

theorem det {z : Fin 4 → V 4} (h : ∀ i, Chord (Pi.single i 1) (z i)) :
    (Matrix.of (fun i j => z j i)).det ≠ 0 := by
  intro he
  obtain ⟨c, n, e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have t : Chord (∑ i, c i • (Pi.single i 1 : V 4)) (∑ i, c i • z i) := by
    simp only [Fin.sum_univ_four]
    repeat' first | apply Chord.add | exact (h _).smul _
  have t₁ : ∑ i, c i • (Pi.single i 1 : V 4) = c := by
    ext; simp [Pi.single_apply]
  have t₂ : ∑ i, c i • z i = 0 := by
    rw [← e]
    ext
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)
  rw [t₁, t₂] at t
  exact n t.mute
end

variable [Zoom] {w : ℝ}

theorem pack [BoundaryAlgebra] {k : Rank} {d : Face.Door k} (hw : 0 ≤ w) (h : Face.Polished d) :
    Pack w 0 d where
  door α ha b hb := by
    obtain ⟨C, hb'⟩ := h.exists_bound ha
    have h : b < 0 := hb.trans (sub_lt_self _ (mul_pos ha.1 (by linarith)))
    have : Ev (C ≤ stepR b) := step_ev (by eprice []) h
    exact this.mono fun e => hb'.mono e
  casing α ha m b hb := by
    have h0 : b < 0 := by nlinarith [mul_pos ha.1 (show 0 < w+1 by linarith)]
    have t : 1 ≲ stepR b := by eprice [h0]
    obtain ⟨h₁, h₂⟩ := casing_smooth ha h m
    exact ⟨fun n => (h₁ n).mono t, fun n => (h₂ n).mono t⟩

theorem away : Away (fun [UIdx] => (0 : Field)) := by
  refine ⟨0, fun _ _ _ _ _ => ⟨.of_forall contDiffAt_const, ?_⟩⟩
  simp only [weight, iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero]
  eprice []

theorem veil_zero : Veil w (0 : Bundle .v) (fun [UIdx] => (0 : Field)) :=
  fun _ _ => .zero

variable [AxK.Theory] [AFTheory] [TransferTheory] [KerrK.Theory] [ToolsTheory]
  [Cal.ZoomTheory] [KGeom]

def spin (H : Bundle .v) : Ten := (2:K) • DeT.symD schwarzPilot.g H

omit [AxK.Theory] in
theorem shade_twist (hw : 0 ≤ w)
    {H : Bundle .v} {u : Hy Field} (h : Good w .v H) (v : Veil w H u) :
    Shade (spin H ∘ ring 3) (twist u ∘ Face.pt) := by
  have t (n) : DrawsAt (spin H) (twist u) (ring 3 n) := by
    have hx := ring_mem (w := w) n
    exact without_expected_type (DrawsAt.const (show Reads (2:K) 2 from .ofNat 2)).smul
      (Glass.sym (veil_schwarz hw _ hx) ((schwarz_okay hw).facts.metric hx)
        (v _ hx) (Cal.niceV_zoom.mpr (h.reg.holAt hx)))
  exact shade_pt.through t

variable [GlobalTheory] [InteriorTheory] [Seeley.Theory] [Kerr.BLTheory]
  [RegTheory] [ReductionTheory] [ArcTheory] [KAreaRender] [ShootTheory] [GaugeTheory] [BoundaryAlgebra]

theorem tone (bridge : Reflects) (hw : 0 ≤ w) (i : Fin 4) :
    ∃ H a, ∃ z : V 4, Gate w (k := .v) 0 (knock (Pi.single i 1)) H a ∧ BoundAF w 2 0.8 0 H ∧
      Reads (dial (spin H)) z ∧ Chord (Pi.single i 1) z := by
  have ok := tap_ok (Pi.single i 1)
  let u := (returnPair 0 (tap (Pi.single i 1))).1
  have ans := answer (α := 0.01) (C := 0) (by constructor <;> norm_num) .zero Zone.BdY.zero ok
  obtain ⟨H, a, e⟩ := Kit.echo
    ⟨veil_zero.stuff hw .zero (.zero (q:=0)) (.of_forall (fun _ _ => rfl)) away,
     pack hw ⟨ok.1, ok.2.1, ok.2.2.1⟩, .of_forall ans⟩
    bridge hw .zero veil_zero (knock_mirror (reads_single i))
  have s := shade_twist hw e.good e.veil
  refine ⟨H, a, Face.dial (twist u), e.toGate, e.bound, reads_dial s, u,
    ans.clean.ok, ans.eq, ans.fade, congrFun (congrArg Prod.fst ans.door), ?_, rfl⟩
  exact fun i => (shade_ringlet s i).integrable.exists.choose_spec

theorem card [KernelTheory] (bridge : Reflects) (hw : 0 ≤ w) :
    ∃ H, Card w H := by
  choose H a z g b r h using tone bridge hw
  have he : Flux H = K.real.mapMatrix (Matrix.of (fun i j => z j i)) := by
    ext i j
    exact (r j i).uniq (.real _)
  refine ⟨H, (fun i => (g i).good), b, (fun i => (g i).eq), ?_, ?_, ?_⟩
  · intro i n; rw [post_gam]
    exact congrFun (congrArg Prod.fst (g i).output) n
  · rw [he]
    exact fun i j => Price.real _
  · rw [he, ← RingHom.map_det]
    exact .real (det h)

end Notes
end

/-! ## Identifying the screen output -/

section

open ZoomCalc AxK Ext Ext.Ell
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Zoom]

def bend (h : Ten) (n : KS2) : KMat 4 4 :=
  let a := ktx 0 n.val
  let H := h (ring 3 n)
  let dΓ := EE.Spot.linChrist schwarzPilot.g h (ring 3 n)
  Kin.cut n ((∑ i, a i • Matrix.of (dΓ i)) +
    (1/9:K) • (H - ((a ⬝ᵥ (H *ᵥ a))/6) • gam n))

section
open Kin

theorem christ_rad [AxK.Theory] (n) (D) :
    (∑ i, ktx 0 n.val i • Matrix.of (EE.christ (schwarzPilot.g (ring 3 n))⁻¹ D i)) =
      (1/6:K) • (Matrix.of fun i j => ∑ k, ktx 0 n.val k * (D i j k + D j i k - D k i j)) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, EE.christ, smul_eq_mul]

  let v := fun k => D i j k + D j i k - D k i j
  change ktx 0 n.val ⬝ᵥ ((EE.half:K) • ((schwarzPilot.g (ring 3 n))⁻¹ *ᵥ v))
      = 1 / 6 * (ktx 0 n.val ⬝ᵥ v)
  rw [dotProduct_smul, Matrix.dotProduct_mulVec, radial_up, smul_dotProduct]
  rw [EE.half, map_inv₀, map_ofNat]
  simp only [smul_eq_mul]
  ring

theorem bend_round [AxK.Theory] [ToolsTheory] [AFTheory] [EE.Theory] [Cal.ZoomTheory]
    {h : Ten} {w : ℝ} (hw : 0 ≤ w) (hh : TenOK w h) (n) :
    bend h n = Kin.sRound • Kin.roundQ h 0 n ∧
    tr n (bend h n) = Kin.sRound * Kin.roundTrace h 0 n := by
  suffices e : bend h n = sRound • roundQ h 0 n by
    rw [e, (tr_linear _).map_smul, roundTrace, roundQ, tr_eq_bg]
    exact ⟨rfl, rfl⟩
  have hx := ring_mem (w := w) n
  have hc := ((schwarz_okay hw).facts.metric hx).linChrist_eq (symm_at hh hw hx)
  rw [roundQ, bend]
  rw [show schwarz 1 = schwarzPilot.g from rfl, show face 0 n = ring 3 n from rfl]
  rw [hc, christ_rad]
  have s : sRound * sRound = 1/3 := by
    rw [← sq, sRound, inv_pow, K.sq_sqrt (by norm_num)]
    ring
  have t : sRound * kRound = -(1/9) := by
    rw [kRound]; linear_combination -s / 3
  simp only [(cut_linear n).map_add, (cut_linear n).map_sub, (cut_linear n).map_smul,
    cut_gam, cut_bg]
  rw [smul_sub sRound, smul_add, smul_smul sRound, smul_smul sRound, smul_smul sRound,
    ← mul_div_assoc, s, ← mul_assoc, ← mul_div_assoc, t]
  module
end

open Ultra

def wire (h : Ten) (n : KS2) :=
  let x := ring 3 n
  let g := schwarzPilot.g x
  let dΓ := EE.Spot.linChrist schwarzPilot.g h x
  g *ᵥ (fun i => EE.pair g⁻¹ (Matrix.of (dΓ i)))

theorem B_eq [AFTheory] [ToolsTheory] [GaugeTheory] [Cal.ZoomTheory]
    {h : Ten} {w : ℝ} (hw : 0 ≤ w) (hh : TenOK w h) (n) :
    B schwarzPilot h (ring 3 n) = wire h n := by
  have hx := ring_mem (w := w) n
  have m := (schwarz_okay hw).facts.metric hx
  have s := symm_at hh hw hx
  exact (m.reduced.bGauge_eq s).trans (Reduced.bForm_trace m s)

variable {w : ℝ} {h : Ten}

section
variable [AxK.Theory] [Kin.CovTheory] [ToolsTheory] [AFTheory] [EE.Theory] [Cal.ZoomTheory]
open Kin

theorem round_output (hw : 0 ≤ w) (hh : TenOK w h) (a : Pad) :
    output .m h a =
    (fun n => tf n (h (ring 3 n) - adjust n a.1 a.2.1),
      fun n => tr n (bend h n),
      gauge h a,
      ∫ᶻ n, bend h n 0 0 ∂kArea2,
      ∫ᶻ n, (bend h n *ᵥ axis (ring 3 n)) 0 ∂kArea2,
      dial h) := by
  rw [output, reply_schwarz (regularity.gentleAF hh.toRegAF hh.symm _), press]
  simp only [clin_tf, padKnob, roundReply, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, dt_dotProduct]
  refine Prod.ext rfl (Prod.ext (funext fun n => ?_) (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))))
  · dsimp only
    rw [(bend_round hw hh n).2]; ring
  · dsimp only
    rw [div_eq_iff (by norm_num), mul_comm _ (-108),
      ← integralZ_const_mul, ← integralZ_const_mul, ← integralZ_sub]
    congr 1; funext n
    rw [(bend_round hw hh n).1, Matrix.smul_apply, dt_eq, Matrix.mulVec_single]
    simp
    ring
  · dsimp only
    rw [div_eq_iff (by norm_num), mul_comm _ (-108), ← integralZ_const_mul, ← integralZ_const_mul]
    congr 1; funext n
    rw [(bend_round hw hh n).1, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    unfold ring face
    ring

end

section
variable [KGeom]

theorem shade_axis : Shade (fun n => axis (ring 3 n)) (fun n => Ax.axis (Face.pt n)) := by
  refine .pi fun i => ?_
  fin_cases i
  · exact .zero
  · exact (shade_pt.apply 2).neg
  · exact shade_pt.apply 1
  · exact .zero

variable {a : Pad} {b : Hy Face.Aux}

theorem shade_adjust (r : Reads a b) :
    Shade (fun n => adjust n a.1 a.2.1) (fun n => Face.adjust n b.1 b.2.1) := by
  have z := ((Shade.const (r.fst.neg.div (.ofNat 3) (by norm_num))).smul shade_dt).add
    ((Shade.const r.snd.fst).smul shade_axis)
  exact (shade_dt.outer z).add (z.outer shade_dt)

theorem shade_post [AxK.Theory] (r : Reads a b) : Shade (post a.2.2) (Face.post b.2.2) := by
  rw [funext (post_gam _)]
  exact shade_gam.mulVec (shade_kill r.snd.snd)

variable [AFTheory] [KerrK.Theory] [ToolsTheory] [TransferTheory]
  {g : Hy (V 4 → Mat 4 4)}

theorem hinge (hw : 0 ≤ w) (v : Veil w h g) :
    Shade (bend h) (Face.bend g) ∧ Shade (wire h) (Face.B g ∘ Face.pt) := by
  have bg := veil_schwarz hw
  have nd (n) := ((schwarz_okay hw).facts.metric (ring_mem n)).det_ne
  have u := shade_pt.through (fun n => v _ (ring_mem n))
  have d := shade_pt.through (fun n => (bg _ (ring_mem n)).spot_linChrist (nd n) (v _ (ring_mem n)))
  have mat (i) : Shade
      (fun n => Matrix.of (EE.Spot.linChrist schwarzPilot.g h (ring 3 n) i))
      (fun n => Matrix.of (EE.Spot.linChrist (Kerr.bl 0) g (Face.pt n) i)) :=
    .mat fun j k => ((d.apply i).apply j).apply k
  constructor
  · refine .cut (.add (.sum (fun i _ => (shade_rad.apply i).smul (mat i))) ?_)
    exact (Shade.const (Reads.one.div (.ofNat 9) (by norm_num))).smul
      (u.sub (((shade_rad.dot (u.mulVec shade_rad)).div (.const (.ofNat 6)) (fun _ => by norm_num)).smul
        shade_gam))
  · have m := shade_pt.through (fun n => bg _ (ring_mem n))
    have up := shade_pt.through (fun n => (bg _ (ring_mem n)).matrix_inv (nd n))
    exact m.mulVec (.pi (fun i => up.pair (mat i)))

variable [Kin.CovTheory] [AxK.Theory] [KAreaRender] [EE.Theory] [Cal.ZoomTheory]

theorem reflects [GaugeTheory] : Reflects := by
  intro k w u v a b hw good vu rp
  have base := shade_pt.through (fun n => vu _ (ring_mem n))
  cases k with
  | v => exact ⟨base, .zero, .zero, rp⟩
  | m =>
    rw [round_output hw good]
    obtain ⟨q, l⟩ := hinge hw vu
    refine ⟨(base.sub (shade_adjust rp)).tf, q.tr, ?_, ?_⟩
    · have e : gauge u a = (fun n => wire u n - post a.2.2 n) :=
        funext (fun n => by rw [gauge, B_eq hw good])
      dsimp only; rw [e]
      exact l.sub (shade_post rp)
    · exact (q.entry 0 0).integral.pair
        (((q.mulVec shade_axis).apply 0).integral.pair (reads_dial base))

end

omit [Zoom] in
theorem axisTheory [AFTheory] [KerrK.Theory] [ToolsTheory] [TransferTheory]
    [Kin.CovTheory] [AxK.Theory] [KAreaRender] [EE.Theory] [Cal.ZoomTheory] [KGeom]
    [GlobalTheory] [InteriorTheory] [Seeley.Theory] [Kerr.BLTheory]
    [RegTheory] [ReductionTheory] [ArcTheory] [ShootTheory] [GaugeTheory] [BoundaryAlgebra]
    [KernelTheory] [KinToolsTheory] [FilterTheory] :
    AxisTheory where
  estimate := estimate reflects
  solve := solve reflects
  lifts := lifts reflects
  card hw := Notes.card reflects hw
  local_wide h r b hx hw e := local_wide h r b hx hw e

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.SS.Booth.Crystal.axisTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth.Crystal
