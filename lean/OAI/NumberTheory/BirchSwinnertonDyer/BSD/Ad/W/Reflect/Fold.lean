module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Reflect.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Zoom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Torus.Torus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Hilbert

/-!
# Folding estimate

A `Bench` packages scalar-energy comparisons for torus samples:
* a pair functional computing finite-sample costs on flats,
* swapping two fields on the negative set of a scalar wave:
  sum of costs changes by at most (half) the wave-unfolding error,
  provided the wave dominates their distance,
* scalar-energy doubling and convergence to Dirichlet.

Using this we compare the full sign-average to that on folded-wave fields.
Repeated flips fold and rescale, at scalar-unfolding error that telescopes
exactly. These are finite-level estimates.
At a fixed grid, integrate the differentiated formula as waves shrink.
Combining these limits via a three-step filter give torus reflection
(subject only to availability of a Bench and Lower).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate


namespace W
namespace Reflect
open RS.Torus

universe u

structure Base where
  pair : Sample Torus → (Torus → Torus → ℝ) →ₗ[ℝ] ℝ

/-- Scalar moment. -/
def Base.p (B : Base) (s) (g : Torus → ℝ) :=
  B.pair s (fun x y => (g x - g y)^2)

structure Bench extends Base where
  flat {X : Type u} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
      (s : Sample Torus) (z : Torus → ℂ) {b : ℂ → X} {D} (hb : Frame b D) :
    s.cost (b ∘ z) = pair s (fun x y => D (z x - z y)^2)
  swap {X : Type u} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
      (s : Sample Torus) (x y x' y' : Torus → X) (g : Torus → ℝ) (L : ℝ)
      (hL : 0 ≤ L) (hd : ∀ t, dist (x t) (y t) ≤ L * |g t|)
      (he : ∀ t, if g t < 0 then x' t = y t ∧ y' t = x t
        else x' t = x t ∧ y' t = y t) :
    |s.cost x + s.cost y - (s.cost x' + s.cost y')| ≤
      L^2 / 2 * (toBase.p s g - toBase.p s (fun t => |g t|))
  cover (a k : ℕ) (g : Torus → ℝ) :
    toBase.p (tray a (k+1)) (g ∘ dbl) = 4 * toBase.p (tray a k) g
  tendsto {g : Torus → ℝ} (h : ∀ z, NiceAt g z) :
    Tendsto (fun s => toBase.p s g) (feed Torus) (𝓝 (((dir ℝ).mass g).real univ))

lemma UnitRate.total {g} (h : UnitRate g) :
    ((dir ℝ).mass g).real univ = 1/2 := by
  have hn z := h.lip.lipAt.niceAt (x:=z)
  have hd := (dirDensity_total g hn).2
  rw [hd]
  have := probability
  calc
    _ = ∫ _ : Torus, (1:ℝ)/2 := by
      apply integral_congr_ae
      filter_upwards [ae_hasSpeed_chart g] with t ht
      rw [(ht (hn t)).trace]
      obtain ⟨z,rfl⟩ := surjective_proj t
      rw [speed_proj, speed_proj,h.speed]
    _ = _ := by simp

namespace Bench
variable (B : Bench.{u})

def gap (s) (g : Torus → ℝ) :=
  B.p s g - B.p s (fun t => |g t|)

lemma tendsto_unit {g} (h : UnitRate g) :
    Tendsto (fun s => B.p s g) (feed Torus) (𝓝 (1/2)) := by
  simpa only [h.total] using B.tendsto (fun _ => h.lip.lipAt.niceAt)

lemma tendsto_gap {g} (h : UnitRate g) :
    Tendsto (fun s => B.gap s g) (feed Torus) (𝓝 0) := by
  simpa [gap] using (B.tendsto_unit h).sub (B.tendsto_unit h.abs)

lemma gap_step (a k b) :
    B.gap (tray a (k+1)) (tentAxis b) =
      B.p (tray a (k+1)) (tentAxis b) - B.p (tray a k) (tentAxis b) := by
  have h : B.p (tray a (k+1)) (tentAxis b ∘ dbl) =
      4 * B.p (tray a (k+1)) (fun z => |tentAxis b z|) := by
    unfold Base.p
    rw [← smul_eq_mul (α := ℝ), ← map_smul]
    congr 1
    ext x y
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,abs_tentAxis]
    ring
  rw [B.cover] at h
  unfold gap
  linarith

variable {X : Type u} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
    {f : Torus → X} {L : ℝ≥0}

lemma row_fold (hf : LipschitzWith L f)
    (s) {g r u u'} (hr : 0 < r) (h : Fold g r u u') (v : Run) :
    |row s f u v - row s f u' v| ≤ ((2*L*r : ℝ)^2 / 2) * B.gap s g := by
  let w (t) := if g t < 0 then -u t else u t
  obtain ⟨c,e⟩ := h.eq
  rw [row_same s hf.continuous v c (u':=w) e]
  have hi q := tor_int (continuous_shift s hf.continuous q)
  refine tor_sub ((hi _).add (hi _)) ((hi _).add (hi _)) fun z => ?_
  let F (a : Run) (t) := f (z+a t)
  refine B.swap s (F (u+v)) (F (-u+v)) (F (w+v)) (F (-w+v)) _ _
    (by positivity) ?_ ?_
  · intro t
    refine (hf.dist_le_mul ..).trans ?_
    rw [dist_add_left,Pi.add_apply,Pi.add_apply,dist_add_right]
    exact (mul_le_mul_of_nonneg_left (h.near t) L.2).trans (by apply le_of_eq; ring!)
  · intro t
    by_cases ht : g t < 0 <;> simp [F,w,ht]

lemma mass_fold (hf : LipschitzWith L f)
    (s) {g : Bool → Torus → ℝ} {r : ℝ} {u u' : Bool → Run}
    (hr : 0 < r) (h : ∀ b, Fold (g b) r (u b) (u' b)) :
    |mass s f u - mass s f u'| ≤ (2*L*r : ℝ)^2 * (B.gap s (g false) + B.gap s (g true)) := by
  have one (b v) :
      |(∫ z, four s f (u b) v z) - (∫ z, four s f (u' b) v z)| ≤
        (2*L*r : ℝ)^2 * B.gap s (g b) := by
    rw [row_sum s hf.continuous,row_sum s hf.continuous, add_sub_add_comm]
    exact ((abs_add_le ..).trans (add_le_add (B.row_fold hf _ hr (h b) _)
      (B.row_fold hf _ hr (h b) _))).trans (le_of_eq (by ring))
  unfold mass
  rw [mul_add]
  refine (abs_sub_le ..).trans (add_le_add (one false _) ?_)
  rw [four_comm s (u' false),four_comm s (u' false)]
  exact one true _

def both (s) :=
  B.p s (tentAxis false) + B.p s (tentAxis true)

lemma tendsto_both : Tendsto B.both (feed Torus) (𝓝 1) := by
  conv_rhs => rw [show (1:ℝ) = 1/2 + 1/2 by norm_num]
  exact (B.tendsto_unit (wave_rate ..)).add (B.tendsto_unit (wave_rate ..))

end Bench

variable {X : Type u} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]

/-- Normalized average on doubly folded waves of level n. -/
def tileMass (f : Torus → X) (s) (n : ℕ) :=
  mass s f (folded (step n)) / step n ^ 2

lemma tile_zero (f : Torus → X) (s) : tileMass f s 0 = mass s f (folded 1) := by
  simp [tileMass,step]

namespace Bench

variable (B : Bench.{u}) {f : Torus → X} {L : ℝ≥0}

lemma tile_step (hf : LipschitzWith L f) (a k n) :
    |tileMass f (tray a (k+1)) n - tileMass f (tray a k) (n+1)| ≤
      (2*(L:ℝ))^2 * (B.both (tray a (k+1)) - B.both (tray a k)) := by
  have hn := step_pos n
  have h := B.mass_fold hf (tray a (k+1)) hn (fun b => next_fold b hn)
  rw [mass_dbl,B.gap_step,B.gap_step, ← add_sub_add_comm] at h
  have e : step (n+1) = step n / 2 := by
    rw [step,step,pow_succ,mul_inv,div_eq_mul_inv]
  unfold tileMass
  rw [e,div_pow,div_div_eq_mul_div,mul_comm _ (2^2),
    ← sub_div,abs_div,abs_of_pos (by positivity : 0 < step n ^ 2),
    div_le_iff₀ (by positivity)]
  rw [show (2:ℝ)^2=4 by norm_num]
  exact h.trans (le_of_eq (by unfold both; ring))

lemma tile_telescope (hf : LipschitzWith L f) (a k n) :
    |tileMass f (tray a (k+n)) 0 - tileMass f (tray a k) n| ≤
      (2*(L:ℝ))^2 * (B.both (tray a (k+n)) - B.both (tray a k)) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [show k+(n+1) = k+1+n by omega]
    exact ((abs_sub_le ..).trans (add_le_add (ih (k+1))
      (B.tile_step hf a k n))).trans (le_of_eq (by ring))

include B

lemma error_final (hf : LipschitzWith L f) :
    Tendsto (fun i => tileMass f (tray i.1.1 (i.1.2+i.2)) 0 -
      tileMass f (tray i.1.1 i.1.2) i.2) tri (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun i => B.tile_telescope hf ..) ?_
  have ht := B.tendsto_both.comp tray_feed
  simpa using ((ht.comp tri_final).sub (ht.comp tri_base)).const_mul ((2*(L:ℝ))^2)

lemma error_straight (hf : LipschitzWith L f) :
    Tendsto (fun s => mass s f straight - tileMass f s 0) (feed Torus) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  simp_rw [tile_zero]
  refine squeeze_zero (fun _ => abs_nonneg _)
    (fun _ => B.mass_fold hf _ zero_lt_one first_fold) ?_
  have ht b := B.tendsto_gap (g:=gate b) (wave_rate ..)
  simpa using ((ht false).add (ht true)).const_mul ((2*(L:ℝ)*1)^2)

end Bench

/-! ## Zoom limit of a fixed sample -/

def offset (r : ℝ) : (Torus → ℂ) →+ Run where
  toFun v z := proj (r • v z)
  map_zero' := by ext z : 1; simp
  map_add' _ _ := by ext z : 1; simp [proj_add]

open Complex (I)

lemma folded_x (r) : folded r false = offset r (fun t => tentAxis false t • 1) := by
  ext <;> simp [folded,embed,offset]

lemma folded_y (r) : folded r true = offset r (fun t => tentAxis true t • I) := by
  ext <;> simp [folded,embed,offset]

namespace Bench

variable (B : Bench.{u}) (s : Sample Torus) {f : Torus → X} {z : Torus}

def form (D : ℂ → ℝ) (v : Torus → ℂ) :=
  B.pair s (fun x y => D (v x - v y)^2)

lemma zoom_one (hf : HasSpeed (f ∘ chart z) 0) (v) :
    Tendsto (fun n => shift s f (offset (step n) v) z / step n ^ 2)
      atTop (𝓝 (B.form s (speed (f ∘ chart z) 0) v)) := by
  have ht : Tendsto step atTop tiny :=
    tendsto_nhdsWithin_iff.mpr ⟨step_lim,Eventually.of_forall step_pos⟩
  unfold shift Sample.cost
  refine tendsto_flat s.H (v ∘ s.center) _ hf.smul
    (fun n a => (f ∘ chart z) (0 + step n • a))
    (Eventually.of_forall step_pos)
    (fun _ _ => hf.tendsto ht tendsto_const_nhds tendsto_const_nhds)
    (fun _ => by simp [offset])
    (fun _ hb => B.flat s v hb)

omit [CAT0 X] [CompleteSpace X] [WSpace X] in
lemma form_neg (hf : HasSpeed (f ∘ chart z) 0) (v) :
    B.form s (speed (f ∘ chart z) 0) (-v) = B.form s (speed (f ∘ chart z) 0) v := by
  unfold form
  congr 1
  ext
  rw [Pi.neg_apply,Pi.neg_apply, ← neg_sub', hf.neg]

omit [CompleteSpace X] [WSpace X] in
lemma form_para (hf : HasSpeed (f ∘ chart z) 0) (u v) :
    let F := B.form s (speed (f ∘ chart z) 0)
    F (u+v) + F (-u+v) = (2:ℝ) * (F u + F v) := by
  simp only [form]
  rw [← map_add,← map_add,← smul_eq_mul (α := ℝ),← map_smul]
  congr 1
  ext x y
  simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply, smul_eq_mul]
  rw [add_sub_add_comm, show -u x + v x - (-u y + v y) =
    -((u x - u y) - (v x - v y)) by abel, hf.neg, hf.parallelogram]

omit [CAT0 X] [CompleteSpace X] [WSpace X] in
lemma form_axis (hf : HasSpeed (f ∘ chart z) 0) (g : Torus → ℝ) (v) :
    B.form s (speed (f ∘ chart z) 0) (fun t => g t • v) =
      speed (f ∘ chart z) 0 v ^ 2 * B.p s g := by
  rw [Base.p,← smul_eq_mul (α := ℝ),← map_smul,form]
  congr 1
  ext x y
  rw [← sub_smul, hf.smul,mul_pow,sq_abs,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,mul_comm]

lemma zoom_four (hf : HasSpeed (f ∘ chart z) 0) (u v) :
    Tendsto (fun n => four s f (offset (step n) u) (offset (step n) v) z / step n ^ 2)
      atTop (𝓝 (4 * (B.form s (speed (f ∘ chart z) 0) u +
        B.form s (speed (f ∘ chart z) 0) v))) := by
  have pair w := (B.zoom_one s hf (u+w)).add (B.zoom_one s hf (-u+w))
  have h := (pair v).add (pair (-v))
  rw [B.form_para s hf, B.form_para s hf, B.form_neg s hf, ← add_mul,
    show (2:ℝ)+2=4 by norm_num] at h
  simpa only [four, map_add, map_neg, add_div] using h

end Bench

def tileAt (f : Torus → X) (s) (n : ℕ) (z) :=
  four s f (folded (step n) false) (folded (step n) true) z / step n ^ 2

lemma tileIntegral (f : Torus → X) (s n) :
    tileMass f s n = ∫ z, tileAt f s n z := (integral_div ..).symm

lemma norm_folded {r : ℝ} (hr : 0 < r) (b z) :
    ‖folded r b z‖ ≤ r * (1/4) := by
  rw [folded,← dist_zero_right, ← (embed b).map_zero,dist_embed,dist_zero_right]
  refine (norm_coe_le _).trans ?_
  rw [abs_mul,abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left (norm_tent _) hr.le

variable {f : Torus → X}

lemma tile_bound_uniform (hf : ∀ z, NiceAt f z) (s : Sample Torus) :
    ∃ C, ∀ n z, ‖tileAt f s n z‖ ≤ C := by
  obtain ⟨L,hL⟩ := lipschitz_compactSpace fun z => (hf z).lipAt
  obtain ⟨A,δ,hr⟩ := regular X s.H
  refine ⟨4 * feeConstant s.H A δ * (L:ℝ)^2, fun n z => ?_⟩
  have hn := step_pos n
  have hb {u v : Run}
      (hu : ∀ t, ‖u t‖ ≤ step n * (1/4)) (hv : ∀ t, ‖v t‖ ≤ step n * (1/4)) :
      |shift s f (u+v) z| ≤ feeConstant s.H A δ * ((L:ℝ) * step n)^2 := by
    refine abs_j_le hr (o:=f z) fun i =>
      (hL.dist_le_mul ..).trans (mul_le_mul_of_nonneg_left ?_ L.2)
    rw [dist_eq_norm_sub,add_sub_cancel_left,Pi.add_apply]
    exact ((norm_add_le ..).trans (add_le_add (hu _) (hv _))).trans (by linarith)
  have hn' (b t) : ‖(-folded (step n) b) t‖ ≤ step n * (1/4) := by
    simpa using norm_folded hn b t
  rw [tileAt,four, Real.norm_eq_abs,abs_div,
    abs_of_pos (by positivity : 0 < step n ^ 2), div_le_iff₀ (by positivity)]
  have hp := norm_folded hn
  refine (abs_add_le ..).trans ((add_le_add
    ((abs_add_le ..).trans (add_le_add (hb (hp _) (hp _)) (hb (hn' _) (hp _))))
    ((abs_add_le ..).trans (add_le_add (hb (hp _) (hn' _)) (hb (hn' _) (hn' _))))).trans
    (le_of_eq ?_))
  ring

namespace Bench

variable (B : Bench.{u})

def tangent (f : Torus → X) (s : Sample Torus) (z : Torus) : ℝ :=
  4 * (speed (f ∘ chart z) 0 1 ^ 2 * B.p s (tentAxis false) +
    speed (f ∘ chart z) 0 I ^ 2 * B.p s (tentAxis true))

lemma tile_dct (hf : ∀ z, NiceAt f z) (s : Sample Torus) :
    Integrable (B.tangent f s) ∧
    Tendsto (tileMass f s) atTop (𝓝 (∫ z, B.tangent f s z)) := by
  have h : ∀ᵐ z : Torus, Tendsto (fun n => tileAt f s n z) atTop (𝓝 (B.tangent f s z)) := by
    filter_upwards [ae_hasSpeed_chart f] with z hz
    specialize hz (hf _)
    unfold tileAt tangent
    simp_rw [folded_x,folded_y, ← B.form_axis s hz]
    exact B.zoom_four s hz ..
  have hi (n) : AEStronglyMeasurable (tileAt f s n) volume :=
    ((continuous_four s (continuous_of_nice hf) ..).div_const _).aestronglyMeasurable
  obtain ⟨C,hC⟩ := tile_bound_uniform hf s
  constructor
  · exact (integrable_const C).mono' (aestronglyMeasurable_of_tendsto_ae _ hi h)
      (h.mono fun z hz => le_of_tendsto hz.norm (Eventually.of_forall fun n => hC n z))
  · simpa only [← tileIntegral] using tendsto_integral_of_dominated_convergence
      (fun _ => C) hi (integrable_const _) (fun n => Eventually.of_forall (hC n)) h

lemma tangent_lim (hf : ∀ z, NiceAt f z) :
    Tendsto (fun s => ∫ z, B.tangent f s z) (feed Torus)
      (𝓝 (4 * ((dir X).mass f).real univ)) := by
  let d := ((dir X).mass f).real univ
  have hs := dirDensity_total f hf
  have he (r : ℝ) : r * d = ∫ z, r * dirDensity (f ∘ chart z) 0 := by
    rw [integral_const_mul, ← hs.2]
  have hl b := B.tendsto_unit (g:=tentAxis b) (wave_rate ..)
  have ha := (((hl false).min (hl true)).const_mul 8).mul_const d
  have hb := (((hl false).max (hl true)).const_mul 8).mul_const d
  norm_num at ha hb
  have hmul (x y r : ℝ) : 8*r*((x+y)/2) = 4*(x*r+y*r) := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ha hb (fun s => ?_) (fun s => ?_)
  · rw [he]
    refine integral_mono_ae (hs.1.const_mul _) (B.tile_dct hf s).1 ?_
    filter_upwards [ae_hasSpeed_chart f] with z hz
    rw [(hz (hf _)).trace,tangent,hmul]
    gcongr
    · exact min_le_left ..
    · exact min_le_right ..
  · rw [he]
    refine integral_mono_ae (B.tile_dct hf s).1 (hs.1.const_mul _) ?_
    filter_upwards [ae_hasSpeed_chart f] with z hz
    rw [(hz (hf _)).trace,tangent,hmul]
    gcongr
    · exact le_max_left ..
    · exact le_max_right ..

include B

theorem reflect (hf : ∀ z, NiceAt f z)
    (h : Lower f) (h' : Lower (f ∘ ofMirror)) :
    FiniteEnergy f ∧ FiniteEnergy (f ∘ ofMirror) ∧
      energy f + energy (f ∘ ofMirror) = 2 * ((dir X).mass f).real univ := by
  have ht : Tendsto (fun i => tileMass f (tray i.1.1 i.1.2) i.2) tri
      (𝓝 (4 * ((dir X).mass f).real univ)) := by
    rw [tendsto_order]
    have ht := tendsto_order.mp ((B.tangent_lim hf).comp tray_feed)
    exact ⟨fun _ ha => eventually_curry_iff.mpr ((ht.1 _ ha).mono fun _ hx =>
        (tendsto_order.mp (B.tile_dct hf _).2).1 _ hx),
      fun _ ha => eventually_curry_iff.mpr ((ht.2 _ ha).mono fun _ hx =>
        (tendsto_order.mp (B.tile_dct hf _).2).2 _ hx)⟩
  obtain ⟨L,hL⟩ := lipschitz_compactSpace fun z => (hf z).lipAt
  have hs := tray_feed.comp tri_final
  refine reflect_of_mass hf h h' hs ?_
  simpa [Function.comp_def] using
    ((B.error_straight hL).comp hs).add ((B.error_final hL).add ht)

end Bench
end Reflect
end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
