module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Pitch.Brush
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DRowFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz

/-!
# Line cancellation in parametrix coefficients, and conclusion of proposal

Straight-segment averages of the large derivative are small (`LineFade`).
Passing to the first-order coefficients and to derivatives of
the second-order coefficients, we may use the chain rule and linearity
in the metric gradient to express them the same way: at each point
of a very short segment they are nominal linear maps applied to
that derivative, up to pointwise-small errors. We do the computation
before localization and then transfer cancellation to torus segments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Pitch

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Corr Micro Ultra Render Stat.High Render.High
open Cyl hiding shift
open Filter Set Matrix MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Micro.FastC
sb_fix_matrix
open scoped Render.ModuleShortcut

open Stat.Chart Render.High.Chart Render.Gravity

section
open scoped Ultra.Grow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [Freq]

local notation "N" => Freq.N
local notation "I" => Ioc (0:ℝ) 1

/-! ## Cancellation along a segment -/

/-- Bounded, with cancellation. Allowing pointwise-tiny errors
whatever their regularity simplifies the bookkeeping. -/
structure Smudge (f : Hy (ℝ → E)) : Prop where
  bound {t : Hy ℝ} : Ev (t ∈ I) → ‖f t‖ ≲ₛ 1
  cancel : ∃ g : Hy (ℝ → E), Ev (IntegrableOn g I) ∧
    ‖∫ t in I, g t‖ ≺ₛ 1 ∧ ∀ t : Hy ℝ, Ev (t ∈ I) → ‖f t - g t‖ ≺ₛ 1

namespace Smudge

variable {f g : Hy (ℝ → E)} (hf : Smudge f)

theorem tiny (h : ∀ t : Hy ℝ, Ev (t ∈ I) → ‖f t‖ ≺ₛ 1) : Smudge f := by
  refine ⟨fun ht => by ugrow [h _ ht],0,.of_forall (integrable_zero ..),?_,?_⟩
  · simp only [Pi.zero_apply,integral_zero,norm_zero]
    ugrow []
  · simpa using h

include hf

theorem edit (h : ∀ t : Hy ℝ, Ev (t ∈ I) → ‖g t - f t‖ ≺ₛ 1) :
    Smudge g := by
  obtain ⟨a,ha,ca,da⟩ := hf.cancel
  refine ⟨fun {t} ht => ?_,a,ha,ca,fun t ht => ?_⟩
  · ugrow [h t ht,hf.bound ht,Ev.of_forall (norm_le_norm_sub_add (g t) (f t))]
  · ugrow [h t ht,da t ht,Ev.of_forall (norm_sub_le_norm_sub_add_norm_sub (g t) (f t) (a t))]

theorem add (hg : Smudge g) : Smudge (fun t => f t + g t) := by
  obtain ⟨a,ha,ca,da⟩ := hf.cancel
  obtain ⟨b,hb,cb,db⟩ := hg.cancel
  refine ⟨fun {t} ht => by ugrow [hf.bound ht,hg.bound ht,Ev.of_forall (norm_add_le (f t) (g t))],fun t => a t + b t,
    (ha.and hb).mono fun h => h.1.add h.2,?_,fun t ht => ?_⟩
  · ugrow [ca,cb,(ha.and hb).mono fun h => (integral_add h.1 h.2) ▸ norm_add_le (∫ t in I, a t) (∫ t in I, b t)]
  · have he : Ev (‖f t + g t - (a t + b t)‖ ≤ ‖f t - a t‖ + ‖g t - b t‖) :=
      .of_forall (by intro; rw [add_sub_add_comm]; exact norm_add_le ..)
    ugrow [da t ht,db t ht,he]

theorem congr (h : ∀ t : Hy ℝ, Ev (t ∈ I) → Ev (g t = f t)) : Smudge g :=
  hf.edit fun t ht => by ugrow [(h t ht).mono fun e => show ‖g t - f t‖ = 0 by simp [e]]

theorem map [CompleteSpace E] [CompleteSpace F]
    (L : Hy (E →L[ℝ] F)) (hL : ‖L‖ ≲ₛ 1) :
    Smudge (fun t => L (f t)) := by
  obtain ⟨a,ha,ca,da⟩ := hf.cancel
  refine ⟨fun {t} ht => ?_,fun t => L (a t),ha.mono fun h => L.integrable_comp h,?_,fun t ht => ?_⟩
  · ugrow [hL,hf.bound ht,Ev.of_forall (L.le_opNorm (f t))]
  · ugrow [hL,ca,ha.mono fun h => (L.integral_comp_comm h) ▸ L.le_opNorm (∫ t in I, a t)]
  · simp only [← map_sub]
    ugrow [hL,da t ht,Ev.of_forall (L.le_opNorm (f t-a t))]

theorem smul [CompleteSpace E] {r : Hy ℝ} (hr : r ≲ₛ 1) :
    Smudge (fun t => r • f t) :=
  hf.map (r • .id ℝ E) (by simp only [norm_smul]; ugrow [hr])

theorem integral_small :
    ‖∫ t in I, f t‖ ≺ₛ 1 := by
  obtain ⟨a,ha,ca,da⟩ := hf.cancel
  suffices Ev (∃ t ∈ I, ‖∫ t in I, f t‖ ≤ ‖∫ t in I, a t‖ + 2 * ‖f t - a t‖) by
    obtain ⟨t,h⟩ := ev_exists.mp this
    ugrow [ca,da t (h.mono And.left),h.mono And.right]
  filter_upwards [ha] with _ ha
  by_cases h : IntegrableOn f I
  · by_contra! bad
    let c := ‖∫ t in I, f t‖ - ‖∫ t in I, a t‖
    have b (t) (ht : t ∈ I) : ‖f t - a t‖ ≤ c/2 := by
      dsimp [c]; linarith only [bad t ht]
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (by simp) b
    rw [integral_sub h ha] at hb
    norm_num at hb
    dsimp [c] at hb
    linarith only [hb,bad 1 ⟨zero_lt_one,le_rfl⟩,norm_nonneg (f 1-a 1),
      norm_le_norm_sub_add (∫ t in I, f t) (∫ t in I, a t)]
  · refine ⟨1,⟨zero_lt_one,le_rfl⟩,?_⟩
    rw [integral_undef h,norm_zero]
    positivity

end Smudge

/-! ## Physical silence -/

def walk (x v : V 4) (t : ℝ) := x + (t * rad x) • v

def SmallWalk (v : Hy (V 4)) : Prop :=
  ∃ ζ : ℝ, 0 < ζ ∧ ζ < gap ∧ ‖v‖ ≐ₛ N ^ (-1 + ζ)

def Quiet (f : Hy (V 4 → E)) : Prop :=
  ∀ ⦃x v : Hy (V 4)⦄, Ev (x ≠ 0) → SmallWalk v → Smudge (fun t => f (walk x v t))

variable {x v : Hy (V 4)}

theorem SmallWalk.tiny (h : SmallWalk v) : ‖v‖ ≺ₛ 1 := by
  obtain ⟨ζ,-,hz,h⟩ := h
  have : ζ < 1 := hz.trans (by norm_num [gap])
  dgrow [h,freq_large (sub_pos.mpr this),freq_hints]

theorem tick {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 1)) : t ≲ₛ 1 :=
  .of_le (ht.mono And.left) (ht.mono And.right)

theorem radial (x : Hy (V 4)) : rad x ≐ₛ ‖x‖ := by
  have b : Ev (rad x ≤ 2 * ‖x‖) := .of_forall (by
    intro
    convert rad_le x
    norm_num
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)])
  ugrow [b,Ev.of_forall (norm_le_rad x)]

theorem SmallWalk.out (h : SmallWalk v) (hx : Ev (x ≠ 0))
    {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 1)) : Ev (walk x v t ≠ 0) := by
  have a : ‖walk x v t - x‖ ≺ₛ ‖x‖ := by
    simp only [walk,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    ugrow [h.tiny,tick ht,radial x,rad_ne hx]
  exact a.strict.lt.mono fun he e => by simp [e] at he

theorem SmallWalk.off (h : SmallWalk v) (hx : Ev (x ≠ 0))
    {t : Hy ℝ} (ht : Ev (t ∈ I)) : Ev (walk x v t ≠ 0) :=
  h.out hx (ht.mono fun ht => Ioc_subset_Icc_self ht)

variable {f g : Hy (V 4 → E)}

theorem Quiet.tiny (h : ∀ {y : Hy (V 4)}, Ev (y ≠ 0) → ‖f y‖ ≺ₛ 1) : Quiet f :=
  fun _ _ hx hv => .tiny fun _ ht => h (hv.off hx ht)

theorem Quiet.add (hf : Quiet f) (hg : Quiet g) : Quiet (f+g) :=
  fun _ _ hx hv => (hf hx hv).add (hg hx hv)

theorem Quiet.edit (hf : Quiet f)
    (h : ∀ {y : Hy (V 4)}, Ev (y ≠ 0) → ‖g y - f y‖ ≺ₛ 1) : Quiet g :=
  fun _ _ hx hv => (hf hx hv).edit fun _ ht => h (hv.off hx ht)

theorem Quiet.congr (hf : Quiet f) (h : Ev (f = g)) : Quiet g :=
  fun _ _ hx hv => (hf hx hv).congr fun _ _ => h.mono fun e => congrFun e.symm _

theorem drift {φ : Hy (E → F)} {x y : Hy E} (h : ‖y - x‖ ≺ₛ 1)
    (hφ : ∀ z : Hy E, ‖z - x‖ ≺ₛ 1 → JetAt subpow 1 1 φ z) :
    ‖φ y - φ x‖ ≺ₛ 1 := by
  ugrow [lip_of_halo_jet hφ h,h]

theorem near_rad (hx : 1 ≲ₛ rad x) {y : Hy (V 4)} (hy : ‖y - x‖ ≺ₛ 1) :
    1 ≲ₛ rad y := by
  ugrow [hx,hy,radial x,radial y,
    Ev.of_forall (norm_le_norm_sub_add x y),Ev.of_forall (norm_sub_rev y x)]

theorem slow (hf : CNice subpow 1 1 f) (hx : Ev (x ≠ 0)) (hv : SmallWalk v)
    {t : Hy ℝ} (ht : Ev (t ∈ I)) :
    ‖f (walk x v t) - f x‖ ≺ₛ 1 := by
  have ht' := tick (ht.mono fun h => Ioc_subset_Icc_self h)
  have hd : ‖dir x + t • v - dir x‖ ≺ₛ 1 := by
    simp only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    ugrow [ht',hv.tiny]
  have h := hf.rescale (hx.mono fun hx => (norm_pos_iff.mpr hx).trans_le (norm_le_rad _))
  have hm : 1 ≲ₛ rad (dir x) := by ugrow [hx.mono rad_dir]
  simpa only [walk,smul_add,rad_smul_dir,smul_smul,mul_comm] using
    drift hd (fun _ hz => NiceAt.one_iff.mp
      (h.std_region (.of_forall one_ne_zero) (near_rad hm hz)) 1)

theorem Quiet.apply [CompleteSpace E] [CompleteSpace F]
    (hf : Quiet f) {L : Hy (V 4 → E →L[ℝ] F)} (hL : CNice subpow 1 1 L) :
    Quiet (fun x => L x (f x)) := by
  intro x v hx hv
  refine ((hf hx hv).map (L x) (hL.val x)).edit fun t ht => ?_
  simp only [← _root_.sub_apply]
  ugrow [slow hL hx hv ht,(hf hx hv).bound ht,
    Ev.of_forall ((L (walk x v t) - L x).le_opNorm (f (walk x v t)))]

theorem Quiet.pi [CompleteSpace E] {f : Hy (V 4 → Fin 4 → E)}
    (h : ∀ i : Fin 4, Quiet (fun x => f x i)) : Quiet f := by
  let s := ContinuousLinearMap.single ℝ (fun _ : Fin 4 => E)
  have k (i) : Quiet (fun x => s i (f x i)) :=
    fun _ _ hx hv => (h i hx hv).map _ (.const _)
  refine Quiet.congr (Quiet.add (Quiet.add (Quiet.add (k 0) (k 1)) (k 2)) (k 3)) (.of_forall ?_)
  intro
  funext x
  simp only [Pi.add_apply, s]
  exact (Fin.sum_univ_four (fun i => Pi.single i (f x i))).symm.trans (by ext; simp [Finset.sum_apply,Pi.single_apply])

/-! ## Localization -/

section

variable {m : Hy (V 4 → ℝ)} (hm : Veil m)

omit [Freq] in
theorem center {m : V 4 → ℝ} (hm : Mask m) (j : ℤ) (f : V 4 → E)
    (x v : V 4) (hv : ‖v‖ < 1/4) :
    wrapFun m (x + v) = m (wrap x + v) ∧
    look j m f (x + v) = wrapFun m (x + v) • f (dy j (wrap x + v)) := by
  obtain ⟨k,hk⟩ := exists_wrap_grid x
  have hw : wrap (wrap x + v) = wrap (x + v) := by rw [← hk,add_right_comm,wrap_grid]
  have hv' : ‖wrap x + v‖ < 3/4 :=
    (norm_add_le ..).trans_lt (by linarith [norm_wrap x])
  have h : wrapFun m (x + v) = m (wrap x + v) := by
    rw [wrapFun,← hw]; exact hm.short.wrap_eq hv'
  refine ⟨h,?_⟩
  rw [h,look_apply,← hw]
  exact (hm.short.smul_left (fun y => f (dy j y))).wrap_eq hv'

theorem SmallWalk.tick (hv : SmallWalk v) {t : Hy ℝ} (ht : Ev (t ∈ I)) :
    ‖t • v‖ ≺ₛ 1 := by
  simp only [norm_smul,Real.norm_eq_abs]
  ugrow [Pitch.tick (ht.mono fun h => Ioc_subset_Icc_self h),hv.tiny]

theorem SmallWalk.step (hv : SmallWalk v) {t : Hy ℝ} (ht : Ev (t ∈ I)) :
    Ev (‖t • v‖ < 1/4) := by
  have h : ‖t • v‖ ≺ₛ (1/4) := by ugrow [hv.tick ht]
  simpa using h.strict.lt

theorem Quiet.scale (hf : Quiet f) (hx : rad x ≐ₛ 1) (hv : SmallWalk v) (j : Hy ℤ) :
    Smudge (fun t => f (dy j (x + t • v))) := by
  have hx' := Pay.ne_of_rad hx.2
  have h : Ev (dy j x ≠ 0) := hx'.mono fun h => smul_ne_zero (by positivity) h
  have v' : SmallWalk ((rad x)⁻¹ • v) := by
    obtain ⟨ζ,hp,hz,h⟩ := hv
    refine ⟨ζ,hp,hz,?_⟩
    simp only [norm_smul,Real.norm_eq_abs]
    ugrow [hx,h]
  refine (hf h v').congr fun t _ => (rad_ne hx').mono fun hx => ?_
  simp only [dy,smul_add,walk,rad_smul,smul_smul,abs_of_pos (zpow_pos (by norm_num : (0:ℝ)<2) _)]
  congr 3
  field_simp

include hm
variable [Later]

theorem away (h : Ev (m x ≠ 0)) : 1 ≲ₛ rad x := by
  obtain ⟨c,hc,hc'⟩ := hm.cost (fun m c => ∀ x, m x ≠ 0 → 1 ≤ c * ‖x‖) (by
    intro m hm
    obtain ⟨k,hk,hz,h⟩ := hm.annular
    obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp (hk.isClosed.isOpen_compl.mem_nhds hz)
    exact ⟨ε⁻¹,fun x hx => by
      rw [le_inv_mul_iff₀ hε,mul_one]
      exact le_of_not_gt fun he => hh (Metric.mem_ball.mpr (by simpa using he)) (h hx)⟩)
  ugrow [hc,(hc'.and h).mono fun h => h.1 x h.2,radial x]

theorem Quiet.look_smudge [CompleteSpace E] (hf : Quiet f)
    (j : Hy ℤ) (x : Hy (V 4)) (hv : SmallWalk v) :
    Smudge (fun t => look j m f (x + t • v)) := by
  by_cases hx : 1 ≲ₛ rad (wrap x)
  · have hx' : rad (wrap x) ≐ₛ 1 := by
      ugrow [hx,radial (wrap x),Ev.of_forall (norm_wrap x)]
    have h := hf.scale hx' hv j
    have jets (y : Hy (V 4)) : JetAt subpow 1 1 (wrapFun m) y := by
      simpa using (JetAt.zoom_iff (.of_forall le_rfl)).mp ((hm.shade 1).jet y) 1 le_rfl
    have hc : wrapFun m x ≲ₛ 1 := by ugrow [(jets x).val]
    refine (h.smul hc).edit fun t ht => ?_
    have hd : ‖x + t • v - x‖ ≺ₛ 1 := by
      simp only [add_sub_cancel_left]
      exact hv.tick ht
    have he : Ev (‖look j m f (x + t • v) -
        wrapFun m x • f (dy j (wrap x + t • v))‖ =
        ‖wrapFun m (x + t • v) - wrapFun m x‖ * ‖f (dy j (wrap x + t • v))‖) := by
      filter_upwards [hm.mask,hv.step ht] with _ hm hv
      rw [(center hm _ _ _ _ hv).2,← sub_smul,norm_smul]
    ugrow [he,h.bound ht,drift hd (fun y _ => jets y)]
  · refine .tiny fun t ht => ?_
    have hz : Ev (m (wrap x + t • v) = 0) := by
      by_contra hn
      apply hx
      refine near_rad (away hm (ev_not.mpr hn)) ?_
      simp only [sub_add_cancel_left,norm_neg]
      exact hv.tick ht
    have he : Ev (‖look j m f (x + t • v)‖ = 0) := by
      filter_upwards [hz,hm.mask,hv.step ht] with _ h hm hv
      obtain ⟨a,b⟩ := center hm j f x _ hv
      rw [b,a,h,zero_smul,norm_zero]
    ugrow [he]

theorem Quiet.look_mute [CompleteSpace E] (hf : Quiet f) (j : Hy ℤ) :
    LineMute (look j m f) :=
  fun ζ h h' x _ hv => (hf.look_smudge hm j x ⟨ζ,h,h',hv⟩).integral_small

end

structure Hush (f : Hy (V 4 → E)) : Prop where
  cd : Ev (IsCd 1 f)
  val {x : Hy (V 4)} : Ev (x ≠ 0) → ‖f x‖ ≺ₛ 1
  quiet (i : Fin 4) : Quiet (rpd i f)

structure Soft (f : Hy (V 4 → E)) : Prop extends Hush f where
  grad {x : Hy (V 4)} : Ev (x ≠ 0) → ∀ i, ‖rpd i f x‖ ≲ₛ 1

namespace Hush

theorem mute [Later] [CompleteSpace E] {m : Hy (V 4 → ℝ)} (hf : Hush f)
    (hm : Veil m) (j : Hy ℤ) (i : Fin 4) :
    LineMute (pd i (look j m f)) := by
  intro ζ hz hz' x v hv
  have hv' : SmallWalk v := ⟨ζ,hz,hz',hv⟩
  have q : Quiet f := .tiny hf.val
  have hv₁ : Veil (pd i m) := ⟨hm.old.map (pd i),hm.mask.mono fun h => h.pd i⟩
  have hv₂ : Veil (m/rad) := ⟨hm.old.map (· / rad),hm.mask.mono Mask.div_rad⟩
  apply Smudge.integral_small
  exact ((q.look_smudge hv₁ j x hv').add ((hf.quiet i).look_smudge hv₂ j x hv')).congr
    fun _ _ => (hm.mask.and hf.cd).mono fun h => congrFun (pd_look i h.1 h.2 j) _

end Hush

namespace Soft

theorem add (hf : Soft f) (hg : Soft g) : Soft (f+g) where
  cd := (hf.cd.and hg.cd).mono fun h => h.1.add h.2
  val {x} hx := by
    simp only [Pi.add_apply]
    ugrow [hf.val hx,hg.val hx,Ev.of_forall (norm_add_le (f x) (g x))]
  quiet i := ((hf.quiet i).add (hg.quiet i)).congr
    ((hf.cd.and hg.cd).mono fun h => (rpd_add i h.1 h.2).symm)
  grad {x} hx i := by
    have he : Ev (‖rpd i (f+g) x‖ ≤ ‖rpd i f x‖ + ‖rpd i g x‖) :=
      (hf.cd.and hg.cd).mono fun h => by rw [rpd_add i h.1 h.2]; exact norm_add_le ..
    ugrow [he,hf.grad hx i,hg.grad hx i]

theorem hard {u : Hy Tensor} (h : CNice subpow N N⁻¹ u) (hq : LineFade u) :
    Soft u := by
  have c : Ev (IsCd 1 u) := by simpa using h.cd (Freq.huge.pos.mono fun h => h.ne') 1
  have b (i) (x : Hy (V 4)) : ‖rpd i u x‖ ≲ₛ 1 := by
    ugrow [(h.rpd (by ugrow [n1]) i).val x]
  refine ⟨⟨c,fun {x} _ => by ugrow [h.val x,freq_large zero_lt_one,n1],?_⟩,
    fun _ i => b i _⟩
  intro i x v hx hv
  have he : Ev (∀ t ∈ Icc (0:ℝ) 1, walk x v t ≠ 0) :=
    ev_forall.mpr fun _ => ev_imp.mpr (hv.out hx)
  obtain ⟨ζ,hζ,hζ',hv⟩ := hv
  refine ⟨fun _ => b i _,fun t => rpd i u (walk x v t),?_,hq ζ hζ hζ' i x v hx hv,?_⟩
  · filter_upwards [c,he] with _ c he
    have cg : ContinuousOn (fun t => rpd i u (walk x v t)) (Icc 0 1) :=
      fun t ht => (((c.rpd i (l := 0) (by simp)).continuousAt (he t ht)).comp
        (show ContinuousAt (walk x v) t from by unfold walk; fun_prop)).continuousWithinAt
    exact cg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · intro t _
    simp only [sub_self,norm_zero]
    ugrow []

theorem cushion {t : Tune} {i : ℕ} {u : Hy Tensor} (ht : t.Good) (h : Cushioned t i u 1) :
    Soft u := by
  have hu : u ≲g[subpow, scC N 1] (N ^ (-1-t.δ/2) * 1) := by
    obtain ⟨v,hv,h,-⟩ := h
    have a : v ≲g[subpow, scC N 1] (N ^ (-1-t.δ/2) * 1) :=
      hv.map (.of_forall fun _ => scC_mono (by omega))
    simpa only [sub_add_cancel] using scC_evValid.add
      (h.map (.of_forall fun _ => scC_mono (by unfold midLevel; omega))) a
  obtain ⟨r,hr,cost⟩ := scC_at Freq.huge.pos hu (.of_forall le_rfl)
  have h : Ev (CdBall 1 u r) := hr
  have rr : r ≺ₛ 1 := by dgrow [cost,ht.powers]
  have hi (i) (x : Hy (V 4)) : ‖rpd i u x‖ ≺ₛ 1 := by
    obtain ⟨c,-,hc⟩ := exists_cd_rpd_bound (n := 4) (E := EAlg.Ten ℝ) 0
    ugrow [rr,h.mono fun h => (hc i _ _ h).eval x]
  exact ⟨⟨by simpa using h.mono fun h => h.1,
    fun {x} _ => by ugrow [rr,h.mono fun h => h.eval x],
    fun i => Quiet.tiny fun _ => hi i _⟩,
    fun {x} _ i => by ugrow [hi i x]⟩

end Soft

/-! ## Postcomposition and linearization along segments -/

namespace Overlay

open EAlg

variable [Later]
variable {d : Hy Core} {u : Hy Tensor} (hd : Background d) (hu : Soft u)

def Silky (φ : Ten ℝ → E) := ∀ y, Sliced (mat y) → ContDiffAt ℝ ∞ φ y

include hd

theorem coat {φ : Ten ℝ → E} (hφ : Silky φ) :
    CNice subpow 1 1 (puncture (fun x => φ (d.g x))) := by
  refine CNice.puncture fun x hx =>
    (NiceAt.one_iff.mpr (((hd.metric hx).allJetAt hφ).mono_budget sharp_le)).comp
      (.of_forall one_ne_zero) ?_
  simp only [inv_one]
  exact (hd.g.mono_budget sharp_le).niceAt hx

omit [Freq] [Later] in
theorem one : Ev (IsCd 1 d.g) := by
  simpa using hd.g.cd (.of_forall one_ne_zero) 1

include hu

theorem slices (hx : Ev (x ≠ 0)) :
    Ev (Sliced (mat (d.g x)) ∧ Sliced (mat ((d.g + u) x))) :=
  have h := hd.metric hx
  (h.mem Wave.open_metric).and
    ((h.perturb_norm (by simp only [Pi.add_apply,add_sub_cancel_left]; ugrow [hu.val hx,sharp_le])).mem Wave.open_metric)

theorem chips {φ : Ten ℝ → E} (hφ : Silky φ) (hx : Ev (x ≠ 0)) :
    ‖φ ((d.g + u) x) - φ (d.g x)‖ ≺ₛ 1 := by
  refine drift (by simpa using hu.val hx) fun z hz => ?_
  exact ((((hd.metric hx).perturb_norm (by ugrow [hz,sharp_le])).allJetAt hφ).mono_budget sharp_le) 1

/-- Difference of linear terms with a smooth metric-dependent coefficient. -/
theorem wash [CompleteSpace E] [CompleteSpace F] {φ : Ten ℝ → E →L[ℝ] F}
    (hφ : Silky φ)
    {p q : Hy (V 4 → E)} (h : Quiet (p-q))
    (hp : ∀ {x : Hy (V 4)}, Ev (x ≠ 0) → ‖p x‖ ≲ₛ 1)
    {f : Hy (V 4 → F)}
    (he : ∀ {x : Hy (V 4)}, Ev (x ≠ 0) →
      Ev (f x = φ ((d.g + u) x) (p x) - φ (d.g x) (q x))) : Quiet f := by
  refine (h.apply (coat hd hφ)).edit fun {x} hx => ?_
  have e : Ev (‖f x - puncture (fun y => φ (d.g y)) x ((p-q) x)‖ ≤
      ‖φ ((d.g + u) x) - φ (d.g x)‖ * ‖p x‖) := by
    filter_upwards [hx,he hx] with _ hx he
    rw [he,puncture_eq _ hx,Pi.sub_apply,map_sub,sub_sub_sub_cancel_right,← _root_.sub_apply]
    exact ContinuousLinearMap.le_opNorm ..
  ugrow [e,chips hd hu hφ hx,hp hx]

omit [Later] in
theorem delta (i : Fin 4) : Quiet (rpd i (d.g+u) - rpd i d.g) :=
  (hu.quiet i).congr (((one hd).and hu.cd).mono fun h => by
    rw [rpd_add i h.1 h.2,add_sub_cancel_left])

theorem slope (i : Fin 4) (hx : Ev (x ≠ 0)) : ‖rpd i (d.g+u) x‖ ≲ₛ 1 := by
  have h := (((hd.g.mono_budget sharp_le).rpd (.refl _) i).val x)
  have e : Ev (‖rpd i (d.g+u) x‖ ≤ ‖rpd i d.g x‖ + ‖rpd i u x‖) :=
    ((one hd).and hu.cd).mono fun h => by rw [rpd_add i h.1 h.2]; exact norm_add_le ..
  ugrow [e,h,hu.grad hx i]

theorem post [CompleteSpace E] {φ : Ten ℝ → E} (hφ : Silky φ) :
    Hush (puncture (fun x => φ ((d.g+u) x) - φ (d.g x))) := by
  have hφ₁ y hy := (hφ y hy).of_le (show 1 ≤ ∞ from by simp)
  have hs : Ev (∀ x, x ≠ 0 → Sliced (mat (d.g x)) ∧ Sliced (mat ((d.g + u) x))) :=
    ev_forall.mpr fun _ => ev_imp.mpr (slices hd hu)
  constructor
  · filter_upwards [hs,one hd,hu.cd] with _ hs c cu
    refine ⟨puncture_at_zero _,fun {x} hx => ?_⟩
    exact (((hφ₁ _ (hs x hx).2).comp x ((c.add cu).contDiffAt hx)).sub
      ((hφ₁ _ (hs x hx).1).comp x (c.contDiffAt hx))).congr_of_eventuallyEq (puncture_ev _ hx)
  · intro x hx
    have e : Ev (‖puncture (fun x => φ ((d.g+u) x) - φ (d.g x)) x‖ =
        ‖φ ((d.g+u) x) - φ (d.g x)‖) := hx.mono fun hx => by rw [puncture_eq _ hx]
    ugrow [e,chips hd hu hφ hx]
  · intro i
    have h : Silky (fderiv ℝ φ) := fun y hy => (hφ y hy).fderiv_right (by simp)
    refine wash hd hu h (delta hd hu i) (slope hd hu i) fun {x} hx => ?_
    filter_upwards [hx,hs,one hd,hu.cd] with _ hx hs c cu
    have hp := ((hφ₁ _ (hs x hx).2).differentiableAt one_ne_zero).hasFDerivAt.comp x
      ((c.add cu).differentiableAt hx one_ne_zero).hasFDerivAt
    have hq := ((hφ₁ _ (hs x hx).1).differentiableAt one_ne_zero).hasFDerivAt.comp x
      (c.differentiableAt hx one_ne_zero).hasFDerivAt
    have h := (hp.sub hq).congr_of_eventuallyEq
      (puncture_ev (fun x => φ ((d.g+u) x) - φ (d.g x)) hx)
    simp only [rpd,pd,h.fderiv,_root_.sub_apply,ContinuousLinearMap.comp_apply,map_smul,smul_sub]

theorem first [API] (i : Fin 4) :
    Quiet (puncture (fun x => einB (rj1 (d.g+u) x) i - einB (rj1 d.g x) i)) := by
  have de : Quiet (tailGrad (d.g+u) - tailGrad d.g) := Quiet.pi (delta hd hu)
  refine wash hd hu (nib_cd i) de (fun {x} hx => ?_) fun {x} hx => ?_
  · have e : Ev (‖tailGrad (d.g+u) x‖ ≤ ∑ k, ‖rpd k (d.g+u) x‖) := .of_forall (by
      intro
      exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k =>
        Finset.single_le_sum (f := fun k => ‖rpd k (d.g+u) x‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ k))
    simp only [Fin.sum_univ_four] at e
    ugrow [e,slope hd hu 0 hx,slope hd hu 1 hx,slope hd hu 2 hx,slope hd hu 3 hx]
  · filter_upwards [hx,slices hd hu hx] with _ hx h
    rw [puncture_eq _ hx,nib_eq i h.2,nib_eq i h.1]
    rfl

end Overlay

/-! ## Final ink laws -/

variable [Later] {C : Hy Calendar} {t : Tune} {i : ℕ} {a b : Hy Act} {r : Hy ℝ}
    {c : Hy Config} (hc : Std 2 c) (hcal : Calendar.Good C) (ht : t.Good)

open EAlg

namespace Stage

variable (hs : Stage C t i a)
include hs hcal

theorem fast : Tint a.fast := (set_tint (hcal.bg hs.mem)).perturb hs.ansatz.hard

end Stage

variable [DilationAPI]

include ht in
theorem both {u x : Hy Tensor} (hu : Cushioned t i u r) (hx : CNice subpow N (N⁻¹*r) x) :
    Dyed i (N⁻¹*r) (u+x) :=
  ((Dyed.soft hu).mono (by dgrow [ht.powers])).add (.nice hx)

omit [DilationAPI] in
theorem self (u : Hy Tensor) : Dyed i r (u-u) := by
  simp only [sub_self]
  exact .nice .null

include ht in
theorem Stage.dye (hs : Stage C t i a) : Dyed i N⁻¹ (a.full-a.d.g) := by
  simp only [Act.full,add_sub_cancel_left,Act.h]
  simpa only [mul_one] using both ht hs.ansatz.soft (by simpa using hs.ansatz.hard)

variable [Gravity.API] [TorBoxAPI]
include hc hcal ht

theorem Stage.bill (hs : Stage C t i a) (j : Hy ℤ) :
    Bill i 1 (a.ink c j) := by
  have hd := hcal.bg hs.mem
  simp only [Act.pieces]
  exact jump_bill hc hd j (hs.fast hcal) (set_tint hd)
    (by simpa only [Act.fast,add_sub_cancel_left,mul_one] using hs.ansatz.hard)
    (.refl _) (hs.dye ht) (self _) (by simpa only [mul_one] using hs.dye ht)

theorem Step.bill (h : Step C t i a b r) (hs : Stage C t i a) (hs' : Stage C t i b)
    (j : Hy ℤ) :
    Bill i r (a.ink c j - b.ink c j) := by
  have hr : r ≲ₛ 1 := subpow.of_bound h.size
  have hd := hcal.bg hs.mem
  have hd' := hcal.bg hs'.mem
  have e := (h.metric hcal).mono_freq (q := N) (.of_forall one_ne_zero) (by ugrow [n1])
  have pa : Dyed i (N⁻¹*r) (a.d.g - b.d.g) := .nice e
  have pb : Dyed i N⁻¹ (b.d.g - a.d.g) := by
    simpa only [neg_sub] using pa.neg.mono (s := N⁻¹) (by ugrow [hr])
  simp only [Act.pieces_sub]
  refine Bill.sub ?_ (jump_bill hc hd j (set_tint hd) (set_tint hd') e hr (self _) pb pa)
  refine jump_bill hc hd j (hs.fast hcal) (hs'.fast hcal) ?_ hr (hs.dye ht) ?_ ?_
  · unfold Act.fast
    simpa only [← add_sub_add_comm] using e.add h.hard
  · simpa only [sub_add_sub_cancel] using (hs'.dye ht).add pb
  · unfold Act.full Act.h
    simpa only [← add_sub_add_comm] using pa.add (both ht h.soft h.hard)

public theorem pitch : InkLaw C t c where
  pieces hs j := by
    have hd := hcal.bg hs.mem
    obtain ⟨cost,motif⟩ := (hs.bill hc hcal ht j).paid hs.size
    have hx := Soft.hard hs.ansatz.hard hs.ansatz.fade
    have hu := (Soft.cushion ht hs.ansatz.soft).add hx
    refine ⟨suitable hd j,⟨.of_forall (Act.compatible _ _ _),cost,?_,?_,?_⟩,motif,nominal hc hd j⟩
    · exact fun k l => (Overlay.post hd hu (φ := fun g => einA g k l)
        (fun _ h => einA_cd contDiffAt_id h.toLorentz.det_ne k l)).mute (veil_coat hc) j
    · exact fun k => (Overlay.first hd hx k).look_mute (veil_rad hc) j
    · exact hu.mute (veil_coat hc) j
  lip hs hs' h j := by
    have hd := hcal.bg hs.mem
    have hd' := hcal.bg hs'.mem
    obtain ⟨cost,motif⟩ := (h.bill hc hcal ht hs hs' j).paid hs.size
    refine ⟨?_,?_,cost,motif,h.nominal hc hcal hd hd' j⟩
    · exact (shift_nice (h.metric hcal) j).congr (.of_forall (map_sub ..))
    · exact (shift_nice (h.block hcal) j).congr (.of_forall (map_sub ..))

end

public theorem proposalAPI [DilationAPI] [TorBoxAPI] [Gravity.API]
    [QTAPI] [ParaAPI] [TraceAPI] [StatAPI] [CheckAPI] :
    ProposalAPI where
  make hc ht := propose hc ht (fun _ h => pitch h hc.toGood ht)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Pitch.proposalAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Pitch
