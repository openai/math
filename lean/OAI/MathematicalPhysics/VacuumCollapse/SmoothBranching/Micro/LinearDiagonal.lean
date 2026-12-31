module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearFProp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Linear evolutions: diagonal energy criterion

A V.A5-type criterion for linear well-posedness: complex arrays, diagonal
weighted square norm, energy inequality on finite tests. We work with a triple
of weights `hi`, `lo`, `ll`. Generator is of order one between successive
levels. Energy inequality at `hi` gives existence by Galerkin (compactness
to `lo` and order from `lo` suffice to pass to the limit); energy at `lo`
gives uniqueness at `hi` by differentiating the energy one level down.
We also allow a time-dependent change of frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

public section

noncomputable section

open Filter Set Topology

variable {I J : Type} {S T : Set ℝ} {a b t r C K : ℝ}

@[expose] section

/-- Upper bound for the Hermitian part at `w`, tested on finite arrays. -/
def EnergyLE (w : Wt I) (A : Op I I) (C : ℝ) : Prop :=
  ∀ x, FinSupp x → (wpair w x (A x)).re ≤ C * (wpair w x x).re

structure DiagCriterion (T : Set ℝ) (hi lo ll : Wt I)
    (G : ℝ → Op I I) (C : ℝ) : Prop where
  compact : CompactWt hi lo
  high : MapsOn T hi lo G
  low : MapsOn T lo ll G
  cont : EntryContinuousOn T G
  nonneg : 0 ≤ C
  energy (t : ℝ) : t ∈ T → EnergyLE hi (G t) C
  below : ∃ K, ∀ t ∈ T, EnergyLE lo (G t) K

/-- Generator in a frame (`D` change to frame, `E` inverse). -/
def frameGen (G : Op I I) (D D' : Op I J) (E : Op J I) : Op J J :=
  (D' + D ∘ₗ G) ∘ₗ E

structure IsFrame (T : Set ℝ) (D D' : ℝ → Op I J) (E : ℝ → Op J I) : Prop where
  deriv : EntryDerivOn T D D'
  cont : EntryContinuousOn T D'
  left (t : ℝ) : t ∈ T → ∀ x, E t (D t x) = x
  right (t : ℝ) : t ∈ T → ∀ x, D t (E t x) = x

structure FrameLevel (T : Set ℝ) (w : Wt I) (v : Wt J)
    (G : ℝ → Op I I) (D D' : ℝ → Op I J) (E : ℝ → Op J I) (K C : ℝ) : Prop where
  change : BdOn T w v D K
  rate : BdOn T w v D' K
  inv : BdOn T v w E K
  energy (t : ℝ) : t ∈ T → EnergyLE v (frameGen (G t) (D t) (D' t) (E t)) C

end

variable {w : Wt I} {x : Arr I} {A : Op I I}

theorem Fits.energy_eq (hx : Fits w x) :
    (wpair w x x).re = wnorm w x ^ 2 :=
  congrArg Complex.re hx.wpair_self

theorem Fits.energy_nonneg (hx : Fits w x) :
    0 ≤ (wpair w x x).re :=
  hx.energy_eq ▸ sq_nonneg _

/-! ## Energy inequalities -/

namespace EnergyLE

theorem mono (h : EnergyLE w A C) (hle : C ≤ K) :
    EnergyLE w A K :=
  fun _ hx => (h _ hx).trans (mul_le_mul_of_nonneg_right hle (hx.fits w).energy_nonneg)

theorem of_bound (h : Bd w w A C) : EnergyLE w A C := by
  intro x hx
  have hx' := hx.fits w
  rw [hx'.energy_eq, sq, mul_left_comm]
  exact (Complex.re_le_norm _).trans (hx'.self.wpair_le (h.ap hx'.self))

theorem zero : EnergyLE w 0 0 := of_bound .zero

theorem add (h : EnergyLE w A C) {B} (g : EnergyLE w B K) :
    EnergyLE w (A + B) (C + K) := by
  intro x hx
  rw [LinearMap.add_apply, wpair_eq, pair_add_right, Complex.add_re, add_mul]
  rw [← wpair_eq, ← wpair_eq]
  exact add_le_add (h _ hx) (g _ hx)

theorem proj (h : EnergyLE w A C) (hC : 0 ≤ C) (s : Set I) :
    EnergyLE w (projOp s ∘ₗ A ∘ₗ projOp s) C := by
  intro x hx
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← wpair_proj]
  refine (h _ (hx.proj s)).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hx' := hx.fits w
  rw [(hx'.proj s).energy_eq, hx'.energy_eq]
  gcongr
  · exact wnorm_nonneg ..
  · exact (hx'.self.proj s).wnorm_le

theorem extend {u : Wt I} (h : EnergyLE w A C)
    (ha : Maps u w A) (hx : Fits u x) (hx' : Fits w x) :
    (wpair w x (A x)).re ≤ C * (wpair w x x).re := by
  have lim := hx'.tendsto_proj
  have lim' := hx.tendsto_proj.map ha
  obtain ⟨_, hb⟩ := lim.bound hx'
  obtain ⟨_, hb'⟩ := lim'.bound (ha.ap hx)
  exact le_of_tendsto_of_tendsto'
    ((Complex.continuous_re.tendsto _).comp (lim.wpair_weak hx' lim'.tendsto hb'))
    (tendsto_const_nhds.mul ((Complex.continuous_re.tendsto _).comp (lim.wpair_weak hx' lim.tendsto hb)))
    (fun s => h _ (.proj_finset s x))

end EnergyLE

/-! ## Scalar comparison -/

open Real

theorem linear_gronwall {u u' d : ℝ → ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hd : ContinuousOn d (Icc a b))
    (hd0 : ∀ t ∈ Icc a b, 0 ≤ d t)
    (hle : ∀ t ∈ Icc a b, u' t ≤ C * u t + d t) :
    u b ≤ exp (C*(b-a)) * (u a + ∫ t in a..b, d t) := by
  rw [← div_le_iff₀' (exp_pos _), div_eq_inv_mul, ← exp_neg]
  let f t := exp (-(C * (t-a))) * u t
  have eq : f a = u a := by simp [f]
  change f b ≤ _
  rw [← eq, add_comm, ← sub_le_iff_le_add]
  refine sub_le_integral (f' := fun t => exp (-(C*(t-a))) * (u' t-C*u t)) hab ?_ hd ?_
  · intro t ht
    convert! ((((hasDerivWithinAt_id t _).sub_const a).const_mul C).neg.exp.mul
      (hu t ht)) using 1
    simp only [id_eq, Pi.neg_apply]
    ring
  · intro t ht
    have hl : u' t-C*u t ≤ d t := by linarith only [hle t ht]
    refine (mul_le_mul_of_nonneg_left hl (exp_pos _).le).trans ?_
    exact mul_le_of_le_one_left (hd0 t ht) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hC (sub_nonneg.mpr ht.1))))

theorem energy_gronwall {u u' d : ℝ → ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (2 * u' t) (Icc a b) t)
    (hu0 : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hd : ContinuousOn d (Icc a b))
    (hd0 : ∀ t ∈ Icc a b, 0 ≤ d t)
    (hle : ∀ t ∈ Icc a b, u' t ≤ C * u t + √(u t) * d t) :
    √(u b) ≤ exp (C*(b-a)) * (√(u a) + ∫ t in a..b, d t) := by
  have lim t : Tendsto (fun ε => √(u t + ε)) (𝓝[>] 0) (𝓝 (√(u t))) :=
    Tendsto.sqrt (by
      simpa only [add_zero] using (tendsto_const_nhds (x := u t)).add
        (show Tendsto (fun ε => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds))
  apply le_of_tendsto_of_tendsto (lim b)
    (tendsto_const_nhds.mul ((lim a).add tendsto_const_nhds))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp t ht := add_pos_of_nonneg_of_pos (hu0 t ht) (show 0 < ε from hε)
  refine linear_gronwall (u := fun t => √(u t + ε)) hab hC
    (fun t ht => ((hu t ht).add_const ε).sqrt (hp t ht).ne') hd hd0 ?_
  intro t ht
  apply (div_le_iff₀ (mul_pos zero_lt_two (sqrt_pos_of_pos (hp t ht)))).mpr
  calc
    _ ≤ 2 * (C * u t + √(u t) * d t) :=
      mul_le_mul_of_nonneg_left (hle t ht) zero_le_two
    _ ≤ 2 * (C * (u t + ε) + √(u t + ε) * d t) := by
      have := hd0 t ht
      have heu : u t ≤ u t + ε := le_add_of_nonneg_right (show 0 < ε from hε).le
      gcongr
    _ = (C * √(u t + ε) + d t) * (2 * √(u t + ε)) := by
      nth_rw 1 [← sq_sqrt (hp t ht).le]
      ring

variable {f y z : Traj I} {d : ℝ → ℝ}

theorem Fits.sqrt_energy (hx : Fits w x) :
    √((wpair w x x).re) = wnorm w x := by
  rw [hx.energy_eq, sqrt_sq (wnorm_nonneg ..)]

theorem PathDerivOn.gronwall (hy : PathDerivOn (Icc a b) y z)
    (hz : FitsOn (Icc a b) w z)
    (hab : a ≤ b) (ha : Ball w (y a) r) (hC : 0 ≤ C)
    (hd : ContinuousOn d (Icc a b))
    (hd0 : ∀ t ∈ Icc a b, 0 ≤ d t)
    (hp : ∀ t ∈ Icc a b, (Micro.wpair w (y t) (z t)).re ≤
      C * (Micro.wpair w (y t) (y t)).re + wnorm w (y t) * d t) :
    Ball w (y b) (exp (C*(b-a)) * (r + ∫ t in a..b, d t)) := by
  have hf t (ht : t ∈ Icc a b) : Fits w (y t) := by
    obtain ⟨_, hz'⟩ := hz
    rw [← sub_add_cancel (y t) (y a)]
    exact (hy.mean (convex_Icc ..) hz' (left_mem_Icc.mpr hab) ht).fits.add ha.fits
  have hb := hf b (right_mem_Icc.mpr hab)
  apply hb.ball_iff.mpr
  have h := energy_gronwall hab hC (fun t ht =>
      hy.energy (convex_Icc ..) hz ht (hf t ht))
    (fun t ht => (hf t ht).energy_nonneg) hd hd0
    (fun t ht => by rw [(hf t ht).sqrt_energy]; exact hp t ht)
  rw [hb.sqrt_energy, ha.fits.sqrt_energy] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left ha.wnorm_le _) (exp_pos _).le)

variable {hi lo ll : Wt I} {G : ℝ → Op I I}

theorem TrajSol.energy_est (hy : TrajSol (fixedQ hi) a b (instant G) x f y)
    (hw : FitsOn (Icc a b) lo y) (hf : FitsOn (Icc a b) lo f)
    (hg : MapsOn (Icc a b) hi lo G) (hC : 0 ≤ C)
    (he : ∀ u ∈ Icc a b, EnergyLE lo (G u) C)
    (hx : Ball lo x r) (ht : t ∈ Icc a b)
    (hd : ContinuousOn d (Icc a t))
    (hb : ∀ u ∈ Icc a t, Ball lo (f u) (d u)) :
    Ball lo (y t) (exp (C*(b-a)) * (r + ∫ u in a..t, d u)) := by
  have hy' := wpg_fitsOn hy.mem
  have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  rw [← hy.init] at hx
  refine ((hy.deriv.mono hs).gronwall
    (((hg.ap hy').add hf).restrict hs) ht.1 hx hC hd (fun u hu => (hb u hu).nonneg) ?_).mono ?_
  · intro u hu
    have hl := hw.fits (hs hu)
    rw [Pi.add_apply, wpair_eq, pair_add_right, Complex.add_re, ← wpair_eq, ← wpair_eq]
    exact add_le_add ((he u (hs hu)).extend (hg.maps (hs hu)) (hy'.fits (hs hu)) hl)
      ((Complex.re_le_norm _).trans (hl.self.wpair_le (hb u hu)))
  · refine mul_le_mul_of_nonneg_right ?_ (add_nonneg hx.nonneg
      (intervalIntegral.integral_nonneg ht.1 fun u hu => (hb u hu).nonneg))
    gcongr
    exact ht.2

/-! ## Finite systems -/

theorem PathDerivOn.mem (hy : PathDerivOn (Icc a b) y z)
    (hz : FitsOn (Icc a b) w z) (ha : Fits w (y a)) :
    (wpg (Icc a b) w).mem y := by
  obtain ⟨d, hd0, hd⟩ := hz.pos_bound
  obtain ⟨r, ha⟩ := ha
  refine FitsOn.wpg_mem ⟨d * (b-a) + r, fun t ht => ?_⟩ hy.continuousOn
  have hm := hy.mean (convex_Icc ..) hd (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at hm
  rw [← sub_add_cancel (y t) (y a)]
  exact (hm.mono (mul_le_mul_of_nonneg_left
    (sub_le_sub_right ht.2 _) hd0.le)).add ha

variable {s : Set I}

theorem bound_supported {α : Type*} [TopologicalSpace α] {k : Set α} {v : α → Arr I}
    (hk : IsCompact k) (hv : ContinuousOn v k)
    (hs : s.Finite) (hsupp : ∀ i ∈ k, Supported s (v i)) (w : Wt I) :
    ∃ r, ∀ i ∈ k, Ball w (v i) r := by
  let d i := ∑ j ∈ hs.toFinset, (w j * ‖v i j‖)^2
  have hc : ContinuousOn d k :=
    continuousOn_finsetSum _ fun j _ =>
      (continuousOn_const.mul (continuousOn_pi.mp hv j).norm).pow _
  obtain ⟨r, hr⟩ := hk.bddAbove_image hc.sqrt
  refine ⟨r, fun i hi => Ball.mono (.sqrt_energy (fin_energy ?_ _)) (hr ⟨i, hi, rfl⟩)⟩
  intro j hj
  exact hsupp i hi j (by simpa using hj)

theorem EntryContinuousOn.mapsOn_box {F : ℝ → Op I J} {s' : Set J}
    (h : EntryContinuousOn T F) (hc : IsCompact T)
    (hs : s.Finite) (hs' : s'.Finite)
    (hb : ∀ t ∈ T, Box s s' (F t))
    (w : Wt I) (v : Wt J) :
    MapsOn T w v F := by
  have hv : ContinuousOn (fun p => F p.1 p.2) (T ×ˢ {x | Ball w x 1}) :=
    continuousOn_apply_of_inSupp hs (fun p hp => (hb _ hp.1).inp)
      (fun j i => (h j i).comp continuousOn_fst (fun _ hp => hp.1))
      continuousOn_snd
  obtain ⟨r, hr⟩ := bound_supported (hc.prod (isCompact_ball _ _)) hv hs'
    (fun p hp => (hb _ hp.1).out.write _) v
  exact ⟨r, fun t ht => .of_unit_ball (fun x hx => hr (t,x) ⟨ht,hx⟩)⟩

namespace FGenOn

theorem mapsOn (h : FGenOn T s G) (hc : IsCompact T) (hi lo : Wt I) :
    MapsOn T hi lo G :=
  h.cont.mapsOn_box hc h.finite h.finite (fun _ => h.box) hi lo

theorem sol (h : FGenOn (Icc a b) s G)
    (hy : PathDerivOn (Icc a b) y (instant G y + f)) (ha : y a = x)
    (hx : Fits w x) (hf : FitsOn (Icc a b) w f) :
    TrajSol (fixedQ w) a b (instant G) x f y := by
  have hg : FitsOn (Icc a b) w (instant G y) :=
    bound_supported isCompact_Icc (h.cont_apply hy.continuousOn) h.finite
      (fun _ ht => (h.box ht).out.write _) _
  exact ⟨hy.mem (hg.add hf) (ha ▸ hx), ha, hy⟩

theorem wp (h : FGenOn (Icc a b) s G) (hab : a ≤ b) (hC : 0 ≤ C)
    (he : ∀ t ∈ Icc a b, EnergyLE w (G t) C) :
    WP (fixedQ w) a b (instant G) (exp (C*(b-a))) where
  le := hab
  good := fixedQ_good ..
  nonneg := (exp_pos _).le
  est hy hf hx ht hd hb := hy.energy_est (wpg_fitsOn hy.mem) (wpg_fitsOn hf)
    (h.mapsOn isCompact_Icc _ _) hC he hx ht hd hb
  ex {x f} hx hf := by
    obtain ⟨y, ha, hy⟩ := h.exists_solution (pg_cont hf) (left_mem_Icc.mpr hab) x
    exact ⟨y, h.sol hy ha hx (wpg_fitsOn hf)⟩

end FGenOn

@[expose] def propSolve (G : ℝ → Op I I) (a : ℝ) :
    Arr I × Traj I →ₗ[ℂ] Traj I :=
  (LinearMap.pi fun t => prop G t a).coprod (respond G a)

theorem propSolve_apply :
    propSolve G a (x,f) t = prop G t a x + respond G a f t := rfl

theorem propSolve_zero :
    propSolve G a (x,0) t = prop G t a x := by
  rw [propSolve_apply, map_zero, Pi.zero_apply, add_zero]

theorem propSolve_init :
    propSolve G a (x,f) a = x := by
  rw [propSolve_apply, prop_self, LinearMap.id_apply, respond_self, add_zero]

theorem FGenOn.propSolve_sol (h : FGenOn (Icc a b) s G) (hab : a ≤ b)
    (hx : Fits w x) (hf : (wpg (Icc a b) w).mem f) :
    TrajSol (fixedQ w) a b (instant G) x f (propSolve G a (x,f)) := by
  refine h.sol ?_ propSolve_init hx (wpg_fitsOn hf)
  have ha := left_mem_Icc.mpr hab
  refine ((h.prop_deriv ha x).add (h.respond_deriv ha (pg_cont hf))).congr_deriv ?_
  intro t _
  rw [Pi.add_apply, Pi.add_apply, instant_apply, propSolve_apply, map_add, add_assoc]

theorem FGenOn.bd_prop_forward (h : FGenOn T s G) (hC : 0 ≤ C)
    (he : ∀ t ∈ T, EnergyLE w (G t) C)
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) :
    Bd w w (prop G b a) (exp (C*(b-a))) := by
  have hs := h.interval.ordConnected.out ha hb
  have h' := h.mono isPreconnected_Icc hs
  have g := h'.wp hab hC (fun _ ht => he _ (hs ht))
  refine ⟨g.nonneg, fun {x r} hx => ?_⟩
  rw [← propSolve_zero]
  exact (g.bound_zero (h'.propSolve_sol hab hx.fits g.pgValid.zero_mem) hx).bound _ g.right

variable {c c' : ℝ → ℝ}

theorem PathDerivOn.reparam (hy : PathDerivOn T y z)
    (hd : ∀ t ∈ S, HasDerivWithinAt c (c' t) S t) (hm : MapsTo c S T) :
    PathDerivOn S (y ∘ c) (fun t => c' t • z (c t)) :=
  fun i t ht => (hy i _ (hm ht)).scomp t (hd t ht) hm

theorem EntryContinuousOn.reparam {F : ℝ → Op I J} (h : EntryContinuousOn T F)
    (hc : ContinuousOn c S) (hm : MapsTo c S T) :
    EntryContinuousOn S (F ∘ c) :=
  fun j i => (h j i).comp hc hm

-- Time reversal

theorem PathDerivOn.reverse (hy : PathDerivOn T y z)
    (hm : MapsTo (fun t => -t) S T) :
    PathDerivOn S (fun t => y (-t)) (fun t => -z (-t)) := by
  refine (hy.reparam (fun t _ => (hasDerivWithinAt_id t S).neg) hm).congr_deriv ?_
  exact fun t _ => neg_one_smul _ _

namespace FGenOn

theorem reverse (h : FGenOn T s G) (hS : IsPreconnected S)
    (hm : MapsTo (fun t => -t) S T) :
    FGenOn S s (fun t => -G (-t)) where
  interval := hS
  finite := h.finite
  box ht := (h.box (hm ht)).neg
  cont := (h.cont.reparam continuousOn_id.neg hm).neg

theorem prop_reverse (h : FGenOn T s G) (hS : IsPreconnected S)
    (hm : MapsTo (fun t => -t) S T) (ha : a ∈ S) (hb : b ∈ S) :
    prop (fun t => -G (-t)) b a = prop G (-b) (-a) := by
  refine LinearMap.ext fun x => ?_
  have e := (h.reverse hS hm).endpoint
    ((h.prop_deriv (hm ha) x).reverse hm) hb ha
  simpa only [prop_self, LinearMap.id_apply] using e

theorem bd_prop_backward (h : FGenOn T s G) (hC : 0 ≤ C)
    (he : ∀ t ∈ T, EnergyLE w (-G t) C)
    (ha : a ∈ T) (hb : b ∈ T) (hab : b ≤ a) :
    Bd w w (prop G b a) (exp (C*(a-b))) := by
  have hm : MapsTo (fun t => -t) (Icc (-a) (-b)) T :=
    fun _ ht => h.interval.ordConnected.out hb ha
      ⟨le_neg.mpr ht.2, neg_le.mpr ht.1⟩
  have hle := neg_le_neg hab
  have hs : IsPreconnected (Icc (-a) (-b)) := isPreconnected_Icc
  have ha' := left_mem_Icc.mpr hle
  have hb' := right_mem_Icc.mpr hle
  have p := (h.reverse hs hm).bd_prop_forward hC
    (fun _ ht => he _ (hm ht)) ha' hb' hle
  rwa [h.prop_reverse hs hm ha' hb', neg_neg, neg_neg, neg_sub_neg] at p

theorem bd_prop (h : FGenOn T s G) (hC : 0 ≤ C)
    (he : ∀ t ∈ T, EnergyLE w (G t) C)
    (he' : ∀ t ∈ T, EnergyLE w (-G t) C)
    (ha : a ∈ T) (hb : b ∈ T) :
    Bd w w (prop G b a) (exp (C*|b-a|)) := by
  rcases le_total a b with hab | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact h.bd_prop_forward hC he ha hb hab
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact h.bd_prop_backward hC he' ha hb hab

end FGenOn

/-! ## Canonical Galerkin limit -/

@[expose] def compress (s : Set I) (A : Op I I) : Op I I :=
  projOp s ∘ₗ A ∘ₗ projOp s

theorem Bd.compress (h : Bd hi lo A C) (s : Set I) :
    Bd hi lo (compress s A) C :=
  ⟨h.nonneg, fun hx => (h.ap (hx.proj _)).proj _⟩

theorem EntryContinuousOn.compress_finite (h : EntryContinuousOn T G)
    (hT : IsPreconnected T) (hs : s.Finite) :
    FGenOn T s (compress s ∘ G) where
  interval := hT
  finite := hs
  box _ :=
    ⟨(inSupp_projOp.comp _).comp _, outSupp_projOp.comp _⟩
  cont := (h.comp_finite (fun i => (FinSupp.unit i).proj _)).comp_continuous
    (by unfold projOp; exact continuous_const.mul continuous_id)

variable {ι : Type*} {l : Filter ι}

theorem tendsto_proj_of_tendsto {p : ι → Finset I} (hp : Tendsto p l atTop)
    {v : ι → Arr I} (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun j => projOp (p j) (v j)) l (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun i => ((tendsto_pi_nhds.mp hv) i).congr' ?_
  filter_upwards [hp.eventually (eventually_ge_atTop {i})] with j hj
  exact (projOp_mem _ (hj (Finset.mem_singleton_self _))).symm

private abbrev ulim (I : Type) : Ultrafilter (Finset I) := Ultrafilter.of atTop

private def approximant (G : ℝ → Op I I) (a : ℝ) (u : Finset I) :=
  propSolve (compress u ∘ G) a

private theorem galExists (G : ℝ → Op I I) (a t : ℝ) :
    ∃ R : Arr I × Traj I →ₗ[ℂ] Arr I,
    ∀ ⦃d⦄, (∃ x, Tendsto (fun u => approximant G a u d t) (ulim I) (𝓝 x)) →
      Tendsto (fun u => approximant G a u d t) (ulim I) (𝓝 (R d)) :=
  linear_choice _ (by simp only [map_zero]; exact tendsto_const_nhds)
    (fun _ _ _ _ h g => by simp only [map_add]; exact h.add g)
    (fun c _ _ h => by simp only [map_smul]; exact h.const_smul c)

/-- Solve via a Galerkin scheme and an ultrafilter. Specification at all
weights for which the diagonal criterion applies. -/
def galSolve (G : ℝ → Op I I) (a : ℝ) : Arr I × Traj I →ₗ[ℂ] Traj I :=
  LinearMap.pi fun t => (galExists G a t).choose

private theorem galSolve_lim {d} (h : ∃ x,
    Tendsto (fun u => approximant G a u d t) (ulim I) (𝓝 x)) :
    Tendsto (fun u => approximant G a u d t) (ulim I)
      (𝓝 (galSolve G a d t)) :=
  (galExists G a t).choose_spec h

theorem galSolve_init : galSolve G a (x,f) a = x := by
  have h : Tendsto (fun u => approximant G a u (x,f) a) (ulim I) (𝓝 x) := by
    simp only [approximant, propSolve_init]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (galSolve_lim ⟨_, h⟩) h

@[expose] def galFlow (G : ℝ → Op I I) (b a : ℝ) : Op I I :=
  LinearMap.proj b ∘ₗ galSolve G a ∘ₗ LinearMap.inl ℂ _ _

theorem galFlow_apply : galFlow G b a x = galSolve G a (x,0) b := rfl

theorem galFlow_self (G : ℝ → Op I I) (a : ℝ) :
    galFlow G a a = LinearMap.id :=
  LinearMap.ext fun _ => galSolve_init

namespace DiagCriterion

theorem restrict (h : DiagCriterion T hi lo ll G C) (hs : S ⊆ T) :
    DiagCriterion S hi lo ll G C where
  compact := h.compact
  high := h.high.restrict hs
  low := h.low.restrict hs
  cont := h.cont.mono hs
  nonneg := h.nonneg
  energy _ ht := h.energy _ (hs ht)
  below := let ⟨K,hK⟩ := h.below; ⟨K, fun _ ht => hK _ (hs ht)⟩

theorem mono (h : DiagCriterion T hi lo ll G C) (hle : C ≤ K) :
    DiagCriterion T hi lo ll G K :=
  { h with
    nonneg := h.nonneg.trans hle
    energy := fun _ ht => (h.energy _ ht).mono hle }

variable (h : DiagCriterion (Icc a b) hi lo ll G C)
include h

theorem unique (hy : TrajSol (fixedQ hi) a b (instant G) x f y)
    (hz : TrajSol (fixedQ hi) a b (instant G) x f z) :
    EqOn y z (Icc a b) := by
  have hd := hy.sub (fixedQ_good ..) hz
  rw [sub_self, sub_self] at hd
  have hw : FitsOn (Icc a b) lo (y-z) :=
    (MapsOn.const h.compact.maps).ap (wpg_fitsOn hd.mem)
  obtain ⟨D, hD⟩ := h.below
  intro t ht
  have hb := hd.energy_est hw .zero h.high (le_max_right D 0)
    (fun _ hu => (hD _ hu).mono (le_max_left ..)) .zero ht
    (continuousOn_const (c := 0)) (fun _ _ => .zero)
  rw [intervalIntegral.integral_zero, add_zero, mul_zero] at hb
  exact sub_eq_zero.mp hb.eq_zero

variable (hab : a ≤ b)
include hab

theorem compressed_wp (hs : s.Finite) :
    WP (fixedQ hi) a b (instant (compress s ∘ G)) (exp (C*(b-a))) :=
  (h.cont.compress_finite isPreconnected_Icc hs).wp hab h.nonneg
    fun _ ht => (h.energy _ ht).proj h.nonneg _

variable (hx : Fits hi x) (hf : (wpg (Icc a b) hi).mem f)
include hx hf

private theorem approx_sol (u : Finset I) :
    TrajSol (fixedQ hi) a b (instant (compress u ∘ G)) x f
      (approximant G a u (x,f)) :=
  (h.cont.compress_finite isPreconnected_Icc u.finite_toSet).propSolve_sol hab hx hf

private theorem approx_bound :
    ∃ r, ∀ u, BallOn (Icc a b) hi (approximant G a u (x,f)) r :=
  let ⟨_, hb⟩ := hf
  ⟨_, fun u => ((h.compressed_wp hab u.finite_toSet).bound
    (h.approx_sol hab hx hf u) hx.self hb).ballOn⟩

private theorem pointwise (ht : t ∈ Icc a b) :
    Tendsto (fun u => approximant G a u (x,f) t) (ulim I)
      (𝓝 (galSolve G a (x,f) t)) := by
  obtain ⟨r, hr⟩ := h.approx_bound hab hx hf
  obtain ⟨x', _, hx'⟩ := (isCompact_ball hi r).ultrafilter_le_nhds'
    ((ulim I).map fun u => approximant G a u (x,f) t)
    (show ∀ᶠ u in (ulim I : Filter (Finset I)), Ball hi (approximant G a u (x,f) t) r
      from .of_forall fun u => hr u _ ht)
  exact galSolve_lim ⟨x', hx'⟩

private theorem fit : FitsOn (Icc a b) hi (galSolve G a (x,f)) :=
  let ⟨r, hr⟩ := h.approx_bound hab hx hf
  ⟨r, fun _ ht => .of_tendsto (h.pointwise hab hx hf ht)
    (.of_forall fun u => hr u _ ht)⟩

private theorem joint (ht : t ∈ Icc a b) :
    Tendsto (fun p => approximant G a p.1 (x,f) p.2)
      ((ulim I : Filter (Finset I)) ×ˢ 𝓝[Icc a b] t)
      (𝓝 (galSolve G a (x,f) t)) := by
  obtain ⟨r, hr⟩ := h.approx_bound hab hx hf
  obtain ⟨_, hd⟩ := h.high
  have hv : FitsOn (Icc a b) lo f :=
    (MapsOn.const h.compact.maps).ap (wpg_fitsOn hf)
  obtain ⟨_, hv⟩ := hv
  exact PathDerivOn.joint (convex_Icc ..)
    (.of_forall fun u => (h.approx_sol hab hx hf u).deriv)
    (.of_forall fun u _ hs =>
      (((hd _ hs).compress _).ap (hr u _ hs)).add (hv _ hs)) ht
    (h.pointwise hab hx hf ht)

theorem gal_sol :
    TrajSol (fixedQ hi) a b (instant G) x f (galSolve G a (x,f)) := by
  have hd : PathDerivOn (Icc a b) (galSolve G a (x,f)) (instant G (galSolve G a (x,f)) + f) := by
    refine PathDerivOn.of_joint (convex_Icc ..)
      (.of_forall fun u => (h.approx_sol hab hx hf u).deriv)
      (fun _ => h.pointwise hab hx hf) ?_
    intro t ht
    have hp : Tendsto Prod.fst ((ulim I : Filter (Finset I)) ×ˢ 𝓝[Icc a b] t) atTop :=
      tendsto_fst.mono_right (Ultrafilter.of_le _)
    have hw := tendsto_proj_of_tendsto hp (h.joint hab hx hf ht)
    obtain ⟨r, hr⟩ := h.approx_bound hab hx hf
    have hl := h.compact.tendsto hw
      ((tendsto_snd.eventually self_mem_nhdsWithin).mono
        fun p hp' => (hr p.1 p.2 hp').proj _)
    have hg := h.cont.tendsto h.low ht tendsto_snd
      (h.compact.maps.ap ((h.fit hab hx hf).fits ht)) hl
    exact (tendsto_proj_of_tendsto hp hg).add
      ((pg_cont hf t ht).tendsto.comp tendsto_snd)
  exact ⟨(h.fit hab hx hf).wpg_mem hd.continuousOn, galSolve_init, hd⟩

omit hx hf

theorem wp : WP (fixedQ hi) a b (instant G) (exp (C*(b-a))) where
  le := hab
  nonneg := (exp_pos _).le
  good := fixedQ_good ..
  ex hx hf := ⟨_, h.gal_sol hab hx hf⟩
  est hy hf hx ht hd hb := by
    rw [h.unique hy (h.gal_sol hab (Ball.fits hx) hf) ht]
    exact Ball.of_tendsto (h.pointwise hab (Ball.fits hx) hf ht)
      (.of_forall fun u => (h.compressed_wp hab u.finite_toSet).est
        (h.approx_sol hab (Ball.fits hx) hf u) hf hx ht hd hb)

theorem galFlow_sol (hx : Fits hi x) :
    TrajSol (fixedQ hi) a b (instant G) x 0 (fun t => galFlow G t a x) :=
  h.gal_sol hab hx (wpg_valid _ _).zero_mem

theorem galFlow_bd : Bd hi hi (galFlow G b a) (exp (C*(b-a))) :=
  ⟨(exp_pos _).le, fun hx => ((h.wp hab).bound_zero
    (h.galFlow_sol hab hx.fits) hx).bound _ (right_mem_Icc.mpr hab)⟩

omit hab in
theorem wpOn : WPOn (fixedQ hi) (Icc a b) (instant G) (exp (C*(b-a))) where
  nonneg := (exp_pos _).le
  wp hcd hs := ((h.restrict hs).wp hcd).mono <| exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub (hs (right_mem_Icc.mpr hcd)).2
      (hs (left_mem_Icc.mpr hcd)).1) h.nonneg)

end DiagCriterion

/-! ## Change of frame -/

@[expose] section

structure FrameMaps (T : Set ℝ) (w : Wt I) (v : Wt J)
    (D D' : ℝ → Op I J) (E : ℝ → Op J I) : Prop where
  change : MapsOn T w v D
  rate : MapsOn T w v D'
  inv : MapsOn T v w E

def inFrame (G : ℝ → Op I I) (D D' : ℝ → Op I J) (E : ℝ → Op J I) :=
  fun t => frameGen (G t) (D t) (D' t) (E t)

def invRate (D' : ℝ → Op I J) (E : ℝ → Op J I) :=
  fun t => -(E t ∘ₗ D' t ∘ₗ E t)

end

variable {D D' : ℝ → Op I J} {E : ℝ → Op J I}
variable {v hi' lo' ll' : Wt J}

theorem IsFrame.restrict (h : IsFrame T D D' E) (hs : S ⊆ T) :
    IsFrame S D D' E :=
  ⟨h.deriv.mono hs, h.cont.mono hs, fun t ht => h.left t (hs ht),
    fun t ht => h.right t (hs ht)⟩

namespace FrameLevel
variable (h : FrameLevel T w v G D D' E K C)
include h

theorem maps : FrameMaps T w v D D' E :=
  ⟨h.change.mapsOn, h.rate.mapsOn, h.inv.mapsOn⟩

theorem restrict (hs : S ⊆ T) :
    FrameLevel S w v G D D' E K C :=
  ⟨h.change.restrict hs, h.rate.restrict hs, h.inv.restrict hs,
    fun t ht => h.energy t (hs ht)⟩

theorem mono {K' C'} (hk : K ≤ K') (hc : C ≤ C') :
    FrameLevel T w v G D D' E K' C' :=
  ⟨h.change.mono hk, h.rate.mono hk, h.inv.mono hk,
    fun t ht => (h.energy t ht).mono hc⟩

end FrameLevel

namespace FrameMaps

theorem restrict (h : FrameMaps T w v D D' E) (hs : S ⊆ T) :
    FrameMaps S w v D D' E :=
  ⟨h.change.restrict hs, h.rate.restrict hs, h.inv.restrict hs⟩

theorem symm (h : FrameMaps T w v D D' E) :
    FrameMaps T v w E (invRate D' E) D where
  change := h.inv
  inv := h.change
  rate := (h.inv.comp (h.rate.comp h.inv)).neg

theorem gen (h : FrameMaps T hi hi' D D' E) (l : FrameMaps T lo lo' D D' E)
    (hw : lo ≤ hi) (hg : MapsOn T hi lo G) :
    MapsOn T hi' lo' (inFrame G D D' E) :=
  ((l.rate.wmono hw le_rfl).add (l.change.comp hg)).comp h.inv

end FrameMaps

namespace IsFrame
variable (h : IsFrame T D D' E) (hT : Convex ℝ T)
include h

theorem apply (ht : t ∈ T) (G : ℝ → Op I I) (x) :
    inFrame G D D' E t (D t x) = D' t x + D t (G t x) := by
  rw [inFrame, frameGen, LinearMap.comp_apply, h.left t ht]
  rfl

theorem reverse_gen (ht : t ∈ T) :
    inFrame (inFrame G D D' E) E (invRate D' E) D t = G t := by
  refine LinearMap.ext fun x => ?_
  change -(E t (D' t (E t (D t x)))) + E t (inFrame G D D' E t (D t x)) = G t x
  rw [h.apply ht, map_add, h.left t ht, h.left t ht, neg_add_cancel_left]

include hT

theorem symm (hv : FrameMaps T w v D D' E) :
    IsFrame T E (invRate D' E) D := by
  have hd := h.deriv.inv hT hv.change hv.rate hv.inv
    (fun _ ht _ _ => h.left _ ht _) (fun _ ht _ _ => h.right _ ht _)
  exact ⟨hd, (hd.comp_entry
    (h.cont.comp_deriv hd hT hv.rate hv.inv hv.symm.rate)
    hT hv.inv hv.symm.rate (hv.rate.comp hv.inv)).neg, h.right, h.left⟩

theorem cont_gen (hh : FrameMaps T hi hi' D D' E)
    (hl : FrameMaps T lo lo' D D' E)
    (hw : lo ≤ hi) (hg : MapsOn T hi lo G)
    (hc : EntryContinuousOn T G) :
    EntryContinuousOn T (inFrame G D D' E) :=
  (h.cont.add (h.deriv.comp_entry hc hT hl.change hl.rate hg)).comp_deriv
    (h.symm hT hh).deriv hT
    ((hl.rate.wmono hw le_rfl).add (hl.change.comp hg))
    hh.inv hh.symm.rate

theorem apply_mem (hv : FrameMaps T w v D D' E)
    (hy : (wpg T w).mem y) :
    (wpg T v).mem (instant D y) :=
  h.deriv.wpg_mem hT hv.change hv.rate hy

end IsFrame

namespace IsFrame
variable (h : IsFrame (Icc a b) D D' E)
variable (hh : FrameMaps (Icc a b) hi hi' D D' E)
  (hl : FrameMaps (Icc a b) lo lo' D D' E)
  (hw : lo ≤ hi) (hv : lo' ≤ hi')
  (hg : MapsOn (Icc a b) hi lo G)
include h hh hl hw hg

theorem sol (hy : TrajSol (fixedQ hi) a b (instant G) x f y)
    (hf : FitsOn (Icc a b) lo f) :
    TrajSol (fixedQ hi') a b (instant (inFrame G D D' E))
      (D a x) (instant D f) (instant D y) where
  mem := h.apply_mem (convex_Icc ..) hh hy.mem
  init := congrArg _ hy.init
  deriv := by
    have hb := wpg_fitsOn hy.mem
    refine (h.deriv.apply (convex_Icc ..) hl.change hl.rate hy.deriv
      (hb.wmono hw) ((hg.ap hb).add hf)).congr_deriv ?_
    intro t ht
    simp only [Pi.add_apply, instant_apply, h.apply ht, map_add, add_assoc]

include hv

theorem pull_sol {z}
    (hab : a ≤ b) (hf : FitsOn (Icc a b) lo f)
    (hz : TrajSol (fixedQ hi') a b (instant (inFrame G D D' E))
      (D a x) (instant D f) z) :
    TrajSol (fixedQ hi) a b (instant G) x f (instant E z) := by
  have g := (h.symm (convex_Icc ..) hh).sol hh.symm hl.symm hv
    (hh.gen hl hw hg) hz (hl.change.ap hf)
  refine ⟨g.mem, g.init.trans (h.left _ (left_mem_Icc.mpr hab) x),
    g.deriv.congr_deriv ?_⟩
  intro t ht
  simp only [Pi.add_apply, instant_apply, h.reverse_gen ht, h.left t ht]

theorem transfer {N}
    (hd : BdOn (Icc a b) hi hi' D K)
    (he : BdOn (Icc a b) hi' hi E N)
    (p : WP (fixedQ hi') a b (instant (inFrame G D D' E)) C) :
    WP (fixedQ hi) a b (instant G) (K*N*C) where
  le := p.le
  good := fixedQ_good ..
  nonneg := mul_nonneg (mul_nonneg (hd _ p.left).nonneg (he _ p.left).nonneg)
    p.nonneg
  ex hx hf := by
    obtain ⟨z, hz⟩ := p.ex ((hh.change.maps p.left).ap hx)
      (h.apply_mem (convex_Icc ..) hh hf)
    exact ⟨_, h.pull_sol hh hl hw hv hg p.le ((wpg_fitsOn hf).wmono hw) hz⟩
  est := by
    intro x f y r t d hy hf hx ht hc hb
    have b' := (he _ ht).ap <| p.est
      (h.sol hh hl hw hg hy ((wpg_fitsOn hf).wmono hw))
      (h.apply_mem (convex_Icc ..) hh hf) ((hd _ p.left).ap hx)
      ht (hc.const_mul K)
      (fun u hu => (hd u (Icc_subset_Icc_right ht.2 hu)).ap (hb u hu))
    rw [instant_apply, h.left t ht, intervalIntegral.integral_const_mul,
      ← mul_add] at b'
    rw [mul_comm K N, mul_assoc N, mul_assoc N, mul_comm K C, mul_assoc C]
    exact b'

end IsFrame

/-- Framed diagonal criterion. -/
theorem IsFrame.wp {K' C'}
    (h : IsFrame (Icc a b) D D' E)
    (hh : FrameLevel (Icc a b) hi hi' G D D' E K C)
    (hl : FrameLevel (Icc a b) lo lo' G D D' E K' C')
    (hl' : FrameMaps (Icc a b) ll ll' D D' E)
    (hw : lo ≤ hi) (hw' : ll ≤ lo)
    (hv : lo' ≤ hi') (hc : CompactWt hi' lo')
    (hg : MapsOn (Icc a b) hi lo G) (hg' : MapsOn (Icc a b) lo ll G)
    (he : EntryContinuousOn (Icc a b) G)
    (hC : 0 ≤ C) (hab : a ≤ b) :
    WP (fixedQ hi) a b (instant G) (K*K*exp (C*(b-a))) := by
  have d : DiagCriterion (Icc a b) hi' lo' ll' (inFrame G D D' E) C := {
    compact := hc
    high := hh.maps.gen hl.maps hw hg
    low := hl.maps.gen hl' hw' hg'
    cont := h.cont_gen (convex_Icc ..) hh.maps hl.maps hw hg he
    nonneg := hC
    energy := hh.energy
    below := ⟨_, hl.energy⟩
  }
  exact h.transfer hh.maps hl.maps hw hv hg hh.change hh.inv (d.wp hab)

/-! ## Constant forcing -/

@[expose] def galInt (G : ℝ → Op I I) (b a : ℝ) : Op I I :=
  LinearMap.proj b ∘ₗ galSolve G a ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ
    LinearMap.pi fun _ => LinearMap.id

theorem galInt_apply :
    galInt G b a x = galSolve G a (0, fun _ => x) b := rfl

theorem DiagCriterion.galInt_sol
    (h : DiagCriterion (Icc a b) hi lo ll G C)
    (hab : a ≤ b) (hx : Fits hi x) :
    TrajSol (fixedQ hi) a b (instant G) 0 (fun _ => x) (fun t => galInt G t a x) :=
  h.gal_sol hab .zero ((FitsOn.const hx).wpg_mem continuousOn_const)

theorem DiagCriterion.galInt_bd
    (h : DiagCriterion (Icc a b) hi lo ll G C) (hab : a ≤ b) :
    Bd hi hi (galInt G b a) (exp (C*(b-a)) * (b-a)) := by
  refine ⟨mul_nonneg (exp_pos _).le (sub_nonneg.mpr hab), ?_⟩
  intro x r hx
  have hb := ((h.wp hab).bound (h.galInt_sol hab hx.fits) Ball.zero
    ⟨hx.nonneg, continuousOn_const, fun _ _ => hx⟩).bound b (right_mem_Icc.mpr hab)
  rwa [zero_add, ← mul_assoc] at hb

/-- For a constant generator, applying it to the constant-source
solution gives the flow minus identity. -/
theorem DiagCriterion.apply_galInt
    (h : DiagCriterion (Icc a b) hi lo ll (fun _ => A) C)
    (g : WP (fixedQ lo) a b (instant (fun _ => A)) K)
    (hx : Fits hi x) :
    A (galInt (fun _ => A) b a x) = galFlow (fun _ => A) b a x - x := by
  let G : ℝ → Op I I := fun _ => A
  let y t := galInt G t a x
  let z := instant G y + (fun _ => x)
  have hy := h.galInt_sol g.le hx
  have hb : FitsOn (Icc a b) lo z :=
    (h.high.ap (wpg_fitsOn hy.mem)).add (.const (h.compact.maps.ap hx))
  have hd : PathDerivOn (Icc a b) z (instant G z + 0) :=
    ((h.low.maps g.left).path hy.deriv (convex_Icc ..) hb).add (.const _ x)
  have hz : TrajSol (fixedQ lo) a b (instant G) x 0 z := by
    refine ⟨hb.wpg_mem hd.continuousOn, ?_, hd⟩
    rw [show z a = A (galInt (fun _ => A) a a x) + x from rfl,
      galInt_apply, galSolve_init, map_zero, zero_add]
  have hv := h.galFlow_sol g.le hx
  exact eq_sub_of_add_eq (g.unique hz
    ⟨h.compact.maps.wpg_mem hv.mem, hv.init, hv.deriv⟩ g.right)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
