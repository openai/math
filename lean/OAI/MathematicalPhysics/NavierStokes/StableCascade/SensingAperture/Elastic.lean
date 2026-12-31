module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Chart
public import OAI.Analysis.AsymptoticField.Flow.Regularity
public import OAI.Analysis.AsymptoticField.Flow.Quantitative
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.TimeDuringRest
import OAI.Analysis.AsymptoticField.Transport
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.Flow.RoomAPI
import OAI.Analysis.AsymptoticField.RawContraction


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.SensingAperture

open Analysis.AsymptoticField HarmonicTransfer TwoRegionControl Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale]

/-! ## Picard method on small displacements

Work uniformly over a family of spatial domains,
each with a direction set for jet bounds.
Also used for a second contraction in Mirroring.
-/

@[expose] public section

variable {T : Type} {T₀ : ℕ → Type} [Model T T₀]

/-- Joint NI on a family and small in jet estimates on each fiber. -/
structure Shift (I : Set T) (S P : T → Set AsymptoticVector3) (a : ℝ)
    (w : T → AsymptoticVector3 → AsymptoticVector3) : Prop where
  ni : NearlyInternalOn (Function.uncurry w) {q | q.1 ∈ I ∧ q.2 ∈ S q.1}
  skin : ∀ {t}, t ∈ I → Skin (S t) (P t) (w t) a

variable {I : Set T} {S P : T → Set AsymptoticVector3} {a : ℝ}

def Gap (I : Set T) (S : T → Set AsymptoticVector3)
    (w z : T → AsymptoticVector3 → AsymptoticVector3) (b : ℝ) :=
  ∀ t ∈ I, ∀ x ∈ S t, ‖w t x - z t x‖ ≤ b

open Function

/-- Fix a contracting step, maintaining smallness through jets. -/
lemma shift (fit : ∀ t ∈ I, Fits (S t) (P t)) (ha : 0 ≤ a)
    (step : (T → AsymptoticVector3 → AsymptoticVector3) → (T → AsymptoticVector3 → AsymptoticVector3))
    (next : ∀ {w}, Shift I S P a w → Shift I S P a (step w))
    {c : ℝ} (hc : 0 ≤ c) (hl : c < 1)
    (contract : ∀ {w z b}, Shift I S P a w → Shift I S P a z → Gap I S w z b →
      Gap I S (step w) (step z) (c * b)) :
    ∃ w, Shift I S P a w ∧ ∀ t ∈ I, EqOn (w t) (step w t) (S t) := by
  -- In raw (uncurried) fields the budget is just sup norm.
  let D : Set (T × AsymptoticVector3) := {p | p.1 ∈ I ∧ p.2 ∈ S p.1}
  let B (u : T × AsymptoticVector3 → AsymptoticVector3) r := ∀ p ∈ D, ‖u p‖ ≤ r
  have zero : Shift I S P a 0 := ⟨.const _, fun _ => Skin.zero.mono ha⟩
  let F u := uncurry (step (curry u))
  suffices ∃ u, Shift I S P a (curry u) ∧ B u a ∧ EqOn (F u) u D by
    obtain ⟨u, hu, _, e⟩ := this
    exact ⟨curry u, hu, fun t ht x hx => e.symm (show (t, x) ∈ D from ⟨ht, hx⟩)⟩
  refine raw_contraction
    (F := F) (P := fun u => Shift I S P a (curry u))
    (D := D) (B := B) (C := 1)
    (fun _ _ _ _ x y h p hp => um_sub (x p hp) ((y p hp).trans h))
    (fun _ _ _ x p hp => (x p hp).trans_eq (one_mul _).symm)
    (fun _ _ _ b lim p hp => le_of_tendsto' (lim.tendsto_at hp).norm fun n => b n p hp)
    zero (fun _ x => next x) ?_
    ha (fun p hp => ((next zero).skin hp.1).norm hp.2) hc hl ?_
  · intro u h _ _ _ lim
    exact ⟨niOn_of_tendstoUniformlyOn (fun n => (h n).ni) lim, fun {t} ht =>
      skin_limit (fit t ht) (fun n => (h n).skin ht)
        ((lim.comp (Prod.mk t)).mono fun _ hx => ⟨ht, hx⟩)⟩
  · intro v r _ g i _ k p hp
    rw [mul_comm]
    exact contract g i (fun t ht x hx => k (t, x) ⟨ht, hx⟩) _ hp.1 _ hp.2

end

variable [p : Params]

/-! ## Correct the drift

Here the contraction step is the integral equation, in sweep labels.
Composition with a Shift preserves jet bounds at the `scout` directions,
and the latter decrease as we go away from the anchor, so the integral
keeps us within budget.
-/

namespace Film

variable [FarApart] [Capacity]

variable {c : Scene} (f : Film c) {w : Field} {t : 𝓡} {x y : AsymptoticVector3}

def slide (w : Field) : Field := fun t x => x + w t x

abbrev Admissible (c : Scene) : Field → Prop :=
  Shift times (fun _ => deck) c.toScript.scout (V (-0.92))

namespace Admissible

variable (h : Admissible c w)
include h

lemma joint : Joint times deck (slide w) :=
  NearlyInternalOn.id.snd.add (Shift.ni h)

lemma maps (ht : t ∈ times) : MapsTo (slide w t) deck deck :=
  fun _ hx => deck_roomy.add hx (((h.skin ht).norm hx).trans (by trop []))

include f

lemma comp {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    (ht : t ∈ times) {g : AsymptoticVector3 → Y} {a} (hg : Skin deck (c.scout t) g a) :
    Skin deck (c.scout t) (g ∘ slide w t) a := by
  refine hg.comp (RegularOn.id.add (h.skin ht).reg) ?_ (h.maps ht)
  intro x hx
  have j := (((h.skin ht).jet x hx).mono (B := Q (-2)) (by trop [])).map.mono (f.script.wide ht)
  exact (PositiveOrderJetBound.id MaterialKernel.zero_mem_box Subset.rfl).add j
    (fun _ ha _ hb => MaterialKernel.add_mem_box ha hb)

end Admissible

def rhs (w : Field) : Field :=
  fun t => f.drift t ∘ slide w t

def step (w : Field) : Field :=
  fun t x => intervalIntegral tDwell t (fun u => f.rhs w u x)

lemma joint_rhs (h : Admissible c w) : Joint times deck (f.rhs w) :=
  f.drift_joint.after h.joint (fun _ ht => h.maps ht)

include f in
lemma fits (ht : t ∈ times) : Fits deck (c.scout t) :=
  deck_roomy.fits.mono (f.script.wide ht)

lemma admissible (h : Admissible c w) : Admissible c (f.step w) := by
  have hj := f.joint_rhs h
  constructor
  · exact hj.ni.intervalIntegral_joint_left ordConnected_Icc dwell_mem_times
  · intro t ht
    have i := times_sub dwell_mem_times ht
    refine (hj.skin_intervalIntegral (a := V (-0.92)) (f.fits ht) i ?_).mono
      (by trop [times_diff ht dwell_mem_times])
    intro u hu
    exact (h.comp f (i hu) (f.drift_skin (i hu))).dirs (f.script.scout_anti ht hu)

lemma contract {z b} (h : Admissible c w) (k : Admissible c z)
    (hb : Gap times (fun _ => deck) w z b) :
    Gap times (fun _ => deck) (f.step w) (f.step z) (V (-0.91) * b) := by
  intro t ht x hx
  have i := times_sub dwell_mem_times ht
  have n := ((f.joint_rhs h).curve hx).mono i
  have m := ((f.joint_rhs k).curve hx).mono i
  rw [step, step, ← intervalIntegral_sub n m]
  apply norm_intervalIntegral_le_short (n.sub m) (times_diff ht dwell_mem_times)
  intro u hu
  refine (f.drift_lip (i hu) (h.maps (i hu) hx) (k.maps (i hu) hx)).trans ?_
  rw [slide, slide, add_sub_add_left_eq_sub]
  trop [hb u (i hu) x hx]

lemma solve :
    ∃ w, Admissible c w ∧ EqOn (slide w tDwell) id deck ∧
      ∀ x ∈ deck, CTraj f.drift (fun t => slide w t x) times := by
  obtain ⟨w, h, e⟩ := shift (fun _ ht => f.fits ht) (Real.exp_nonneg _) f.step
    f.admissible (Real.exp_nonneg _) (by trop []) f.contract
  change Admissible c w at h
  refine ⟨w, h, ?_, fun x hx => ⟨h.joint.curve hx, fun t ht => ?_⟩⟩
  · intro x hx
    simp [slide, e _ dwell_mem_times hx, step]
  · exact ((hasDerivWithinAt_intervalIntegral ordConnected_Icc ((f.joint_rhs h).curve hx)
      dwell_mem_times ht).const_add x).congr_of_mem (fun u hu => by rw [slide, e u hu hx]; rfl) ht

-- Geometry survives the small relabeling.

namespace Admissible

variable (h : Admissible c w)
include f h

lemma metric (ht : t ∈ times) (hx : x ∈ deck) (hy : y ∈ deck) :
    ‖c.D t *ᵥ (x - y)‖ ≤ ‖c.D t *ᵥ (slide w t x - slide w t y)‖ := by
  rw [slide, slide, add_sub_add_comm, Matrix.mulVec_add]
  have hl := ((h.skin ht).dirs (f.script.wide ht)).lip deck_roomy hx hy
  trop [hl, f.script.pullback ht (x - y), f.script.budget ht]

lemma correction (ht : t ∈ times) :
    Skin deck (c.scout t)
      (fun x => c.D t * jac (slide w) t x * (c.D t)⁻¹) 1 := by
  have q := h.skin ht
  have j := q.jac open_deck deck_roomy.pos (f.script.wide ht)
  have m := (Skin.const (1 : AsymptoticMatrix3)).add (((Skin.const (c.D t)).matMul j).matMul
    (Skin.const (c.D t)⁻¹))
  refine (m.congr open_deck ?_).mono (by trop [f.script.budget ht])
  intro x hx
  have e : jac (slide w) t x = 1 + jacobianWithin univ (w t) x := by
    have r := jacobianWithin_add differentiableAt_id (q.jet x hx).reg.diff
    simpa using! r
  dsimp only
  rw [e, mul_add, mul_one, add_mul, Matrix.mul_nonsing_inv _ (f.script.unit_D ht)]

lemma shape (ht : t ∈ times) :
    Skin deck (c.scout t)
      (frame c.toScript (fun u => c.X u ∘ slide w u) t) (toll t) := by
  have a := (h.comp f ht (f.warp.shape ht)).matMul (h.correction f ht)
  rw [mul_one] at a
  refine a.congr open_deck ?_
  intro x hx
  have rs : RegularAt (slide w t) x := .add .id ((h.skin ht).jet x hx).reg
  have rf := f.warp.regAt ht (h.maps ht hx)
  dsimp only [Function.comp_apply]
  rw [frame, jac, jacobianWithin_comp rf.diff rs.diff]
  change jac c.X t _ * jac (slide w) t _ * _ = _
  rw [f.warp.factor ht]
  simp only [mul_assoc]

end Admissible

lemma rough :
    ∃ F, Warp c.toScript deck F ∧
      (∀ x ∈ deck, CTraj f.v (fun t => F t x) times) ∧
      ∀ t ∈ times, ∀ x ∈ deck, ‖F t x - c.X t x‖ ≤ V (-0.91) := by
  obtain ⟨w, h, h0, hw⟩ := f.solve
  refine ⟨fun t => c.X t ∘ slide w t, {
    sound := f.script
    roomy := deck_roomy
    joint := f.warp.joint.after h.joint (fun _ ht => h.maps ht)
    anchor := fun x hx => by rw [Function.comp_apply, h0 hx, id_eq, f.warp.anchor x hx]
    offset := fun ht => h.comp f ht (f.warp.offset ht)
    shape := h.shape f
    co := fun ht hx hy => (h.metric f ht hx hy).trans
      (f.warp.co ht (h.maps ht hx) (h.maps ht hy))
  }, fun x hx => f.along (fun _ ht => h.maps ht hx) (hw x hx), ?_⟩
  intro t ht x hx
  refine (f.warp.lip ht (h.maps ht hx) hx).trans ?_
  rw [slide, add_sub_cancel_left]
  trop [(h.skin ht).norm hx]

end Film

/-!
## Smooth extension of the preliminary material warp

First, determinant 1 follows from divergence by flow chart calculus.
Hence the flow is stable, thus regular jointly in time and labels.
We smoothly clip inputs in time and labels for a global extension;
to leave the data unchanged up to and including the time endpoints,
we extend the stability interval a bit first.
-/

section
omit p
variable {v : Field}

lemma nid (hv : Regular (Function.uncurry v)) (I : Set 𝓡) :
    CNIDiff v I univ :=
  RegOn.toNIDiff hv.onSet isOpen_univ

/-- Uniform short extensions, starting at bounded seeds. -/
lemma pads (hv : Regular (Function.uncurry v)) :
    ∃ δ : 𝓡, 0 < δ ∧ ∀ a b, ‖a‖ ≤ 1 → ‖b - a‖ ≤ ‖δ‖ →
      ∀ x, ‖x‖ ≤ 1 → StableFlow v a b x := by
  -- Catch both field and derivative on the unit ball
  have hj : Regular (Function.uncurry (jac v)) := hv.jacobianWithin_slice isOpen_univ
  obtain ⟨M, mp, hit⟩ := NearlyInternal.ball_bound (hv.ni.prod hj.ni) 1
  have cap (t : 𝓡) (ht : ‖t‖ ≤ 1) (x : AsymptoticVector3) (hx : ‖x‖ ≤ 1) :
      ‖v t x‖ ≤ M ∧ ‖jac v t x‖ ≤ M :=
    max_le_iff.mp (hit (t, x) (max_le ht hx))
  obtain ⟨δ, hd, hs⟩ := ((frequently_gt_nhds (0 : 𝓡)).and_eventually
    (Metric.ball_mem_nhds _ (inv_pos.mpr (lt_max_of_lt_left zero_lt_one : 0 < max 1 M)))).exists
  rw [dist_zero_right] at hs
  refine ⟨δ, hd, fun a b ha hb x hx => ?_⟩
  have node t (ht : t ∈ uIcc a b) : ‖t‖ ≤ 1 :=
    um_stay ha ((col_step ht).trans (by trop [hb, hs, mp]))
  -- Peano: shortness times speed is too small for escape.
  have stay t (ht : t ∈ uIcc a b) y (hy : CTraj v y (uIcc a t)) (e : y a = x) :
      ‖y t‖ ≤ 1 := by
    subst x
    apply um_stay hx
    exact (hy.ni.stay hy.deriv Subset.rfl zero_le_one (A := M) (by trop [hb, hs, mp, col_step ht])
      fun s g z => (cap s (node s (uIcc_subset_uIcc_left ht g)) _ (um_stay hx z)).1).le
  obtain ⟨y, hy, e⟩ := NearlyInternalOn.exists_traj_of_bound hv.ni.onSet stay
  -- LinStable: the variational equation is a small perturbation of zero.
  refine ⟨y, hy, e, 1, linStable_zero.perturb mp ?_
    ((nid hv _).clin_ni hy.ni) (fun _ _ => ⟨_, rfl⟩) ?_⟩
  · unfold LinStable.gain
    trop [hb, hs, mp]
  · intro t ht u
    have k := stay t ht _ (hy.mono (uIcc_subset_uIcc_left ht)) e
    have n := (cap t (node t ht) _ k).2
    rw [sub_zero, clin, ← fderivWithin_univ, ← dirDerivWithin, ← jacobianWithin_mulVec]
    change ‖jac v t (y t) *ᵥ u‖ ≤ _
    trop [n]

lemma prolong (hv : Regular (Function.uncurry v))
    {a b c : 𝓡} {x : AsymptoticVector3} (hb : b ∈ uIcc a c)
    (hs : StableFlow v a b x) (ht : StableFlow v b c (cflow v a b x)) :
    StableFlow v a c x := by
  have hg := hs.good hv.onSet
  obtain ⟨y, hy, hy0, _, ly⟩ := hs
  obtain ⟨z, hz, hz0, _, lz⟩ := ht
  obtain ⟨w, hw, e, f⟩ := hy.splice hz hb ((hg.eq hy hy0 right_mem_uIcc).trans hz0.symm)
  exact ⟨w, hw, (e left_mem_uIcc).trans hy0, _,
    (ly.clin_congr e).trans (lz.clin_congr f) hb⟩

end

variable [FarApart]

lemma label_clamp :
    ∃ f, Regular f ∧ (∀ x, f x ∈ deck) ∧ EqOn f id a.domain := by
  let r := exp (-0.999 * a.w)
  let s := exp (-a.q - 0.9 * a.β)
  obtain ⟨f, mf⟩ := exists_ballMask (0 : AsymptoticVector3) (r := r) (Real.exp_pos _)
  obtain ⟨g, mg⟩ := exists_ballMask (0 : AsymptoticVector3) (r := s) (Real.exp_pos _)
  let L (x : AsymptoticVector3) := x 1 • center
  have n x : ‖L x‖ = ‖x 1‖ := by simp [L, norm_smul]
  have rl : Regular L := (RegularOn.id.apply 1).smul (.const _)
  refine ⟨_, (mf.reg.mul (mg.reg.after rl)).smul .id, fun x => ?_, ?_⟩
  · by_cases hf : f x = 0
    · simp [hf]
    by_cases hg : g (L x) = 0
    · simp [hg]
    refine MaterialKernel.smul_mem_box ⟨mf.size hf, ?_⟩ ?_
    · rw [← n]; exact mg.size hg
    · trop [mf.cost x, mg.cost (L x)]
  · rintro x ⟨hx, hy⟩
    have fx := mf.one (hx.trans_lt (by unfold r; trop []))
    have gx : g (L x) = 1 := mg.one (by rw [n]; unfold s; trop [hy])
    simp [fx, gx]

variable [Capacity]

namespace Warp

variable {d : Script} {S : Set AsymptoticVector3} {F v : Field}
variable (h : Warp d S F) (hv : Regular (Function.uncurry v))
    (tr : ∀ x ∈ S, CTraj v (fun t => F t x) times)
include h hv tr

public lemma flow_chart {I : Set 𝓡} (hi : I ⊆ times) :
    CFlowChart v F I S := by
  apply (nid hv I).chart _ h.roomy.open (fun x hx => ((tr x hx).mono hi).deriv)
  exact {
    ni := (h.joint.mono hi Subset.rfl).ni
    diff := fun _ ht _ hx => (h.regAt (hi ht) hx).diff
    ni_d := fun e => ((h.jac_joint.mono hi Subset.rfl).ni.mulVec (.const e)).congr
      (fun p _ => by
        dsimp only [Function.uncurry, jac]
        rw [jacobianWithin_mulVec, dirDerivWithin, fderivWithin_univ])
  }

lemma ok (hd : ∀ t ∈ times, ∀ y ∈ zone, (jac v t y).trace = 0) : WarpOK d S F := by
  refine ⟨h, fun {t x} ht hx => ?_⟩
  have det := (h.flow_chart hv tr Subset.rfl).det_eq ordConnected_Icc hx
    (fun t ht => by rw [← trace_jacobianWithin]; exact hd t ht _ (h.in_zone ht hx))
    dwell_mem_times ht
  change _ = (jac F tDwell x).det at det
  exact det.trans (by rw [h.jac_anchor hx, Matrix.det_one])

end Warp

namespace WarpOK

variable {d : Script} {F v : Field}
variable (h : WarpOK d deck F) (hv : Regular (Function.uncurry v))
    (tr : ∀ x ∈ deck, CTraj v (fun t => F t x) times)
include h hv tr

lemma stable {t} (ht : t ∈ times) {x} (hx : x ∈ deck) :
    StableFlow v tDwell t (center + x) := by
  have i := times_sub dwell_mem_times ht
  rw [← h.anchor x hx]
  exact (h.flow_chart hv tr i).stable (nid hv _) hx
    (fun _ g => bijective_fderiv_of_det (h.unit (i g) hx).ne_zero)

lemma cflow_eq {t} (ht : t ∈ times) {x} (hx : x ∈ deck) :
    cflow v tDwell t (center + x) = F t x :=
  (((h.stable hv tr ht hx).good hv.onSet).eq
    ((tr _ hx).mono (times_sub dwell_mem_times ht)) (h.anchor x hx) right_mem_uIcc).symm

lemma clip :
    ∃ g, Regular g ∧ EqOn g id times ∧
      ∀ t, ∀ x ∈ deck, StableFlow v tDwell (g t) (center + x) := by
  obtain ⟨δ, hd, p⟩ := pads hv
  obtain ⟨g, rg, m, e⟩ := exists_smooth_clamp (sub_lt_self _ hd)
    approach_pack.le (lt_add_of_pos_right _ hd)
  refine ⟨g, rg, fun _ ht => (e _ ht).eq_of_nhds, fun t x hx => ?_⟩
  have go (b) (hb : b ∈ times) (hb' : b ∈ uIcc tDwell (g t))
      (gt : g t ∈ Icc (b - δ) (b + δ)) : StableFlow v tDwell (g t) (center + x) := by
    apply prolong hv hb' (h.stable hv tr hb hx)
    rw [h.cflow_eq hv tr hb hx]
    refine p b _ (times_norm hb) ?_ _ ((h.skin hb).norm hx)
    apply norm_le_norm_of_abs_le_abs
    exact (abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add'.mpr gt.2, sub_le_comm.mp gt.1⟩).trans
        (le_abs_self δ)
  rcases le_total (g t) tApproach with lo | lo
  · exact go _ approach_mem_times (mem_uIcc.mpr (.inr ⟨lo, dwell_mem_times.1⟩))
      ⟨(m t).1, lo.trans (le_add_of_nonneg_right hd.le)⟩
  rcases le_total tPack (g t) with hi | hi
  · exact go _ pack_mem_times (mem_uIcc.mpr (.inl ⟨dwell_mem_times.2, hi⟩))
      ⟨(sub_le_self _ hd.le).trans hi, (m t).2⟩
  exact h.stable hv tr ⟨lo, hi⟩ hx

lemma extend :
    ∃ G : Field, Regular (Function.uncurry G) ∧ ∀ t ∈ times, EqOn (G t) (F t) a.domain := by
  obtain ⟨g, hg, i, s⟩ := h.clip hv tr
  obtain ⟨f, rf, m, e⟩ := label_clamp
  have r := RegOn.cflow hv.onSet ordConnected_univ
  refine ⟨fun t x => cflow v tDwell (g t) (center + f x),
    r.comp ((RegularOn.const tDwell).prod ((hg.after RegularOn.id.fst).prod
      ((RegularOn.const center).add (rf.after RegularOn.id.snd))))
      (fun _ _ => ⟨trivial, trivial, s _ _ (m _)⟩), ?_⟩
  intro t ht x hx
  dsimp only
  rw [e hx, i ht, id_eq, id_eq, h.cflow_eq hv tr ht (domain_deck hx)]

end WarpOK

@[expose] public section

/-- Film equipped with its smooth material motion. -/
structure Reel (c : Scene) extends Film c where
  F : Field
  ok : WarpOK c.toScript a.domain F
  reg : Regular (Function.uncurry F)
  traj : ∀ x ∈ a.domain, CTraj v (fun t => F t x) times
  close : ∀ t ∈ times, ∀ x ∈ a.domain, ‖F t x - c.X t x‖ ≤ V (-0.91)

lemma Scene.Sound.reel
    {c} (hc : Scene.Sound c) {M} (hm : 0 < M) :
    ∃ r : Reel c, ‖r.h‖ ≤ M := by
  obtain ⟨f, b⟩ := hc.film hm
  obtain ⟨F, h, tr, n⟩ := f.rough
  have ok := h.ok f.vel.reg tr (fun _ ht _ hy => (f.vel.vacuum ht hy).2)
  obtain ⟨G, rg, e⟩ := ok.extend f.vel.reg tr
  exact ⟨{
    toFilm := f
    F := G
    ok := ok.restrict domain_deck domain_roomy e
    reg := rg
    traj x hx := (tr x (domain_deck hx)).congr (fun _ ht => e _ ht hx)
    close t ht x hx := by rw [e t ht hx]; exact n t ht x (domain_deck hx)
  }, b⟩

end

end StableCascade.SensingAperture

end

end OAI.MathematicalPhysics.NavierStokes
