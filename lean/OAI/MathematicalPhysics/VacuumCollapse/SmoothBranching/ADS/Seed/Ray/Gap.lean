module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray.Compare
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Opening a gap

The separation dynamics in three regimes. Inputs and outputs are
estimates in the ultrapower; all losses here standard. We orient
the gap from the positive sheet toward the negative sheet.

* Early and gap: radial kick nonnegative. Gain from a stronger
  portion. Allow an error whose square is negligible compared to
  kick lower bound times initial gap.
* Pulse window: perturbation during a very short interval.
* Late: the flat Jacobi response.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealLinear Ultra.Grow

open Set Filter Matrix Hamilton
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

open Ultra Ultra.March Billing

attribute [local irreducible] axial ring path variation phasePoint impulse radial
  vector lin model κ Ref.jac Ref.ray

variable {a b c s u : Hy ℝ}

lemma stop_lo (h : Ev (a ≤ b)) (hu : Stop a b u) : Ev (a ≤ u) :=
  ((h.and hu).mono fun h => ((uIcc_of_le h.1).subset h.2).1)

lemma stop_hi (h : Ev (a ≤ b)) (hu : Stop a b u) : Ev (u ≤ b) :=
  ((h.and hu).mono fun h => ((uIcc_of_le h.1).subset h.2).2)

lemma stop_of (h : Ev (a ≤ u)) (k : Ev (u ≤ b)) : Stop a b u :=
  ((h.and k).mono fun h => Icc_subset_uIcc h)

lemma stop_pos (h : Ev (a ≤ b)) : Ev (0 ≤ b-a) :=
  h.mono fun h => sub_nonneg.mpr h

lemma stop_left_pos (h : Ev (a ≤ b)) (hu : Stop a b u) : Ev (0 ≤ u-a) :=
  stop_pos (stop_lo h hu)

lemma peak {d v : Hy (ℝ → Pair)} (r : Route a b d v) :
    ∃ p : Hy ℝ, Stop a b p ∧ ∀ t : Hy ℝ, Stop a b t → ‖d t‖ ≲ ‖d p‖ := by
  have h : Ev (∃ p ∈ uIcc a b, ∀ t ∈ uIcc a b, ‖d t‖ ≤ ‖d p‖) := by
    filter_upwards [r.ev] with _ h
    obtain ⟨p,hp,he⟩ := isCompact_uIcc.exists_isMaxOn (nonempty_uIcc) (f := fun u => ‖d u‖)
      (fun t ht => (h t ht).continuousAt.norm.continuousWithinAt)
    exact ⟨p,hp,fun t ht => he ht⟩
  obtain ⟨p,hp⟩ := ev_exists.mp h
  exact ⟨p,hp.left,fun t ht => .of_le (.of_forall (norm_nonneg _))
    ((hp.right.and ht).mono fun h => h.1 _ h.2)⟩

structure Cone (d : Hy Pair) : Prop where
  fst : Ev (0 ≤ d.1)
  snd : Ev (0 ≤ d.2)
  narrow : d.1 ≺₀ d.2

lemma cone_zero : Cone (0,0) := ⟨.of_forall le_rfl, .of_forall le_rfl,
  by change 0 ≺₀ 0; ugrow []⟩

section Law

variable {d v : Hy Pair} {R F : Hy ℝ} {m t : ℝ}

lemma pair_size (d : Hy Pair) : ‖d‖ ≐ |d.1| + |d.2| := by
  vgrow []

lemma Law.bounds (h : Law d v F R m t) :
    v.1 ≲ ‖d‖ + |R| ∧ v.2 - F ≲ ‖d‖ + |R| := by
  obtain ⟨e,he,h⟩ := h
  have b : ‖v - (0,F)‖ ≲ ‖d‖ + |R| := by
    simp_rw [sub_right_comm _ (radial m t _)] at h
    vgrow! [h,he]
  have size := pair_size (v - (0,F))
  simp only [Prod.fst_sub, sub_zero, Prod.snd_sub] at size
  constructor <;> ugrow [b,size]

lemma Law.radial (h : Law d v F R m 0) (hd : d.1 ≺₀ d.2) :
    ∃ e : Hy ℝ, e ≺₀ d.2 ∧ v.1 - κ * d.2 ≲ |e| + |R| := by
  obtain ⟨e,he,h⟩ := h
  have size := pair_size (v - Ray.radial m 0 d - (0,F))
  simp only [Prod.fst_sub, sub_zero, radial_fst, ← sub_sub] at size
  refine ⟨|e| + |d.1|, by ugrow [he,hd,pair_size d], ?_⟩
  ugrow [size,h]

end Law

section Rise

/-- Short interval, nonnegative kick bounded below by L, allowed
law error R, accumulating to less than initial separation + kick gain. -/
structure Rise (a b : Hy ℝ) (d v : Hy (ℝ → Pair)) (F : Hy (ℝ → ℝ)) (L R : Hy ℝ) : Prop where
  forward : Ev (a ≤ b)
  short : b-a ≺ 1
  route : Route a b d v
  initial : Cone (d a)
  nonneg : Ev (0 ≤ L)
  force {u : Hy ℝ} : Stop a b u → Ev (L ≤ F u)
  rate {u : Hy ℝ} : Stop a b u → (u-a)*R ≺₀ (d a).1 + (u-a)^2*L
  law {u : Hy ℝ} : Stop a b u → ∃ m, Law (d u) (v u) (F u) R m 0

namespace Rise

variable {d v : Hy (ℝ → Pair)} {F : Hy (ℝ → ℝ)} {L R : Hy ℝ}
    (h : Rise a b d v F L R)
include h

lemma first (hu : Stop a b u) : Rise a u d v F L R where
  forward := stop_lo h.forward hu
  short := by ugrow [length hu,h.short]
  route := h.route.first hu
  initial := h.initial
  nonneg := h.nonneg
  force ht := h.force (stop_of_left hu ht)
  rate ht := h.rate (stop_of_left hu ht)
  law ht := h.law (stop_of_left hu ht)

lemma radial : Route a b (fun u => (d u).1) (fun u => (v u).1) :=
  h.route.clm (ContinuousLinearMap.fst ℝ ℝ ℝ)

lemma momentum : Route a b (fun u => (d u).2) (fun u => (v u).2) :=
  h.route.clm (ContinuousLinearMap.snd ℝ ℝ ℝ)

section Control

variable {M : Hy ℝ}
  (bd : ∀ t : Hy ℝ, Stop a b t → ‖d t‖ ≲ M) (hl : (b-a)*L ≲ M)
include bd hl

private lemma small : (b-a)*R ≺₀ M := by
  vgrow [h.rate stop_right,h.short,hl,bd a stop_left]

private lemma pos_err (hu : Stop a b u) : (d u).1 ≺₀ M := by
  have ini : (d a).1 ≺₀ M := by vgrow [h.initial.narrow,bd a stop_left]
  obtain ⟨t, ht, e⟩ := (h.radial.first hu).mean
  have hs := stop_of_left hu ht
  obtain ⟨_,law⟩ := h.law hs
  have diff : (d u).1 - (d a).1 ≺₀ M := by
    ugrow [e,length hu,law.bounds.1,bd t hs,h.short,h.small bd hl]
  ugrow [diff,ini]

private lemma mom_err (hs : Stop a b s) (hu : Stop a b u) :
    ∃ t : Hy ℝ, Stop s u t ∧ ((d u).2 - (d s).2) - (u-s)*F t ≺₀ M := by
  obtain ⟨t,ht,e⟩ := (h.momentum.part hs hu).mean
  have hr := stop_part hs hu ht
  obtain ⟨_,law⟩ := h.law hr
  have e' : Ev (((d u).2 - (d s).2) - (u-s)*F t = (u-s)*((v t).2 - F t)) :=
    e.mono fun he => by rw [mul_sub,← he]
  refine ⟨t,ht,?_⟩
  ugrow [e',length_le hs hu,law.bounds.2,bd t hr,h.short,h.small bd hl]

end Control

private lemma peak_bound {p : Hy ℝ} (hp : Stop a b p)
    (hm : ∀ t : Hy ℝ, Stop a b t → ‖d t‖ ≲ ‖d p‖) :
    ‖d p‖ + |(b-a)*L| ≲ (d b).2 := by
  let M : Hy ℝ := ‖d p‖ + |(b-a)*L|
  have bp : ‖d p‖ ≲ M := by dsimp [M]; ugrow []
  have bd (t : Hy ℝ) (ht : Stop a b t) := (hm t ht).trans bp
  have hl : (b-a)*L ≲ M := by dsimp [M]; ugrow []
  by_contra hf
  change (d b).2 ≺ M at hf
  obtain ⟨t,ht,e⟩ := h.mom_err bd hl stop_left stop_right
  have gain : (b-a)*L ≺ M := by
    ugrow [e,h.force ht,h.initial.snd,hf,h.nonneg,stop_pos h.forward]
  have n : ‖d p‖ ≐ M := by unfold M at gain ⊢; ugrow [gain]
  have n' : (d p).2 ≐ M := by vgrow [n,h.pos_err bd hl hp]
  have pos : Ev (0 ≤ (d p).2) := by
    obtain ⟨t,ht,e⟩ := h.mom_err bd hl stop_left hp
    ugrow [e,n',h.force (stop_of_left hp ht),h.initial.snd,h.nonneg,stop_left_pos h.forward hp]
  obtain ⟨t,ht,e⟩ := h.mom_err bd hl hp stop_right
  apply hf
  ugrow [e,n',pos,hf,h.force (stop_of_right hp ht),h.nonneg,stop_pos (stop_hi h.forward hp)]

lemma control (hu : Stop a b u) : ‖d u‖ ≲ (d b).2 := by
  obtain ⟨_,hp,k⟩ := peak h.route
  ugrow [k u hu,h.peak_bound hp k]

lemma lower : (b-a)*L ≲ (d b).2 := by
  obtain ⟨_,hp,k⟩ := peak h.route
  ugrow [h.peak_bound hp k]

lemma snd_nn : Ev (0 ≤ (d b).2) := by
  obtain ⟨t,ht,e⟩ := h.mom_err (fun _ => h.control) h.lower stop_left stop_right
  ugrow [e,h.force ht,h.initial.snd,h.nonneg,stop_pos h.forward]

lemma narrow : (d b).1 ≺₀ (d b).2 :=
  h.pos_err (fun _ => h.control) h.lower stop_right

lemma gain {K : Hy ℝ} (hs : Stop a b s) (hk : Ev (0 ≤ K))
    (hf : ∀ t : Hy ℝ, Stop s b t → Ev (K ≤ F t)) :
    (b-s)*K ≲ (d b).2 := by
  obtain ⟨t,ht,e⟩ := h.mom_err (fun _ => h.control) h.lower hs stop_right
  vgrow [e,h.control hs,hk,hf t ht]

lemma rad_nonneg (r : Ev (R = 0)) : Ev (0 ≤ (v b).1) := by
  obtain ⟨_,law⟩ := h.law stop_right
  obtain ⟨_,he,k⟩ := law.radial h.narrow
  ugrow [h.snd_nn,he,k,r,κ_pos]

private lemma step (hs : Stop a b s) (hu : Stop a b u) (hl : Ev (s ≤ u)) :
    ∃ t : Hy ℝ, Stop s u t ∧ ∃ G : Hy ℝ, Ev (0 ≤ G) ∧ (u-s)*(d t).2 ≲ G ∧
      ∀ M : Hy ℝ, G ≲ M → (b-a)*R ≺₀ M → (d u).1 - (d s).1 - G ≺₀ M := by
  obtain ⟨t,ht,e⟩ := (h.radial.part hs hu).mean
  have ht' := stop_part hs hu ht
  obtain ⟨_,law⟩ := h.law ht'
  obtain ⟨_,he,k⟩ := law.radial (h.first ht').narrow
  refine ⟨t,ht,(u-s)*(κ*(d t).2),
    by ugrow [stop_pos hl,κ_pos,(h.first ht').snd_nn], by ugrow [κ_pos], fun M bg sm => ?_⟩
  have e' : Ev ((d u).1 - (d s).1 - (u-s)*(κ*(d t).2) =
      (u-s)*((v t).1 - κ*(d t).2)) :=
    e.mono fun h => by rw [mul_sub,← h]
  ugrow [e',length_le hs hu,k,bg,sm,he,κ_pos]

lemma open_gap {K : Hy ℝ} (hs : Stop a b s) (hk : Ev (0 ≤ K))
    (hf : ∀ t : Hy ℝ, Stop s b t → Ev (K ≤ F t))
    (hr : (b-a)*R ≺₀ (d a).1 + (b-s)^2*K) :
    Ev (0 ≤ (d b).1) ∧ (d a).1 ≲ (d b).1 ∧ (b-s)^2*K ≲ (d b).1 := by
  have hs' := stop_hi h.forward hs
  let c : Hy ℝ := (s+b)/2
  have hc : Stop s b c := by
    filter_upwards [hs'] with _ l
    rw [uIcc_of_le l]; dsimp [c]
    exact ⟨by linarith,by linarith⟩
  have hc' := stop_of_right hs hc
  obtain ⟨_,_,A,ha,_,ea⟩ := h.step stop_left hc' (stop_lo h.forward hc')
  obtain ⟨t,ht,B,hb,bt,eb⟩ := h.step hc' stop_right (stop_hi h.forward hc')
  have gt : (b-s)^2*K ≲ B := by
    have ht' := stop_of_right hc ht
    have gain := (h.first (stop_of_right hs ht')).gain
      (stop_of (stop_lo h.forward hs) (stop_lo hs' ht')) hk
      (fun r hr => hf r (stop_of_left ht' hr))
    have ineq : Ev (b-s ≤ 2*(t-s) ∧ b-s ≤ 2*(b-c)) := by
      filter_upwards [stop_lo (stop_hi h.forward hc') ht] with _ l
      dsimp [c] at *
      constructor <;> linarith
    ugrow [bt,gain,ineq.left,ineq.right,stop_pos hs']
  let M : Hy ℝ := A + B + (d a).1
  have ia := h.initial.fst
  have sm : (b-a)*R ≺₀ M := by dsimp [M]; ugrow [ha,hb,ia,gt,hr]
  specialize ea M (by dsimp [M]; ugrow [ha,hb,ia]) sm
  specialize eb M (by dsimp [M]; ugrow [ha,hb,ia]) sm
  unfold M at ea eb
  have p : Ev (0 ≤ (d b).1) := by ugrow [ea,eb,ia,ha,hb]
  exact ⟨p, by ugrow [ea,eb,ia,ha,hb], by ugrow [ea,eb,ia,ha,hb,gt]⟩

lemma success : Cone (d b) ∧ (d a).1 ≲ (d b).1 ∧ (b-a)^2*L ≲ (d b).1 := by
  have w := h.open_gap stop_left h.nonneg (fun _ => h.force)
    (h.rate stop_right)
  exact ⟨⟨w.1,h.snd_nn,h.narrow⟩,w.2⟩

end Rise

end Rise

/-- Late interval, following the flat reference. -/
structure After (a : Hy ℝ) (d v : Hy (ℝ → Pair)) (R : Hy ℝ) : Prop where
  cut : a ≈≫ 0
  route : Route a uEnd d v
  initial : Cone (d a)
  rate : R ≺ (d a).1
  law {u : Hy ℝ} {t : ℝ} : Stop a uEnd u → u ≈≫ t → Law (d u) (v u) 0 R 0 t

namespace After

variable {d v : Hy (ℝ → Pair)} {R : Hy ℝ}
    (h : After a d v R)
include h

lemma len : uEnd-a ≲ 1 := by ugrow [scalar h.cut]

lemma forward : Ev (a ≤ uEnd) :=
  (h.cut.ev_lt (Near.const uEnd) (by unfold uEnd; norm_num)).mono fun h => h.le

lemma shadow (hu : Stop a uEnd u) : ∃ t ∈ Icc (0 : ℝ) uEnd, u ≈≫ t := by
  rw [← uIcc_of_le (by unfold uEnd; norm_num : 0 ≤ uEnd)]
  exact shadowStop h.cut (Near.const uEnd) hu

lemma pos0 : Ev (0 < (d a).2) := by
  ugrow [h.initial.snd,h.initial.narrow,h.rate]

lemma tiny_gap (hu : Stop a uEnd u) (ht : u ≈≫ 0) : Ev (0 < (d u).1) := by
  have r : Rise a u d v (fun _ => 0) 0 R :=
    ⟨stop_lo h.forward hu, by ugrow [close ht h.cut], h.route.first hu,
      h.initial, .of_forall le_rfl, fun _ => .of_forall le_rfl, fun hs => by
        simp only [mul_zero,add_zero]
        ugrow [length (stop_of_left hu hs),h.rate,h.len],
      fun hs => ⟨_,h.law (stop_of_left hu hs) (slideStop h.cut ht hs)⟩⟩
  ugrow [r.success.1.fst,r.success.2.1,h.rate]

lemma size (hu : Stop a uEnd u) : ‖d u‖ ≲ (d a).2 := by
  refine h.route.bound_all (by vgrow [h.initial.narrow]) (fun s hs => ?_) hu
  obtain ⟨_,_,ht⟩ := h.shadow hs
  ugrow [(h.law hs ht).bound,h.len,h.rate,h.initial.narrow]

lemma defect (hu : Stop a uEnd u) :
    ‖v u - radial 0 u (d u)‖ ≺ (d a).2 := by
  obtain ⟨t,_,ht⟩ := h.shadow hu
  obtain ⟨_,he,hv⟩ := h.law hu ht
  simp only [Prod.mk_zero_zero,sub_zero] at hv
  have eq : Ev (v u - radial 0 u (d u) =
      (v u - radial 0 t (d u)) - (radial 0 u - radial 0 t) (d u)) :=
    .of_forall (by intro; rw [_root_.sub_apply]; abel)
  vgrow [eq,slides_iff.mp (radial_lim 0 ht),he,hv,h.rate,h.initial.narrow,h.size hu]

lemma norm_ini : (d a).2⁻¹ • d a ≈≫ (0,1) := by
  have e : Ev (((d a).2⁻¹ * (d a).1,1) = (d a).2⁻¹ • d a) :=
    h.pos0.mono fun h => Prod.ext rfl (inv_mul_cancel₀ h.ne').symm
  exact ((near_zero_iff.mpr (by ugrow [h.initial.narrow])).prodMk (Near.const 1)).congr e

lemma normalized (hu : Stop a uEnd u) {t : ℝ} (ht : u ≈≫ t) :
    (d a).2⁻¹ • d u ≈≫ impulse t := by
  have r : Route a uEnd (fun s => (d a).2⁻¹ • d s) (fun s => (d a).2⁻¹ • v s) :=
    h.route.clm ((d a).2⁻¹ • ContinuousLinearMap.id ℝ Pair)
  have k : Route a uEnd impulse (fun s => radial 0 s (impulse s)) :=
    fun _ _ => .of_forall (impulse_deriv _)
  refine closer (impulse_lim ht) (linear_tiny
    (u:=u) (x:=fun s => (d a).2⁻¹ • d s - impulse s) (r.sub k) h.len ?_ (radial 0) (fun s hs => ?_) hu)
  · exact close h.norm_ini (by rw [← impulse_ini]; exact impulse_lim h.cut)
  · obtain ⟨_,_,ht⟩ := h.shadow hs
    refine ⟨whole (radial_lim 0 ht),?_⟩
    simp only [map_sub, map_smul, sub_sub_sub_cancel_right, ← smul_sub]
    vgrow [h.defect hs,h.len]

lemma positive (hu : Stop a uEnd u) : Ev (0 < (d u).1) := by
  obtain ⟨_,⟨ht,b⟩,hs⟩ := h.shadow hu
  rcases ht.eq_or_lt with e|ht
  · exact h.tiny_gap hu (e.symm ▸ hs)
  have p : Ev (0 < (d a).2⁻¹ * (d u).1) :=
    (h.normalized hu hs).fst.ev_pos (impulse_pos ⟨ht,b⟩)
  ugrow [p,h.pos0]

end After

section Wind

/-- Center trajectory launched at longitude z. -/
def spoke (g : Form) (a σ z : ℝ) := path g a (ring z σ)

@[simp] lemma spoke_self (g : Form) (a σ z : ℝ) : spoke g a σ z a = ring z σ := path_self ..

lemma spoke_run {g : Hy Form} {σ z : Hy ℝ} (h : Trip g a (ring z σ) b) :
    Run g a b (spoke g a σ z) := h.run

lemma ring_lim {z : Hy ℝ} {w : ℝ} (hz : z ≈≫ w) (σ : ℝ) :
    ring z σ ≈≫ ring w σ := by
  unfold ring
  exact axial_lim hz σ (Near.const _)

lemma ring_tracked {x : Hy State} {σ z : ℝ} (hx : x ≈≫ ring z σ) :
    Tracks x σ 0 := ⟨z, by rw [phase_zero]; unfold ring at hx; exact hx⟩

lemma away_ring (σ z : ℝ) : away σ (ring z σ) = 0 := by rw [away,ring,off_axial,sub_self]

/-- Conditions on the early stage. f plays the role of
a local extension of g, with manifest symmetry. -/
structure Wind (g f : Hy Form) (a b S K : Hy ℝ) : Prop where
  begin : a ≈≫ 0
  stop : b ≈≫ 0
  forward : Ev (a ≤ b)
  strength : Ev (0 ≤ K)
  halo {u : Hy ℝ} : Stop a b u → ∀ σ z, Halo g u (model 1 0) 0 (ring z σ)
  frame {u : Hy ℝ} : Stop a b u → Frame g u f 0 1 0
  opens {u : Hy ℝ} {x : Hy State} :
    Stop a b u → Tracks x (-1) 0 →
    Ev (0 ≤ drive f u x ∧ (S ≤ u → K ≤ drive f u x))

attribute [local irreducible] spoke

namespace Wind

variable {g f : Hy Form} {S K : Hy ℝ} (h : Wind g f a b S K)
include h

lemma tiny : b-a ≺ 1 := by ugrow [close h.stop h.begin]

variable {z : Hy ℝ} {w : ℝ}

lemma lim (σ : ℝ) (hz : z ≈≫ w) (hu : Stop a b u) :
    spoke g a σ z u ≈≫ ring w σ := by
  unfold spoke
  exact (short (ring_lim hz σ) h.tiny (fun _ ht => ⟨_,_,h.halo ht σ w⟩)).2 _ hu

lemma trip (σ : ℝ) (hz : z ≲ 1) : Trip g a (ring z σ) b := by
  obtain ⟨w,hw⟩ := limit hz
  exact (short (ring_lim hw σ) h.tiny (fun _ ht => ⟨_,_,h.halo ht σ w⟩)).1

lemma run (σ : ℝ) (hz : z ≲ 1) : Run g a b (spoke g a σ z) :=
  spoke_run (h.trip σ hz)

lemma tracks (σ : ℝ) (hz : z ≲ 1) (hu : Stop a b u) : Tracks (spoke g a σ z u) σ 0 := by
  obtain ⟨_,hw⟩ := limit hz
  exact ring_tracked (h.lim σ hw hu)

lemma axis (σ : ℝ) (hz : z ≲ 1) (hu : Stop a b u) :
    ‖away σ (spoke g a σ z u)‖ ≲ 0 := by
  refine (h.run σ hz).away_bound (E:=0) (by ugrow [h.tiny]) ?_ (by ugrow [])
    (fun _ ht => ⟨_,_,h.tracks σ hz ht,_,h.frame ht⟩) hu
  simp only [spoke_self,away_ring,norm_zero]
  exact .zero

lemma radial (σ : ℝ) {w : Hy ℝ} (hz : z ≲ 1) (hw : w ≲ 1) (hu : Stop a b u) :
    Ev (vp (spoke g a σ z u) = vp (spoke g a σ w u)) := by
  have e : ‖gap (spoke g a σ w u) (spoke g a σ z u)‖ ≲ 0 := by
    refine ((h.run σ hw).split (h.run σ hz)).bound_all ?_ (fun t ht => ?_) hu
    · simp only [spoke_self,gap]
      unfold ring; simp only [vp_axial,sub_self,norm_zero]
      exact .zero
    · have fr := h.frame ht
      have tx := h.tracks σ hw ht
      have ty := h.tracks σ hz ht
      have cent : ‖center f t σ (spoke g a σ z t) - center f t σ (spoke g a σ w t)‖ ≲
          ‖gap (spoke g a σ w t) (spoke g a σ z t)‖ := by
        refine ((fr.halo σ 0).lip
          (axial_lim (Near.const 0) σ tx.vp_lim) (axial_lim (Near.const 0) σ ty.vp_lim)).trans ?_
        have eq (p q : Pair) : axial 0 σ p - axial 0 σ q = inject (p-q) := by
          change _ = axial 0 0 _
          ext i <;> fin_cases i <;> simp [axial]
        simp only [eq,gap]
        vgrow []
      let x : Hy State := spoke g a σ w t
      let y : Hy State := spoke g a σ z t
      have ev : Ev (driftGap g t x y =
          vp ((center f t σ y - center f t σ x) +
            ((vector g (t,y) - center f t σ y) - (vector g (t,x) - center f t σ x)))) := .of_forall (by
        intro
        simp only [driftGap,gap,map_add,map_sub]; abel)
      unfold x y at ev
      vgrow [ev,cent,fr.project tx,fr.project ty,h.axis σ hw ht,h.axis σ hz ht,h.tiny]
  have p : Ev (‖gap (spoke g a σ w u) (spoke g a σ z u)‖ = 0) := by ugrow [e]
  simpa [gap,sub_eq_zero] using p

variable {z' : Hy ℝ} (hz : z ≲ 1) (hz' : z' ≲ 1)
local notation "A" => spoke g a 1 z
local notation "B" => spoke g a (-1) z'
include hz hz'

lemma noise_zero (hu : Stop a b u) : noise (A u) (B u) ≲ 0 :=
  (h.axis 1 hz hu).add (h.axis (-1) hz' hu)

lemma rise :
    Rise a b (fun t => gap (A t) (B t)) (fun t => driftGap g t (A t) (B t))
      (fun t => drive f t (B t)) 0 0 where
  forward := h.forward
  short := h.tiny
  route := (h.run 1 hz).split (h.run (-1) hz')
  initial := by
    simp only [gap, spoke_self]
    unfold ring
    simp only [vp_axial, sub_self]
    exact cone_zero
  nonneg := .of_forall le_rfl
  force hu := (h.opens hu (h.tracks (-1) hz' hu)).left
  law hu := ⟨_,(h.frame hu).law
    (h.tracks 1 hz hu) (h.tracks (-1) hz' hu) .zero (h.noise_zero hz hz' hu)⟩
  rate _ := by ugrow []

lemma cone (hu : Stop a b u) : Cone (gap (A u) (B u)) :=
  ((h.rise hz hz').first hu).success.1

lemma mono (hs : Stop a b s) (hu : Stop a b u) (hl : Ev (s ≤ u)) :
    Ev ((gap (A s) (B s)).1 ≤ (gap (A u) (B u)).1) := by
  have r := h.rise hz hz'
  obtain ⟨_,ht,e⟩ := (r.radial.part hs hu).mean
  ugrow [e,(r.first (stop_part hs hu ht)).rad_nonneg (.of_forall rfl),stop_pos hl]

lemma gain (hu : Stop a b u) (ha : Ev (a ≤ S)) (hs : Ev (S ≤ u)) :
    (u-S)^2*K ≲ (gap (A u) (B u)).1 := by
  refine (((h.rise hz hz').first hu).open_gap (stop_of ha hs) h.strength
    (fun t ht => ?_) (by ugrow [])).2.2
  have t' := stop_of_left hu (stop_of_right (stop_of ha hs) ht)
  exact ev_imp.mp (h.opens t' (h.tracks (-1) hz' t')).right (stop_lo hs ht)

end Wind

end Wind

section Transfers

/-- Lower bound H and tolerance N are carried across a stage. -/
structure Carry (x y : Hy State) (H N : Hy ℝ) : Prop where
  cone : Cone (gap x y)
  gain : H ≲ (gap x y).1
  clean : noise x y ≲ N

lemma Carry.pos {x y : Hy State} {H N : Hy ℝ} (h : Carry x y H N) (hp : Ev (0 < H)) :
    Ev (0 < (gap x y).1) := by ugrow [h.gain,h.cone.fst,hp]

def push (J : ℝ) (y : State) := 2 * (J * (3*(vp y).1^2))

lemma push_pos {y : Hy State} {J : Hy ℝ} (hy : Tracks y (-1) 0) (h : Ev (0 ≤ J)) :
    Ev (J/2 ≤ push J y) := by
  have hx := hy.vp_lim
  rw [phase_zero] at hx
  have hp : Ev (1/4 < 3*(vp y).1^2) :=
    (Near.const _).ev_lt ((Near.const 3).mul (hx.fst.pow 2)) (by norm_num)
  filter_upwards [hp,h] with _ hp h
  unfold push; nlinarith [mul_le_mul_of_nonneg_left hp.le h]

lemma Reading.law {g : Hy Form} {t l : ℝ} {m J R : Hy ℝ}
    (h : Reading g u t m J R) (hl : m ≈≫ l)
    {x y : Hy State} (hx : Tracks x 1 t) (hy : Tracks y (-1) t) (hn : noise x y ≲ R) :
    Law (gap x y) (driftGap g u x y) (push J y) R l t := by
  simpa only [drive,model_kick,push] using (h.frame hl).law hx hy (.refl _) hn

def Reads (g : Hy Form) (u : Hy ℝ) (t : ℝ) (J R : Hy ℝ) :=
  ∃ m : Hy ℝ, Reading g u t m J R

structure PairRun (g : Hy Form) (a c : Hy ℝ) (x y : Hy (ℝ → State)) : Prop where
  cut : c ≈≫ 0
  short : c-a ≺ 1
  mid : Stop a uEnd c
  left : Run g a uEnd x
  right : Run g a uEnd y
  tracks {u : Hy ℝ} {t : ℝ} : Stop a uEnd u → u ≈≫ t → Tracks (x u) 1 t ∧ Tracks (y u) (-1) t

namespace PairRun

variable {g : Hy Form} {x y : Hy (ℝ → State)} (p : PairRun g a c x y)
  {H N J R : Hy ℝ}
include p

lemma zero (hu : Stop a c u) : u ≈≫ 0 :=
  closer p.cut (by ugrow [p.short,length_le stop_right hu])

lemma early (hu : Stop a c u) : Tracks (x u) 1 0 ∧ Tracks (y u) (-1) 0 :=
  p.tracks (stop_of_left p.mid hu) (p.zero hu)

/-- Through a pulse or gap. -/
lemma step (ini : Carry (x s) (y s) H N)
    (hs : Stop a c s) (hb : Stop a c b) (le : Ev (s ≤ b)) (hJ : Ev (0 ≤ J))
    (lo : N ≲ R) (hi : (b-s)*R ≲ N)
    (rate : ∀ u : Hy ℝ, Stop s b u → (u-s)*R ≺₀ |H| + (u-s)^2*J)
    (hr : ∀ u : Hy ℝ, Stop s b u → Reads g u 0 J R)
    (u : Hy ℝ) (hu : Stop s b u) :
    Carry (x u) (y u) H N ∧ (u-s)^2*J ≲ (gap (x u) (y u)).1 ∧
    (gap (x s) (y s)).1 ≲ (gap (x u) (y u)).1 := by
  have left := p.left.part (stop_of_left p.mid hs) (stop_of_left p.mid hb)
  have right := p.right.part (stop_of_left p.mid hs) (stop_of_left p.mid hb)
  have tiny : b-s ≺ 1 := by ugrow [length_le hs hb,p.short]
  have tracks {t : Hy ℝ} (ht : Stop s b t) := p.early (stop_part hs hb ht)
  have clean {t : Hy ℝ} (ht : Stop s b t) : noise (x t) (y t) ≲ N := by
    refine left.noise_bound right (by ugrow [tiny]) ini.clean hi (fun t ht => ?_) ht
    obtain ⟨_,k⟩ := hr t ht
    obtain ⟨_,_,m⟩ := k.limit
    exact ⟨_,_,(tracks ht).1,(tracks ht).2,_,k.frame m⟩
  have r : Rise s b (fun t => gap (x t) (y t)) (fun t => driftGap g t (x t) (y t))
      (fun t => push J (y t)) (J/2) R := by
    refine ⟨le,tiny,left.split right,ini.cone,by ugrow [hJ],
      fun ht => push_pos (tracks ht).2 hJ, ?_, ?_⟩
    · intro t ht; ugrow [rate t ht,hJ,ini.gain,ini.cone.fst]
    · intro t ht
      obtain ⟨_,k⟩ := hr t ht
      obtain ⟨_,_,m⟩ := k.limit
      exact ⟨_,k.law m (tracks ht).1 (tracks ht).2 ((clean ht).trans lo)⟩
  obtain ⟨cone,low,gain⟩ := (r.first hu).success
  exact ⟨⟨cone,ini.gain.trans low,clean hu⟩,by ugrow [gain],low⟩

lemma finish (ini : Cone (gap (x c) (y c))) (clean : noise (x c) (y c) ≲ R)
    (pos : R ≺ (gap (x c) (y c)).1)
    (hr : ∀ (u : Hy ℝ) (t : ℝ), Stop c uEnd u → u ≈≫ t → Reading g u t 0 0 R)
    (hu : Stop c uEnd u) :
    Ev (0 < (gap (x u) (y u)).1) := by
  have left := p.left.part p.mid stop_right
  have right := p.right.part p.mid stop_right
  have len : uEnd-c ≲ 1 := by ugrow [scalar p.cut]
  have n {u : Hy ℝ} (hu : Stop c uEnd u) : noise (x u) (y u) ≲ R := by
    refine left.noise_bound (E:=R) right len clean (by ugrow [len]) (fun u hu => ?_) hu
    obtain ⟨_,_,ht⟩ := shadowStop p.cut (Near.const uEnd) hu
    obtain ⟨hx,hy⟩ := p.tracks (stop_of_right p.mid hu) ht
    exact ⟨_,_,hx,hy,_,(hr _ _ hu ht).frame (Near.const _)⟩
  have r : After c (fun t => gap (x t) (y t)) (fun t => driftGap g t (x t) (y t)) R := by
    refine ⟨p.cut,left.split right,ini,pos,?_⟩
    intro u t hu ht
    obtain ⟨hx,hy⟩ := p.tracks (stop_of_right p.mid hu) ht
    simpa [push] using (hr u t hu ht).law (Near.const _) hx hy (n hu)
  exact r.positive hu

end PairRun

end Transfers

def launch (U : ℝ) := -U/4
def a₁ (U e : ℝ) := 2*U-e^2
def b₁ (U e : ℝ) := 2*U+e^2
def a₂ (U e : ℝ) := 4*U-e^2
def b₂ (U e : ℝ) := 4*U+e^2

/-- The pulse-game hypotheses. J **includes** e². -/
structure Weather (g f : Hy Form) (U e J : Hy ℝ) : Prop where
  pos : Ev (0 < U)
  small : U ≺ 1
  eps : Ev (0 < e)
  tiny : e^(0.001:ℝ) ≺ U
  shift : Ev (e^(2.001:ℝ) ≤ J)
  pre : Wind g f (launch U) (a₁ U e) (0.25*U) (0.1*e^(2.2:ℝ))
  pulse₁ {u : Hy ℝ} : Stop (a₁ U e) (b₁ U e) u → Reads g u 0 0 (e^(0.99:ℝ))
  gap_read {u : Hy ℝ} : Stop (b₁ U e) (a₂ U e) u → Reads g u 0 J (e^(2.18:ℝ))
  pulse₂ {u : Hy ℝ} : Stop (a₂ U e) (b₂ U e) u → Reads g u 0 0 (e^(0.99:ℝ))
  late {u : Hy ℝ} {t : ℝ} : Stop (b₂ U e) uEnd u → u ≈≫ t → Reading g u t 0 0 (e^(2.07:ℝ))

lemma Reads.halo {g : Hy Form} {J R : Hy ℝ}
    (h : Reads g u 0 J R) (σ z : ℝ) :
    ∃ m ∈ Icc (0 : ℝ) 1, Halo g u (model m 0) 0 (ring z σ) := by
  obtain ⟨_,k⟩ := h
  obtain ⟨_,hm,m⟩ := k.limit
  exact ⟨_,hm,by simpa only [phase_zero,ring] using k.halo m σ z⟩

local macro "tide" "[" hs:term,* "]" : tactic =>
  `(tactic| (filter_upwards [$hs,*]; intro; rlinear (expand := [Set.uIcc, launch,a₁,b₁,a₂,b₂,uEnd])))

namespace Weather

variable {g f : Hy Form} {U e J : Hy ℝ} (h : Weather g f U e J)
include h

local notation "A₁" => a₁ U e
local notation "A₂" => a₂ U e
local notation "B₁" => b₁ U e
local notation "B₂" => b₂ U e
local notation "D" => launch U

lemma etiny : e ≺ 1 := by ugrow [h.eps,h.tiny,h.small]

lemma limits : Ev (0 < e^2 ∧ e^2 < U/100 ∧ U < 0.001) :=
  ev_and.mpr ⟨by ugrow [h.eps], ev_and.mpr
    ⟨by ugrow [h.pos,h.eps,h.etiny,h.tiny], by ugrow [h.small]⟩⟩

lemma cut : B₂ ≈≫ 0 :=
  near_zero_iff.mpr (by unfold b₂; ugrow [h.etiny,h.small])

lemma mid : Stop D uEnd B₂ := by tide [h.limits]

omit h in
lemma stages (hu : Stop D B₂ u) :
    Stop D A₁ u ∨ Stop A₁ B₁ u ∨ Stop B₁ A₂ u ∨ Stop A₂ B₂ u :=
  (splitStop A₁ hu).imp_right fun l =>
    (splitStop B₁ l).imp_right fun k => splitStop A₂ k

lemma early (hu : Stop D B₂ u) (σ z : ℝ) :
    ∃ m ∈ Icc (0 : ℝ) 1, Halo g u (model m 0) 0 (ring z σ) := by
  rcases stages hu with k|k|k|k
  · exact ⟨_,right_mem_Icc.mpr zero_le_one,h.pre.halo k σ z⟩
  · exact (h.pulse₁ k).halo σ z
  · exact (h.gap_read k).halo σ z
  · exact (h.pulse₂ k).halo σ z

lemma ground {σ z : ℝ} (hs : σ^2 = 1) {x : Hy State} (hx : x ≈≫ ring z σ) :
    Ground g D x B₂ σ z where
  sign := hs
  init := hx
  start := h.pre.begin
  cut := h.cut
  between := h.mid
  early hu := h.early hu σ z
  late hu ht := by
    rw [Ref.ray,← phasePoint]
    exact (h.late hu ht).halo (Near.const 0) σ _

variable {z w : Hy ℝ} (hz : z ≲ 1) (hw : w ≲ 1)
local notation "X" => spoke g D 1 z
local notation "Y" => spoke g D (-1) w
include hz hw

lemma runs : PairRun g D B₂ X Y := by
  obtain ⟨_,hz⟩ := limit hz
  obtain ⟨_,hw⟩ := limit hw
  have x := h.ground (by norm_num) (ring_lim hz 1)
  have y := h.ground (by norm_num) (ring_lim hw (-1))
  refine ⟨x.cut,x.tiny,x.between,spoke_run x.trip,spoke_run y.trip,?_⟩
  intro _ _ hu ht
  have a := x.near hu ht
  have b := y.near hu ht
  rw [Ref.ray,← phasePoint] at a b
  unfold spoke
  exact ⟨⟨_,a⟩,⟨_,b⟩⟩

local notation "H" => e^(2.21:ℝ)
local notation "N" => e^(2.18:ℝ)
local notation "R" => e^(0.99:ℝ)

lemma start (hu : Stop D A₁ u) (ht : Ev (U/2 ≤ u)) :
    Carry (X u) (Y u) H N := by
  refine ⟨h.pre.cone hz hw hu, ?_, ?_⟩
  · have l := h.pre.gain hz hw hu (by tide [h.limits]) (by tide [h.limits,ht])
    have low : Ev (U ≤ 4*(u-0.25*U)) := by tide [ht]
    ugrow [h.eps,h.pos,h.tiny,h.etiny,l,low]
  · ugrow [h.pre.noise_zero hz hw hu]

lemma pulse (ini : Carry (X s) (Y s) H N)
    (hs : Stop D B₂ s) (hb : Stop D B₂ b) (hl : Ev (b-s = 2*e^2))
    (hr : ∀ u : Hy ℝ, Stop s b u → Reads g u 0 0 R)
    (hu : Stop s b u) :
    Carry (X u) (Y u) H N ∧ (gap (X s) (Y s)).1 ≲ (gap (X u) (Y u)).1 := by
  have k := (h.runs hz hw).step ini hs hb (by tide [hl,h.limits]) (.of_forall le_rfl)
    («R» := R) (J:=0) (by ugrow [h.eps,h.etiny]) (by ugrow [h.eps,h.etiny,hl])
    (fun u hu => by ugrow [length hu,h.eps,h.etiny,hl]) hr u hu
  exact ⟨k.1,k.2.2⟩

lemma first (hu : Stop A₁ B₁ u) : Carry (X u) (Y u) H N :=
  (h.pulse hz hw (h.start hz hw stop_right (by tide [h.limits]))
    (by tide [h.limits]) (by tide [h.limits]) (by tide [h.limits]) (fun _ => h.pulse₁) hu).1

lemma middle (hu : Stop B₁ A₂ u) :
    Carry (X u) (Y u) H N ∧ (u-B₁)^2*J ≲ (gap (X u) (Y u)).1 := by
  have l : A₂-B₁ ≲ 1 := by unfold a₂ b₁; ugrow [h.etiny,h.small]
  have k := (h.runs hz hw).step (h.first hz hw stop_right) (b:=A₂) (J:=J) («R» := N)
    (by tide [h.limits]) (by tide [h.limits]) (by tide [h.limits])
    (by ugrow [h.shift,h.eps]) (.refl _) (by ugrow [l])
    (fun _ _ => by ugrow [h.eps,h.etiny,h.shift]) (fun _ => h.gap_read) u hu
  exact ⟨k.1,k.2.1⟩

lemma second (hu : Stop A₂ B₂ u) :
    Carry (X u) (Y u) H N ∧ e^(2.07:ℝ) ≺ (gap (X u) (Y u)).1 := by
  obtain ⟨m,gain⟩ := h.middle hz hw stop_right
  obtain ⟨k,low⟩ := h.pulse hz hw m (by tide [h.limits]) stop_right (by tide [h.limits])
    (fun _ => h.pulse₂) hu
  have l : Ev (U ≤ A₂-B₁) := by tide [h.limits]
  exact ⟨k,by ugrow [gain,l,low,h.shift,h.tiny,h.eps,h.pos,h.etiny]⟩

/-- The negative-sheet rays are strictly further in v from here on. -/
theorem separation (hu : Stop D uEnd u) (ht : Ev (U/2 ≤ u)) :
    Ev (0 < (gap (X u) (Y u)).1) := by
  rcases splitStop B₂ hu with l|r
  · have hp : Ev (0 < H) := by ugrow [h.eps]
    rcases stages l with k|k|k|k
    · exact (h.start hz hw k ht).pos hp
    · exact (h.first hz hw k).pos hp
    · exact (h.middle hz hw k).1.pos hp
    · exact (h.second hz hw k).1.pos hp
  · obtain ⟨ini,rate⟩ := h.second hz hw stop_right
    exact (h.runs hz hw).finish ini.cone (by ugrow [ini.clean,h.eps,h.etiny]) rate
      (fun _ _ => h.late) r

end Weather

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray
