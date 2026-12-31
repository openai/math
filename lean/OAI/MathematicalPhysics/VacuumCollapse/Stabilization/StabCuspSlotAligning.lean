module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspAlign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open scoped Extensions.Matrix

/-!
# Osculating lenses in aligned cusp slots

Following Hc4, V.F3.1. Verify `AlignAPI`.

* Replacing a conformal frame path by its quadratic osculant
  reduces all slice readings (including the second jet for a push)
  to the instantaneous slot model, at no cost in spatial derivatives.
* The frame velocity reproduces the geodesic aligning field, via
  agreement with the finite tape. Differentiating vertically gives the
  linearized field; differentiating horizontally on a non-degenerate
  motion recovers the true slot acceleration.
* The aligned principal coefficients obey the `Targets` identities
  (in particular the vv, mixed properties of V.F3.1), pointwise.
  Since the *velocity* law suffices for those identities, differentiating
  a family of instantaneous slices gives the full linearized targets
  even where no time-acceleration law is available.
-/

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

namespace Branching.Cusp.SlotDesk
open SmoothBranching.Extensions Stabilization
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Cusp

open Stabilization.Branching.Frame SmoothBranching.Frame _root_.Set _root_.Filter SmoothBranching.Weyl Stabilization.Branching.WJ SmoothBranching.WJ Stabilization.Branching.EAlg SmoothBranching.EAlg
open SmoothBranching.Ground (Span)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

variable {θ : Turf} {m n : ℕ}

theorem room (h : θ.Valid) : 2 ≤ θ.a ∧ θ.a+200 ≤ N θ := by
  unfold N
  constructor <;> upar at h.tower

theorem buffer_room (h : θ.Valid) : θ.a+2 ≤ buffer θ := by
  have := room h; unfold buffer; omega

theorem nat_infty : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top

/-! ## Calculus helpers -/

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ∞ω} {p : E}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.ContDiffAt.slotComp {f : E → F} {g : F → G} {y : F}
    (hg : ContDiffAt ℝ k g y) (hf : ContDiffAt ℝ k f p) (h : f p = y) :
    ContDiffAt ℝ k (fun x => g (f x)) p := by subst y; exact hg.comp p hf

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.ContDiffAt.slotHD {f : ℝ → E} {g : E → F} {v : E} {t : ℝ}
    (hg : ContDiffAt ℝ ∞ g p) (hf : HasDerivAt f v t) (h : f t = p) :
    HasDerivAt (fun x => g (f x)) (fderiv ℝ g p v) t := by
  subst p; exact (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hf

theorem hd_line (x v : E) : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

theorem jet_two {f g : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (h : f x = g x) (h₁ : deriv f x = deriv g x)
    (h₂ : deriv (deriv f) x = deriv (deriv g) x) : EqJet 2 f g x := by
  refine ⟨by simpa, by simpa, fun i hi => ?_⟩
  ext : 1
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  interval_cases i
  · simp [h]
  · simp [h₁]
  · rw [iteratedDeriv_succ', iteratedDeriv_succ' (f:=g)]
    simp [h₂]

section
variable {f g : V 4 → E} {x : V 4}

theorem jet_j1 (h : EqJet (n+1) f g x) : EqJet n (j1 f) (j1 g) x :=
  (h.of_le (Nat.le_succ _)).prodMk (.pi fun i => h.pd i)

theorem jet_j2 (h : EqJet (n+2) f g x) : EqJet n (j2 f) (j2 g) x :=
  (jet_j1 (h.of_le (Nat.le_succ _))).prodMk (.pi fun i => .pi fun j => (h.pd j).pd i)

theorem j1_shift (f : V 4 → E) (b x) :
    j1 f (b+x) = j1 (fun y => f (b+y)) x :=
  Prod.ext rfl (funext fun i => (congrFun (Taylor.pds_translate [i] b) x).symm)

theorem j2_shift (f : V 4 → E) (b x) :
    j2 f (b+x) = j2 (fun y => f (b+y)) x :=
  Prod.ext (j1_shift f b x)
    (funext fun i => funext fun j => (congrFun (Taylor.pds_translate [i,j] b) x).symm)

theorem j2_const_add (f : V 4 → E) (b : E) (x) :
    j2 (fun y => b + f y) x = ((b + f x, (j2 f x).1.2), (j2 f x).2) := by
  have hp (j) : pd j (fun y => b + f y) = pd j f := funext fun _ => pd_const_add b
  exact Prod.ext (Prod.ext rfl (funext fun j => congrFun (hp j) x))
    (funext fun i => funext fun j => congrFun (congrArg (pd i) (hp j)) x)

end

theorem cd_j2 {f : E → V 4 → F} {y : E × V 4}
    (hf : ContDiffAt ℝ (k+2) (Function.uncurry f) y) :
    ContDiffAt ℝ k (fun z => j2 (f z.1) z.2) y :=
  ((hf.of_le le_self_add).prodMk
    (contDiffAt_pi.mpr fun i => Jar.cd_pds (l := [i]) (hf.of_le (by gcongr; simp)))).prodMk
  (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    Jar.cd_pds (l := [i,j]) (by simpa))

/-! ## Slot shots -/

section
variable {a : ℕ}

theorem path_zero (s : Shot a) : s.path 0 = s.1 := by simp [Shot.path]

theorem path_deriv (s : Shot a) (t) :
    HasDerivAt s.path (s.2.1 + t • s.2.2) t := by
  have ht : HasDerivAt (fun x : ℝ => x^2 / 2) t t := by
    have h := ((hasDerivAt_id' t).pow 2).div_const 2
    norm_num at h
    exact h
  have h := (((hasDerivAt_id' t).smul_const s.2.1).const_add s.1).add (ht.smul_const s.2.2)
  rw [one_smul] at h
  exact h

theorem cd_path {s : E → Shot a} {t : E → ℝ}
    (hs : ContDiffAt ℝ k s p) (ht : ContDiffAt ℝ k t p) :
    ContDiffAt ℝ k (fun x => (s x).path (t x)) p :=
  (hs.fst.add (ht.smul hs.snd.fst)).add (((ht.pow 2).div_const 2).smul hs.snd.snd)

theorem cd_pull {s : Shot a} (ho : s.1.OK) (x : V 3) :
    ContDiffAt ℝ ∞ (fun v : Shot a × V 3 => v.1.pull v.2) (s,x) := by
  let y := tx 0 (s.1.X x)
  have ht : ContDiffAt ℝ (∞+2) (fun v : Shot a × V 4 => v.2 0) (s,y) :=
    contDiffAt_pi.mp contDiffAt_snd 0
  have hh : (s.path (y 0)).OK := by simpa [y, path_zero]
  have h : ContDiffAt ℝ (∞+2) (Function.uncurry (fun v : Shot a => unchart v.path)) (s,y) :=
    ht.tx (Slot.cd_inv (cd_path contDiffAt_fst ht) contDiffAt_snd.sp hh)
  exact (cd_j2 h).comp (s,x) (contDiffAt_fst.prodMk (contDiffAt_const.tx
    (Slot.cd_X contDiffAt_fst.fst contDiffAt_snd)))

variable {f : ℝ → Slot a} {t : ℝ}

theorem jet_path (hc : ContDiffAt ℝ 2 f t) :
    EqJet 2 (fun x => f (t+x)) (Shot.ofPath f t).path 0 := by
  refine jet_two (hc.slotComp (contDiffAt_const.add contDiffAt_id) (add_zero t))
    (cd_path contDiffAt_const contDiffAt_id) ?_ ?_ ?_
  · simp [path_zero, Shot.ofPath]
  · rw [deriv_comp_const_add, add_zero, (path_deriv ..).deriv, zero_smul, add_zero]
    rfl
  · rw [show deriv (fun x => f (t+x)) = _ from funext (deriv_comp_const_add f t),
      deriv_comp_const_add, add_zero,
      show deriv (Shot.ofPath f t).path = _ from funext fun x => (path_deriv _ x).deriv,
      (hd_line ..).deriv]
    rfl

theorem unchart_jet (ho : (f t).OK) (hc : ContDiffAt ℝ 2 f t) (x : V 3) :
    j2 (unchart f) (tx t ((f t).X x)) =
      let j := (Shot.ofPath f t).pull x
      ((tx t x, j.1.2), j.2) := by
  let s := Shot.ofPath f t
  let z := tx 0 ((f t).X x)
  have ht : ContDiffAt ℝ ((2:ℕ):ℕ∞ω) (fun x => x 0) z := contDiffAt_pi.mp contDiffAt_id _
  have hi : EqJet 2 (unchart (fun x => f (t+x))) (unchart s.path) z := by
    refine (((jet_path hc).comp_of_eq (.refl ht) rfl).prodMk .id).post
      (g := fun y => tx (y.2 0) (y.1.inv (sp y.2))) ?_
    refine (ht.comp (f (t+z 0), z) contDiffAt_snd).tx
      (Slot.cd_inv contDiffAt_fst contDiffAt_snd.sp ?_)
    simpa [z]
  have h : EqJet 2 (fun x => unchart f (tx t 0 + x)) (fun x => tx t 0 + unchart s.path x) z := by
    have : (fun x => unchart f (tx t 0 + x)) =
        fun x => tx t 0 + unchart (fun x => f (t+x)) x := by
      funext x
      simp [unchart, sp_add, ← tx_add]
    rw [this]
    exact (.add (.const _) hi)
  have he : tx t 0 + unchart s.path z = tx t x := by
    unfold z
    rw [unchart_tx, path_zero, show s.1 = f t from rfl, ho.inv_X, ← tx_add, add_zero, zero_add]
  rw [show tx t ((f t).X x) = tx t 0 + z by simp [z, ← tx_add], j2_shift,
    (jet_j2 (n := 0) h).value, j2_const_add, he]
  rfl

end

/-! ## Pointwise conditions -/

variable {i v : Input θ} {t : ℝ} {T : Set ℝ}

structure At (i : Input θ) (t : ℝ) : Prop where
  fine : (i.view t).Fine
  cd : ContDiffAt ℝ (buffer θ) i.g (i.tip t)

theorem at_of (h : i.Base T) (ht : t ∈ T) : At i t :=
  ⟨h.toFine.view ht, h.reg.tip ht⟩

theorem model_at {a : Lens θ n} (ha : a.Fine) : At (a.model t) t :=
  ⟨by rwa [Lens.view_model], (a.cd_model t).contDiffAt⟩

namespace At

variable (h : At i t)
include h

theorem lens : (i.lens n t).Fine := by
  rw [Lens.Fine, Input.view_lens]; exact h.fine

theorem c (hn : n ≤ buffer θ) : ContDiffAt ℝ n i.g (i.tip t) :=
  h.cd.of_le (by exact_mod_cast hn)

theorem ok : (i.frame t).OK := h.fine.ok

theorem good : Reduced.Good (i.u.uncurry (i.tip t)) := h.fine.good

theorem good_near : ∀ᶠ x in 𝓝 (i.tip t), Reduced.Good (i.u.uncurry x) :=
  h.cd.snd.continuousAt.eventually (Reduced.isOpen_good.mem_nhds h.good)

theorem met (hθ : θ.Valid) : Good i.met t (i.frame t) := by
  have hc := Reduced.decode_cd (h.c (buffer_room hθ)).snd
  exact ⟨h.ok, ⟨hc.of_le (by simp), h.good_near.mono (fun _ => (Reduced.sliced_decode _).mpr)⟩, hc⟩

theorem body (hθ : θ.Valid) : Good i.bodyMet t (i.frame t) := by
  have hc := EAlg.mat.contDiff.comp_contDiffAt _ (Reduced.body_cd (h.c (buffer_room hθ)).snd)
  exact ⟨h.ok, ⟨hc.of_le (by simp), h.good_near⟩, hc⟩

/-- Jet read by the lens model with clock reset to zero. -/
theorem jet (hn : n ≤ buffer θ) :
    EqJet n ((i.lens n t).model 0).g (fun x => i.g (tx t 0 + x)) ((i.frame t).pt 0) := by
  have e : tx t 0 + (i.frame t).pt 0 = i.tip t := by
    simp [Input.tip, Slot.pt, ← tx_add]
  rw [Lens.g_model]
  refine (Jar.eqJet_iff ?_ ?_).mpr ?_
  · exact Jar.cd_model contDiffAt_const contDiffAt_const contDiffAt_id
  · exact (h.c hn).slotComp (contDiffAt_const.add contDiffAt_id) e
  rw [Jar.jar_shift, e]
  exact Jar.jar_model _

end At

theorem cd_model {a : Lens θ n} {x : V 4} :
    ContDiffAt ℝ k (fun y : Lens θ n × V 4 => (y.1.model t).g y.2) (a,x) := by
  simp only [Lens.g_model]
  exact Jar.cd_model contDiffAt_fst.snd.snd
    (Slot.cd_pt contDiffAt_fst.snd.fst.fst contDiffAt_const) contDiffAt_snd

/-! ## Velocity -/

section Velocity

variable [InstantAPI]

theorem cd_vel (hθ : θ.Valid) {a : Lens θ θ.a} (ha : a.Fine) :
    ContDiffAt ℝ ∞ Lens.vel a := by
  apply contDiffAt_infty.mpr
  intro n
  exact (tendsCAt_field (l := (⊤ : Filter Unit)) (n := n) (room hθ).1
    (x := a) (t := fun _ => 0) (g := fun b => (b.model 0).met) (gi := fun _ b => (b.model 0).met)
    contDiffAt_const.tendsCAt contDiffAt_fst.tendsCAt contDiffAt_snd.fst.fst.tendsCAt
    (Reduced.decode_cd cd_model.snd).tendsCAt
    ((Reduced.sliced_decode _).mpr (model_at (t := 0) ha).good) ha.ok).contDiffAt

theorem At.met_eq (h : At i t) (hθ : θ.Valid) :
    field i.met i.r t (i.frame t) = field i.bodyMet i.r t (i.frame t) :=
  field_conformal (room hθ).1 (h.body hθ) (h.met hθ)
    (.of_forall fun _ => ⟨_, Real.exp_pos _, rfl⟩) _

omit [InstantAPI] in
private theorem tape_eq (hn : 1 ≤ n) {f g : Bichar.Met} {d x : V 4}
    (h : EqJet n f (fun y => g (d+y)) x) :
    tape n f x = tape n g (d+x) := by
  apply Prod.ext
  · have hj := h.comp_of_eq (x := (0 : V 3)) (f := fun y => x + tx 0 y)
      (.refl (contDiffAt_const.add (contDiffAt_const.tx contDiffAt_id))) (by simp)
    unfold tape
    simp only [add_assoc]
    exact funext fun s => hj.coeff_eq (Taylor.mem_through.mp s.property)
  · exact (h.pds_eq (l := [0]) hn).trans (congrFun (Taylor.pds_translate [0] d) x)

private theorem field_factory {a : ℕ} (ha : 2 ≤ a) {s : Slot a} {g : Bichar.Met}
    (hg : Good g t s) (r : Rates) :
    field g r t s = factory (tape a g (s.pt t), r, s) :=
  (factory_tape ha hg.ok hg.reg.sliced (hg.cd.of_le (by simp)) _).symm

theorem At.vel (h : At i t) (hθ : θ.Valid) :
    (i.lens θ.a t).vel = field i.met i.r t (i.frame t) := by
  let j := (i.lens θ.a t).model 0
  have ha := (room hθ).1
  have hj : At j 0 := model_at h.lens
  have hje : EqJet θ.a j.met (fun y => i.met (tx t 0 + y)) ((j.frame 0).pt 0) :=
    (h.jet ((Nat.le_add_right _ _).trans (buffer_room hθ))).snd.post
      (g := Reduced.decode) (Reduced.decode_cd contDiffAt_id)
  have e : tx t 0 + (j.frame 0).pt 0 = (i.frame t).pt t := by
    rw [show j.frame 0 = i.frame t from rfl]
    simp [Slot.pt, ← tx_add]
  change field j.met i.r 0 (j.frame 0) = _
  rw [field_factory ha (hj.met hθ), field_factory ha (h.met hθ), tape_eq (by omega) hje, e]
  rfl

end Velocity

/-! ## Vertical perturbations -/

def line (i v : Input θ) (x : ℝ) := i + x • v

theorem line_zero : line i v 0 = i := by simp [line]

structure Pair (i v : Input θ) (t : ℝ) : Prop extends At i t where
  cd_v : ContDiffAt ℝ (buffer θ) v.g (i.tip t)

theorem pair_of (h : i.Base T) (hv : v.Class (buffer θ) T) (ht : t ∈ T) :
    Pair i v t :=
  ⟨at_of h ht, (hv.s.at ht).prodMk (hv.u.at ht)⟩

theorem cd_line {x : V 4} (h : ContDiffAt ℝ k i.g x) (hv : ContDiffAt ℝ k v.g x) :
    ContDiffAt ℝ k (fun y : ℝ × V 4 => (line i v y.1).g y.2) (0,x) :=
  (h.comp ((0:ℝ),x) contDiffAt_snd).add
    (contDiffAt_fst.smul (hv.comp ((0:ℝ),x) contDiffAt_snd))

namespace Pair

variable (h : Pair i v t)
include h

theorem c_v (hn : n ≤ buffer θ) : ContDiffAt ℝ n v.g (i.tip t) :=
  h.cd_v.of_le (by exact_mod_cast hn)

theorem lens_var (hn : n+1 ≤ buffer θ) :
    HasDerivAt (fun x => (line i v x).lens n t) (i.dlens v n t) 0 :=
  Input.lens_var (h.toAt.c hn) (h.c_v (by omega))

theorem view_var (hθ : θ.Valid) :
    HasDerivAt (fun x => (line i v x).view t) (i.dview v t) 0 :=
  Input.view_var ((h.toAt.c (buffer_room hθ)).snd.differentiableAt (by simp))
    h.cd_v.snd.continuousAt

theorem near_line (hθ : θ.Valid) : ∀ᶠ x in 𝓝 0, At (line i v x) t := by
  have h₁ := (h.view_var hθ).continuousAt.tendsto
  have h₂ : ContinuousAt (fun x => (line i v x).tip t) 0 :=
    (i.tip_var v t).continuousAt
  have h₃ := h₂.tendsto
  rw [line_zero] at h₁ h₃
  filter_upwards [h₁.eventually h.fine.eventually, h₃.eventually (h.cd.eventually (by simp)),
    h₃.eventually (h.cd_v.eventually (by simp))] with x hf hc hv
  exact ⟨hf, hc.add ((contDiffAt_const (c:=x)).smul hv)⟩

variable [InstantAPI]

theorem dvel (hθ : θ.Valid) :
    fderiv ℝ Lens.vel (i.lens θ.a t) (i.dlens v θ.a t) =
      lin i.met i.r t (i.frame t) (i.dmet v) v.r (v.frame t) := by
  let j := line i v
  have e : j 0 = i := line_zero
  have hn : θ.a+1 ≤ buffer θ := (Nat.le_succ _).trans (buffer_room hθ)
  have hh := (cd_vel hθ h.toAt.lens).slotHD (h.lens_var hn) (by rw [line_zero])
  apply hh.unique
  have hd : HasDerivAt (fun x => field (j x).met (j x).r t ((j x).frame t))
      (lin (j 0).met (j 0).r t ((j 0).frame t) (i.dmet v) v.r (v.frame t)) 0 := by
    refine field_path_deriv (room hθ).1 ?_ ?_ ?_ ?_ ?_
    · rw [e]; exact h.toAt.met hθ
    · rw [e]; exact Reduced.decode_cd (cd_line (h.toAt.c hn) (h.c_v hn)).snd
    · exact .of_forall fun z => (show ContDiffAt ℝ ∞ Reduced.decode (i.u.uncurry z)
        from Reduced.decode_cd contDiffAt_id).slotHD (hd_line (i.u.uncurry z) (v.u.uncurry z)) (by
          change i.u.uncurry z + (0:ℝ) • _ = _; simp)
    · exact hd_line (i.frame t) _
    · exact hd_line i.r _
  rw [e] at hd
  exact hd.congr_of_eventuallyEq ((h.near_line hθ).mono fun _ a => a.vel hθ)

end Pair

/-! ## Horizontal differentiation -/

theorem hd_agree {f g : ℝ → E} {u w : E} (hT : Span T) (ht : t ∈ T)
    (hf : HasDerivAt f u t) (hg : HasDerivAt g w t) (he : EqOn f g T) : u = w := by
  have hh := hg.hasDerivWithinAt.congr (fun _ hx => he hx) (he ht)
  rw [← hh.derivWithin (hT.uniqueDiffOn _ ht), hf.hasDerivWithinAt.derivWithin (hT.uniqueDiffOn _ ht)]

theorem fine_low {a : Lens θ n} (ha : a.Fine) (h : m ≤ n) : (a.low h).Fine := ha

theorem cd_low (h : m ≤ n) {a : Lens θ n} :
    ContDiffAt ℝ k (fun b => b.low h) a :=
  (Lens.lowL h).contDiff.contDiffAt

theorem lamp_setWave (h : i.Lamp T) (w : ℝ → WaveSlots θ) : (i.setWave w).Lamp T :=
  ⟨⟨⟨h.bright, h.ok, h.good⟩, ⟨h.reg.s,h.reg.u⟩⟩, h.fclass, h.framed⟩

section
variable [InstantAPI]

theorem cd_shot (hθ : θ.Valid) {a : Lens θ (θ.a+1)} (ha : a.Fine) : ContDiffAt ℝ ∞ Lens.shot a := by
  have hv := cd_vel hθ (fine_low ha (Nat.le_succ _))
  have hh := hv.comp a (cd_low (Nat.le_succ _))
  exact contDiffAt_snd.fst.fst.prodMk (hh.prodMk
    (((hv.fderiv_right (by simp : ∞ + 1 ≤ ∞)).comp a (cd_low (Nat.le_succ _))).clm_apply
      (Lens.cd_step contDiffAt_id (hh.prodMk contDiffAt_const))))

theorem hd_frame (hθ : θ.Valid) (h : i.Lamp T) (ht : t ∈ T) :
    HasDerivAt i.frame (i.lens θ.a t).vel t := by
  rw [(at_of h.toBase ht).vel hθ]
  exact h.framed _ ht

theorem shot_read (hθ : θ.Valid) (hT : Span T) (h : i.Lamp T) (ht : t ∈ T) :
    (i.lens (θ.a+1) t).shot = i.shot t := by
  refine Prod.ext rfl (Prod.ext (hd_frame hθ h ht).deriv.symm ?_)
  -- Freeze wave slots (value at t). Differentiate the frame velocity
  -- on this input: this reads exactly the horizontal Lens acceleration.
  let j := i.setWave fun _ => i.wave t
  have hj : j.Lamp T := lamp_setWave h _
  have ha := at_of hj.toBase ht
  have hq : HasDerivAt j.q ((j.lens θ.a t).vel,0) t :=
    (hd_frame hθ hj ht).prodMk (hasDerivAt_const _ _)
  have hd := (cd_vel hθ ha.lens).slotHD
    (Input.hdr_lens (ha.c ((Nat.le_succ _).trans (buffer_room hθ))) hq) rfl
  have h₂ : ContDiffAt ℝ 1 (deriv j.frame) t := (hj.fclass _ ht).derivWithin (by norm_num)
  exact hd_agree hT ht hd (h₂.differentiableAt (by simp)).hasDerivAt (fun _ hx => (hd_frame hθ hj hx).deriv.symm)

end

/-! ## Two principal operators, simultaneous reads -/

abbrev Both := LC SymIx ℝ × LC Ix ℝ

def twins (i : Input θ) (x : V 4) : Both := (i.lc x, i.cw x)

def mix (z : Reduced.Param × Jet2 (Ten ℝ)) : Both :=
  (Reduced.form.lin z, Reduced.cw (z.1,z.2.1))

def setting (i : Input θ) (x : V 4) := (i.env x, j2 i.u.uncurry x)

theorem twins_eq : twins i = mix ∘ setting i := rfl

theorem cd_mix {z : Reduced.Param × Jet2 (Ten ℝ)} (h : Reduced.Good z.2.1.1) :
    ContDiffAt ℝ ∞ mix z :=
  (Form.smoothAt.lin (Reduced.form_smoothAt h)).prodMk
    (Reduced.cw_cd (contDiffAt_fst.prodMk contDiffAt_snd.fst) h)

theorem cd_setting {f : E → Input θ} {x : V 4}
    (hc : ContDiffAt ℝ (k+2) (fun z : E × V 4 => (f z.1).g z.2) (p,x)) :
    ContDiffAt ℝ k (fun z : E × V 4 => setting (f z.1) z.2) (p,x) :=
  ((cd_j2 (f := fun p => (f p).s.uncurry) hc.fst).fst.prodMk contDiffAt_const).prodMk
    (cd_j2 (f := fun p => (f p).u.uncurry) hc.snd)

theorem cd_twins {f : E → Input θ} {x : V 4}
    (hc : ContDiffAt ℝ (k+2) (fun z : E × V 4 => (f z.1).g z.2) (p,x))
    (hg : Reduced.Good ((f p).u.uncurry x)) (hk : k ≤ ∞) :
    ContDiffAt ℝ k (fun z : E × V 4 => twins (f z.1) z.2) (p,x) := by
  simp only [twins_eq]
  exact ((cd_mix (z := setting (f p) x) hg).of_le hk).comp (p,x) (cd_setting hc)

theorem At.cd_twins_tip (h : At i t) (hn : n+2 ≤ buffer θ) :
    ContDiffAt ℝ n (twins i) (i.tip t) :=
  ((cd_mix (z := setting i _) h.good).of_le nat_infty).comp _
    (((j2_cd (h.c hn).fst (by simp : (n:ℕ∞ω)+2 ≤ _)).fst.prodMk contDiffAt_const).prodMk
      (j2_cd (h.c hn).snd (by simp)))

theorem jet_twins {j : Input θ} {x d : V 4} (hg : Reduced.Good (i.u.uncurry x))
    (h : EqJet (n+2) i.g (fun z => j.g (d+z)) x) :
    EqJet n (twins i) (fun z => twins j (d+z)) x := by
  have hh : EqJet n (setting i) (fun z => setting j (d+z)) x := by
    simp only [setting, Input.env, j1_shift _ d, j2_shift _ d]
    exact ((jet_j2 h.fst).fst.prodMk (.const _)).prodMk (jet_j2 h.snd)
  exact hh.post ((cd_mix (z := setting i x) hg).of_le nat_infty)

def press (z : Both × Jet2 (V 4)) : Both :=
  (z.1.1.push z.2, z.1.2.push z.2)

theorem cd_press : ContDiff ℝ k press := by
  have d : ContDiff ℝ k (fun z : Both × Jet2 (V 4) => z) := contDiff_id
  have e := LC.push_cd.comp (d.fst.fst.prodMk d.snd)
  have f := LC.push_cd.comp (d.fst.snd.prodMk d.snd)
  exact e.prodMk f

/-- Shot-aligned pair of coefficient functions at one slice. -/
def slate (i : Input θ) (t : ℝ) (s : Shot θ.a) (x : V 3) : Both :=
  press (twins i (tx t (s.1.X x)), s.pull x)

theorem slate_eq (ho : (i.frame t).OK) (hc : ContDiffAt ℝ 2 i.frame t) (x : V 3) :
    slate i t (i.shot t) x = (i.alc (tx t x), i.al i.cw (tx t x)) := by
  simp only [Input.alc, Input.al, chart_tx, unchart_jet ho hc]
  rfl

theorem At.cd_slate (h : At i t) (hn : n+2 ≤ buffer θ) :
    ContDiffAt ℝ n (slate i t (i.shot t)) 0 := by
  have hx := ((cd_pull (s := i.shot t) h.ok 0).of_le (nat_infty (n := n))).comp 0
    (contDiffAt_const.prodMk contDiffAt_id)
  have hc := (h.cd_twins_tip hn).slotComp
    (p := 0) (contDiffAt_const.tx ((i.frame t).contDiff_X.contDiffAt)) (show tx t _ = _ from rfl)
  exact cd_press.comp_contDiffAt _ (hc.prodMk hx)

theorem cd_slate_param {f : E → Input θ} {s : Shot θ.a}
    (h : At (f p) t) (hs : s.1 = (f p).frame t)
    (hc : ContDiffAt ℝ (k+2) (fun z : E × V 4 => (f z.1).g z.2) (p,(f p).tip t)) (hk : k ≤ ∞) :
    ContDiffAt ℝ k (fun y : E × Shot θ.a × V 3 => slate (f y.1) t y.2.1 y.2.2) (p,s,0) := by
  have d : ContDiffAt ℝ k id (p,s,(0:V 3)) := contDiffAt_id
  have hx := ((cd_pull (s := s) (by rw [hs]; exact h.ok) 0).of_le hk).slotComp d.snd rfl
  have he : (p, tx t (s.1.X 0)) = (p,(f p).tip t) := by rw [hs]; rfl
  have hh := (cd_twins hc h.good hk).slotComp
    (d.fst.prodMk (contDiffAt_const.tx (Slot.cd_X d.snd.fst.fst d.snd.snd))) he
  exact cd_press.comp_contDiffAt _ (hh.prodMk hx)

def display (ha : θ.a+1 ≤ n) (a : Lens θ n) : V 3 → Both :=
  slate (a.model 0) 0 (a.low ha).shot

section
variable [InstantAPI]

theorem cd_display (hθ : θ.Valid) (ha : θ.a+1 ≤ n) {a : Lens θ n} (hf : a.Fine) :
    ContDiffAt ℝ ∞ (Function.uncurry (display ha)) (a,0) := by
  have hh := cd_slate_param (f := fun b => b.model 0) (p := a) (model_at hf)
    (s := (a.low ha).shot) rfl cd_model le_rfl
  have hs := (cd_shot hθ (fine_low hf ha)).slotComp (p := a) (cd_low ha) rfl
  have h₀ := hh.slotComp
    (contDiffAt_fst.prodMk ((hs.slotComp (p := (a,(0:V 3))) contDiffAt_fst rfl).prodMk contDiffAt_snd)) rfl
  exact h₀

theorem readBoth (hθ : θ.Valid) (hT : Span T) (h : i.Lamp T) (ht : t ∈ T)
    (ha : θ.a+1 ≤ n) (hn : n ≤ buffer θ) (hm : m+2 ≤ n) :
    EqJet m (display ha (i.lens n t)) (fun x => (i.alc (tx t x), i.al i.cw (tx t x))) 0 := by
  have hi := at_of h.toBase ht
  have hj := model_at (n := n) (t := 0) hi.lens
  have hc : ContDiffAt ℝ 2 i.frame t := by simpa using h.fclass _ ht
  simp only [display, Input.low_lens, shot_read hθ hT h ht, ← slate_eq hi.ok hc]
  have he := (jet_twins hj.good ((hi.jet hn).of_le hm)).comp_of_eq
    (x := 0) (f := fun x => tx 0 ((i.frame t).X x))
    (.refl (contDiffAt_const.tx ((i.frame t).contDiff_X.contDiffAt))) rfl
  simp only [← tx_add, add_zero, zero_add] at he
  have hx := ((cd_pull (s := i.shot t) hi.ok 0).of_le (nat_infty (n := m))).comp 0
    (contDiffAt_const.prodMk contDiffAt_id)
  exact (he.prodMk (.refl hx)).post cd_press.contDiffAt

theorem sliceRead (hθ : θ.Valid) (hT : Span T) (h : i.Lamp T) (ht : t ∈ T) : i.SliceRead t := by
  have ha := (room hθ).1
  have he := (readBoth hθ hT h ht le_rfl
    ((Nat.le_succ _).trans (buffer_room hθ)) (by omega : 0+2 ≤ _)).value
  have hl := congrArg (fun z : Both => z.1.R i.r) he
  have hr := congrArg (fun z : Both => z.2.redR i.r) he
  unfold display at hr
  rw [Input.low_lens] at hr
  exact ⟨shot_read hθ hT h ht, fun ha hn hm => (readBoth hθ hT h ht ha hn hm).fst, hl, hr⟩

end

/-! ## Principal identities -/

theorem lc_psym (i : Input θ) (x : V 4) :
    (i.lc x).a = Reduced.psym (i.u.uncurry x) := rfl

theorem cw_psym (i : Input θ) (x : V 4) : (i.cw x).a = (i.lc x).a := rfl

theorem lc_sym (i : Input θ) (x : V 4) : (i.lc x).a.IsSymm :=
  (isSymm_mat _).inv.smul _

theorem alc_a (i : Input θ) (x : V 4) :
    (i.alc x).a =
      let y := chart i.frame x
      let B := jacmat (unchart i.frame) y
      B * (i.lc y).a * Bᵀ := rfl

theorem alc_sym (i : Input θ) (x : V 4) : (i.alc x).a.IsSymm := by
  simp [Matrix.IsSymm, alc_a, (lc_sym i _).eq, Matrix.mul_assoc]

theorem jac_unchart_tx {a : ℕ} {f : ℝ → Slot a} {v : Slot a} (ho : (f t).OK)
    (hd : HasDerivAt f v t) (x : V 3) :
    jacmat (unchart f) (tx t ((f t).X x)) = ((f t).Xjet v x)⁻¹ := by
  simpa [chart_tx] using jac_unchart (z := tx t x) hd ho

theorem pull_jac {a : ℕ} {s : Shot a} (ho : s.1.OK) (x : V 3) :
    (s.pull x).1.jac = (s.1.Xjet s.2.1 x)⁻¹ := by
  have h := jac_unchart_tx (by rw [path_zero]; exact ho) (path_deriv s 0) x
  rw [path_zero, zero_smul, add_zero] at h
  exact h

theorem jac_time {f : V 4 → V 4} {x : V 4} (hd : DifferentiableAt ℝ f x)
    (hf : ∀ z, f z 0 = z 0) (v : V 4) : (jacmat f x *ᵥ v) 0 = v 0 := by
  let p : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  rw [jacmat_mulVec]
  have h := fderiv_apply hd 0
  rw [show (fun z => f z 0) = ⇑p from funext hf, p.fderiv] at h
  exact congrArg (· v) h.symm

theorem entry (A B : Mat 4 4) (h : ∀ v, (B *ᵥ v) 0 = v 0) :
    (B * A * Bᵀ) 0 1 = (A *ᵥ Bᵀ *ᵥ Pi.single 1 1) 0 := by
  have e := h (A *ᵥ Bᵀ *ᵥ Pi.single 1 1)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at e
  exact e

section
variable [InstantAPI]

/-- Only slot value and velocity are needed to assert alignment
of the principal symbol. -/
theorem At.targets (h : At i t) (hθ : θ.Valid) {s : Shot θ.a} (he : s.1 = i.frame t)
    (hv : s.2.1 = (i.lens θ.a t).vel) :
    Targets θ.a i.r (fun x => (slate i t s x).1.a) ∧ (slate i t s 0).1.w < 0 := by
  let c (x : V 3) := (Reduced.den (i.u.uncurry (tx t ((i.frame t).X x))))⁻¹
  have hc₀ : 0 < c 0 := inv_pos.mpr h.good.den_pos
  have hc : ContDiffAt ℝ θ.a c 0 := by
    have hu := (h.c ((Nat.le_add_right _ _).trans (buffer_room hθ))).snd.slotComp (p := 0)
      (contDiffAt_const.tx ((i.frame t).contDiff_X.contDiffAt)) (show tx t _ = _ from rfl)
    exact (Reduced.den_cd hu h.good).inv h.good.den_pos.ne'
  rw [h.vel hθ, h.met_eq hθ] at hv
  have hp (x : V 3) : (slate i t s x).1.a =
      let A := ((i.frame t).Xjet s.2.1 x)⁻¹
      A * (c x • (i.bodyMet (tx t ((i.frame t).X x)))⁻¹) * Aᵀ := by
    change ((i.lc _).push (s.pull x)).a = _
    rw [LC.a_push, pull_jac (by rw [he]; exact h.ok), he]
    rfl
  obtain ⟨hh, d, hd, he⟩ := InstantAPI.targets (room hθ).1 (h.body hθ)
    (congrArg Slot.X hv) hc (W := fun x => (slate i t s x).1.a) (.of_forall hp)
  exact ⟨hh, lt_of_eq_of_lt he (mul_neg_of_pos_of_neg hc₀ hd)⟩

theorem aligned (hθ : θ.Valid) (h : i.Lamp T) (ht : t ∈ T) :
    i.AlignedSlice t := by
  have hi := at_of h.toBase ht
  have hc : ContDiffAt ℝ 2 i.frame t := by simpa using h.fclass _ ht
  have hd := hd_frame hθ h ht
  have phase : (i.view t).ζ = (jacmat (unchart i.frame) (i.tip t))ᵀ *ᵥ Pi.single 1 1 := by
    rw [Input.tip, Slot.pt, jac_unchart_tx hi.ok hd]
    have hζ := wav_field (r := i.r) (room hθ).1 (hi.body hθ)
      (congrArg Slot.X ((hi.vel hθ).trans (hi.met_eq hθ)))
    exact hζ
  have ep (x) : (slate i t (i.shot t) x).1 = i.alc (tx t x) :=
    congrArg Prod.fst (slate_eq hi.ok hc x)
  have hh := hi.targets hθ (s := i.shot t) rfl hd.deriv
  simp only [ep] at hh
  refine ⟨⟨hh.1, .of_forall fun _ => alc_sym ..⟩, ?_, ?_, hh.2, phase⟩
  · simp only [← ep]
    exact (hi.cd_slate (by have := room hθ; unfold buffer; omega)).fst
  · have he := jac_time (diff_unchart (z := i.tip t) hd.differentiableAt hi.ok)
      (unchart_zero _)
    rw [View.mixed, phase]
    unfold LC.w
    rw [alc_a, chart_tx]
    have hentry := entry ((i.lc (i.tip t)).a) _ he
    exact hentry

theorem display_neg (hθ : θ.Valid) (ha : θ.a+1 ≤ n) {a : Lens θ n} (hf : a.Fine) :
    (display ha a 0).1.w < 0 := by
  let b := a.low ha
  have he : (a.model 0).lens θ.a 0 = b.low (Nat.le_succ _) := by
    unfold b
    conv_rhs => rw [← Lens.lens_model a 0, Input.low_lens, Input.low_lens]
  exact ((model_at (t := 0) hf).targets hθ (s := b.shot) rfl (by rw [he]; rfl)).2

end

section
variable {I : Type} [Fintype I] [DecidableEq I] {l : E → LC I ℝ} {r : E → Rates}

theorem cd_redR (hl : ContDiffAt ℝ k l p) (hr : ContDiffAt ℝ k r p) (hw : (l p).w < 0) :
    ContDiffAt ℝ k (fun x => (l x).redR (r x)) p := by
  have hc : ContDiffAt ℝ k (fun x => (l x).w) p := contDiffAt_matrix.mp hl.fst 0 1
  have hd : ContDiffAt ℝ k (fun x => (2 * (l x).w)⁻¹) p :=
    (contDiffAt_const.mul hc).inv (mul_ne_zero two_ne_zero hw.ne)
  exact ((Rates.contDiff_κ.comp_contDiffAt p hr).smul contDiffAt_const).sub
    (hd.smul (contDiffAt_pi.mp hl.snd.fst 1))

theorem cd_LR (hl : ContDiffAt ℝ k l p) (hr : ContDiffAt ℝ k r p) (hw : (l p).w < 0) :
    ContDiffAt ℝ k (fun x => (l x).R (r x)) p :=
  (cd_redR hl hr hw).sub ((Rates.contDiff_drift.comp_contDiffAt p hr).smul contDiffAt_const)

end

theorem low_id (a : Lens θ n) : a.low le_rfl = a := rfl

theorem cwR_display :
    Lens.cwR (θ:=θ) = fun a => (display le_rfl a 0).2.redR a.r := by
  funext a
  rw [display, low_id]
  rfl

theorem cd_R [InstantAPI] (hθ : θ.Valid) {a : Lens θ (θ.a + 1)} (ha : a.Fine) :
    ContDiffAt ℝ ∞ Lens.R a ∧ ContDiffAt ℝ ∞ Lens.cwR a := by
  have hc := (cd_display hθ le_rfl ha).slotComp (p := a)
    (contDiffAt_id.prodMk (contDiffAt_const (c := (0:V 3)))) rfl
  change ContDiffAt ℝ ∞ (fun b => display le_rfl b 0) a at hc
  have hn := display_neg hθ le_rfl ha
  have hn' : (display le_rfl a 0).2.w < 0 := hn
  have hr : ContDiffAt ℝ ∞ Lens.r a := contDiffAt_fst
  have hf := cd_LR hc.fst hr hn
  rw [cwR_display]
  exact ⟨hf, cd_redR hc.snd hr hn'⟩

/-! ## Differentiating through jets -/

theorem cd_dPar {f : ℝ → E → F}
    (hc : ContDiffAt ℝ (k+1) (Function.uncurry f) (t,p)) :
    ContDiffAt ℝ k (fun y => deriv (fun x => f x y) t) p := by
  have hh : ContDiffAt ℝ (k+1) (Function.uncurry (fun y x => f x y)) (p,t) :=
    hc.slotComp (contDiffAt_snd.prodMk contDiffAt_fst) rfl
  exact (hh.fderiv (g := fun _ => t) contDiffAt_const (m := k) le_rfl).clm_apply
    (contDiffAt_const (c := (1:ℝ)))

/-- Interchange of a parameter derivative and a spatial/time derivative. -/
theorem mixed_deriv {f : ℝ → E → F} {g : E → F}
    (hc : ContDiffAt ℝ 2 (Function.uncurry f) (t,p))
    (hg : ∀ᶠ y in 𝓝 p, HasDerivAt (fun x => f x y) (g y) t)
    (u : E) :
    HasDerivAt (fun x => fderiv ℝ (f x) p u) (fderiv ℝ g p u) t := by
  let D := fderiv ℝ (Function.uncurry f)
  have hp (t : ℝ) : HasFDerivAt (fun y => (t,y))
      ((0 : E →L[ℝ] ℝ).prod (.id ℝ E)) p :=
    (hasFDerivAt_const t p).prodMk (hasFDerivAt_id _)
  have ht (y : E) : HasDerivAt (fun x => (x,y)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
  have hnear : ∀ᶠ z in 𝓝 (t,p), DifferentiableAt ℝ (Function.uncurry f) z :=
    (hc.eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)
  have he : g =ᶠ[𝓝 p] fun y => D (t,y) (1,0) := by
    filter_upwards [hg, (hp t).continuousAt.eventually hnear] with y hy h
    have hh := h.hasFDerivAt.comp_hasDerivAt t (ht y)
    exact hy.unique hh
  have hD : DifferentiableAt ℝ D (t,p) :=
    (hc.fderiv_right (by norm_num : 1+1 ≤ (2:ℕ∞ω))).differentiableAt (by simp)
  have h₀ := (ContinuousLinearMap.apply ℝ F ((1,0) : ℝ × E)).hasFDerivAt.comp p
    (hD.hasFDerivAt.comp p (hp t))
  have he₀ : fderiv ℝ g p u = fderiv ℝ D (t,p) (1,0) (0,u) := by
    rw [(h₀.congr_of_eventuallyEq he).fderiv]
    exact hc.isSymmSndFDerivAt (by simp) (0,u) (1,0)
  rw [he₀]
  apply ((ContinuousLinearMap.apply ℝ F ((0,u) : ℝ × E)).hasFDerivAt.comp_hasDerivAt t
    (hD.hasFDerivAt.comp_hasDerivAt t (ht p))).congr_of_eventuallyEq
  filter_upwards [(ht p).continuousAt.eventually hnear] with x hx
  exact congrArg (· u) (hx.hasFDerivAt.comp p (hp x)).fderiv

section
variable {d : ℕ} {f : ℝ → V d → F} {g : V d → F} {p : V d}

theorem mixed_pds (l : List (Fin d))
    (hc : ContDiffAt ℝ (l.length + 1 : ℕ) (Function.uncurry f) (t,p))
    (hg : ∀ᶠ y in 𝓝 p, HasDerivAt (fun x => f x y) (g y) t) :
    HasDerivAt (fun x => pds l (f x) p) (pds l g p) t := by
  induction l generalizing p with
  | nil => exact hg.self_of_nhds
  | cons i l ih =>
    apply mixed_deriv (f := fun x => pds l (f x))
    · refine Jar.cd_pds (hc.of_le ?_)
      exact_mod_cast (by simp; omega : 2 + l.length ≤ (i::l).length + 1)
    have hp : ContinuousAt (fun y => (t,y)) p := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hp.eventually (hc.eventually (by simp)), hg.eventually_nhds] with y h hg
    exact ih (h.of_le (by simp)) hg

theorem mixed_cut (hc : ContDiffAt ℝ (n+1 : ℕ) (Function.uncurry f) (t,0))
    (hg : ∀ᶠ y in 𝓝 0, HasDerivAt (fun x => f x y) (g y) t)
    (p : V d) :
    HasDerivAt (fun x => Taylor.cut n (f x) p) (Taylor.cut n g p) t := by
  unfold Taylor.cut Taylor.part Taylor.poly Taylor.coeff
  refine .fun_sum fun s hs => (mixed_pds s.toList (hc.of_le ?_) hg).const_smul _
  exact_mod_cast Nat.add_le_add_right
    (by simpa using Taylor.mem_through.mp hs : s.toList.length ≤ n) 1

end

theorem hd_eq {f g : ℝ → E} {x y : E} (hf : HasDerivAt f x t) (hg : HasDerivAt g y t)
    (he : f =ᶠ[𝓝 t] g) : x = y :=
  hf.unique (hg.congr_of_eventuallyEq he)

/-- Differentiating the target identities (rates held fixed). -/
private theorem targets_var {a : ℕ} (ha : 2 ≤ a) {r : Rates}
    {f : ℝ → V 3 → Mat 4 4} {g : V 3 → Mat 4 4}
    (hc : ContDiffAt ℝ (a+1 : ℕ) (Function.uncurry f) (t,0))
    (hg : ∀ᶠ y in 𝓝 0, ∀ i j, HasDerivAt (fun x => f x y i j) (g y i j) t)
    (hh : ∀ᶠ x in 𝓝 t, Targets a r (f x)) : Targets a r g := by
  have hv := hg.self_of_nhds
  have hc' (i j) : ContDiffAt ℝ (a+1 : ℕ) (Function.uncurry (fun x y => f x y i j)) (t,0) :=
    contDiffAt_matrix.mp hc i j
  have hd (i j k) : HasDerivAt (fun x => pd k (fun y => f x y i j) 0)
      (pd k (fun y => g y i j) 0) t :=
    mixed_deriv (g := fun y => g y i j) ((hc' i j).of_le (by exact_mod_cast (by omega : 2 ≤ a+1)))
      (hg.mono fun _ h => h i j) _
  constructor
  · exact hd_eq (hv ..) (hasDerivAt_const _ 0) (hh.mono fun _ h => h.vv)
  · exact hd_eq (hd ..) ((hv ..).const_mul _) (hh.mono fun _ h => h.radial)
  · have hi : ContDiffAt ℝ (a+1 : ℕ) (tx 0) (0 : V 2) := contDiffAt_const.tx contDiffAt_id
    have hg' : ∀ᶠ y : V 2 in 𝓝 0,
        HasDerivAt (fun x => f x (tx 0 y) 1 1) (g (tx 0 y) 1 1) t :=
      hi.continuousAt.eventually (by rw [tx_zero_zero]; exact hg.mono fun _ h => h 1 1)
    funext p
    apply hd_eq (mixed_cut (f := fun x y => f x (tx 0 y) 1 1) (n := a) ?_ hg' p)
      (hasDerivAt_const _ 0) (hh.mono fun _ h => congrFun h.pure p)
    exact (hc' 1 1).slotComp (contDiffAt_fst.prodMk (hi.comp (t,0) contDiffAt_snd))
      (by simp)
  · exact fun i => hd_eq (hv ..) (hasDerivAt_const _ 0) (hh.mono fun _ h => h.mixed i)
  · exact fun i j => hd_eq (hd ..) ((hv ..).const_mul _) (hh.mono fun _ h => h.diag i j)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.HasDerivAt.slotFst {f : ℝ → E × F} {v} (h : HasDerivAt f v t) :
    HasDerivAt (fun x => (f x).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt _ h

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.HasDerivAt.slotSnd {f : ℝ → E × F} {v} (h : HasDerivAt f v t) :
    HasDerivAt (fun x => (f x).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt _ h

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.HasDerivAt.slotEntry {f : ℝ → Mat m n} {v}
    (h : HasDerivAt f v t) (i j) :
    HasDerivAt (fun x => f x i j) (v i j) t :=
  hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j

theorem d_comp {f : ℝ → E} {g : E → F} {v}
    (hg : DifferentiableAt ℝ g p) (hf : HasDerivAt f v t) (he : f t = p) :
    HasDerivAt (fun x => g (f x)) (fderiv ℝ g p v) t := by
  subst p; exact hg.hasFDerivAt.comp_hasDerivAt _ hf

theorem cd_affine (x v : E) : ContDiffAt ℝ k (fun y : ℝ => x + y • v) t :=
  contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)

theorem shot_line (hi : ContDiffAt ℝ 2 i.frame t) (hv : ContDiffAt ℝ 2 v.frame t) (x : ℝ) :
    (line i v x).shot t = i.shot t + x • v.shot t := by
  have he : deriv (line i v x).frame =ᶠ[𝓝 t] deriv i.frame + x • deriv v.frame := by
    filter_upwards [hi.eventually (by simp), hv.eventually (by simp)] with y a b
    exact ((a.differentiableAt (by simp)).hasDerivAt.add
      ((b.differentiableAt (by simp)).hasDerivAt.const_smul x)).deriv
  have a := (hi.derivWithin (by norm_num : 1+1 ≤ (2:ℕ∞ω))).differentiableAt (by simp)
  have b := (hv.derivWithin (by norm_num : 1+1 ≤ (2:ℕ∞ω))).differentiableAt (by simp)
  exact Prod.ext rfl (Prod.ext he.eq_of_nhds (he.deriv_eq.trans
    (a.hasDerivAt.add (b.hasDerivAt.const_smul x)).deriv))

/-- Parameter-dependent lens. -/
theorem cd_lens {i : E → Input θ} {t : E → ℝ}
    (hr : ContDiffAt ℝ k (fun x => (i x).r) p)
    (hq : ContDiffAt ℝ k (fun x => (i x).q (t x)) p)
    (ht : ContDiffAt ℝ k t p)
    (hg : ContDiffAt ℝ (k+n) (fun z : E × V 4 => (i z.1).g z.2)
      (p,(i p).tip (t p))) :
    ContDiffAt ℝ k (fun x => (i x).lens n (t x)) p := by
  have h := (Jar.cd_param (f := fun x => (i x).g) hg).slotComp
    (contDiffAt_id.prodMk (Slot.cd_pt hq.fst ht)) rfl
  exact hr.prodMk (hq.prodMk h)

/-! ## Linearized alignment -/

/-- Master slate family varying both parameter and instantaneous shot. -/
def master (i v : Input θ) (t : ℝ) (z : ℝ × Shot θ.a × V 3) :=
  (slate (line i v z.1) t z.2.1 z.2.2).1

theorem master_eq (x : ℝ)
    (ho : ((line i v x).frame t).OK) (hc : ContDiffAt ℝ 2 (line i v x).frame t) (y) :
    master i v t (x,(line i v x).shot t,y) = (line i v x).alc (tx t y) :=
  congrArg Prod.fst (slate_eq ho hc y)

theorem Pair.cd_master (h : Pair i v t) (hn : n+2 ≤ buffer θ) :
    ContDiffAt ℝ n (master i v t) (0,i.shot t,0) := by
  refine (cd_slate_param (f := line i v) (p := 0) (s := i.shot t)
    (k := n) (t := t) ?_ ?_ ?_ nat_infty).fst
  · rw [line_zero]; exact h.toAt
  · rw [line_zero]; rfl
  · rw [line_zero]
    have he := cd_line (h.toAt.c hn) (h.c_v hn)
    simpa using he

theorem Pair.lens_line (h : Pair i v t) (hm : m+n ≤ buffer θ) :
    ContDiffAt ℝ m (fun x => (line i v x).lens n t) 0 := by
  refine cd_lens (cd_affine i.r v.r) (cd_affine (i.q t) (v.q t)) contDiffAt_const ?_
  rw [line_zero]
  have he := cd_line (h.toAt.c hm) (h.c_v hm)
  rw [Nat.cast_add] at he
  exact he

def dMaster (i v : Input θ) (t : ℝ) (y : V 3) :=
  fderiv ℝ (master i v t) (0,i.shot t,y) (1,v.shot t,0)

theorem master_hd {s : ℝ → Shot θ.a} (hz : s 0 = i.shot t)
    (hs : HasDerivAt s (v.shot t) 0) {y}
    (hd : DifferentiableAt ℝ (master i v t) (0,i.shot t,y)) :
    HasDerivAt (fun x => master i v t (x,s x,y)) (dMaster i v t y) 0 :=
  d_comp hd ((hasDerivAt_id' _).prodMk (hs.prodMk (hasDerivAt_const _ _))) (by rw [hz])

theorem Pair.alc_hd (h : Pair i v t) (hθ : θ.Valid)
    (hi : ContDiffAt ℝ 2 i.frame t) (hv : ContDiffAt ℝ 2 v.frame t) {y}
    (hd : DifferentiableAt ℝ (master i v t) (0,i.shot t,y)) :
    HasDerivAt (fun x => (line i v x).alc (tx t y)) (dMaster i v t y) 0 := by
  apply (master_hd (by simp) (hd_line (i.shot t) _) hd).congr_of_eventuallyEq
  filter_upwards [h.near_line hθ] with x hx
  rw [← shot_line hi hv]
  exact (master_eq x hx.ok (hi.add ((contDiffAt_const (c := x)).smul hv)) y).symm

theorem daligned [InstantAPI] (hθ : θ.Valid) (h : i.Lamp T)
    (hv : i.DLamp v T) (ht : t ∈ T) : i.DAlignedSlice v t := by
  have hp := pair_of h.toBase hv.reg ht
  have hc : ContDiffAt ℝ 2 i.frame t := by simpa using h.fclass _ ht
  have hcv : ContDiffAt ℝ 2 v.frame t := by simpa using hv.fclass _ ht
  have ha := room hθ
  have hn : θ.a + 1 ≤ buffer θ := (Nat.le_succ _).trans (buffer_room hθ)
  -- Correct the velocity *only*, on the whole parameter line, to keep targets.
  let s (x : ℝ) : Shot θ.a := ((line i v x).frame t, ((line i v x).lens θ.a t).vel,
    (i.shot t).2.2 + x • (v.shot t).2.2)
  have hz : s 0 = i.shot t := by
    simp only [s, line_zero, zero_smul, add_zero]
    exact Prod.ext rfl (Prod.ext (hd_frame hθ h ht).deriv.symm rfl)
  have hcvel := cd_vel hθ hp.toAt.lens
  have hs : HasDerivAt s (v.shot t) 0 := by
    have hh := hcvel.slotHD (hp.lens_var hn) (by rw [line_zero])
    rw [hp.dvel hθ, ← (hv.dframed _ ht).deriv] at hh
    exact (hd_line (i.frame t) (v.frame t)).prodMk (hh.prodMk (hd_line _ _))
  let n := 50 * N θ + 1
  have hcs : ContDiffAt ℝ n s 0 :=
    (cd_affine (i.frame t) (v.frame t)).prodMk
      (((hcvel.of_le nat_infty).slotComp
        (hp.lens_line (by unfold n buffer; omega : n + θ.a ≤ buffer θ)) (by rw [line_zero])).prodMk
        (cd_affine _ _))
  have hm := hp.cd_master (by unfold n buffer; omega : n+2 ≤ buffer θ)
  let f (x y) := master i v t (x,s x,y)
  have hf : ContDiffAt ℝ n (Function.uncurry f) (0,0) :=
    hm.slotComp (contDiffAt_fst.prodMk
      ((hcs.comp (0,(0:V 3)) contDiffAt_fst).prodMk contDiffAt_snd)) (by simp [hz])
  -- First-order agreement between the true parameter line and corrected slate
  have hh : ∀ᶠ y in 𝓝 0,
      HasDerivAt (fun x => (line i v x).alc (tx t y)) (i.dalc v (tx t y)) 0 ∧
      HasDerivAt (fun x => f x y) (i.dalc v (tx t y)) 0 := by
    have hi : ContinuousAt (fun y : V 3 => ((0:ℝ),i.shot t,y)) 0 :=
      continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
    filter_upwards [hi.eventually (hm.eventually (by simp))] with y hy
    have hd := hy.differentiableAt (by simp [n])
    have he := hp.alc_hd hθ hc hcv hd
    rw [show i.dalc v (tx t y) = _ from he.deriv]
    exact ⟨he, master_hd hz hs hd⟩
  constructor
  · intro hr
    constructor
    · refine targets_var ha.1 (t := (0:ℝ)) (f := fun x y => (f x y).a)
        (hf.fst.of_le (by exact_mod_cast (show θ.a+1 ≤ n by unfold n; omega)))
        (hh.mono fun y h _ _ => h.2.slotFst.slotEntry _ _) ?_
      filter_upwards [hp.near_line hθ] with x hx
      have er : (line i v x).r = i.r := by change i.r + x • v.r = _; simp [hr]
      rw [← er]
      exact (hx.targets hθ (s := s x) rfl rfl).1
    · filter_upwards [hh] with y hy
      ext a b
      exact hd_eq (hy.1.slotFst.slotEntry b a) (hy.1.slotFst.slotEntry a b)
        (.of_forall fun x => (alc_sym (line i v x) (tx t y)).apply _ _)
  · refine (cd_dPar (t := (0:ℝ)) (f := f) (by simpa [n] using hf)).congr_of_eventuallyEq ?_
    exact hh.mono fun _ h => h.2.deriv.symm

/-! ## Assembly -/

theorem align [InstantAPI] : AlignAPI where
  cd_pull := cd_pull
  unchart_jet := unchart_jet
  good_met hθ _ _ h _ ht := ⟨(at_of h ht).met hθ, (at_of h ht).body hθ⟩
  cd_vel := cd_vel
  vel hθ _ _ h _ ht :=
    let hp := at_of h ht
    ⟨hp.vel hθ, (hp.vel hθ).trans (hp.met_eq hθ)⟩
  dvel hθ _ _ _ h hv _ ht := (pair_of h hv ht).dvel hθ
  cd_shot := cd_shot
  cd_alc hθ _ ha _ h := (cd_display hθ ha h).fst
  lens_mixed hθ _ ha _ h := display_neg hθ ha h
  cd_R := cd_R
  sliceRead hθ _ hT _ h _ ht := sliceRead hθ hT h ht
  aligned hθ _ _ h _ ht := aligned hθ h ht
  daligned hθ _ _ _ h hv _ ht := daligned hθ h hv ht

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.SlotDesk.align

end Branching.Cusp.SlotDesk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
