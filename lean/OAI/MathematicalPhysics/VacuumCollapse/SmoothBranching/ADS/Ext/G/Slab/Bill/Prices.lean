module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Prism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsNem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VJet

/-!
# Higher derivatives and shell prices
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Calculator Ultra.Grow
open Filter Topology
open Cal (SmoothNear)
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Ultra

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

abbrev Ticket := ℝ × Plate
abbrev Price := Net →L[ℝ] Net →L[ℝ] ℝ
abbrev Fee := Net →L[ℝ] ℝ

def halfPair : M4 →L[ℝ] M4 →L[ℝ] ℝ :=
  let e (i j : I4) := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  ∑ i, ∑ j, ((2:ℝ)⁻¹ • e i j).smulRight (e i j)

theorem halfPair_apply (a b) : halfPair a b = EE.pair ((2:ℝ)⁻¹ • a) b := by
  simp [halfPair, EE.pair]

def toll (p : Plate) : M4 →L[ℝ] Fee :=
  ((ContinuousLinearMap.compL ℝ Net M4 ℝ).flip (stamp p)).comp halfPair

@[bill_rule]
theorem smooth_toll {p} (h : Nice p.1) : SmoothNear toll p := by
  unfold toll; bill_track; exact h

def Ticket.OK (t : Ticket) := Nice t.2.1

def tagTicket (t : Tag) : Ticket := (t.1,t.2.1.1)

def veloPrice (t : Tag) : Price := fderiv ℝ rate (tagTicket t) (0,t.2.2)

@[bill_rule]
theorem smooth_tagTicket (t) : SmoothNear tagTicket t := by unfold tagTicket; bill_track

theorem smooth_runDiff {f : F → G} {g v : E → F} {x}
    (h : SmoothNear f (g x)) (k : SmoothNear g x) (l : SmoothNear v x) :
    SmoothNear (fun y => fderiv ℝ f (g y) (v y)) x := by
  bill_track

@[bill_rule]
theorem smooth_veloPrice {t} (h : Quite t) : SmoothNear veloPrice t := by
  unfold veloPrice
  refine smooth_runDiff (smooth_rate h) (smooth_tagTicket t) ?_
  bill_track

theorem velo_steady {s} (h : Steady s) (a x) : veloPrice (s.tag a x) = 0 := by
  rw [veloPrice, h.stopped]
  exact map_zero _

namespace Data
variable (d : Data)

def tab (p : Params) (x : X3) : Ticket := (d.scene p.2).tab (d.pt p x)
def price (p : Params) (x : X3) : Price := rate (d.tab p x)
def fee (p : Params) (x : X3) : Fee := R x • toll (d.tab p x).2 (d.f p x)

/-- Compact data shifted by a spacetime increment. -/
def reach (r : (Params × X3) × X4) :=
  (d.scene r.1.1.2).bar (d.pt r.1.1 r.1.2 + r.2)

namespace Ready
variable {d} {p : Params} (h : Ready d p) {x : X3} (hx : x ∈ shell d.m)
include h hx

theorem tabOK : Ticket.OK (d.tab p x) := rack_quite (h.compact x hx)

theorem reach_smooth : SmoothNear d.reach ((p,x),0) := by
  let g := fun r : (Params × X3) × X4 =>
    (d.par r.1.1.2 ((d.pt r.1.1 r.1.2 + r.2) 0), sp (d.pt r.1.1 r.1.2 + r.2))
  refine Cal.SmoothNear.comp (f := Function.uncurry d.gBar) (g := g) ?_ ?_
  · simp only [g,add_zero,d.sp_pt,Data.par_pt h.time.ne']
    exact (h.regular _ hx).1
  · unfold g par pt; bill_track

theorem profile_joint :
    SmoothNear (fun r : (Params × X3) × X4 =>
      (d.scene r.1.1.2).profile (d.pt r.1.1 r.1.2) r.2) ((p,x),0) := by
  let w := (site d.m 1 schwarz).w
  have k : SmoothNear w x := weight_smooth _ zero_le_one _ hx.1
  unfold Scene.profile Scene.ink Scene.L
  simp only [sp_pt]
  change SmoothNear (fun r : (Params × X3) × X4 =>
    (wall d.m r.1.2 (sp r.2),
     w (sp (focus (ℓ d.m r.1.2) (d.pt r.1.1 r.1.2) r.2)),
     d.reach (r.1, ℓ d.m r.1.2 • r.2))) ((p,x),0)
  unfold pt focus
  bill_track
  · simpa only [smul_zero,add_zero,sp_tx] using k
  · rw [smul_zero]; exact h.reach_smooth hx

theorem tab_joint : SmoothNear (Function.uncurry d.tab) (p,x) := by
  have a := Prism.smooth_family_jet
    (f := fun r : Params × X3 => (d.scene r.1.2).profile (d.pt r.1 r.2))
    (h.profile_joint hx)
  have b : SmoothNear (fun r : Params × X3 =>
      (d.scene r.1.2).plate (d.pt r.1 r.2)) (p,x) :=
    a.comp (x := (p,x)) (g := fun y => (y,0)) (by bill_track)
  change SmoothNear (fun r : Params × X3 => d.tab r.1 r.2) _
  simp only [tab, Scene.tab, sp_pt]
  change SmoothNear (fun r : Params × X3 =>
    (R r.2 ^ 2 * d.Λ, (d.scene r.1.2).plate (d.pt r.1 r.2))) _
  bill_track

theorem price_joint : SmoothNear (Function.uncurry d.price) (p,x) :=
  (smooth_rate (h.tabOK hx)).comp (x := (p,x)) (g := Function.uncurry d.tab) (h.tab_joint hx)

theorem fee_joint (f : Regular d.f p (shell d.m)) :
    SmoothNear (Function.uncurry d.fee) (p,x) := by
  have k := h.tab_joint hx
  have g := (f _ hx).1
  change SmoothNear (fun r : Params × X3 =>
    R r.2 • toll (Function.uncurry d.tab r).2 (Function.uncurry d.f r)) _
  bill_track
  exact h.tabOK hx

theorem first_smooth : SmoothNear (d.first x) p := by
  have k := h.reach_smooth hx
  have g := (h.regular _ hx).1
  have e (q : Params) : d.first x q =
      (Function.uncurry d.gBar (q,x), fderiv ℝ (fun y => d.reach ((q,x),y)) 0) := by
    change (_, fderiv ℝ ((d.scene q.2).bar) (d.pt q x)) =
      (_, fderiv ℝ (fun y => (d.scene q.2).bar (d.pt q x + y)) 0)
    rw [fderiv_comp_add_left, add_zero]
    rfl
  rw [funext e]
  bill_track [smooth_partial]

private def pairWall (d : Data) (x : X3) (y : X4) :=
  (wall d.m x (sp y), (d.scene 0).w (x + ℓ d.m x • sp y))

private theorem tab_near :
    ∀ᶠ q in 𝓝 p, d.tab q x =
      ((R x)^2 * d.Λ,
        (1,(d.scene 0).w x,(d.first x q).1), fun i =>
          let a := fderiv ℝ (pairWall d x) 0 (axis i)
          (a.1, a.2, ℓ d.m x • (d.first x q).2 (axis i))) := by
  have u : SmoothNear (pairWall d x) 0 := by
    unfold pairWall
    bill_track
    rw [show sp (0:X4) = 0 from rfl, smul_zero, add_zero]
    exact weight_smooth _ zero_le_one _ hx.1
  have k := (h.regular x hx).1
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually k.eventually] with q g
  have t : SmoothNear (d.scene q.2).bar (d.pt q x) := by
    let r := fun y : X4 => (d.par q.2 (y 0), sp y)
    refine Cal.SmoothNear.comp (f := Function.uncurry d.gBar) (g := r) ?_ ?_
    · simp only [r,Data.par_pt h.time.ne',sp_pt]; exact g
    · unfold r par; bill_track
  have e : (d.scene q.2).profile (d.pt q x) = fun y =>
      ((pairWall d x y).1,(pairWall d x y).2,
        (d.scene q.2).bar (focus (ℓ d.m x) (d.pt q x) y)) := by
    funext y
    simp only [Scene.profile, Scene.L, Scene.ink, pairWall, sp_pt]
    rw [show (d.scene q.2).m = d.m from rfl]
    rw [show sp (focus (ℓ d.m x) (d.pt q x) y) = x + ℓ d.m x • sp y by
      change sp (d.pt q x) + _ = _; rw [sp_pt]; rfl]
    rfl
  rw [tab,Scene.tab,Scene.plate,sp_pt]
  refine Prod.ext rfl (Prod.ext ?_ (funext fun i => ?_))
  · change (d.scene q.2).profile _ _ = _
    rw [Scene.profile_zero, sp_pt]
    change (_, _, d.gBar (d.par q.2 (d.pt q x 0)) (sp (d.pt q x))) = _
    rw [Data.par_pt h.time.ne',sp_pt]
    rfl
  · change step _ _ _ = _
    rw [e]
    have u₁ : Track (focus (ℓ d.m x) (d.pt q x)) 0 (axis i)
        (d.pt q x) (ℓ d.m x • axis i) :=
      (track_focus ..).change (focus_zero ..) rfl
    bill_diff
    rw [map_smul]
    rfl

theorem price_velo :
    fderiv ℝ (fun q => d.price q x) p ((d.m*d.δ)⁻¹ • (1,0)) =
      veloPrice ((d.scene p.2).tag d.m (d.pt p x)) := by
  let r := fun t : ℝ => path p ((d.m*d.δ)⁻¹ • (1,0)) t
  have tr : Track r 0 1 p ((d.m*d.δ)⁻¹ • (1,0)) := track_path ..
  have u : SmoothNear (fun q => d.tab q x) p :=
    (h.tab_joint hx).comp (g := fun q => (q,x)) (by bill_track)
  let t := tr.thenApply (u.track _)
  have k : (fun a => (d.tab (r a) x).2) =
      fun a => (d.scene p.2).plate (Slide d.m (d.pt p x) a) := by
    funext a
    have e : d.pt (r a) x = Slide d.m (d.pt p x) a := by
      simp only [Slide, sp_tx, pt, tx_zero, r, path, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have := h.time
      have := h.mass
      congr 1
      field_simp
    rw [tab, Scene.tab, e, show (r a).2 = p.2 by simp [r,path]]
  have u₁ := t.fst.slope
  have f : (fun a => (d.tab (r a) x).1) = fun _ => (R x)^2 * d.Λ := by
    funext
    rw [tab, Scene.tab, sp_pt]
    rfl
  rw [f, fderiv_const_apply, zero_apply] at u₁
  have eq : fderiv ℝ (fun q => d.tab q x) p ((d.m*d.δ)⁻¹ • (1,0)) =
      (0, ((d.scene p.2).tag d.m (d.pt p x)).2.2) := by
    refine Prod.ext u₁.symm (t.snd.slope.symm.trans ?_)
    rw [k]; rfl
  exact ((show Track _ _ _ _ _ from (u.track _).change rfl eq).thenApply
    ((smooth_rate (h.tabOK hx)).track _)).slope

end Ready
end Data

section
variable {b : Budget} {f : Hy (E → F)} {x : Hy E} {r : Hy ℝ}

/-- Centered charges (omit the zeroth order value). -/
def Charge (b : Budget) (r : Hy ℝ) (f : Hy (E → F)) (x : Hy E) :=
  AllJetAt b r (fun y => f y - f x) x

theorem Charge.deriv (h : Charge b r f x) : AllJetAt b r (fderiv ℝ f) x := by
  refine (AllJetAt.fderiv h).congr ?_
  filter_upwards with _
  apply Eventually.of_forall
  intro y
  symm
  exact fderiv_sub_const (f x)

theorem Charge.of_deriv (s : Ev (SmoothNear f x))
    (h : AllJetAt b r (fderiv ℝ f) x) : Charge b r f x := by
  intro n
  have k : JetAt b (n+1) r (fun y => f y - f x) x := by
    refine (h n).of_hasFDerivAt ?_ ?_
    · simp only [sub_self,norm_zero]; exact .zero
    · exact s.mono fun e => e.eventually.mono fun _ a =>
        a.differentiableAt.hasFDerivAt.sub_const _
  exact k.of_le (.of_forall (Nat.le_succ _))

theorem Charge.full (h : Charge b r f x) (k : r ≲[b] 1)
    (v : ‖f x‖ ≲[b] 1) : AllJetAt b 1 f x := by
  simpa only [sub_add_cancel] using (AllJetAt.mono h k).add (.const v)

theorem Charge.post (h : Charge b r f x) (s : Ev (SmoothNear f x)) (k : r ≲[b] 1)
    {a : F} (e : Near (𝓝 a) (f x)) {g : F → G} (m : SmoothNear g a) :
    Charge b r (fun y => g (f y)) x := by
  have es := s.and (e.ev m.eventually)
  refine Charge.of_deriv (es.mono fun c => c.2.comp c.1) ?_
  have j := (h.full k (by ugrow [bound_near e])).comp_left
    (.of_near m.fderiv_right.contDiffAt e)
  refine ((j.bilinear (ContinuousLinearMap.compL ..) h.deriv).mono (by ugrow [])).congr ?_
  exact es.mono fun c =>
    (c.1.eventually.and (c.1.continuousAt.eventually c.2.eventually)).mono
      fun _ a => fderiv_comp _ a.2.differentiableAt a.1.differentiableAt
end

/-! ## Pointwise higher derivatives -/

namespace Offer
variable {o : Ops} {d : Hy Data} {p : Hy Params} {b : Budget} {J : Hy ℝ}
variable (h : Offer o d p b J) (g : Ev (d.Ready p))
variable {x : Hy X3} (hx : Ev (x ∈ shell d.m))
include h g hx

theorem radius : R x ≲[b] 1 := by
  have k : Ev (0 < d.m ∧ 0 ≤ d.m * R x ∧ d.m * R x ≤ 3) :=
    (g.and hx).mono fun e => ⟨e.1.mass, dil_range e.1.mass.le e.1.small e.2.2⟩
  ugrow [h.mass,k]

theorem length : ℓ d.m x ≲[b] 1 := by
  have k : Ev (0 ≤ z d.m x ∧ z d.m x ≤ 1) :=
    hx.mono fun e => ⟨e.2,z_le_one _ _⟩
  unfold ℓ
  ugrow [k,h.radius g hx]

theorem ticket : Charge b d.δ (fun q => d.tab q x) p := by
  have s := g.and hx
  have k : Charge b d.δ (d.first x) p := by
    have u := s.mono fun e => e.1.first_smooth e.2
    exact Charge.of_deriv u fun n =>
      ⟨u.mono fun t => t.fderiv_right.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top),
        h.metric x n hx⟩
  unfold Charge at k ⊢
  have a : AllJetAt b d.δ (fun q =>
      (((0:ℝ),(0,0,(d.first x q - d.first x p).1),
      fun i => (0,0,ℓ d.m x • (d.first x q - d.first x p).2 (axis i))) : Ticket)) p := by
    refine AllJetAt.zero.prodMk ((AllJetAt.zero.prodMk
      (AllJetAt.zero.prodMk k.fst)).prodMk (.pi fun i =>
      AllJetAt.zero.prodMk (AllJetAt.zero.prodMk ?_)))
    exact ((k.snd.clm_apply_const (c := axis i) (B := 1) (by ugrow [])).const_smul
      (h.length g hx)).mono (by ugrow [])
  refine a.congr ?_
  filter_upwards [s] with _ e
  have t := e.1.tab_near e.2
  filter_upwards [t] with q u
  rw [u,t.self_of_nhds]
  simp [Prod.mk_sub_mk, smul_sub]
  funext i
  simp [Prod.mk_sub_mk]

omit h in
theorem anchor : ∃ t : Ticket, t.OK ∧ Near (𝓝 t) (d.tab p x) := by
  obtain ⟨t,a,e⟩ := near_of_isCompact rack_compact ((g.and hx).mono fun r => r.1.compact x r.2)
  exact ⟨tagTicket t,rack_quite a,e.map_nhds (smooth_tagTicket _).continuousAt⟩

theorem price : Charge b d.δ (fun q => d.price q x) p := by
  obtain ⟨t,a,e⟩ := anchor g hx
  refine (h.ticket g hx).post ?_ h.scale e (smooth_rate a)
  filter_upwards [g,hx] with _ c l
  exact (c.tab_joint l).comp (g := fun q => (q,x)) (by bill_track)

theorem action {f : Plate → F} (m : ∀ z, Nice z.1 → SmoothNear f z) :
    AllJetAt b 1 (fun q => f (d.tab q x).2) p := by
  obtain ⟨t,a,e⟩ := anchor g hx
  exact ((h.ticket g hx).full h.scale (by ugrow [bound_near e])).snd.comp_left
    (.of_near (m _ a).contDiffAt e.snd)

theorem fee : AllJetAt b J (fun q => d.fee q x) p := by
  have u : AllJetAt b J (fun q => d.f q x) p := by
    refine fun n => ⟨?_, h.force x n hx⟩
    filter_upwards [h.regular,hx] with _ r e
    exact (((r _ e).1.comp (g := fun q => (q,x)) (by bill_track)).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top))
  exact (((h.action g hx (f := toll) (fun _ => smooth_toll)).clm_apply u).const_smul
    (h.radius g hx)).mono (by ugrow [])

end Offer

def booth (m : ℝ) : Set X3 :=
  shell m ∩ Metric.closedBall 0 (2/m)

theorem closed_shell (m) : IsClosed (shell m) :=
  (isClosed_le continuous_const rad_cont).inter
    (isClosed_le continuous_const (continuous_iff_continuousAt.mpr
      (fun x => (smooth_z m x).continuousAt)))

theorem compact_booth (m) : IsCompact (booth m) :=
  (isCompact_closedBall ..).inter_left (closed_shell m)

instance (m) : CompactSpace (booth m) := isCompact_iff_compactSpace.mp (compact_booth m)

theorem shell_booth {m : ℝ} (h : 0 < m) : shell m ⊆ booth m := by
  intro x hx
  refine ⟨hx, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_le_rad x).trans ((le_div_iff₀ h).mpr ?_)
  have e := hx.2
  rw [z_eq] at e
  nlinarith only [e]

def poster (m : ℝ) (f : X3 → E) : C(booth m,E) :=
  ContinuousMap.mkD (fun x => f x) 0

def post (m : ℝ) (f : E → X3 → F) (p : E) := poster m (f p)

structure Showing (m : ℝ) (f : E → X3 → F) (p : E) : Prop where
  smooth : SmoothNear (post m f) p
  val : ∀ᶠ q in 𝓝 p, ∀ x : booth m, post m f q x = f q x

omit [NormedSpace ℝ E] in
theorem poster_apply {m} {f : X3 → E} (h : ContinuousOn f (booth m)) (x : booth m) :
    poster m f x = f x := by
  unfold poster ContinuousMap.mkD
  rw [dite_eq_left (show Continuous (fun x : booth m => f x) from
    continuousOn_iff_continuous_domRestrict.mp h)]
  rfl

omit [NormedSpace ℝ E] in
theorem booth_eventually {m} {p : E} {P : E × X3 → Prop}
    (h : ∀ x ∈ booth m, ∀ᶠ q in 𝓝 (p,x), P q) :
    ∀ᶠ y in 𝓝 p, ∀ x ∈ booth m, P (y,x) := by
  let i : C(booth m,X3) := ⟨Subtype.val, continuous_subtype_val⟩
  have a := eventually_all_path (γ := i) (l := 𝓝 p) (p := P) (fun x => by
    rw [← nhds_prod_eq]; exact h x x.property)
  exact ((tendsto_id.prodMk (tendsto_const_nhds (x := i))).eventually a).mono
    fun _ k x hx => k ⟨x,hx⟩

theorem showing {m} {f : E → X3 → F} {p}
    (h : ∀ x ∈ shell m, SmoothNear (Function.uncurry f) (p,x)) : Showing m f p := by
  have a : ∀ᶠ y in 𝓝 p, ∀ x ∈ booth m, ContDiffAt ℝ ∞ (Function.uncurry f) (y,x) :=
    booth_eventually (P := ContDiffAt ℝ ∞ _) (fun x hx => h x hx.1)
  refine ⟨a.mono fun y k => contDiffAt_mkD (r₀ := Function.uncurry f)
    (γ := (⟨Subtype.val, continuous_subtype_val⟩ : C(booth m,X3)))
    (fun x => k _ x.property) (by simp), a.mono fun y k x => poster_apply ?_ x⟩
  intro z hz
  exact ((k z hz).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

theorem Showing.deriv {m} {f : E → X3 → F} {p} (h : Showing m f p) (x : booth m) (v) :
    (fderiv ℝ (post m f) p v) x = fderiv ℝ (fun q => f q x) p v :=
  ((h.smooth.track v).clm (ContinuousMap.evalCLM ℝ x)).slope.symm.trans
    (step_congr (h.val.mono fun _ e => e x))

theorem booth_jet {m} {F₀ : E → C(booth m,F)} {p} (s : SmoothNear F₀ p)
    {k : ℕ} {b : ℝ} (b₀ : 0 ≤ b)
    (h : ∀ x, jnorm k (fun q => F₀ q x) p ≤ b) :
    jnorm k F₀ p ≤ b := by
  refine jnorm_le_iff.mpr (fun i hi =>
    ContinuousMultilinearMap.opNorm_le_bound b₀ (fun v => ?_))
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  change ‖((ContinuousMap.evalCLM ℝ x).compContinuousMultilinearMap
    (iteratedFDeriv ℝ i F₀ p)) v‖ ≤ _
  rw [← ContinuousLinearMap.iteratedFDeriv_comp_left _ s.contDiffAt
    (WithTop.coe_le_coe.mpr le_top)]
  exact (ContinuousMultilinearMap.le_opNorm ..).trans
    (mul_le_mul_of_nonneg_right (jnorm_le_iff.mp (h x) i hi) (by positivity))

theorem booth_VJet {b : Budget} {m A : Hy ℝ} {f : Hy (E → X3 → F)}
    {g : Family (E → C(booth m,F))} {p : Hy E} (s : Ev (SmoothNear g p))
    (e : Ev (∀ᶠ q in 𝓝 p, ∀ x, g q x = f q x))
    (h : ∀ x : Hy X3, Ev (x ∈ shell m) → AllJetAt b A (fun q => f q x) p)
    (k : ℕ) : VJet b k A g p := by
  obtain ⟨C,hC,c0,u⟩ := b.uniform (fun x => x ∈ shell m)
    (fun x => jnorm k (fun q => f q x) p) (fun _ => A)
    (fun x hx => (h x hx k).bound)
  have t : C*|A| ≲[b] A := by ugrow [hC]
  apply VJet.of_bound t
  filter_upwards [s,e,c0,u] with _ a i c v
  refine ⟨a.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top),
    booth_jet a (by positivity) (fun x => ?_)⟩
  rw [jnorm_congr (i.mono fun _ d => d x)]
  exact (le_abs_self _).trans (v _ x.property.1)

theorem Data.Ready.prices {d p} (h : Data.Ready d p) :
    Showing d.m d.price p := showing (fun _ => h.price_joint)

theorem Data.Ready.fees {d p} (h : Data.Ready d p) (f : Regular d.f p (shell d.m)) :
    Showing d.m d.fee p := showing (fun _ e => h.fee_joint e f)

/-- Uniformly bounded linear collection of prices on the shell
(`booth` is just the shell when m is positive). -/
structure Bank (m : ℝ) (T : (X3 → F) → G) (K : ℝ) : Prop where
  linear (r : ℝ) {f g : X3 → F} :
    ContinuousOn f (booth m) → ContinuousOn g (booth m) →
    T (r • f + g) = r • T f + T g
  norm {f : X3 → F} {c : ℝ} :
    ContinuousOn f (booth m) → 0 ≤ c → (∀ x ∈ booth m, ‖f x‖ ≤ c) → ‖T f‖ ≤ K*c
  nonneg : 0 ≤ K

namespace Bank
variable {m K : ℝ} {T : (X3 → F) → G} (h : Bank m T K)

private theorem zero (h : Bank m T K) {f} (e : ∀ x ∈ booth m, f x = 0) : T f = 0 := by
  have c : ContinuousOn f (booth m) := continuousOn_const.congr e
  simpa using h.norm c le_rfl (fun x hx => by rw [e x hx,norm_zero])

theorem congr (h : Bank m T K) {f g} (c : ContinuousOn g (booth m))
    (e : Set.EqOn f g (booth m)) : T f = T g := by
  have a := h.linear (-1) c (c.congr e)
  rw [h.zero, neg_one_smul] at a
  · exact (neg_add_eq_zero.mp a.symm).symm
  · intro x hx; simp [e hx]

def Factors (T : (X3 → F) → G) (L : C(booth m,F) →L[ℝ] G) : Prop :=
  ∀ u f, (∀ x : booth m, u x = f x) → T f = L u

include h

private theorem factor : ∃ L : C(booth m,F) →L[ℝ] G, ‖L‖ ≤ K ∧ Factors T L := by
  classical
  let pad (u : C(booth m,F)) (x : X3) := if p : x ∈ booth m then u ⟨x,p⟩ else 0
  have c (u) : ContinuousOn (pad u) (booth m) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact u.continuous.congr (fun x => by simp [pad])
  have e (r : ℝ) (u v) : T (pad (r • u + v)) = r • T (pad u) + T (pad v) := by
    rw [← h.linear r (c u) (c v)]
    congr 1
    funext x
    by_cases b : x ∈ booth m <;> simp [pad,b]
  have z : T (pad 0) = 0 := h.zero (by simp [pad])
  let M : C(booth m,F) →ₗ[ℝ] G :=
    { toFun := fun u => T (pad u)
      map_add' := fun u v => by simpa using e 1 u v
      map_smul' := fun r u => by simpa [z] using e r u 0 }
  have b (u) : ‖M u‖ ≤ K * ‖u‖ := by
    apply h.norm (c u) (norm_nonneg _)
    intro x hx
    simpa [pad,hx] using u.norm_coe_le_norm ⟨x,hx⟩
  exact ⟨M.mkContinuous K b, ContinuousLinearMap.opNorm_le_bound _ h.nonneg b,
    fun u f g => h.congr (c u) (fun x hx => by simp [pad,hx,g])⟩

theorem track {f : E → X3 → F} {p} (s : Showing m f p)
    (v : E) (g : X3 → F)
    (e : ∀ x ∈ booth m, fderiv ℝ (fun q => f q x) p v = g x) :
    Track (fun q => T (f q)) p v (T (f p)) (T g) := by
  obtain ⟨L,_,t⟩ := h.factor
  have a := (s.smooth.track v).clm L
  refine Track.change
    (a.congr (s.val.mono fun _ k => (t _ _ k).symm))
    (t _ _ s.val.self_of_nhds).symm
    (t _ _ (fun x => (s.deriv x v).trans (e x x.property))).symm

theorem smooth {f : E → X3 → F} {p} (s : Showing m f p) :
    SmoothNear (fun q => T (f q)) p :=
  (h.track s 0 _ (fun _ _ => rfl)).smooth

end Bank

section
variable {V : Hy Type} [∀ [UIdx], NormedAddCommGroup V] [∀ [UIdx], NormedSpace ℝ V]
variable {m A K : Hy ℝ} {b : Budget} {T : Family ((X3 → F) → V)}
variable (h : Ev (Bank m T K)) (k : K ≲[b] 1)
variable {f : Hy (E → X3 → F)} {p : Hy E} (s : Ev (Showing m f p))
include h k s

theorem collect
    (a : ∀ x : Hy X3, Ev (x ∈ shell m) → AllJetAt b A (fun q => f q x) p)
    (n : ℕ) : jnorm n (fun q => T (f q)) p ≲[b] A := by
  obtain ⟨L,u⟩ := ev_exists'.mp (h.mono Bank.factor)
  have z : ‖L‖ ≲[b] 1 := by ugrow [u.left,k]
  have g := (booth_VJet (s.mono Showing.smooth) (s.mono Showing.val) a n).clm_comp z
  simp only [one_mul] at g
  exact (g.congr (g := fun q => T (f q)) ((u.and s).mono
    fun e => e.2.val.mono fun _ hx => e.1.2 _ _ hx)).bound

theorem collect_centered
    (a : ∀ x : Hy X3, Ev (x ∈ shell m) → Charge b A (fun q => f q x) p)
    (n : ℕ) : jnorm n (fderiv ℝ (fun q => T (f q))) p ≲[b] A := by
  obtain ⟨L,u⟩ := ev_exists'.mp (h.mono Bank.factor)
  have z : ‖L‖ ≲[b] 1 := by ugrow [u.left,k]
  have c : VJet b (n+1) A (fun q => post m f q - post m f p) p := by
    apply booth_VJet (f := fun q x => f q x - f p x)
    · exact s.mono fun r =>
        (Track.sub (r.smooth.track 0) (Track.const (y := post m f p))).smooth
    · exact s.mono fun r => r.val.mono fun _ e x =>
        congrArg₂ (· - ·) (e x) (r.val.self_of_nhds x)
    · exact a
  have g := c.clm_comp z
  simp only [one_mul,map_sub] at g
  have t : VJet b (n+1) A (fun q => T (f q) - T (f p)) p :=
    g.congr ((u.and s).mono fun e => e.2.val.mono fun _ hx =>
      congrArg₂ (· - ·) (e.1.2 _ _ hx) (e.1.2 _ _ e.2.val.self_of_nhds))
  refine (t.fderiv.congr (g := fderiv ℝ (fun q => T (f q))) ?_).bound
  filter_upwards with _
  apply Eventually.of_forall
  intro y
  symm
  exact fderiv_sub_const (T (f p))
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill
