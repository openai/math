module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayTailStudio
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamVenue
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge

open scoped Names

open_stabilization_methods

/-!
# Tail optics at a station

Proof of `StationTailAPI`. At a fixed asymptotic direction we can widen
the fitted wedge to work at ordinary smooth points, including through the
tip estimates that give the zoom decay.

We also set up the tail solver on lanes; this includes uniform lower
bounds, on closed sub-trays, that use the nondegenerate trajectory
labels and their change of chart on the zoom.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
section
open SmoothBranching SmoothBranching.Wedge
open Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ SmoothBranching.Ultra SmoothBranching.Bichar Branching.Stab SmoothBranching.Stab Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Studio Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
sb_fix_matrix

local notation "Z" => V 4
local notation "Q" => (ℝ × Phase)
open Function (uncurry)
variable {θ : Turf}

namespace Studio
open SmoothBranching.Extensions

open SmoothBranching.Wedge.Koba

def pos (q : Q) := tx q.1 q.2.1

lemma cd_pos {k : ℕ∞ω} {x : Q} : ContDiffAt ℝ k pos x :=
  contDiffAt_fst.tx contDiffAt_snd.fst

lemma roll_pos (r : Frame.Rates) (q : Q) :
    r.roll 0 (pos q) = tx q.1 (r.dil q.1 * q.2.1) := by
  simp [Frame.Rates.roll,pos]

section

variable (τ : Take θ) (o : Song θ)

def decM (σ) (x) := Reduced.decode ((τ.shiftTip o σ).u.uncurry x)

def hamilton (σ : ℝ) (q : Q) :=
  Frame.comovingHam (decM τ o σ) τ.rates q.1
    (τ.varFrame o σ q.1) (deriv (τ.varFrame o σ) q.1) q.2

lemma play_place (σ q) :
    τ.playOut o σ (pos q) =
      tx q.1 ((τ.varFrame o σ q.1).X (τ.rates.dil q.1 * q.2.1)) := by
  rw [Take.playOut,Function.comp_apply,roll_pos,Frame.chart_tx]

variable {τ o} {σ : ℝ} {q : Q}

lemma decode_coherent {u : Ten ℝ} (hu : Reduced.Good u) :
    Coherent (Reduced.psym u) (Reduced.decode u) := by
  have h := hu.sliced.smul (Real.exp_pos (2 * Reduced.size u))
  exact ⟨h,_,inv_pos.mpr (neg_pos.mpr h.inv_neg), Reduced.psym_decode _⟩

lemma frame_coherent (h : τ.Spins o 1 σ q.1)
    (hg : Reduced.Good ((τ.shiftTip o σ).u.uncurry (τ.playOut o σ (pos q)))) :
    Coherent ((τ.shiftTip o σ).alc (τ.rates.roll 0 (pos q))).a
      ((τ.varFrame o σ q.1).metric (deriv (τ.varFrame o σ) q.1) (decM τ o σ)
        q.1 (τ.rates.dil q.1 * q.2.1)) := by
  rw [Take.playOut,Function.comp_apply,roll_pos] at hg
  rw [roll_pos]
  unfold Cusp.Input.alc Cusp.Input.al
  rw [Take.shiftTip_frame]
  exact Coherent.align (decode_coherent hg)
    (h.slice.differentiableAt one_ne_zero).hasDerivAt h.ok

lemma ham_speed (h : τ.Spins o 1 σ q.1)
    (hg : Reduced.Good ((τ.shiftTip o σ).u.uncurry (τ.playOut o σ (pos q))))
    (hd : drift (τ.playLC o σ (pos q)).a q.2.2 < 0) :
    hamilton τ o σ q = speed (τ.playLC o σ (pos q)).a q.2.2 :=
  Koba.comovingHam_eq (frame_coherent h hg) hd

end

variable {τ : Take θ} {M : Mold} {B : Budget} {A : Hy (ℝ → ℝ)} {o : Hy (Song θ)}

lemma nlim_bound {E : Type*} [SeminormedAddCommGroup E] {x : Hy E} {x₀ : E}
    (n : Near (𝓝 x₀) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C,-,hc⟩ := n.bounded
  exact (Bound.of_le (.of_forall (norm_nonneg _)) (hc.mono fun g => g.le)).trans (.const C)

lemma Mix.hamilton {x : Hy Q} {p : V 3} (m : Mix τ M B o A)
    (hz : Far τ M (pos x)) (hp : Near (𝓝 p) x.2.2) (hp0 : 0 < p 0) :
    TJetAt B (A x.1) (fog τ x.1) (Studio.hamilton τ o) x := by
  have c : AllJetAt B 1 (fun y => y - x) x := by
    simp_rw [sub_eq_neg_add]
    exact AllJetAt.comp_add_left (-x) (.id (by simp only [neg_add_cancel]; exact .const _))
  have pc : TJetAt B (A x.1) 1 (fun _ y => pos y - pos x) x := by
    apply TJetAt.stationary
    exact .pi fun i => Fin.cases c.fst (fun j => c.snd.fst.apply j) i
  have jp : TJetAt B (A x.1) 1 (fun _ y => y.2.2) x := by
    apply TJetAt.stationary
    simpa using c.snd.snd.add (.const (B.of_bound (nlim_bound hp)))
  let F : Hy (ℝ → Q → Mat 4 4) := fun σ y => (τ.playLC o σ (pos y)).a
  let u : Hy (ℝ → Q → ℝ) := fun σ y => (τ.redOp o σ y.1).w
  have je : TJetAt B (A x.1) (fog τ x.1) (fun σ y => F σ y - mixed (u σ y)) x :=

    TJetAt.comp_centered (f := fun _ => pos) (m.error hz).fst pc
  obtain ⟨v,hv,nu⟩ := m.w_limit x.1
  have nu : Near (𝓝 v) (u 0 x) := by simp_rw [u,Take.redOp_zero]; exact nu
  have nt := nu.map_nhds cd_mixed.continuous.continuousAt
  have tiny : fog τ x.1 ≺ 1 := hz.fog
  have nF : Near (𝓝 (mixed v)) (F 0 x) := by
    have ne : Near (𝓝 0) (F 0 x - mixed (u 0 x)) := by
      rw [near_nhds_iff]
      simp_rw [dist_zero_right,F,u,Take.playLC_zero,Take.redOp_zero]
      intro contra
      exact tiny (contra.trans (Budget.bound_base.mp ((m.toBase.error hz).fst.val)))
    simpa using ne.add nt
  have ju : TJetAt B (A x.1) 1 u x :=
    TJetAt.comp_centered (f := fun _ => pos) ((m.red_z (pos x)).fst.entry 0 1) pc
  have jt := ju.smooth cd_mixed.contDiffAt nu
  have jF : TJetAt B (A x.1) 1 F x := by
    simpa using (je.mono (by ugrow [tiny])).add jt
  have nh := speed_near (mul_neg_of_neg_of_pos hv hp0)
  refine ((jF.prodMk jp).smooth_sub (jt.prodMk jp) ?_ (nF.prodMk hp) (nt.prodMk hp)
    (nh.mono fun _ h => h.2)).congr ?_
  · simp only [Prod.mk_sub_mk, sub_self]
    exact je.prodMk .zero
  filter_upwards [(jF.prodMk jp).ev (nF.prodMk hp) nh, hz.inside, m.spins x.1 1,
    m.u_var hz.inside 1] with _ d hx g cg
  rw [Nat.cast_one] at g
  have pmap := contDiffAt_fst.prodMk (go (x := ((0:ℝ),x)) contDiffAt_snd (cd_pos (k := 1)))
  have a := contDiffAt_fst.prodMk (go pmap (g.out_cd (z := pos x)))
  have cg' := a.continuousAt
  have tp : Tendsto (fun y => (y.1, τ.playOut o y.1 (pos y.2)))
      (𝓝 (0,x)) (𝓝 (0,rewind τ (pos x))) := by
    rw [← τ.playOut_zero o]
    exact cg'
  have good : Reduced.Good ((τ.shiftTip o 0).u.uncurry (rewind τ (pos x))) := by
    rw [Take.shiftTip_zero]
    exact m.good hx
  filter_upwards [tp.eventually (cg.continuousAt.eventually (Reduced.isOpen_good.mem_nhds good)),
    pmap.continuousAt.eventually (g.there (z := pos x) (by decide)), d] with y gy sy dy
  simp only [uncurry,speed_mixed,sub_zero]
  exact ham_speed sy gy dy.1

private lemma decode_teq {u v : ℝ → Ten ℝ}
    (du : DifferentiableAt ℝ u 0) (dv : DifferentiableAt ℝ v 0) :
    Teq (fun σ => Reduced.decode (u σ + σ • v σ))
      (fun σ => Reduced.decode (u σ) + σ • fderiv ℝ Reduced.decode (u σ) (v σ)) := by
  have c := Reduced.decode_cd (n := 2) contDiffAt_id (x := u 0)
  let D := fderiv ℝ Reduced.decode (u 0)
  have d : HasFDerivAt Reduced.decode D (u 0) :=
    (c.differentiableAt (by decide)).hasFDerivAt
  have l := du.hasDerivAt.add ((hasDerivAt_id (0:ℝ)).smul dv.hasDerivAt)
  simp at l
  have ll := d.comp_hasDerivAt_of_eq 0 l (by simp)
  have e := (((c.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).comp 0 du).clm_apply dv
  have rr := (d.comp_hasDerivAt 0 du.hasDerivAt).add ((hasDerivAt_id (0:ℝ)).smul e.hasDerivAt)
  refine ⟨ll.differentiableAt,rr.differentiableAt,by simp,?_⟩
  exact ll.deriv.trans (Eq.trans (by simp [D]) rr.deriv.symm)

private lemma hamilton_teq {o : Song θ} {q : Q} {k : ℕ∞ω} (hk : 1 ≤ k)
    (h : τ.Spins o (k+1) 0 q.1)
    (cu : ContDiffAt ℝ k τ.u.uncurry (τ.playOut o 0 (pos q)))
    (cv : ContDiffAt ℝ k o.u.uncurry (τ.playOut o 0 (pos q)))
    (hg : Reduced.Good (τ.u.uncurry (τ.playOut o 0 (pos q))))
    (hp : 0 < q.2.2 0) :
    ContDiffAt ℝ k (fun w => τ.tkHam o w.1 w.2.1 w.2.2) (0,q) ∧
      Teq (fun σ => hamilton τ o σ q) (fun σ => τ.tkHam o σ q.1 q.2) := by
  let b := ((0:ℝ),q)
  let r := τ.rates
  let w (y : ℝ × Q) := τ.varFrame o y.1 y.2.1
  let dw (y : ℝ × Q) := deriv (τ.varFrame o y.1) y.2.1
  let z (y : ℝ × Q) := r.dil y.2.1 * y.2.2.1
  let p (y : ℝ × Q) := (r.dil y.2.1)⁻¹ * y.2.2.2
  let j y := (w y).Xjet (dw y) (z y)
  let x (y : ℝ × Q) := tx y.2.1 ((w y).X (z y))
  let l (y : ℝ × Q) := decM τ o y.1 (x y)
  let m (y : ℝ × Q) := τ.I (x y) + y.1 • τ.dI o.u (x y)
  have nk : k ≠ 0 := (one_pos.trans_le hk).ne'

  have cw : ContDiffAt ℝ k w b :=
    by
      have h1 := go (x := b) (contDiffAt_fst.prodMk contDiffAt_snd.fst) (h.cd.of_le (show k ≤ _ from le_self_add))
      exact h1
  have cdw : ContDiffAt ℝ k dw b := by
    have ct : ContDiffAt ℝ (k+1) (uncurry fun y : ℝ × Q => τ.varFrame o y.1) (b,b.2.1) :=
      by
        have h1 := go (x := (b,b.2.1)) (contDiffAt_fst.fst.prodMk contDiffAt_snd) h.cd
        exact h1
    exact (ct.fderiv contDiffAt_snd.fst le_rfl).clm_apply contDiffAt_const
  have cd : ContDiffAt ℝ k (fun y => r.dil y.2.1) b := by
    refine contDiffAt_pi.mpr fun i => ?_
    unfold Frame.Rates.dil; fun_prop
  have cz : ContDiffAt ℝ k z b := cd.mul contDiffAt_snd.snd.fst
  have cp : ContDiffAt ℝ k p b :=
    (contDiffAt_pi.mpr fun i => (contDiffAt_pi.mp cd i).inv (r.dil_pos _ _).ne').mul
      contDiffAt_snd.snd.snd
  have cj := Frame.Slot.cd_Xjet cw cdw cz
  have cx : ContDiffAt ℝ k x b := contDiffAt_snd.fst.tx (Frame.Slot.cd_X cw cz)
  rw [play_place] at cu cv
  have u := go cx cu
  have v := go cx cv
  have cm : ContDiffAt ℝ k m b := by
    have c := Reduced.decode_cd (n := k+1) contDiffAt_id (x := τ.u.uncurry (x b))
    exact (Reduced.decode_cd u).add
      (contDiffAt_fst.smul ((go u (c.fderiv_right le_rfl)).clm_apply v))
  have E : Teq (fun σ => l (σ,q)) (fun σ => m (σ,q)) :=
    decode_teq ((u.comp₂ contDiffAt_id contDiffAt_const).differentiableAt nk)
      ((v.comp₂ contDiffAt_id contDiffAt_const).differentiableAt nk)

  have cs : Sliced (pull (l b) (j b)) :=
    (frame_coherent (q := q) (h.of_le le_add_self) (by rw [Take.shiftTip_zero]; exact hg)).1
  have pn : p b ≠ 0 := by
    have : 0 < p b 0 := mul_pos (inv_pos.mpr (r.dil_pos _ _)) hp
    exact fun eq => by simp [eq] at this
  constructor
  · have cs' : Sliced (pull (m b) (j b)) := E.eq ▸ cs
    exact (go ((cm.pull cj).prodMk cp) (cd_ham cs' pn)).sub
      (contDiffAt_snd.snd.snd.dotProduct (contDiffAt_const.mul contDiffAt_snd.snd.fst))
  · have j' := Teq.refl ((cj.comp₂ contDiffAt_id contDiffAt_const).differentiableAt nk)
    have pull' := (E.prodMk j').comp
      (((contDiffAt_fst (n := 1)).pull contDiffAt_snd).differentiableAt one_ne_zero)
    exact ((pull'.prodMk (.const (p b))).comp
      ((cd_ham (n := 1) cs pn).differentiableAt one_ne_zero)).sub (.const _)

lemma Mix.tkHam {x : Hy Q} {p : V 3} (m : Mix τ M B o A)
    (hz : Far τ M (pos x)) (hp : Near (𝓝 p) x.2.2) (hp0 : 0 < p 0) :
    TJetAt B (A x.1) (fog τ x.1) (fun σ => uncurry (τ.tkHam o σ)) x := by
  have g (k : ℕ) : Ev (∀ᶠ q : Q in 𝓝 x,
      ContDiffAt ℝ k (fun w => τ.tkHam o w.1 w.2.1 w.2.2) (0,q) ∧
      Teq (fun σ => Studio.hamilton τ o σ q) (fun σ => τ.tkHam o σ q.1 q.2)) := by
    filter_upwards [hz.inside,m.du (k+1) _ hz.inside,m.spins x.1 (k+1+1),
      hp.ev ((continuous_apply (0 : Fin 3)).continuousAt.eventually (lt_mem_nhds hp0))]
      with _ hx cv sp pe
    have t : Tendsto (fun q => ((0:ℝ),pos q)) (𝓝 x) (𝓝 (0,pos x)) :=
      tendsto_const_nhds.prodMk_nhds (cd_pos (k := 1)).continuousAt
    have u : Tendsto (fun q => τ.playOut o 0 (pos q)) (𝓝 x) (𝓝 (rewind τ (pos x))) := by
      rw [← τ.playOut_zero o]
      exact (sp.out_cd (z := pos x)).continuousAt.tendsto.comp t
    have pn : ∀ᶠ q in 𝓝 x, 0 < q.2.2 0 :=
      ((continuous_apply 0).comp continuous_snd.snd).continuousAt.eventually (lt_mem_nhds pe)

    filter_upwards [t.eventually (sp.there (z := pos x) (by simp)),
      u.eventually (m.isOpen.mem_nhds hx), u.eventually (cv.eventually (by simp)), pn]
      with q sq hq cq pq
    rw [Nat.cast_add,Nat.cast_one] at sq
    have e := hamilton_teq (q := q) (by norm_cast; omega) sq
      ((m.u_cd hq).of_le (WithTop.coe_le_coe.mpr le_top)) cq (m.good hq) pq
    exact ⟨e.1.of_le (by norm_cast; omega), e.2⟩
  exact (m.hamilton hz hp hp0).congr_teq
    (fun k => (g k).mono fun u => u.self_of_nhds.1)
    ((g 0).mono fun u => u.mono fun _ v => v.2.symm)

end Studio

private lemma fog_eq (τ : Take θ) (t) :
    fog τ t = Real.exp (0.44 * θ.α * τ.rates.κ * t) := by
  rw [fog,Frame.Rates.d_eq,← Real.exp_mul]
  ring_nf

lemma silent_input [Tracks] [StateAPI] {τ : Take θ} (hk : 0 ≤ τ.rates.κ) (lo : ℝ) :
    WInput .base τ lo 0 1 :=
  .of_periodic (.of_forall hk) (.of_forall (Submodule.zero_mem _))
    (.of_forall (map_zero _)) (by simp only [map_zero]; exact st_valid.evValid.zero)
    (.of_forall rfl) (.const ‖(0 : Song θ).rates‖) .zero

lemma WInput.to_left [Tracks] {τ : Take θ} {B : Budget} {o : Hy (Song θ)} {A : Hy (ℝ → ℝ)}
    {lo lo' : ℝ} (h : WInput B τ lo o A) (g : τ.rates.Weights) (hle : lo' ≤ lo) :
    WInput B τ lo' o A := by
  refine { h with tape := { h.tape with clears := ?_ } }
  filter_upwards [h.tape.clears] with _ h j y hy
  exact le_trans (mul_le_mul_of_nonneg_right (add_le_add_left hle 5) (g.rho_nonneg _)) (h j y hy)

namespace Vocal
open scoped SmoothBranching.Ultra.UPar

variable [Cusp.Engine] [Gear.Climate] {s : Show θ} {M : Mold} (h : Vocal s s.toTake M)
include h

lemma box_nhds : M.box s.view ∈ 𝓝 0 := by
  have hR : 0 < M.R := h.built.core_valid.R.1
  have w : s.rates.Weights := h.built.ok.aligned.valid.weights
  have hz : |(0:V 3) 0| < M.R * M.Z := by
    have : 0 < M.Z := by unfold Mold.Z; linarith [h.built.lo,h.built.hi]
    simpa using mul_pos hR this

  have c : Continuous (fun y : V 3 => s.rates.rho (sp y)) :=
    w.continuous_rho.comp (spCLM 2).continuous
  have h0 : s.rates.rho (sp (0:V 3)) < M.R := by simpa using hR
  filter_upwards [(continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds hz),
    c.continuousAt.eventually (gt_mem_nhds h0)] with _ a b
  exact ⟨a.le,b.le⟩

lemma west_eq {x} (hx : M.f x < 2) : s.site.i =ᶠ[𝓝 x] s.I := by
  filter_upwards [h.built.smooth.continuous.continuousAt.eventually (gt_mem_nhds hx)]
    with y hy using h.west (h.built.inside _ hy.le).le

lemma frame_ready [Frame.ReadingAPI] : Frame.Ready s.P s.site.i s.rates s.frame := by
  have a : Frame.Aligned s.P s.site.i s.rates s.frame := h.built.ok.aligned
  refine ⟨a,fun t _ => ?_⟩
  rw [← a.facts.pt]
  have e : s.view.coord ((s.frame t).pt t) = 0 := by
    change (s.frame t).inv (sp ((s.frame t).pt t)) = 0
    rw [Frame.Slot.pt,sp_tx,(a.good t).ok.inv_X]
  have cap : M.f ((s.frame t).pt t) < -2 :=
    (h.built.box_fits _ (show s.view.coord _ ∈ M.box s.view by
      rw [e]; exact mem_of_mem_nhds h.box_nhds)).2
  have c := Reduced.decode_cd (h.base_on.reg.base.u t trivial ((s.frame t).X 0))
  refine (c.of_le ?_).congr_of_eventuallyEq (h.west_eq (cap.trans (by norm_num)))
  exact_mod_cast show θ.a + 5 ≤ Cusp.buffer θ by unfold Cusp.buffer Cusp.N; upar at h.valid.tower

end Vocal

variable [Cusp.Engine] [Gear.Climate] [Tracks] [RegularityAPI] [MoldAPI]
  [StationAPI] [Cusp.AlignAPI] [Cusp.LocatorAPI]

namespace Vocal

variable {s : Show θ} {M : Mold} (h : Vocal s s.toTake M)
include h

lemma past {y : Hy (V 3)} {y₀ : V 3} (ha : sp y₀ ≠ 0)
    (hm : y₀ 0 / s.rates.rho (sp y₀) < M.hi)
    {t : Hy ℝ} (ht : Near atBot t) (hy : Near (𝓝 y₀) y) :
    Far s.toTake M (tx t y) := by
  let z : Hy Z := tx t y
  let x : Hy Z := rewind s.toTake z
  let d : Hy ℝ := s.rates.d 0 t
  have w := h.studio.weights
  have tiny : Near (𝓝 0) d := by
    simp_rw [d,Frame.Rates.d_eq,sub_zero]
    exact Real.tendsto_exp_atBot.comp
      (ht.tendsto.atBot_mul_const w.κ_pos)
  have dp : Ev (0 < d) := .of_forall (s.rates.d_pos ..)
  have sx : ‖sp z‖ ≲ 1 := by simp_rw [z,sp_tx]; exact nlim_bound hy
  have nc : Near (𝓝 0) (s.view.coord x) := by
    simp_rw [x,h.studio.coord]
    exact roll_limit w (near_zero_iff.mp tiny) sx
  have rp := w.rho_pos ha
  have nr := hy.map_nhds ((w.continuous_rho.comp (spCLM 2).continuous).continuousAt)
  have eq [UIdx] : s.view.ρ x = d * s.rates.rho (sp y) := by
    simpa only [View.ρ,x,h.studio.coord,z,sp_tx] using! h.built.core_valid.ρ_roll 0 (tx t y)

  have v [UIdx] : s.view.v x = d * y 0 := by
    rw [View.v, h.studio.coord, sp_roll, Pi.mul_apply]
    simp only [z,sp_tx]
    rfl
  refine ⟨near_zero_iff.mp tiny,sx,?_,?_⟩
  · have n := hy.map_nhds (continuous_apply (0 : Fin 3)).continuousAt
    have nr0 : Near (𝓝 0) (s.view.ρ x) := by simp_rw [eq]; simpa using! tiny.mul nr
    filter_upwards [nc.mem h.box_nhds, nr.mem (lt_mem_nhds rp),
      nr0.mem (gt_mem_nhds zero_lt_one),
      (n.div nr rp.ne').mem (gt_mem_nhds hm),dp] with _ b p a g dpos
    refine (M.mem_D ..).mpr ⟨(h.built.box_fits _ b).2.trans (by norm_num), fun _ => ?_⟩
    have u : s.view.ρ x ^ M.δ ≤ 1 := Real.rpow_le_one (w.rho_nonneg _) a.le h.built.core_valid.δ.1.le
    rw [v,eq,mul_assoc]
    exact mul_lt_mul_of_pos_left ((div_lt_iff₀' p).mp (g.trans (by rw [←eq]; linarith))) dpos
  · obtain ⟨r,r0,rlt⟩ := exists_between rp
    have b : r ≲ s.rates.rho (sp y) :=
      .of_le (ev_const.mpr r0.le) ((nr.mem (lt_mem_nhds rlt)).mono fun a => a.le)
    change d ≲ s.view.ρ x
    simp_rw [eq]
    ugrow [b,r0]

lemma ray_base [StateAPI] {x : Hy Q} {p : V 3}
    (hz : Far s.toTake M (pos x)) (hp : Near (𝓝 p) x.2.2) (hp0 : 0 < p 0) :
    AllJetAt .base (fog s.toTake x.1) (uncurry (Frame.movingH s.site.i s.rates s.frame)) x ∧
    Ev (Regular s.site.i (tx x.1 (Frame.ofComoving s.rates s.frame x.1 x.2).1)) := by
  have i := silent_input (τ := s.toTake) h.studio.weights.κ_pos.le M.lo
  have m := h.studio_mix i (.of_forall rfl)
  have w (y : Q) :
      s.playOut 0 0 (pos y) = tx y.1 ((s.frame y.1).X (s.rates.dil y.1 * y.2.1)) := by
    rw [play_place,Take.varFrame_zero]
  have hx := hz.inside
  simp_rw [← s.playOut_zero 0] at hx
  constructor
  · refine (m.tkHam hz hp hp0).base.congr ?_
    filter_upwards [hx] with _ hx
    have c := (m.smooth_spin _).out_cd (z := pos x)
    have t : Tendsto (fun y => s.playOut 0 0 (pos y)) (𝓝 x) (𝓝 _) :=
      c.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds
        (cd_pos (k := ∞)).continuousAt)
    filter_upwards [t.eventually (m.isOpen.mem_nhds hx)] with y hy
    have a : Frame.Aligned s.P s.site.i s.rates s.frame := h.built.ok.aligned
    simp only [uncurry,Take.tkHam,Frame.movingH,Take.varFrame_zero,zero_smul,
      add_zero,(a.hasDerivAt _).deriv,Frame.comovingHam,Frame.Slot.metric,Frame.Rates.dilPhase]
    rw [← w,h.west (m.ki hy)]

  · filter_upwards [hx] with _ hx
    change Regular s.site.i (tx _ ((s.frame x.1).X (s.rates.dil x.1 * x.2.1)))
    rw [← w]
    refine ⟨(h.smooth_i hx).of_le (by decide),?_⟩
    filter_upwards [m.isOpen.mem_nhds hx] with y hy
    rw [h.west (m.ki hy)]
    exact (decode_coherent (m.good hy)).1

end Vocal

variable [Stage] [StageAPI] {e : Cal.Env} {laser : Bool} {s : Show e.θ}

omit [Tracks] [RegularityAPI] [MoldAPI] [StationAPI] [Cusp.AlignAPI] [Cusp.LocatorAPI] in
private lemma wide (r : Rendered e laser s) (lo hi : ℝ) :
    ∃ M, Vocal s s.toTake M ∧ M.lo < lo ∧ hi < M.hi := by
  obtain ⟨_,h,hw⟩ := (r.exists_vocal.and (eventually_gt_atTop hi)).exists
  obtain ⟨_,g,gl⟩ := (h.and (eventually_lt_atBot lo)).exists
  obtain ⟨M,v,rfl,rfl,-⟩ := g 1 one_pos
  exact ⟨M,v,gl,hw⟩

variable [StateAPI] [Frame.ZoomAPI] [Frame.ReadingAPI]

theorem stationTail_provider : StationTailAPI where
  base_ham {e _ s} r {l} hp ha {t p} ht hl := by
    obtain ⟨_,v,-,w⟩ := wide r 0 (l.1 0 / s.rates.rho (sp l.1))
    simp_rw [← fog_eq]
    exact (v.ray_base (x := (t,p)) (v.past ha w ht hl.fst) hl.snd hp).1
  ham {e _ s} r {_ _ lo _} hu hr {l} hp ha {t p} ht hl := by
    obtain ⟨_,v,b,w⟩ := wide r lo (l.1 0 / s.rates.rho (sp l.1))
    simp_rw [← fog_eq]
    exact (v.studio_mix (hu.to_left v.studio.weights b.le) hr).tkHam (x := (t,p))
      (v.past ha w ht hl.fst) hl.snd hp
  tail {e _ s} r {l} hp ha {t p} ht hl := by
    obtain ⟨_,v,-,w⟩ := wide r 0 (l.1 0 / s.rates.rho (sp l.1))
    have a : 0 < e.θ.α := by unfold Turf.α; positivity
    have k := v.studio.weights.κ_pos
    refine Koba.tail (b' := 0.44 * e.θ.α * s.rates.κ) hp ?_ ?_
      (.of_forall v.frame_ready) (fun t h p n => ?_) ht hl

    · change 0 < 2 / 5 * e.θ.α * s.rates.κ
      positivity
    · exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by norm_num) a) k
    · simp_rw [mul_comm _ (0.44 * e.θ.α * s.rates.κ),← fog_eq]
      exact (v.ray_base (x := (t,p)) (v.past ha w h n.fst) n.snd hp).symm

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Wedge.stationTail_provider

-- The second part sets up the tail solver on lanes.

namespace TailDeck
open SmoothBranching SmoothBranching.Wedge
open Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ SmoothBranching.Ultra SmoothBranching.Bichar Branching.Stab SmoothBranching.Stab Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Studio Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
sb_fix_matrix
open Function (uncurry)
local notation "Z" => V 4
variable {θ : Turf} {n : ℕ}

structure Patch (a : TailDeck θ n) (M : Mold) (w δ : ℝ) : Prop where
  mix : Mix a.τ M .base a.song a.run.v
  metric : EqOn a.f.g a.τ.I (dom a.τ M)
  core : ∃ D, a.f.BaseCore D ∧ D ⊆ dom a.τ M
  tail : ∃ C, a.f.Tail a.τ C
  width : w < 16
  gap : 0 < δ
  shape (l : Label) : a.f.size l ≤ w →
    ContDiffAt ℝ ∞ a.shape l.1 ∧ deriv a.shape l.1 ≠ 0
  exponent : -(0.4 * θ.α) < a.ν
  parameters : a.Parameters

variable {a : TailDeck θ n} {M : Mold} {w δ : ℝ}

namespace Setup

variable [Cusp.Engine] [Gear.Climate] [Tracks] {s : Show θ} (h : a.Setup s M w)
include h

lemma live : a.τ.On := by rw [h.take]; exact h.vocal.base_on

omit h [Gear.Climate] [Tracks] in
private lemma active {τ : Take θ} (h : τ.On) (o : Song θ) (x)
    (hx : ‖τ.view.coord x‖ ≤ τ.cut) :
    (τ.scene.env τ.u).uncurry =ᶠ[𝓝 x] τ.tip.env ∧
      (τ.scene.denv τ.u o.u).uncurry =ᶠ[𝓝 x] 0 := by
  have f : sp x ∈ τ.tip.footprint τ.cut (x 0) :=
    ⟨τ.view.coord x, Metric.mem_closedBall.mpr (by simpa),
      (h.reg.ok _ trivial).X_inv _⟩
  obtain ⟨b,ss,-⟩ := h.foot _ trivial _ f
  rw [tx_sp] at ss
  have out : x ∉ τ.scene.senders := by
    rw [h.shrink,Ha.Setup.shrink_senders]
    exact fun j => ss (.inr j)
  have hc : sp x ∈ Ha.cube := by
    rw [Ha.cube,Metric.mem_closedBall,dist_zero_right]
    exact (norm_le_rad _).trans (b.le.trans (by norm_num))
  constructor
  · refine (Ha.orthodox.env_outside τ.u hc out).trans (.of_forall fun y => ?_)
    rw [h.shrink]
    simp [Ha.Setup.shrink,Ha.Scene.envBase,Ground.uncurry,Ground.j1,
      Ha.Paint.basic,Cusp.Input.env]
    exact ⟨rfl, funext fun _ => pd_const ..⟩
  · exact Ha.eventually_zero_of_notMem_footprint hc fun j =>
      out (Ha.orthodox.denvξ_subset τ.scene _ _ _ j)

omit h [Cusp.Engine] [Gear.Climate] [Tracks] in
lemma tiny {r : Frame.Rates} (w : r.Weights) {t : Hy ℝ} (ht : Near atBot t) :
    r.d 0 t ≺ 1 := by
  simp_rw [Frame.Rates.d_eq,sub_zero]
  exact near_zero_iff.mp (Real.tendsto_exp_atBot.comp (ht.tendsto.atBot_mul_const w.κ_pos))

private lemma past_cut :
    ∀ᶠ t in atBot, ∀ l x, a.f.On a.i .back l x → x 0 = t →
      ‖a.τ.view.coord x‖ ≤ a.τ.cut := by
  obtain ⟨_,q⟩ := h.tail
  refine eventually_iff_near.mpr fun t ht =>
    ev_forall.mpr fun l => ev_forall.mpr fun x =>
      ev_imp.mpr fun g => ev_imp.mpr fun e => ?_
  have n : Near atBot (x 0) := ht.tendsto.congr' (e.mono fun a => a.symm)
  have b := (q.tiny_iff g).mpr (tiny h.live.aligned.valid.weights n)
  exact (near_zero_iff.mpr b).mem (ge_mem_nhds h.live.reg.pos)

variable [StateAPI]

lemma in_song : WInput .base s.toTake M.lo a.song a.run.v := by
  rw [← h.take]
  rcases h.input with ⟨e,v⟩|i
  · have g : a.run.v = 1 := by funext t; simp [TailRun.v,run,v]
    rw [g,e]
    exact silent_input h.live.aligned.valid.weights.κ_pos.le _
  · exact i

variable [RegularityAPI]

lemma parameters : a.Parameters := by
  rcases h.param with ⟨p,d⟩|⟨p,d⟩|g

  · refine ⟨fun _ => ?_, .of_forall fun _ _ _ _ _ => by rw [p,d]; exact ⟨.rfl,.rfl⟩⟩
    rw [p,d,h.take]
    exact ⟨h.vocal.env_tip.contDiffAt,contDiffAt_const⟩
  · constructor
    · intro _ x _
      rw [p,d,h.take]
      exact ⟨contDiffAt_infty.mpr fun k => ev_const.mp (h.vocal.env x (.of_forall trivial) k).cd,
        contDiffAt_infty.mpr fun k =>
          ev_const.mp (h.vocal.denv h.in_song x (.of_forall trivial) k).cd⟩
    · filter_upwards [h.past_cut] with t cut l x g e
      rw [p,d]
      exact active h.live _ x (cut _ _ g e)
  · exact g

variable [MoldAPI] [StationAPI] [Cusp.AlignAPI] [Cusp.LocatorAPI]

lemma patch (d : 0 < δ) : a.Patch M w δ where
  mix := by rw [h.take]; exact h.vocal.studio_mix h.in_song (.of_forall h.rates)
  metric := by
    rw [h.take,h.metric]
    exact fun x hx => h.vocal.west (h.vocal.studio.ki hx)
  core := by rw [h.take]; exact h.core
  tail := h.tail
  width := h.width
  gap := d
  shape := h.shape
  exponent := h.exponent
  parameters := h.parameters

end Setup

namespace Patch
open SmoothBranching.Ultra.Extensions

variable (g : a.Patch M w δ)
include g

lemma χ0 : a.χ 0 = a.f.map a.i := by
  funext y
  rw [χ,Function.comp_apply,Function.comp_apply,Take.varFrame_zero,Frame.chart_unchart (g.mix.ok _)]

lemma ζ0 : a.ζ 0 = a.f.inv := by
  funext x
  rw [ζ,Function.comp_apply,Function.comp_apply,Take.varFrame_zero,Frame.chart_unchart (g.mix.ok _)]

lemma phase0 : a.phase 0 = a.shape ∘ a.f.phase := by
  rw [phase,TailRun.phase_zero,g.ζ0]
  rfl

lemma geometry : a.f.Geometry := g.core.choose_spec.1.toGeometry

lemma inside {l x} (h : a.f.On a.i .back l x) : x ∈ dom a.τ M :=
  g.core.choose_spec.2 (g.core.choose_spec.1.back h)

lemma spin (t) : a.τ.Spins a.song ∞ 0 t := g.mix.smooth_spin t

lemma chart {y} (h : a.f.Pass a.i .back (Label.unpack y) (y 0)) :
    a.Chart y (a.f.map a.i y) := by
  let x := a.f.map a.i y
  let out := a.τ.playOut a.song
  let q := a.τ.playIn a.song
  have o (x) : out 0 (q 0 x) = x := Take.playOut_in (g.spin _).ok
  have i (x) : q 0 (out 0 x) = x := Take.playIn_out (g.spin _).ok
  have χ' (σ) : a.χ σ = out σ ∘ q 0 ∘ a.f.map a.i := by
    rw [χ_eq, show q 0 = _ from a.τ.playIn_zero a.song]
    rfl
  have ζ' (σ) : a.ζ σ = a.f.inv ∘ out 0 ∘ q σ := by
    rw [ζ_eq, show out 0 = _ from a.τ.playOut_zero a.song]
    rfl

  have hx : a.f.On a.i .back (Label.unpack y) x := h.on
  have inv : a.f.inv x = y := g.geometry.inv_map h
  have hd := g.inside hx
  obtain ⟨_,d,-⟩ := g.core
  have c := d.smoothD.map hx (d.back hx)
  rw [show x 0 = y 0 from rfl,Label.pack_unpack] at c
  have qy : ContDiffAt ℝ ∞ (fun w => q 0 (a.f.map a.i w.2)) ((0:ℝ),y) := by
    have c := go ((contDiffAt_const (c := (0:ℝ))).prodMk
      (go (x := ((0:ℝ),y)) contDiffAt_snd c)) ((g.spin _).in_cd (x := x))
    exact c
  have bx : ContDiffAt ℝ ∞ (fun w => out 0 (q w.1 w.2)) (0,x) := by
    have c := go ((contDiffAt_const (c := (0:ℝ))).prodMk
      ((g.spin _).in_cd (x := x))) ((g.spin _).out_cd (z := q 0 x))
    exact c
  have u : ContDiffAt ℝ ∞ (uncurry a.u) (0,x) := g.mix.smooth_u hd
  have p : ContDiffAt ℝ ∞ (uncurry a.param) (0,x) := by
    have c := (go (x := ((0:ℝ),x)) contDiffAt_snd (g.parameters.smooth hx).1).add
      (contDiffAt_fst.smul (go contDiffAt_snd (g.parameters.smooth hx).2))
    exact c
  refine ⟨hx, by rw [g.χ0], by rw [g.ζ0,inv], ?_, ?_, ?_, ?_, u,p, ?_⟩
  · have l := g.geometry.germ_inv_map hx
    rw [inv] at l
    filter_upwards [(continuousAt_fst.prodMk_nhds qy.continuousAt).eventually
        ((g.spin _).left (z := q 0 x)),
      continuousAt_snd.eventually l] with z e ey
    rw [χ',ζ']
    simp only [Function.comp_apply]
    rw [show q z.1 _ = _ from e, o]
    exact ey

  · have t : Tendsto (fun w => out 0 (q w.1 w.2)) (𝓝 (0,x)) (𝓝 x) := by
      simpa [o] using bx.continuousAt.tendsto
    filter_upwards [t.eventually (g.geometry.germ_map_inv hx),
      ((g.spin _).right (x := x))] with z e ey
    rw [χ',ζ']
    simp only [Function.comp_apply]
    rw [show a.f.map a.i _ = out 0 _ from e,i]
    exact ey
  · rw [funext χ']
    have e := go (contDiffAt_fst.prodMk qy) ((g.spin _).out_cd (z := q 0 x))
    exact e
  · rw [funext ζ']
    have b : ContDiffAt ℝ ∞ a.f.inv (out 0 (q 0 x)) := by
      rw [o]; exact d.smoothD.inv hx.lanes (d.back hx)
    exact go bx b
  · have uj := Cusp.cd_j2_param (k := ∞) u
    have ge : Reduced.Good (j2 (a.u 0) x).1.1 := by rw [u_zero]; exact g.mix.good hd
    have c := go (p.prodMk uj) (Reduced.lin_cd ge)
    exact c

lemma pass {y} (h : y ∈ a.tray w δ) :
    a.f.Pass a.i .back (Label.unpack y) (y 0) :=
  g.geometry.past _ (h.1.trans g.width) ((lt_add_of_pos_right _ g.gap).trans h.2)

lemma clock {y : Z} (hy : a.f.size (Label.unpack y) ≤ w) :
    ContinuousAt (a.f.clock a.i) (y 1) :=
  (g.geometry.clock_cd _ _ (g.geometry.label_time (hy.trans_lt g.width))).continuousAt

lemma past : PastOpen (a.tray w δ) where
  isOpen := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    have c := (Fleet.cd_size (m := 1) a.f).continuous.comp (Label.cd_unpack (m := 1)).continuous
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds hy.1),
      ((continuous_apply 0).continuousAt.add continuousAt_const).eventually_lt
        ((g.clock hy.1.le).comp (f := fun y : Z => y 1) (continuous_apply 1).continuousAt) hy.2]
      with _ b d using ⟨b,d⟩
  past := by
    intro x s t h e
    refine ⟨?_, (add_le_add_left e δ).trans_lt h.2⟩
    simpa [Label.unpack] using h.1

lemma above : ∃ T, ∀ z ∈ a.tray w δ, z 0 ≤ T := by
  obtain ⟨T,p⟩ := g.geometry.upper
  exact ⟨_,fun _ h => p (g.pass h)⟩

lemma lim_label {y : Hy Z} (h : Ev (y ∈ a.tray w δ)) :
    ∃ l, a.f.size l ≤ w ∧ Near (𝓝 l) (Label.unpack y) :=
  (a.f.compact_labels g.geometry.width_pos _).exists_near (h.mono fun h => h.1.le)

structure NearHere (a : TailDeck θ n) (w : ℝ) (y : Hy Z) (x : Z) : Prop where
  lim : Near (𝓝 x) y
  pass : a.f.Pass a.i .back (Label.unpack x) (x 0)
  edge : a.f.size (Label.unpack x) ≤ w

lemma here {y : Hy Z} (h : Ev (y ∈ a.tray w δ)) (t : ¬ Near atBot (y 0)) :
    ∃ x, NearHere a w y x := by
  obtain ⟨b,bt⟩ : ∃ b, ¬ Ev (y 0 ≤ b) := not_forall.mp (mt tendsto_atBot.mpr t)
  obtain ⟨T,p⟩ := g.above
  have e : Ev (y 0 ∈ Icc b T) := by
    filter_upwards [ev_not.mpr bt,h] with _ i j using ⟨le_of_not_ge i,p _ j⟩
  obtain ⟨t,-,n⟩ := isCompact_Icc.exists_near e
  obtain ⟨l,hl,nl⟩ := g.lim_label h
  let x := l.pack t
  have xe : a.f.size (Label.unpack x) ≤ w := by simpa [x]
  have c := nl.fst.map_nhds (g.clock xe)
  have le : t + δ ≤ a.f.clock a.i (x 1) :=
    le_of_tendsto_of_tendsto (n.add (.const δ)).tendsto c.tendsto (h.mono fun h => h.2.le)
  exact ⟨x, ((nl.prodMk n).map_nhds (Label.cd_pack (m := 1)).continuous.continuousAt).congr
    (.of_forall (Label.pack_unpack _)), g.geometry.past _ (xe.trans_lt g.width)
      ((lt_add_of_pos_right _ g.gap).trans_le le), xe⟩

lemma reach {y : Hy Z} (h : Ev (y ∈ a.tray w δ)) (t : Near atBot (y 0)) :
    a.Reach M y := by
  obtain ⟨_,tl⟩ := g.tail
  have r := tl.forward a.i (h.mono fun h => (g.pass h).small) (Setup.tiny g.mix.weights t)
  refine ⟨g.mix,r.far (r.on_.mono fun h => g.inside h),
    g.parameters.overlap g.mix (by simpa [A]) ?_, r⟩
  filter_upwards [r.rewind,h] with _ e h
  rw [e]
  exact g.chart (g.pass h)

omit g in
lemma l_cd {y x} (c : a.Chart y x) :
    ContDiffAt ℝ ∞ (uncurry a.run.l) (0,y) := by
  have u := Cusp.cd_j2_param (k := ∞) c.ζ_cd
  have cu := go (c.euler_cd.prodMk u) LC.push_cd.contDiffAt
  rw [← c.image] at cu
  have v := go (contDiffAt_fst.prodMk c.χ_cd) cu
  have d := go (x := ((0:ℝ),y)) (contDiffAt_pi.mp contDiffAt_snd (0 : Fin 4))
    ((a.τ.rates.contDiff_d (k := ∞) 0).contDiffAt)
  exact d.smul v

omit g in
lemma near_unit {y : Hy ℝ} {x : ℝ} (h : Near (𝓝 x) y) (hx : x ≠ 0) :
    1 ≲ y := by
  obtain ⟨b,p,l⟩ := exists_between (abs_pos.mpr hx)
  have r : b ≲ |y| :=
    .of_le (ev_const.mpr p.le) (((h.map_nhds continuous_abs.continuousAt).mem
      (lt_mem_nhds l)).mono fun k => k.le)
  ugrow [r,p]

lemma nice {y : Hy Z} (h : Ev (y ∈ a.tray w δ)) :
    Nice .base (a.run.v (y 0)) (a.run.η (y 0)) a.run.l (fun σ v => a.run.R σ (v 0)) y := by
  by_cases t : Near atBot (y 0)
  · exact (g.reach h t).nice
  obtain ⟨x,e⟩ := g.here h t
  have n := e.lim.map_nhds (continuous_apply (0:Fin 4)).continuousAt
  have b (p : ℝ) : 1 ≲[Budget.base] Real.exp (p * y 0) :=
    Budget.bound_base.mpr (near_unit (((Near.const p).mul n).map_nhds
      Real.continuous_exp.continuousAt) (Real.exp_ne_zero _))
  refine .triv ?_ ((g.mix.red_z y).redR (r := fun _ _ => a.τ.rates)
    (.const (.const _)) ?_) (b _)
  · have j : TJetAt .base (a.run.v (y 0)) 1 (fun σ _ => σ) y := by
      simpa using (TJetAt.linearize (u := fun _ => (0:ℝ)) (v := fun _ => (1:ℝ))
        (x := y) (B := Budget.base) (a := 1) (w := a.run.v (y 0)) .zero
        (.const (by unfold TailRun.v; simp; exact b _)))

    have k := AllJetAt.id (Budget.bound_base.mpr (nlim_bound e.lim))
    exact (j.prodMk (.stationary k)).smooth (l_cd (g.chart e.pass))
      ((Near.const 0).prodMk e.lim)
  · simp_rw [Take.redOp_zero]
    exact Budget.bound_base.mpr (g.mix.w_unit _)

local notation "e₀" => (Pi.single 0 1 : Z)
local notation "e₁" => (Pi.single 1 1 : Z)

omit g in
lemma symb_eq (A : Mat 4 4) (k : Z) : symb A k = bil A k k := by
  simp only [symb, boxJet, bil, Matrix.mulVec, dotProduct, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma physical {l x} (h : a.f.On a.i .back l x) :
    0 < (a.euler 0 x).tc (a.f.k x) ∧
      symb (a.euler 0 x).a (a.f.k x) = 0 ∧
      (a.euler 0 x).vel (a.f.k x) = a.f.velocity x := by
  have ge : Reduced.Good (a.u 0 x) := by rw [u_zero]; exact g.mix.good (g.inside h)
  have m : a.f.g x = Reduced.decode (a.u 0 x) := by
    rw [g.metric (g.inside h),u_zero]; rfl
  obtain ⟨_,r,rp,e⟩ : Koba.Coherent (a.euler 0 x).a (a.f.g x) := by
    rw [m]
    exact decode_coherent ge
  have sy : (a.euler 0 x).a.IsSymm := Reduced.psym_sym _
  have v : (a.euler 0 x).vec (a.f.k x) = (r+r) • a.f.nullVec x := by
    rw [LC.vec,sy.eq,e,Fleet.nullVec, ← add_smul, Matrix.smul_mulVec, smul_neg]
  have rp' := add_pos rp rp
  unfold LC.vel LC.tc
  rw [v,Pi.smul_apply,smul_eq_mul]
  refine ⟨mul_pos rp' (g.geometry.nullVec_pos h.lanes),?_,?_⟩

  · rw [e,symb_smul,symb_eq,(g.geometry.wav h.lanes).null,mul_zero]
  · rw [mul_inv_rev,mul_smul,inv_smul_smul₀ rp'.ne']
    rfl

lemma map_dir {y} (h : a.f.Pass a.i .back (Label.unpack y) (y 0)) :
    fderiv ℝ (a.ζ 0) (a.f.map a.i y) (a.f.velocity (a.f.map a.i y)) = e₀ := by
  let t := y 0
  let l := Label.unpack y
  let p := a.f.place a.i l
  have d : HasDerivAt p (a.f.velocity (p t)) t := g.geometry.place_deriv h
  have dd := ((g.chart h).rechart.diff.hasFDerivAt.comp_hasDerivAt t d)
  have dl : HasDerivAt l.pack e₀ t := by
    have f (s) : l.pack s = l.pack 0 + s • e₀ := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Label.pack]
    rw [funext f]
    simpa using ((hasDerivAt_id t).smul_const e₀).const_add (l.pack 0)
  apply dd.unique (dl.congr_of_eventuallyEq ?_)
  have u := (continuousAt_const (x := t) (y := l)).prodMk_nhds continuousAt_id
  filter_upwards [u.eventually ((g.geometry.pass_open a.i .back).mem_nhds h)] with s hs
  rw [g.ζ0]
  exact g.geometry.inv_eq (Fleet.Pass.on hs)

lemma raw {y} (h : a.f.Pass a.i .back (Label.unpack y) (y 0)) :
    0 < (a.run.l 0 y).tc e₁ ∧
      symb (a.run.l 0 y).a e₁ = 0 ∧ (a.run.l 0 y).vel e₁ = e₀ := by
  let p (x : Z) := x 1
  have d : ContDiffAt ℝ 2 p y := contDiffAt_pi.mp contDiffAt_id _
  have l : grad p y = e₁ := by
    funext i
    change pd i p y = _
    simp [p,pd_proj,Pi.single_apply,eq_comm]
  let x := a.f.map a.i y
  have k : grad (p ∘ a.ζ 0) x = a.f.k x := by rw [g.ζ0]; rfl
  have r := (g.chart h).rechart
  obtain ⟨t,e,v⟩ := g.physical (x := x) h.on
  rw [←l, r.tc d, r.symbol d, r.vel d, k, e, v]
  exact ⟨mul_pos (a.d_pos _) t,mul_zero _,g.map_dir h⟩

def slope (a : TailDeck θ n) (y : Z) := deriv a.shape (y 1)

lemma φ_shape {y} (he : a.f.size (Label.unpack y) ≤ w) :
    grad a.run.φ y = slope a y • e₁ ∧ slope a y ≠ 0 := by
  obtain ⟨c,n⟩ : ContDiffAt ℝ ∞ a.shape (y 1) ∧ slope a y ≠ 0 := g.shape _ he
  let p : Z →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have d := (c.differentiableAt (by decide)).hasFDerivAt.comp (f := p) y p.hasFDerivAt
  refine ⟨funext fun i => ?_,n⟩

  change fderiv ℝ (a.shape ∘ p) y (Pi.single i 1) = _
  rw [d.fderiv,ContinuousLinearMap.comp_apply]
  by_cases e : i = 1
  · subst i; simp [p,slope]
  simp [p,e,Ne.symm e]

lemma eik {y} (h : y ∈ a.tray w δ) :
    pd 0 a.run.φ y = 0 ∧
    symb (a.run.l 0 y).a (grad a.run.φ y) = 0 ∧
    (a.run.l 0 y).tc (grad a.run.φ y) = slope a y * (a.run.l 0 y).tc e₁ ∧
    (a.run.l 0 y).vel (grad a.run.φ y) = e₀ := by
  obtain ⟨e,n⟩ := g.φ_shape h.1.le
  obtain ⟨-,k,v⟩ := g.raw (g.pass h)
  change grad a.run.φ y 0 = 0 ∧ _
  rw [e,symb_eq,bil_smul_smul, ← symb_eq,k,mul_zero]
  have m : (a.run.l 0 y).vec (slope a y • e₁) = slope a y • (a.run.l 0 y).vec e₁ := by
    simp [LC.vec,Matrix.mulVec_smul]
  unfold LC.vel LC.tc
  rw [m]
  refine ⟨by simp, rfl,rfl,?_⟩
  rw [Pi.smul_apply, smul_eq_mul,mul_inv_rev,mul_smul,inv_smul_smul₀ n]
  exact v

lemma raw_lower {y : Hy Z} (h : Ev (y ∈ a.tray w δ)) :
    1 ≲ (a.run.l 0 y).tc e₁ := by
  by_cases t : Near atBot (y 0)
  · exact (g.reach h t).lower
  obtain ⟨x,e⟩ := g.here h t
  have n := ((Near.const 0).prodMk e.lim).map_nhds (l_cd (g.chart e.pass)).continuousAt

  have c : Continuous (fun l : LC SymIx ℝ => l.tc e₁) := by
    unfold LC.tc LC.vec LC.a
    fun_prop
  exact near_unit (n.map_nhds c.continuousAt) (g.raw e.pass).1.ne'

lemma lower {y : Hy Z} (h : Ev (y ∈ a.tray w δ)) :
    1 ≲ (a.run.l 0 y).tc (grad a.run.φ y) := by
  obtain ⟨l,r,n⟩ := g.lim_label h
  obtain ⟨c,ne⟩ := g.shape _ r
  have cd : ContinuousAt (deriv a.shape) l.1 :=
    ((c.fderiv_right (m := 0) (by decide)).clm_apply contDiffAt_const).continuousAt
  have s : 1 ≲ slope a y := near_unit (n.fst.map_nhds cd) ne
  ugrow [s,g.raw_lower h,h.mono fun h => (g.eik h).2.2.1]

lemma jet_φ {y : Hy Z} (h : Ev (y ∈ a.tray w δ)) :
    AllJetAt .base 1 a.run.φ y := by
  obtain ⟨l,r,n⟩ := g.lim_label h
  have j : AllJetAt .base 1 (fun y => y 1) y := by
    simpa using ((jet_sub_id (z := y)).apply 1).add
      (.const (Budget.bound_base.mpr (show ‖y 1‖ ≲ 1 from nlim_bound n.fst)))
  exact ((TJetAt.stationary (w := 1) j).smooth (g.shape _ r).1 n.fst).base

lemma good
    (grows : Grows a.run.μ (a.tray w δ) (fun y => a.run.R 0 (y 0)))
    (jet : ∀ t : Hy ℝ, TJetAt .base (a.run.v t) (a.run.M t) a.run.J t)
    (eq : ∀ t, Teq (fun s => deriv (a.run.J s) t) (fun s => a.run.R s t * a.run.J s t)) :
    a.run.Good (a.tray w δ) where
  openPast := g.past
  above := g.above
  pos := mul_pos (by unfold Turf.α; positivity) g.mix.weights.κ_pos
  add_pos := by
    change 0 < a.ν * a.τ.rates.κ + 0.4 * θ.α * a.τ.rates.κ
    rw [← add_mul]
    exact mul_pos (by linarith [g.exponent]) g.mix.weights.κ_pos
  nice := g.nice
  jet_J _ := jet _
  jet_φ := g.jet_φ
  lower := g.lower
  time _ h := (g.eik h).1
  eik _ h := (g.eik h).2.1
  velocity _ h := (g.eik h).2.2.2
  J_eq _ _ := eq _
  grows := grows

end Patch

end TailDeck

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge
