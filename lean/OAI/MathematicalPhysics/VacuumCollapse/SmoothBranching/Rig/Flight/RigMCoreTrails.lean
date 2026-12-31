module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight.RigMCoreLeg
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Growth on controlled ray flights

Proof of the trail estimates (see Leg). For long arcs we
work in log-gap time and reciprocal phase-space units. This changes no
symplectic form on the time slices; in these units the flow transport
is still controlled by the flight test. Thus we can use all-orders
tame ODE estimates (`Ultra.Move`) and even follow nearby trajectories.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight

set_option autoImplicit false
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.JGrow

open Ultra Bichar Cyl Set Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed
open scoped ContDiff Topology
sb_fix_matrix

/-! ## The symbol in local units -/

section Air
open SmoothBranching.Extensions

variable {n : ℕ}

lemma compact_jet {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Hy (Set E)} {x : Hy E} {f : E → F}
    (s : Std n K) (c : Ev (IsCompact K))
    (j : Ev (∀ y ∈ K, ContDiffAt ℝ ∞ f y)) (h : Ev (x ∈ K)) :
    AllJetAt (Budget.level n) 1 f x := by
  intro k
  have j : Ev (∀ y ∈ K, ContDiffAt ℝ k f y) :=
    j.mono fun j y hy => (j y hy).of_le (WithTop.coe_le_coe.mpr le_top)
  have : Ev (∃ C, ∀ y ∈ K, jnorm k f y ≤ C) := by
    filter_upwards [j,c] with _ j c
    obtain ⟨C,hC⟩ := (c.image_of_continuousOn fun y hy =>
      (j y hy).continuousAt_jnorm.continuousWithinAt).bddAbove
    exact ⟨C, fun y hy => hC ⟨y,hy,rfl⟩⟩
  obtain ⟨C,r,b⟩ := (Std.ev_exists (k:=n) (by ustd [s])).mp this
  exact JetAt.of_bound r.level_bound ((h.mp (j.all x)).and (h.mp (b.all x)))

def rwav (g : Met) (x : V 4) (z : V 4 × V 3) : V 4 :=
  wav (g (x + rad x • z.1)) z.2

lemma rforce {g : Met} {x : V 4} (hx : rad x ≠ 0)
    {z} (h : DifferentiableAt ℝ (fun u => rwav g x u 0) z)
    (i : Fin 3) :
    (rad x • force g (x + rad x • z.1) z.2) i =
      fderiv ℝ (fun u => rwav g x u 0) z (tx 0 (Pi.single i 1),0) := by
  let see (y : V 4) := ((rad x)⁻¹ • (y-x),z.2)
  let y := x + rad x • z.1
  have d : HasFDerivAt see
      (((rad x)⁻¹ • ContinuousLinearMap.id ℝ (V 4)).prod 0) y :=
    ((hasFDerivAt_id y).sub_const x |>.const_smul (rad x)⁻¹).prodMk (hasFDerivAt_const z.2 _)
  have e : see y = z := by simp [see,y,inv_smul_smul₀ hx]
  rw [← e] at h
  have d := (h.hasFDerivAt.comp y d).neg
  rw [e] at d
  have e : -((fun u => rwav g x u 0) ∘ see) = fun y => ham (g y) z.2 := by
    funext y
    simp [rwav,see,wav_time,smul_inv_smul₀ hx]
  rw [e] at d
  have p := force_dot g y z.2 (Pi.single i 1)
  rw [dotProduct_single_one,d.fderiv] at p
  simp only [neg_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply,smul_apply, ContinuousLinearMap.id_apply,
    zero_apply,neg_neg] at p
  rw [Pi.smul_apply,p,← map_smul,Prod.smul_mk,smul_inv_smul₀ hx,smul_zero]

variable {g : Hy Met} {C : Hy (Set (Mat 4 4))}
    (s : Std n C) (c : Ev (IsCompact C ∧ (∀ z ∈ C, Sliced z) ∧ ∀ x ∈ X, g x ∈ C))
    (m : ∀ x : Hy (V 4), Ev (x ∈ X) →
      AllJetAt (Budget.level n) 1 (fun y => g (x + rad x • y)) 0)
include s c m
local notation "β" => Budget.level n

lemma symbol0 {x : Hy (V 4)} {p : Hy (V 3)}
    (hx : Ev (x ∈ X)) (hp : Ev (p ≠ 0)) :
    AllJetAt β 1 (rwav g x) (0,dir p) ∧
      AllJetAt β 1 (fun z => Bichar.vel (g (x + rad x • z.1)) z.2) (0,dir p) ∧
      AllJetAt β 1 (fun z => rad x • force g (x + rad x • z.1) z.2) (0,dir p) := by
  have j := compact_jet (f := fun z => (wav z.1 z.2,Bichar.vel z.1 z.2))
    (s.map fun C => C ×ˢ {p | rad p = 1}) (c.mono fun c => c.1.prod (isCompact_rad_eq _))
    (c.mono fun c => by
      rintro ⟨y,p⟩ ⟨hy,hp⟩
      have h := c.2.1 _ hy
      have h' : p ≠ 0 := rad_eq_zero.not.mp (ne_zero_of_eq_one hp)
      exact (cd_wav h h').prodMk (cd_vel h h'))
    (x := (g (x + rad x • 0), dir p)) (by
      filter_upwards [c,hx,hp] with _ c hx hp
      rw [smul_zero,add_zero]; exact ⟨c.2.2 _ hx,rad_dir hp⟩)

  have v : AllJetAt β 1 (fun z : V 4 × V 3 => z) (0,dir p) :=
    .id (by vgrow [hp.mono rad_dir, Hop.radial (dir p)])
  have k := (((v.fst.comp_left (m x hx)).prodMk v.snd).comp_left j)
  refine ⟨k.fst,k.snd, AllJetAt.pi fun i => ?_⟩
  have l := k.fst.apply 0
  have t := l.fderiv.clm_apply_const (c := (tx 0 (Pi.single i 1),0)) (.const _)
  simp only [one_mul] at t
  apply t.congr
  filter_upwards [(l 1).cd,hx] with _ h hx
  filter_upwards [h.eventually (by decide)] with z hz using
    rforce (rad_eq_zero.not.mpr hx) (hz.differentiableAt (by decide)) i

lemma air_pf : Air β g where
  reg := ev_forall.mpr fun x => ev_imp.mpr fun hx => by
    filter_upwards [hx,c,(m _ hx 2).cd] with _ hx c j
    refine ⟨?_, (isOpen_X.eventually_mem hx).mono (fun _ hy => c.2.1 _ (c.2.2 _ hy))⟩
    have hj : ContDiffAt ℝ 2 (fun y => (rad x)⁻¹ • (y-x)) x :=
      by fun_prop
    have h := (show ContDiffAt ℝ 2 (fun y => g (x + rad x • y)) ((rad x)⁻¹ • (x-x))
      from by simpa using j).comp x hj
    simpa [Function.comp_def, smul_inv_smul₀ (rad_eq_zero.not.mpr hx)] using h
  wav_norm {x p} hx hp := by
    have t := (symbol0 s c m hx hp).1.val
    simp only [rwav,dir,smul_zero,add_zero,
      wav_smul _ _ (inv_nonneg.mpr (rad_nonneg _)),norm_smul] at t
    ugrow [t,hp.mono rad_pos_iff.mpr, Hop.radial p,
      show Ev (‖p‖ ≤ ‖wav (g x) p‖) from .of_forall (by intro; simpa using norm_sp_le (wav (g x) p))]
  symbol {b} le _ _ _ Y P z _ _ hx hp hA hB y p := by
    obtain ⟨w,v,f⟩ := symbol0 s c m hx hp
    have a := hx.mono rad_pos_iff.mpr
    have d := hp.mono rad_pos_iff.mpr
    have e : Ev (((rad (Y z))⁻¹ • (Y z-Y z),(rad (P z))⁻¹ • P z) = (0,dir (P z))) :=
      .of_forall (by intro; rw [sub_self,smul_zero]; rfl)

    have j : AllJetAt b 1 (fun t =>
        ((rad (Y z))⁻¹ • (Y t-Y z),(rad (P z))⁻¹ • P t)) z := by
      jgrow [y,p,y.val,hA,hB,a,d]
    have w := j.comp_left ((w.mono_budget le).congr_point (e.mono Eq.symm))
    have v := j.comp_left ((v.mono_budget le).congr_point (e.mono Eq.symm))
    have f := j.comp_left ((f.mono_budget le).congr_point (e.mono Eq.symm))
    refine ⟨((w.const_smul hB.1).mono (by ugrow [])).congr ?_, v.congr ?_,
      ((f.const_smul (c := rad (P z) / rad (Y z)) .rfl).mono
        (by ugrow [hA,hB])).congr ?_⟩
    all_goals
      filter_upwards [a,d] with _ a d
      refine Eventually.of_forall fun _ => ?_
      dsimp only
    · rw [rwav,wav_smul _ _ (inv_nonneg.mpr d.le),smul_inv_smul₀ d.ne',smul_inv_smul₀ a.ne',add_sub_cancel]
    · rw [smul_inv_smul₀ a.ne',add_sub_cancel,vel_smul _ _ (inv_pos.mpr d)]
    · rw [smul_inv_smul₀ a.ne',add_sub_cancel,smul_smul,div_mul_cancel₀ _ a.ne',
          force_smul _ _ _ (inv_nonneg.mpr d.le),smul_inv_smul₀ d.ne']

end Air

/-! ## Log-gap time, reciprocal phase units -/

structure Dial where
  s : ℝ
  pm : s = 1 ∨ s = -1
  o : ℝ
  l : ℝ

namespace Dial

section Clock

variable (d : Dial)

def R (t : ℝ) := Real.exp (d.l + t)
def Q (t : ℝ) := d.o + d.s * d.R t
def gap (q : ℝ) := d.s * (q - d.o)
def time (q : ℝ) := Real.log (d.gap q) - d.l

variable {t u q : ℝ}

lemma pos : 0 < d.R t := Real.exp_pos _

lemma gap_Q : d.gap (d.Q t) = d.R t := by
  rcases d.pm with e|e <;> simp [Q,gap,e]

lemma time_Q : d.time (d.Q t) = t := by simp [time,d.gap_Q,R]

lemma R_time (h : 0 < d.gap q) : d.R (d.time q) = d.gap q := by
  simp [R,time,Real.exp_log h]

lemma Q_time (h : 0 < d.gap q) : d.Q (d.time q) = q := by
  rw [Q,d.R_time h,gap]
  rcases d.pm with e|e <;> simp [e]

lemma R_deriv : HasDerivAt d.R (d.R t) t := by
  unfold R
  simpa using ((hasDerivAt_id' t).const_add d.l).exp

lemma R_inv_deriv : HasDerivAt (fun t => (d.R t)⁻¹) (-(d.R t)⁻¹) t := by
  simp only [R,← Real.exp_neg]
  simpa using ((hasDerivAt_id' t).const_add d.l).neg.exp

lemma Q_deriv : HasDerivAt d.Q (d.s * d.R t) t :=
  (d.R_deriv.const_mul _).const_add _

lemma time_deriv : HasDerivAt d.time (d.s / d.R t) (d.Q t) := by
  have g : HasDerivAt d.gap d.s (d.Q t) := by
    unfold gap
    simpa using (((hasDerivAt_id' (d.Q t)).sub_const d.o).const_mul d.s)
  unfold time
  simpa only [gap_Q] using (g.log (by rw [gap_Q]; exact d.pos.ne')).sub_const d.l

lemma onto : uIcc (d.Q t) (d.Q u) ⊆ d.Q '' uIcc t u :=
  intermediate_value_uIcc fun _ _ => d.Q_deriv.continuousAt.continuousWithinAt

lemma into {a} (h : a ∈ uIcc t u) : d.Q a ∈ uIcc (d.Q t) (d.Q u) := by
  rcases d.pm with s|s
  · simpa [Q,s,R,mem_uIcc] using h
  · simp only [Q,s,R,mem_uIcc,neg_one_mul,add_le_add_iff_left,neg_le_neg_iff,Real.exp_le_exp]
    exact (mem_uIcc.mp h).symm.imp And.symm And.symm

end Clock

section Frame

variable (d : Dial)

open ContinuousLinearMap (fst snd)

def pack (t : ℝ) : Phase →L[ℝ] Phase :=
  ((d.R t)⁻¹ • fst ℝ _ _).prod (d.R t • snd ℝ _ _)

def raw (t : ℝ) : Phase →L[ℝ] Phase :=
  (d.R t • fst ℝ _ _).prod ((d.R t)⁻¹ • snd ℝ _ _)

lemma pack_def (t) (z) : d.pack t z = ((d.R t)⁻¹ • z.1, d.R t • z.2) := rfl
lemma raw_def (t) (z) : d.raw t z = (d.R t • z.1, (d.R t)⁻¹ • z.2) := rfl

variable {t u : ℝ} {z : Phase}

@[simp] lemma pack_raw : d.pack t (d.raw t z) = z := by
  simp only [raw_def,pack_def,inv_smul_smul₀ d.pos.ne',smul_inv_smul₀ d.pos.ne']

@[simp] lemma raw_pack : d.raw t (d.pack t z) = z := by
  simp only [raw_def,pack_def,inv_smul_smul₀ d.pos.ne',smul_inv_smul₀ d.pos.ne']

def input (z : ℝ × Phase) := (d.Q z.1,d.raw z.1 z.2)

def place (z : ℝ × Phase) := tx (d.input z).1 (d.input z).2.1

def D (g : Met) := d.input ⁻¹' domain g ∩ d.place ⁻¹' X

def Vect (g : Met) (z : ℝ × Phase) : Phase :=
  (d.s • (field g (d.input z)).1 - z.2.1,
    d.R z.1 • d.R z.1 • d.s • (field g (d.input z)).2 + z.2.2)

abbrev move (g : Met) := ode (d.D g) (d.Vect g)

lemma good (g : Met) : (d.move g).Good := by
  have a : ContDiff ℝ 1 (fun z : ℝ × Phase => d.R z.1) := by unfold R; fun_prop
  have b := a.inv fun _ => d.pos.ne'
  have c : ContDiff ℝ 1 d.input :=
    (contDiff_const.add (contDiff_const.mul a)).prodMk
      ((a.smul (contDiff_snd.fst)).prodMk (b.smul (contDiff_snd.snd)))
  have cp : Continuous d.place :=
    (txCLE 3).continuous.comp (c.continuous.fst.prodMk c.continuous.snd.fst)
  apply ode_good_of_contDiffOn
    (((isOpen_domain g).preimage c.continuous).inter (isOpen_X.preimage cp))
  intro z hz
  have f := (cd1_field (show d.input z ∈ domain g from hz.1)).comp z c.contDiffAt
  have s : ContDiffAt ℝ 1 (fun _ => d.s) z := contDiffAt_const
  exact (((s.smul f.fst).sub contDiffAt_snd.fst).prodMk
    ((a.contDiffAt.smul (a.contDiffAt.smul (s.smul f.snd))).add
      contDiffAt_snd.snd)).contDiffWithinAt

variable {g : Met}

lemma toDial (h : Through g X (d.Q t) (d.raw t z) (d.Q u)) :
    (d.move g).Lives t z u ∧
      (d.move g).flow t z u = d.pack u (ray g (d.Q t) (d.raw t z) (d.Q u)) := by
  let y := ray g (d.Q t) (d.raw t z)
  let c a := d.pack a (y (d.Q a))
  have e : c t = z := by simp [c,y]
  have s : (d.move g).Sol c (uIcc t u) := by
    intro a ha
    have k := h.sub (d.into ha)
    have eq : d.input (a,c a) = (d.Q a,y (d.Q a)) := by simp [input,c]
    have j := k.lives.deriv.scomp a d.Q_deriv
    have A := d.R_inv_deriv.smul j.fst
    have B := d.R_deriv.smul j.snd
    simp only [Prod.smul_fst,Prod.smul_snd,mul_comm d.s, mul_smul,inv_smul_smul₀ d.pos.ne',
      neg_smul,Function.comp_apply] at A B
    refine ⟨?_, ?_⟩
    · simp only [D,mem_inter_iff,mem_preimage,place,eq]
      exact ⟨k.lives.finish,k.finish⟩
    · rw [Vect,eq,sub_eq_add_neg]
      exact (A.prodMk B).hasDerivWithinAt
  have r := (d.good g).eq_of_sol isPreconnected_uIcc s left_mem_uIcc right_mem_uIcc
  rw [e] at r
  exact ⟨⟨_,s,e⟩,r⟩

lemma raw_deriv (h : (d.move g).Lives t z u) :
    HasDerivAt (fun b => d.raw b ((d.move g).flow t z b))
      ((d.s * d.R u) • field g (d.input (u,(d.move g).flow t z u))) u := by
  have j := (d.good g).hasDerivAt h
  have A := d.R_deriv.smul j.fst
  have B := d.R_inv_deriv.smul j.snd
  simp only [Vect, smul_sub,sub_add_cancel,smul_add,inv_smul_smul₀ d.pos.ne',neg_smul,
    add_neg_cancel_right] at A B
  rw [mul_comm,mul_smul]
  exact A.prodMk B

lemma ofDial (h : (d.move g).Lives t z u) :
    Through g X (d.Q t) (d.raw t z) (d.Q u) ∧
      ray g (d.Q t) (d.raw t z) (d.Q u) = d.raw u ((d.move g).flow t z u) := by
  let y a := d.raw a ((d.move g).flow t z a)
  have s : (rays g).Sol (y ∘ d.time) (uIcc (d.Q t) (d.Q u)) := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := d.onto hq
    rw [Function.comp_apply,time_Q]
    have k := (d.good g).uIcc_life h ha
    refine ⟨((d.good g).finish k).1, ?_⟩
    have hd := d.time_deriv (t:=a)
    have hj := d.raw_deriv k
    rw [← d.time_Q (t:=a)] at hj
    have w := hj.scomp _ hd
    rw [time_Q,smul_smul,show d.s/d.R a*(d.s*d.R a)=1 by
      rcases d.pm with e|e <;> simp [e,d.pos.ne'],one_smul] at w
    exact w.hasDerivWithinAt
  have start : (y ∘ d.time) (d.Q t) = d.raw t z := by simp [y,time_Q,Evolution.flow_self]
  have endpt : (y ∘ d.time) (d.Q u) = d.raw u ((d.move g).flow t z u) := by simp [y,time_Q]
  rw [← endpt]
  apply followsThrough s start
  intro q hq
  obtain ⟨a,ha,rfl⟩ := d.onto hq
  rw [Function.comp_apply,time_Q]
  exact ((d.good g).finish ((d.good g).uIcc_life h ha)).2

abbrev U (g : Met) := (d.move g).stateDeriv

lemma U_eq (h : (d.move g).Lives t z u) (w) :
    d.U g t z u w =
      d.pack u (phaseD (ray g) (d.Q t) (d.raw t z) (d.Q u) (d.raw t w)) := by
  have a := ((d.pack u).hasFDerivAt.comp _
    ((phaseD_deriv (d.ofDial h).1.lives.cd1).comp _ (d.raw t).hasFDerivAt))
  have b : ∀ᶠ w in 𝓝 z, (d.move g).Lives t w u :=
    (show Continuous fun w : Phase => (t,w,u) from by fun_prop).continuousAt.eventually
      ((d.good g).isOpen_flowSet.eventually_mem h)
  have c := a.congr_of_eventuallyEq (f₁ := fun w => (d.move g).flow t w u)
    (b.mono fun _ e => (d.toDial (d.ofDial e).1).2)
  exact DFunLike.congr_fun c.fderiv w

lemma U_comp {a} (h : (d.move g).Lives t z a) (k : (d.move g).Lives t z u) (w) :
    d.U g a ((d.move g).flow t z a) u (d.U g t z a w) = d.U g t z u w := by
  rw [d.U_eq (((d.good g).lives_flow h).mpr k),d.U_eq h,d.U_eq k,raw_pack,← (d.ofDial h).2,
    ← (d.ofDial h).1.lives.comp_phaseD (d.ofDial k).1.lives]
  rfl

lemma U_radial (h : (d.move g).Lives t z u) :
    d.U g t z u (radial z) = radial ((d.move g).flow t z u) := by
  rw [d.U_eq h, show d.raw t (radial z) = radial (d.raw t z) by simp [raw_def,radial],
    (d.ofDial h).1.lives.phaseD_radial, (d.ofDial h).2]
  simp [radial,raw_def,pack_def,smul_inv_smul₀ d.pos.ne']

lemma dtaut_pack (v w : Phase) :
    dtaut (d.pack t v) (d.pack t w) = dtaut v w := by
  simp [dtaut,taut,pack_def,dotProduct_smul,smul_dotProduct,inv_mul_cancel_left₀ d.pos.ne']

lemma U_symplectic (h : (d.move g).Lives t z u) (v w) :
    dtaut (d.U g t z u v) (d.U g t z u w) = dtaut v w := by
  rw [d.U_eq h,d.U_eq h,d.dtaut_pack,(d.ofDial h).1.lives.symplectic,
    ← d.dtaut_pack (t:=t)]
  simp

lemma lower (h : (d.move g).Lives t z u) (w) :
    ‖w‖ ≤ ‖dtautB‖ * ‖d.U g t z u‖ * ‖d.U g t z u w‖ := by
  have a (v : Phase) (e : ‖v‖ = 1) :
      ‖dtaut v w‖ ≤ ‖dtautB‖ * ‖d.U g t z u‖ * ‖d.U g t z u w‖ := by
    rw [← d.U_symplectic h,dtaut_eq]
    have := (d.U g t z u).le_opNorm v
    rw [e,mul_one] at this
    exact (dtautB.le_opNorm₂ ..).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left this (norm_nonneg _)) (norm_nonneg _))
  rw [Prod.norm_def,max_le_iff]
  constructor <;> refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  · simpa [dtaut,taut] using a (0,Pi.single i 1) (by simp [Prod.norm_def,Pi.norm_single])
  · simpa [dtaut,taut] using a (Pi.single i 1,0) (by simp [Prod.norm_def,Pi.norm_single])

lemma between {a} (h : (d.move g).Lives t z a) (k : (d.move g).Lives t z u) :
    ‖d.U g a ((d.move g).flow t z a) u‖ ≤
      ‖d.U g t z u‖ * (‖dtautB‖ * ‖d.U g t z a‖) := by
  have s : Function.Surjective (d.U g t z a) := by
    apply LinearMap.surjective_of_injective (f := (d.U g t z a).toLinearMap)
    intro v w (e : d.U g t z a v = d.U g t z a w)
    simpa [e,sub_eq_zero] using d.lower h (v-w)

  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  rintro y
  obtain ⟨w,rfl⟩ := s y
  rw [d.U_comp h k,mul_assoc]
  exact ((d.U g t z u).le_opNorm w).trans
    (mul_le_mul_of_nonneg_left (d.lower h w) (norm_nonneg _))

end Frame

/-! ## Cost of changing coordinates -/

variable {β β' : Budget} {g : Hy Met} {t u q : Hy ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : Hy E}

lemma analytic {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (h : t-x ≺[β] 1) :
    AllJetAt β 1 f t := by
  refine .of_near hf ?_
  intro s hs
  obtain ⟨ε,p,l⟩ := Metric.mem_nhds_iff.mp hs
  have : Ev (t ∈ Metric.ball x ε) := by
    simp only [Metric.mem_ball,Real.dist_eq]
    ugrow [p,h]
  exact this.mono fun e => l e

lemma analytic_near {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (h : t-x ≺[β] 1) :
    f t - f x ≺[β] 1 := by
  ugrow [h, lip_of_halo_jet (x := x) (y := t) (b := β)
    (fun y hy => analytic hf (by ugrow [hy]) 1) (by ugrow [h])]

variable (d : Hy Dial)

lemma rate : d.s ≐ 1 := by ugrow [show Ev (d.s=1 ∨ d.s= -1) from .of_forall d.pm]

lemma positive (t : Hy ℝ) : Ev (0 < d.R t) := .of_forall d.pos

lemma radius_near (h : u-t ≺[β] 1) : d.R u ≐[β] d.R t := by
  have a := analytic_near (x:=0) Real.contDiff_exp.contDiffAt (t:=u-t) (β:=β) (by ugrow [h])
  simp only [Real.exp_zero] at a
  ugrow [a, show Ev (d.R u = d.R t * Real.exp (u-t)) from .of_forall
    (by intro; rw [R,R,← Real.exp_add]; congr 1; ring)]

lemma radius_jet {T : Hy (E → ℝ)} (j : AllJetAt β 1 T z) :
    AllJetAt β (d.R (T z)) (fun y => d.R (T y)) z := by
  have k := (j.sub (.const j.val)).comp_left
    (analytic Real.contDiff_exp.contDiffAt (x:=0) (by ugrow []))
  refine ((k.const_smul (c:=d.R (T z)) .rfl).mono (by ugrow [])).congr
    (.of_forall (Eventually.of_forall fun y => ?_))
  dsimp only
  rw [R,smul_eq_mul,R,← Real.exp_add]
  congr 1; ring

lemma gap_near (h : q-d.Q t ≺[β] d.R t) :
    Ev (0 < d.gap q) ∧ d.gap q / d.R t - 1 ≺[β] 1 := by
  have : Ev (d.gap q - d.R t = d.s * (q - d.Q t)) := .of_forall (by
    intro
    rw [← gap_Q,gap,gap]
    ring)
  ugrow [this,h,rate d,positive d t,
    show Ev (d.gap q / d.R t - 1 = (d.gap q - d.R t) / d.R t)
    from .of_forall (by intro; rw [sub_div,div_self d.pos.ne'])]

lemma t_eq {d : Dial} {q : ℝ} (h : 0 < d.gap q) (t) :
    d.time q = Real.log (d.gap q / d.R t) + t := by
  rw [Real.log_div h.ne' d.pos.ne',R,Real.log_exp,time]; ring

lemma time_near (h : q-d.Q t ≺[β] d.R t) : d.time q - t ≺[β] 1 := by
  have k := analytic_near (Real.contDiffAt_log.mpr one_ne_zero) (gap_near d h).2
  simp only [Real.log_one] at k
  ugrow [k,show Ev (d.time q - t = Real.log (d.gap q / d.R t)) from
    (gap_near d h).1.mono fun h => sub_eq_iff_eq_add.mpr (t_eq h t)]

lemma time_jet {f : Hy (E → ℝ)} (h : f z-d.Q t ≺[β] d.R t) (ht : t ≲[β] 1)
    (ho : d.o ≲[β] d.R t) (le : β ≤ β') (j : AllJetAt β' (d.R t) f z) :
    AllJetAt β' 1 (fun y => d.time (f y)) z := by
  have v : AllJetAt β' 1 (fun y => d.gap (f y) / d.R t) z := by
    unfold gap; jgrow [j,ho,rate d,le]
  obtain ⟨p,w⟩ := gap_near d h
  have b := analytic (Real.contDiffAt_log.mpr one_ne_zero) w
  refine ((v.comp_left (b.mono_budget le)).add (.const (c:=t) (by ugrow [ht,le]))).congr ?_
  filter_upwards [p,(j 0).cd] with _ p j
  have c : ContinuousAt (fun y => d.gap (f y)) z :=
    continuousAt_const.mul (j.continuousAt.sub continuousAt_const)
  exact (c.eventually_const_lt p).mono fun _ p => t_eq p _

def key (d : Dial) (x : V 4) (p : V 3) : ℝ × Phase :=
  (d.time (x 0), (d.gap (x 0))⁻¹ • sp x,d.gap (x 0) • p)

def point (d : Dial) (t : ℝ) (w : Phase) := d.place (t,w)
def freq (d : Dial) (t : ℝ) (w : Phase) := (d.raw t w).2

lemma point_q {d : Dial} {t w} : d.point t w 0 = d.Q t := rfl
lemma point_sp {d : Dial} {t w} : sp (d.point t w) = (d.raw t w).1 := sp_tx ..

structure Node (β : Budget) (d : Hy Dial) (t : Hy ℝ) (w : Hy Phase) : Prop where
  age : t ≲[β] 1
  radius : rad (d.point t w) ≐[β] d.R t
  normed : ‖w.2‖ ≐[β] 1

variable {d} {w : Hy Phase}

namespace Node

variable (h : Node β d t w)
include h

lemma band : rad (d.freq t w) ≐[β] (d.R t)⁻¹ := by
  simp only [freq,raw_def,rad_smul]
  ugrow [h.normed,Hop.radial w.2]

lemma center : d.o ≲[β] d.R t := by
  have e : Ev (|d.o+d.s*d.R t| ≤ rad (d.point t w)) :=
    .of_forall ((norm_le_pi_norm (d.point t w) 0).trans (norm_le_rad _))
  ugrow [e,h.radius,rate d]

lemma bounded : ‖w‖ ≲[β] 1 := by
  have e : Ev (‖d.R t • w.1‖ ≤ rad (d.point t w)) :=
    .of_forall (by intro; simpa [point_sp, raw_def] using
      (norm_sp_le (d.point t w)).trans (norm_le_rad _))
  vgrow [h.radius,h.normed,e,positive d t]

omit h

lemma q_near {x : Hy (V 4)}
    (hx : ‖x - d.point t w‖ ≺[β] d.R t) : x 0 - d.Q t ≺[β] d.R t := by
  ugrow [hx, show Ev (|x 0 - d.Q t| ≤ ‖x - d.point t w‖)
         from .of_forall (norm_le_pi_norm (x - d.point t w) 0)]

include h

lemma key_near {x : Hy (V 4)} {p : Hy (V 3)}
    (hx : ‖x - d.point t w‖ ≺[β] d.R t) (hp : ‖p - d.freq t w‖ ≺[β] (d.R t)⁻¹) :
    ‖d.key x p - (t,w)‖ ≺[β] 1 := by
  have m := q_near hx
  have c := time_near d m
  obtain ⟨g,r⟩ := gap_near d m
  have v : d.R t / d.gap (x 0) - 1 ≺[β] 1 := by
    have e : Ev (d.R t / d.gap (x 0) - 1 = -(d.gap (x 0) / d.R t - 1) * (d.R t / d.gap (x 0))) := by
      filter_upwards [g,positive d t] with _ g s
      field_simp; ring
    ugrow [e,r,g,positive d t]
  have a : ‖(d.gap (x 0))⁻¹ • sp x - w.1‖ ≺[β] 1 := by
    have e : Ev ((d.gap (x 0))⁻¹ • sp x - w.1 =
          (d.gap (x 0))⁻¹ • sp (x - d.point t w) + (d.R t / d.gap (x 0)-1) • w.1) :=
      .of_forall (by
        intro
        simp only [sp_sub,point_sp,raw_def,smul_sub,sub_smul,one_smul,smul_smul,
          div_eq_inv_mul,sub_add_sub_cancel])
    vgrow [e,h.bounded,v,g,hx,show Ev (‖sp (x - d.point t w)‖ ≤ _)
           from .of_forall (norm_sp_le _)]

  have b : ‖d.gap (x 0) • p - w.2‖ ≺[β] 1 := by
    have e : Ev (d.gap (x 0) • p - w.2 =
          d.gap (x 0) • (p - d.freq t w) + (d.gap (x 0) / d.R t-1) • w.2) :=
      .of_forall (by
        intro
        simp only [freq,raw_def,smul_sub,sub_smul,one_smul,smul_smul,
          div_eq_mul_inv,sub_add_sub_cancel])
    vgrow [e,h.normed,r,hp,positive d t]
  change ‖(d.time (x 0)-t, (d.gap (x 0))⁻¹ • sp x - w.1,d.gap (x 0) • p - w.2)‖ ≺[β] 1
  vgrow [a,b,c]

lemma key_jet (le : β ≤ β') {X : Hy (E → V 4)} {P : Hy (E → V 3)}
    (hx : ‖X z - d.point t w‖ ≺[β] d.R t)
    (jx : AllJetAt β' (d.R t) X z) (jp : AllJetAt β' (d.R t)⁻¹ P z) :
    AllJetAt β' 1 (fun y => d.key (X y) (P y)) z := by
  have m := q_near hx
  have a := time_jet d (f := fun y => X y 0) (z := z) m h.age h.center le (jx.apply 0)
  have g : AllJetAt β' (d.R t) (fun y => d.gap (X y 0)) z := by
    unfold gap; jgrow [jx.apply 0,h.center,le,rate d]
  have b : AllJetAt β' (d.R t) (fun y => sp (X y)) z := .pi fun i => jx.apply i.succ
  unfold key
  jgrow [a,g,b,jp,gap_near d m,le,positive d t]

lemma raw_jet (le : β ≤ β') {T : Hy (E → ℝ)} {W : Hy (E → Phase)}
    (near : T z-t ≺[β] 1)
    (jt : AllJetAt β' 1 T z) (jw : AllJetAt β' 1 W z) :
    AllJetAt β' (d.R t) (fun y => d.point (T y) (W y)) z ∧
    AllJetAt β' (d.R t)⁻¹ (fun y => d.freq (T y) (W y)) z := by
  have j := radius_jet d jt
  have c := radius_near d near
  constructor
  · exact AllJetAt.map (txCLE 3).toContinuousLinearMap
      (show AllJetAt β' (d.R t) (fun y => (d.Q (T y), d.R (T y) • (W y).1)) z by
        unfold Q; jgrow [j,jw,c,h.center,rate d,le])
  · simp only [freq,raw_def]
    jgrow [j,jw,c,le,positive d t]

omit h

lemma shift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (E → F)} {c : Hy ℝ} {y : Hy E}
    (hc : Ev (0 < c)) (hj : ∀ y : Hy E, ‖y-z‖ ≺[β] 1 → AllJetAt β c f y)
    (hy : ‖y-z‖ ≺[β] 1) :
    ‖f y - f z‖ ≺[β] c := by
  have r := lip_of_halo_jet (f := fun y => c⁻¹ • f y) (fun y h =>
    (show AllJetAt β 1 (fun x => c⁻¹ • f x) y by jgrow [hj y h]) 1) hy
  simp only [← smul_sub,norm_smul] at r; ugrow [r,hy,hc]

lemma step {n : ℕ} {f : Hy (E → V n)} {c : Hy ℝ} {y : Hy E}
    (hc : Ev (0 < c)) (hj : ∀ y : Hy E, ‖y-z‖ ≺[β] 1 → AllJetAt β c f y)
    (hz : rad (f z) ≐[β] c) (hy : ‖y-z‖ ≺[β] 1) :
    rad (f y) ≐[β] c := by
  have : ‖f y - f z‖ ≺[β] rad (f z) := by ugrow [hz,shift hc hj hy]
  ugrow [hz,Hop.change_rad this]

include h

lemma halo (hg : Air β g) {a : Hy (ℝ × Phase)} (ha : ‖a-(t,w)‖ ≺[β] 1) :
    Ev (a ∈ d.D g) ∧ AllJetAt β 1 (d.Vect g) a := by
  have idj {b : Hy (ℝ × Phase)} (hb : ‖b-(t,w)‖ ≺[β] 1) :
      AllJetAt β 1 (fun y => y) b := .id (by vgrow! [hb,h.age,h.bounded])
  have near {b : Hy (ℝ × Phase)} (hb : ‖b-(t,w)‖ ≺[β] 1) : b.1-t ≺[β] 1 := by
    change (b-(t,w)).1 ≺[β] 1
    vgrow [hb]
  have j := fun (b : Hy (ℝ × Phase)) hb =>
    h.raw_jet (z:=b) (T:=Prod.fst) (W:=Prod.snd) le_rfl (near hb) (idj hb).fst (idj hb).snd
  have x : rad (d.point a.1 a.2) ≐[β] d.R t :=
    step (f := fun b : ℝ × Phase => d.point b.1 b.2) (z:=(t,w)) (y:=a)
      (positive d t) (fun b hb => (j b hb).1) h.radius ha
  have p : rad (d.freq a.1 a.2) ≐[β] (d.R t)⁻¹ :=
    step (f := fun b : ℝ × Phase => d.freq b.1 b.2) (z:=(t,w)) (y:=a)
      (.of_forall (inv_pos.mpr d.pos)) (fun b hb => (j b hb).2) h.band ha
  have hx : Ev (d.point a.1 a.2 ∈ X) :=
    (show Ev (rad (d.point a.1 a.2) ≠ 0) by ugrow [x,positive d t]).mono rad_eq_zero.not.mp
  have hp : Ev (d.freq a.1 a.2 ≠ 0) :=
    (show Ev (rad (d.freq a.1 a.2) ≠ 0) by ugrow [p,positive d t]).mono rad_eq_zero.not.mp
  obtain ⟨_,v,f⟩ := hg.symbol (X := fun b : ℝ × Phase => d.point b.1 b.2)
    (P := fun b : ℝ × Phase => d.freq b.1 b.2)
    (z:=a) le_rfl hx hp x p (j a ha).1 (j a ha).2
  constructor
  · filter_upwards [hx,hp,hg.reg] with _ x p r using ⟨⟨r _ x,p⟩,x⟩
  · change AllJetAt β 1 (fun b : ℝ × Phase => (
      d.s • Bichar.vel (g (d.point b.1 b.2)) (d.freq b.1 b.2) - b.2.1,
      d.R b.1 • d.R b.1 • d.s • force g (d.point b.1 b.2) (d.freq b.1 b.2) + b.2.2)) a
    jgrow [idj ha,v,f,radius_jet d (idj ha).fst,radius_near d (near ha),rate d]

end Node

/-! ## A leg gives a hop -/

def args (d : Dial) (x : V 4) (p : V 3) (q : ℝ) :=
  ((d.key x p).1,(d.key x p).2,d.time q)

section
variable {d : Dial} {g : Met} {t u : ℝ} {w : Phase}

lemma physical (h : (d.move g).Lives t w u) :
    Reach g (d.point t w) (d.freq t w) (d.Q u) ∧
    Flight.pos g (d.point t w) (d.freq t w) (d.Q u) = d.point u ((d.move g).flow t w u) ∧
    mom g (d.point t w) (d.freq t w) (d.Q u) = d.freq u ((d.move g).flow t w u) := by
  rw [Reach,Flight.pos,mom,point_q,point_sp,freq,Prod.mk.eta,(d.ofDial h).2]
  exact ⟨(d.ofDial h).1,rfl,rfl⟩

lemma physical_args {x p q} (hx : 0 < d.gap (x 0)) (hq : 0 < d.gap q)
    (h : d.args x p q ∈ (d.move g).flowSet) :
    Reach g x p q ∧
    Flight.pos g x p q = d.point (d.time q) ((d.move g).flowMap (d.args x p q)) ∧
    mom g x p q = d.freq (d.time q) ((d.move g).flowMap (d.args x p q)) := by
  have r := physical (t:=(d.key x p).1) (w:=(d.key x p).2) (u:=d.time q) h
  simp only [key,point,place,input,freq,raw_def,d.R_time hx,d.Q_time hx,d.Q_time hq,
    smul_inv_smul₀ hx.ne', inv_smul_smul₀ hx.ne', tx_sp] at r ⊢
  exact r

end

structure Ride (β : Budget) (g : Hy Met) (d : Hy Dial)
    (t : Hy ℝ) (w : Hy Phase) (u : Hy ℝ) : Prop where
  leg : Move.Leg β (d.D g) (d.Vect g) t w u
  node {a : Hy ℝ} : Ev (a ∈ uIcc t u) → Node β d a ((d.move g).flow t w a)

namespace Ride

variable (h : Ride β g d t w u)
include h

lemma start : Node β d t w := by
  simpa only [Evolution.flow_self] using h.node (.of_forall left_mem_uIcc)

lemma finish : Node β d u ((d.move g).flow t w u) :=
  h.node (.of_forall right_mem_uIcc)

lemma endpoint :
    radius g (d.point t w) (d.freq t w) (d.Q u) ≐[β] d.R u ∧
    rad (mom g (d.point t w) (d.freq t w) (d.Q u)) ≐[β] (d.R u)⁻¹ := by
  have k := h.leg.lives.mono (fun h => And.intro
    (congrArg rad (physical h).2.1) (congrArg rad (physical h).2.2))
  unfold radius
  ugrow [h.finish.radius,h.finish.band,k]

variable (hg : Air β g)
include hg

lemma stable {x : Hy (V 4)} {p : Hy (V 3)}
    (hx : ‖x - d.point t w‖ ≺[β] d.R t)
    (hp : ‖p - d.freq t w‖ ≺[β] (d.R t)⁻¹)
    (hq : q - d.Q u ≺[β] d.R u) :
    Ev (d.args x p q ∈ (d.move g).flowSet) ∧ AllJetAt β 1 (d.move g).flowMap (d.args x p q) := by
  have k := h.start.key_near hx hp
  have s : ‖d.args x p q - (t,w,u)‖ ≺[β] 1 := by
    change ‖((d.key x p - (t,w)).1,(d.key x p - (t,w)).2,d.time q-u)‖ ≺[β] 1
    vgrow [k,time_near d hq]
  obtain ⟨m,_,j⟩ := h.leg.perturb_all (fun _ e _ => (h.node e).halo hg) s
  exact ⟨m, (j.add (.const h.start.bounded)).congr
    (.of_forall (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))⟩

lemma plot (le : β ≤ β')
    {Y : Hy (E → V 4)} {P : Hy (E → V 3)} {F : Hy (E → ℝ)}
    (hx : ‖Y z - d.point t w‖ ≺[β] d.R t)
    (hp : ‖P z - d.freq t w‖ ≺[β] (d.R t)⁻¹)
    (hq : F z - d.Q u ≺[β] d.R u)
    (jx : AllJetAt β' (d.R t) Y z)
    (jp : AllJetAt β' (d.R t)⁻¹ P z)
    (jq : AllJetAt β' (d.R u) F z) :
    AllJetAt β' (d.R u) (fun y => Flight.pos g (Y y) (P y) (F y)) z ∧
    AllJetAt β' (d.R u)⁻¹ (fun y => mom g (Y y) (P y) (F y)) z := by
  have k := h.start.key_jet le hx jx jp
  have j := time_jet d (z:=z) (f:=F) hq h.finish.age h.finish.center le jq
  have a : AllJetAt β' 1 (fun y => d.args (Y y) (P y) (F y)) z :=
    k.fst.prodMk (k.snd.prodMk j)
  obtain ⟨m,b⟩ := h.stable hg hx hp hq
  have c := a.comp_left (b.mono_budget le)
  have e : Ev (∀ᶠ y in 𝓝 z, 0 < d.gap (Y y 0) ∧ 0 < d.gap (F y) ∧
      d.args (Y y) (P y) (F y) ∈ (d.move g).flowSet) := by

    filter_upwards [m,(a 0).cd,(gap_near d (Node.q_near hx)).1,(gap_near d hq).1,
      ((jx.apply 0) 0).cd,(jq 0).cd] with _ m a x q X F'
    have g' : Continuous d.gap := continuous_const.mul (continuous_id.sub continuous_const)
    exact ((g'.continuousAt.comp X.continuousAt).eventually_const_lt x).and
      (((g'.continuousAt.comp F'.continuousAt).eventually_const_lt q).and
        (a.continuousAt.eventually ((d.good g).isOpen_flowSet.eventually_mem m)))
  obtain ⟨p,q⟩ := h.finish.raw_jet (T := fun y => d.time (F y)) (z:=z)
    le (time_near d hq) j c
  exact ⟨p.congr (e.mono fun g => g.mono fun _ k => (physical_args k.1 k.2.1 k.2.2).2.1),
    q.congr (e.mono fun g => g.mono fun _ k => (physical_args k.1 k.2.1 k.2.2).2.2)⟩

lemma hop : Hop β g (d.point t w) (d.freq t w) (d.Q u) := by
  have a := h.start.radius
  obtain ⟨b,c⟩ := h.endpoint
  refine ⟨by ugrow [a,h.start.band,positive d t],by ugrow [b,c,positive d u],?_,?_⟩
  · intro x p q hx hp hq
    have hx : ‖x - d.point t w‖ ≺[β] d.R t := by ugrow [hx,a]
    have hq : q-d.Q u ≺[β] d.R u := by ugrow [hq,b]
    filter_upwards [(h.stable hg (p:=p) hx (by ugrow [hp,a]) hq).1,
      (gap_near d (Node.q_near hx)).1,(gap_near d hq).1] with _ m hx hq
    exact (physical_args hx hq m).1
  · intro β' le E _ _ Y P F z hx hp hq jx jp jq
    obtain ⟨p,q⟩ := h.plot hg le (Y:=Y) (P:=P) (F:=F) (z:=z)
      (by ugrow [hx,a]) (by ugrow [hp,a]) (by ugrow [hq,b])
      (jx.mono (by ugrow [a,le])) (jp.mono (by ugrow [a,le])) (jq.mono (by ugrow [b,le]))
    exact ⟨p.mono (by ugrow [b,le]),q.mono (by ugrow [b,le])⟩

end Ride

/-! ## From transport bounds to all rides -/

structure Trip (β : Budget) (g : Hy Met) (d : Hy Dial) (w : Hy Phase) (u : Hy ℝ) : Prop where
  live : Ev ((d.move g).Lives 0 w u)
  age : u ≲[β] 1
  freq : ‖w.2‖ ≐[β] 1
  size {a : Hy ℝ} : Ev (a ∈ uIcc 0 u) →
    rad (d.point a ((d.move g).flow 0 w a)) ≐[β] d.R a
  transport {a : Hy ℝ} : Ev (a ∈ uIcc 0 u) → ‖d.U g 0 w a‖ ≲[β] 1

namespace Trip

variable (h : Trip β g d w u)
include h

lemma sub (ht : Ev (t ∈ uIcc 0 u)) : Ev ((d.move g).Lives 0 w t) :=
  (h.live.and ht).mono fun h => (d.good g).uIcc_life h.1 h.2

lemma duration (ht : Ev (t ∈ uIcc 0 u)) : t ≲[β] 1 := by
  simp only [mem_uIcc] at ht
  ugrow [h.age,ht]

lemma node (ht : Ev (t ∈ uIcc 0 u)) : Node β d t ((d.move g).flow 0 w t) := by
  refine ⟨h.duration ht,h.size ht, ?_⟩
  have e : Ev (‖((d.move g).flow 0 w t).2‖ ≤ ‖d.U g 0 w t‖ * ‖w.2‖ ∧
      ‖w.2‖ ≤ ‖dtautB‖ * ‖d.U g 0 w t‖ * ‖((d.move g).flow 0 w t).2‖) := by

    filter_upwards [h.sub ht] with _ k
    have j (w : Phase) : ‖radial w‖ = ‖w.2‖ := by simp [radial,Prod.norm_def]
    rw [← j, ← j w, ← d.U_radial k]
    exact ⟨ContinuousLinearMap.le_opNorm _ _, d.lower k _⟩
  ugrow [h.freq,e,h.transport ht]

omit h in
lemma node_congr {w' : Hy Phase} (n : Node β d t w) (e : Ev (w'=w)) :
    Node β d t w' := by
  have j : Ev (rad (d.point t w') = rad (d.point t w) ∧ ‖w'.2‖ = ‖w.2‖) :=
    e.mono fun e => by rw [e]; exact ⟨rfl,rfl⟩
  exact ⟨n.age, by ugrow [n.radius,j], by ugrow [n.normed,j]⟩

lemma ride {b : Hy ℝ} (ht : Ev (t ∈ uIcc 0 u)) (hb : Ev (b ∈ uIcc 0 u)) :
    Ride β g d t ((d.move g).flow 0 w t) b := by
  have j {a : Hy ℝ} (ha : Ev (a ∈ uIcc t b)) : Ev (a ∈ uIcc 0 u) := by
    filter_upwards [ha,ht,hb] with _ ha ht hb using uIcc_subset_uIcc ht hb ha
  refine ⟨⟨.of_forall (d.good g), ?_, by ugrow [h.duration ht,h.duration hb], ?_⟩, ?_⟩
  · filter_upwards [h.sub ht,h.sub hb] with _ ht hb using ((d.good g).lives_flow ht).mpr hb
  · intro a v ha hv
    have ha := j ha
    have hv : Ev (v ∈ uIcc 0 u) := by
      filter_upwards [ha,hb,hv] with _ ha hb hv using uIcc_subset_uIcc ha hb hv
    change ‖d.U g a _ v‖ ≲[β] 1
    have k : Ev (‖d.U g a ((d.move g).flow t ((d.move g).flow 0 w t) a) v‖ ≤
        ‖d.U g 0 w v‖ * (‖dtautB‖ * ‖d.U g 0 w a‖)) := by
      filter_upwards [h.sub ha,h.sub hv,h.sub ht] with _ ha hv ht
      rw [(d.good g).flow_flow ht ha]
      exact d.between ha hv
    ugrow [k,h.transport ha,h.transport hv]
  · intro a ha
    apply node_congr (h.node (j ha))
    filter_upwards [h.sub ht,h.sub (j ha)] with _ ht ha using (d.good g).flow_flow ht ha

lemma trail (hg : Air β g) : Trail β g (d.point 0 w) (d.freq 0 w) (d.Q u) := by
  constructor
  · have j := h.ride (.of_forall left_mem_uIcc) (.of_forall right_mem_uIcc)
    simp only [Evolution.flow_self] at j
    exact j.hop hg
  intro r s hr hs
  obtain ⟨a,ha⟩ := ev_exists.mp (hr.mono fun e => d.onto e)
  obtain ⟨b,hb⟩ := ev_exists.mp (hs.mono fun e => d.onto e)
  refine ((h.ride ha.left hb.left).hop hg).congr ?_ ?_ hb.right
  · filter_upwards [h.sub ha.left,ha.right] with _ k e
    rw [← e]; exact (physical k).2.1.symm
  · filter_upwards [h.sub ha.left,ha.right] with _ k e
    rw [← e]; exact (physical k).2.2.symm

end Trip

/-! ## Using the flight test -/

section

variable {d : Dial} {x : V 4}

lemma phase_start (hr : rad x = d.R 0) (w : Phase) :
    phaseNorm x (d.raw 0 w) ≤ 2 * ‖w‖ := by
  simp only [phaseNorm, hr, raw_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos d.pos,
    mul_div_cancel_left₀ _ d.pos.ne']
  rw [mul_comm (d.R 0)⁻¹, mul_assoc, inv_mul_cancel₀ d.pos.ne', mul_one,two_mul]
  exact add_le_add (norm_fst_le w) (norm_snd_le w)

lemma phase_pack {B a : ℝ} (hx : 0 < rad x) (hb : 0 ≤ B)
    (hl : d.R a ≤ B * rad x) (hu : rad x ≤ B * d.R a) (w : Phase) :
    ‖d.pack a w‖ ≤ B * phaseNorm x w := by
  rw [Prod.norm_def]
  simp only [phaseNorm, pack_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos d.pos,mul_add]
  refine max_le (le_add_of_le_of_nonneg ?_ (by positivity)) (le_add_of_nonneg_of_le (by positivity) ?_)
  · rw [mul_div_left_comm,mul_comm _ (B / rad x)]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hx).mpr (by
      rw [inv_mul_le_iff₀ d.pos]; rwa [mul_comm])) (norm_nonneg _)
  · rw [mul_comm _ (rad x),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)

variable {q : ℝ}

lemma age_nn : 0 ≤ age x q :=
  Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (rad_nonneg _)))

lemma dial (p : V 3) (q : ℝ) (hx : 0 < rad x) :
    ∃ d : Dial, ∃ w : Phase,
      d.R 0 = rad x ∧ d.point 0 w = x ∧ d.freq 0 w = p ∧ d.Q (age x q) = q := by
  obtain ⟨s,pm,e⟩ : ∃ s : ℝ, (s=1 ∨ s= -1) ∧ s * |q-x 0| = q-x 0 := by
    rcases le_total 0 (q-x 0) with h|h
    · exact ⟨1,.inl rfl,by simp [abs_of_nonneg h]⟩
    · exact ⟨-1,.inr rfl,by simp [abs_of_nonpos h]⟩
  let d : Dial := ⟨s,pm,x 0-s*rad x,Real.log (rad x)⟩
  have r : d.R 0 = rad x := by simp [d,R,Real.exp_log hx]
  have Q0 : d.Q 0 = x 0 := by rw [Q,r]; exact sub_add_cancel ..
  refine ⟨d,d.pack 0 (sp x,p),r, ?_, ?_, ?_⟩
  · simp [point,place,input,Q0]
  · simp [freq]
  · simp only [d,Q,R,age,Real.exp_add,Real.exp_log hx,
      Real.exp_log (show 0 < 1+|q-x 0|/rad x by positivity)]
    rw [mul_add (rad x),mul_one,mul_div_cancel₀ _ hx.ne',mul_add,e]
    ring

lemma radius_formula {a : ℝ} (ha : 0 ≤ a) (hr : d.R 0 = rad x) (hx : d.Q 0 = x 0) :
    d.R a = rad x + |d.Q a - x 0| := by
  have h : d.R 0 ≤ d.R a := Real.exp_le_exp.mpr (by gcongr)
  rw [← hr,← hx,Q,Q,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]
  rcases d.pm with e|e <;> simp [e]

variable {B ν : ℝ}

lemma cost_up (hx : 0 < rad x) (hb : 0 ≤ B) {r : ℝ} (hr : r ∈ uIcc (x 0) q) :
    cost B ν x r ≤ B + cost B ν x q := by
  rcases le_total 0 ν with h|h
  · apply le_add_of_nonneg_of_le hb
    have := abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc_left hr)
    unfold cost age
    gcongr
  · refine le_add_of_le_of_nonneg ?_ (by unfold cost; positivity)
    exact mul_le_of_le_one_right hb
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg h age_nn))

variable {g : Met} {w : Phase}

lemma live {u} (h : Reach g (d.point 0 w) (d.freq 0 w) (d.Q u)) :
    (d.move g).Lives 0 w u := by
  rw [Reach,point_q,point_sp] at h
  exact (d.toDial h).1

lemma at_sub {p : V 3} (hr : d.R 0 = rad x) (hx : d.point 0 w = x) (hp : d.freq 0 w = p)
    (hq : d.Q (age x q) = q)
    (h : Reach g x p q) (hb : ∀ t ∈ uIcc (x 0) q, Bounds B ν g x p t)
    {a : ℝ} (ha : a ∈ uIcc 0 (age x q)) :
    let y := d.point a ((d.move g).flow 0 w a)
    0 < rad y ∧ d.R a ≤ B * rad y ∧ rad y ≤ B * d.R a ∧
      ‖d.U g 0 w a‖ ≤ B * ((B + cost B ν x q) * 2) := by
  have he : d.Q 0 = x 0 := by rw [← hx]; rfl
  have ht := d.into ha
  rw [he,hq] at ht
  have h' := hb _ ht
  have k : (d.move g).Lives 0 w a := live (by rw [hx,hp]; exact h.sub ht)
  dsimp only
  rw [← (physical k).2.1,hx,hp]
  have l := h'.lower
  have u := h'.upper
  have j := radius_formula ((uIcc_of_le age_nn ▸ ha : a ∈ Icc 0 (age x q)).1) hr he
  rw [← j] at l u
  have X := rad_pos_iff.mpr h.start
  have Y := rad_pos_iff.mpr (h.sub ht).finish
  have b : 0 ≤ B := (pos_of_mul_pos_left (d.pos.trans_le l) Y.le).le
  have c : 0 ≤ cost B ν x (d.Q a) := by unfold cost; positivity

  refine ⟨Y,l,u,ContinuousLinearMap.opNorm_le_bound _ (by unfold cost; positivity) (fun v => ?_)⟩
  have e : d.raw 0 w = (sp x,p) := by rw [← hx,← hp,point_sp]; rfl
  rw [d.U_eq k,e,he,mul_assoc,mul_assoc]
  refine (phase_pack Y b l u _).trans (mul_le_mul_of_nonneg_left ((h'.flow _).trans ?_) b)
  exact (mul_le_mul_of_nonneg_left (phase_start hr.symm _) c).trans
    (mul_le_mul_of_nonneg_right (cost_up X b ht) (by positivity))

end
end Dial

lemma trail_pf {β : Budget} {g : Hy Met} {x : Hy (V 4)} {p : Hy (V 3)} {q B ν : Hy ℝ}
    (hg : Air β g)
    (hr : Ev (Reach g x p q))
    (hp : rad x * rad p ≐[β] 1)
    (hb : Ev (∀ t ∈ uIcc (x 0) q, Bounds B ν g x p t))
    (hB : B ≲[β] 1)
    (ha : age x q ≲[β] 1)
    (hc : cost B ν x q ≲[β] 1) :
    Trail β g x p q := by
  obtain ⟨d,h⟩ := ev_exists.mp (hr.mono fun h => Dial.dial p q (rad_pos_iff.mpr h.start))
  obtain ⟨w,h⟩ := ev_exists.mp h
  suffices t : Dial.Trip β g d w (age x q) from
    (t.trail hg).congr h.right.left h.right.right.left h.right.right.right
  have sub := fun (a : Hy ℝ) (ha' : Ev (a ∈ uIcc 0 (age x q))) =>
    (((h.and hr).and hb).and ha').mono fun ⟨⟨⟨⟨r,x,p,q⟩,hr⟩,b⟩,t⟩ =>
      Dial.at_sub r x p q hr b t
  refine ⟨?_,ha,?_,fun {a} k => ?_,fun {a} k => ?_⟩
  · filter_upwards [h,hr] with _ h r
    apply Dial.live
    rw [h.2.1,h.2.2.1,h.2.2.2]
    exact r

  · have e : Ev (‖p‖ = |(rad x)⁻¹| * ‖w.2‖) := by
      filter_upwards [h] with _ h
      rw [← h.2.2.1,Dial.freq,Dial.raw_def,h.1]
      exact norm_smul ..
    ugrow [hp,e,Hop.radial p]
  · ugrow [(sub a k).left,(sub a k).right.left,(sub a k).right.right.left,
      hB,Dial.positive d a]
  · ugrow [(sub a k).right.right.right,hB,hc]

lemma bounds_here (g : Met) (x : V 4) (p : V 3) :
    ∀ t ∈ uIcc (x 0) (x 0), Bounds 1 0 g x p t := by
  simp only [uIcc_self,mem_singleton_iff,forall_eq]
  constructor <;> simp [pos_start,phaseD_self,cost]

public theorem makeTrailTheory : TrailTheory where
  air := air_pf
  trail := trail_pf
  atStart {β g x p} hg hp := by
    have m : Ev (rad x ≠ 0 ∧ rad p ≠ 0) := by ugrow [hp]
    have r : Ev (Reach g x p (x 0)) := by
      filter_upwards [hg.reg,m] with _ g m
      have x := rad_eq_zero.not.mp m.1
      exact through_refl ⟨by simpa using g _ x,rad_eq_zero.not.mp m.2⟩ (by simpa)
    refine (trail_pf hg r hp (.of_forall (bounds_here g x p)) .rfl ?_ ?_).toHop
    · simp [age]; ugrow []
    · simp [cost]; ugrow []

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Flight.makeTrailTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight
