module

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Vestibule
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Decay
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Bill
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

/-!
# Inner solver — one coefficient

We treat the two systems at the interior face. The wave part of the
normal problem separates in harmonics (trigonometric *polynomials*);
the phase part is a radial primitive. The phase correction has weight
0 (logs allowed); it's used in the expansion of the phase after
division by ρ, in which its contribution has weight −1.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow

open Shop _root_.Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Cove hiding diamond strike
open SmoothBranching.Stab.Laser.Columns Complex
open Pier (stray)

variable {c : Cove} {p : Pier} {d e t : ℝ} {z : V 4} {k : ℤ} {n m : ℕ}

def notes (m n : ℕ) : Finset ℤ :=
  (Finset.Ioc 0 (m:ℤ)).filter fun k ↦ (-1:ℝ)^k = (-1:ℝ)^n

lemma note_pos (h : k ∈ notes m n) : 0 < k :=
  (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).1

def sustain (m n : ℕ) (V : ℤ → Ten ℂ) (θ : ℝ) : Ten ℝ :=
  ∑ k ∈ notes m n, carrier k (V k) θ

lemma sustain_music (m n V) : Musical m n (sustain m n V) :=
  Musical.sum fun _ hk ↦
    (Musical.carrier_packet (note_pos hk).ne' (Finset.mem_filter.mp hk).2 _).mono
      (by have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1; omega)

lemma helm_nil (k : ℤ) :
    helm k (fun _ ↦ 0) = fun _ ↦ 0 := by
  have s (i) : pd i (fun _ : V 3 ↦ (0:ℂ)) = fun _ ↦ 0 := funext fun _ ↦ pd_const _
  funext x
  simp [helm,lap3,s]

lemma helm_mean {v : V 3 → ℝ} (hv : ContDiff ℝ ∞ v) :
    helm 0 (fun x ↦ v x) = fun x ↦ ofReal (lap3 v x) := by
  have s {u : V 3 → ℝ} (h : ContDiff ℝ ∞ u) (i) :
      pd i (fun x ↦ (u x : ℂ)) = fun x ↦ ofReal (pd i u x) := by
    funext x
    change pd i (ofRealCLM ∘ u) x = _
    rw [pd,pd,fderiv_comp x ofRealCLM.differentiableAt (h.differentiable (by simp) x),
      ofRealCLM.fderiv]
    rfl
  funext x
  simp [helm,lap3,s hv,s (hv.pd _ (show ∞ + 1 ≤ ∞ by simp))]

namespace Cove

def PitchBound (d : ℝ) (S : Res) (m : ℕ) :=
  ∀ z, slab d z → Trig m (fun θ ↦ S.2 (z,θ))

def leader (c : Cove) (S : Res) (z : V 4) :=
  circleMean (c.strike S z)

structure Scale (c : Cove) (d : ℝ) (m n : ℕ) (S : Res) : Prop where
  parity : Parity d .int n S
  bound : PitchBound d S m

namespace Scale

variable {S : Res} (a : c.Scale d m n S) (hz : slab d z)
include a hz

lemma trig : Trig m (c.strike S z) := (a.bound z hz).const_smul _

lemma mean (i) : c.overtone S 0 z i = c.leader S z i :=
  harmon_freq_zero (a.trig hz).continuous i

lemma odd (h : (-1:ℝ)^k ≠ (-1:ℝ)^n) : c.overtone S k z = 0 := by
  have b θ : c.strike S z (θ+Real.pi) = (-1:ℝ)^n • c.strike S z θ := by
    rw [strike,strike,a.parity.wave z θ hz,smul_comm]
  have g := harmon_shift (a.trig hz).periodic Real.pi k
  simp only [b,harmon_smul,oscK_pi] at g
  apply (smul_eq_zero.mp (show ((-1:ℝ)^k - (-1:ℝ)^n) • c.overtone S k z = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr h)
  rw [overtone,sub_smul,g,sub_eq_zero]
  funext i; simp

lemma quiet (hk : 0 < k) (h : k ∉ notes m n) : c.overtone S k z = 0 := by
  simp only [notes,Finset.mem_filter,Finset.mem_Ioc,hk,true_and,not_and] at h
  rcases le_or_gt k (m:ℤ) with l|l
  · exact a.odd hz (h l)
  · exact (a.trig hz).harmon_eq_zero (by omega)

lemma odd_leader (hn : Odd n) : c.leader S z = 0 := by
  funext i
  apply ofReal_injective
  rw [← a.mean hz i,a.odd hz (by rw [hn.neg_one_pow]; norm_num)]
  simp

end Scale

end Cove

structure Keys where
  base : MeanFn
  strings : ℤ → V 4 → Ten ℂ
  amps : ℤ → V 4 → Ten ℂ

def Keys.wave (w : Keys) (m n : ℕ) : WaveFn :=
  fun x ↦ sustain m n (fun k ↦ w.strings k x.1) x.2

def Keys.plus (w : Keys) (m n : ℕ) (ψ : Phases) : State :=
  (w.base, ψ, w.wave m n)

def Keys.screen (w : Keys) (m n : ℕ) : Screen :=
  fun ((t,x),θ) ↦ sustain m n (fun k ↦ w.amps k (tx t x)) θ

namespace Cove

structure ScalePlay (c : Cove) (d : ℝ) (m n : ℕ) (S : Res) (w : Keys) : Prop
    extends Scale c d m n S where
  cd_base {z : V 4} : slab d z → ContDiffAt ℝ ∞ w.base z
  cd_wave {z : V 4} : slab d z → ∀ θ, ContDiffAt ℝ ∞ (sliceWave (w.wave m n) θ) z
  mean_eq {t : ℝ} : |t| < d → ∀ i,
    lap3 (fun x ↦ w.base (tx t x) i) = (fun x ↦ c.leader S (tx t x) i)
  wave_eq {t : ℝ} : |t| < d → ∀ k ∈ notes m n, ∀ i,
    helm k (ph innerPhase k (fun x ↦ w.strings k (tx t x) i)) =
      ph innerPhase k (fun x ↦ c.overtone S k (tx t x) i)

lemma tune (w : Keys) (m n : ℕ) (z) :
    Musical m n (fun θ ↦ w.wave m n (z,θ)) :=
  sustain_music m n (fun k ↦ w.strings k z)

namespace ScalePlay

variable {w : Keys} {S : Res} (h : c.ScalePlay d m n S w) (ht : |t| < d) (ψ : Phases)
include h ht

lemma cd (i) : ContDiff ℝ ∞ (fun x ↦ w.base (tx t x) i) :=
  contDiff_iff_contDiffAt.mpr fun x ↦
    (contDiffAt_pi.mp (h.cd_base (by simpa [slab] : slab d (tx t x))) i).comp x
      (contDiffAt_const.tx contDiffAt_id)

lemma strum : Strum m (innerField (w.plus m n ψ) t) where
  cd := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    have hx : slab d (tx t (sp x)) := by simpa [slab]
    have c := (contDiffAt_const (c := t) (n := ∞)).tx (contDiffAt_id (x := x)).sp
    refine ((h.cd_base hx).comp x c).add ?_
    apply Trig.contDiffAt_apply (u := fun x θ ↦ w.wave m n (tx t (sp x), θ))
      (Eventually.of_forall fun x ↦ (tune w m n _).trig) (fun θ ↦ ((h.cd_wave hx θ).comp x c :))
    exact (contDiffAt_apply ℝ ℝ 0 x).add (innerPhase_cd.contDiffAt.comp x contDiffAt_id.sp)
  trig x := by
    simp only [innerField,sp_tx,tx_zero]
    exact .add (.const _) ((tune w m n _).trig.shift _)

omit h ht in
lemma pluck (hk : 0 ≤ k) (x : V 3) :
    pitch (innerField (w.plus m n ψ) t) k x =
      (if k = 0 then cVec (w.base (tx t x)) else 0) +
      chirp k x • (if k ∈ notes m n then w.strings k (tx t x) else 0) := by
  have a := (tune w m n (tx t x)).trig
  simp only [pitch,innerField,Keys.plus,sp_tx,tx_zero]
  rw [harmon_add continuous_const ((a.shift _).continuous),harmon_const,harmon_shift a.periodic]
  congr 2
  exact harmon_sum_carrier (fun _ ↦ note_pos) (fun k ↦ w.strings k (tx t x)) hk

lemma equations (hk : 0 ≤ k) (i) :
    helm k (fun x ↦ pitch (innerField (w.plus m n ψ) t) k x i) =
      ph innerPhase k (fun x ↦ c.overtone S k (tx t x) i) := by
  simp_rw [pluck ψ hk]
  have l (x) : slab d (tx t x) := by simpa [slab]
  rcases hk.eq_or_lt with rfl|hk
  · have g : 0 ∉ notes m n := by simp [notes]
    simp only [g,ite_true,ite_false,smul_zero,add_zero]
    refine (helm_mean (h.cd ht i)).trans ?_
    funext x
    rw [h.mean_eq ht]
    simp [ph,h.mean (l x)]
  · simp only [ite_eq_right hk.ne',zero_add]
    by_cases b : k ∈ notes m n
    · simp only [ite_eq_left b]
      exact h.wave_eq ht k b i
    · simp only [ite_eq_right b,smul_zero,Pi.zero_apply,helm_nil]
      funext x
      simp [ph,h.quiet (l x) hk b]

lemma synthesis (x) :
    (fun T ↦ surface (innerField (w.plus m n ψ) t) (tx T x)) =
      (fun T ↦ c.strike S (tx t x) (T + innerPhase x)) := by
  have a := h.trig (by simpa [slab] : slab d (tx t x))
  have b := h.strum ht ψ
  apply (b.trig_surface x).ext_harmon (a.shift _)
  intro k hk
  rw [harmon_shift a.periodic,← pitch]
  funext i
  rw [b.helm_surface, h.equations ht ψ hk]
  rfl

omit ht in
lemma normal_wave (g : c.Shell d) (hz : slab d z) (θ) :
    (c.normal (w.plus m n ψ)).2 (z,θ) = -S.2 (z,θ) := by
  simp only [normal, congrFun (h.synthesis hz ψ (sp z)) (θ-innerPhase (sp z)),
    sub_add_cancel,strike]
  rw [tx_sp,neg_smul,smul_inv_smul₀ (g.factor_pos hz).ne']

end ScalePlay

end Cove

/-! ### Coefficients of the normal system -/

def stub (z : V 4) := Real.smoothTransition (4 * rz z - 1) • dir (sp z)

lemma stub_cd : ContDiff ℝ ∞ stub := by
  refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
  by_cases h : 0 < rz z
  · exact (Real.smoothTransition.contDiff.contDiffAt.fun_comp z
      (((contDiffAt_const (c := 4)).mul (contDiffAt_rz h)).sub contDiffAt_const)).smul
      ((contDiffAt_dir (rz_pos_iff.mp h)).fun_comp z contDiffAt_id.sp)
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_rz.continuousAt.eventually
      (gt_mem_nhds (show rz z < 1/4 by linarith))] with y hy
    rw [stub,Real.smoothTransition.zero_of_nonpos (by linarith),zero_smul]

def shorten (z : V 4) := sh (kap 1 z)⁻¹ z

lemma stub_dir (hz : 1 < rz z) : stub (shorten z) = dir (sp z) := by
  have hk := kap_one_pos z
  have hp : 0 < (kap 1 z)⁻¹ := inv_pos.mpr hk
  have h : 1/2 ≤ (kap 1 z)⁻¹ * rz z := by
    rw [inv_mul_eq_div,le_div_iff₀ hk]
    nlinarith [kap_sq 1 z]
  rw [shorten,stub,rz_sh hp.le,sp_sh,dir_smul hp,
    Real.smoothTransition.one_of_one_le (by linarith),one_smul]

def rake (i : Half) (x : (Mat 4 4 × Ten ℝ) × V 4) : Ten ℝ →L[ℝ] ℝ :=
  (symbL ((x.1.1⁻¹)ᵀ *ᵥ tx 1 (-i.sign • stub x.2))).comp
    (fderiv ℝ Reduced.psym x.1.2)

lemma rake_cd (i) {x : (Mat 4 4 × Ten ℝ) × V 4}
    (h : x.1.1.det ≠ 0) (v : Reduced.Good x.1.2) :
    ContDiffAt ℝ ∞ (rake i) x := by
  have sy : ContDiff ℝ ∞ symbL :=
    contDiff_clm_apply_iff.mpr fun y ↦ contDiff_iff_contDiffAt.mpr fun _ ↦
      cd_symb (contDiffAt_const (c := y)) contDiffAt_id
  have a : ContDiffAt ℝ ∞ Reduced.psym x.1.2 := Reduced.psym_cd contDiffAt_id v
  unfold rake
  refine ContDiffAt.clm_comp ?_ ?_
  · exact (sy.contDiffAt.fun_comp x ((contDiffAt_fst.fst.matrix_inv h).matrix_transpose.matrix_mulVec
    (contDiffAt_const.tx (contDiffAt_const.fun_smul (stub_cd.contDiffAt.fun_comp x contDiffAt_snd)))))
  · exact ((a.fderiv_right (by simp)).fun_comp x contDiffAt_fst.snd)

namespace Cove

def slant (c : Cove) (i : Half) (z : V 4) :=
  rake i ((c.seat (z 0), c.frozen (z 0)), z)

lemma slant_shorten (hz : 1 < rz z) (i v) :
    c.slant i (shorten z) v = c.innerTilt i z v := by
  simp only [slant,rake,stub_dir hz,show shorten z 0 = z 0 by simp [shorten]]
  rfl

end Cove

lemma shortened {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {β : Budget}
    {f : Hy (V 4 → E)}
    (h : ∀ z : Hy (V 4), Ev (slab d z) → ‖z‖ ≲ 1 → TameAt .base f z) :
    Far β d (fun z ↦ f (shorten z)) := by
  refine Far.of_canon (LogChart.of_base (f := fun y ↦ f y.2) ?_) (.of_forall (by intros; rfl))
  intro x hx
  have b : TameAt .base (fun y ↦ y.2) x := (JAt.id (far_bound hx)).snd
  exact (b.comp_left (h _ (hx.mono fun w ↦ w.2.2) (by ugrow [b.val]))).mono_budget (Budget.base_le _)

namespace Pier.Hall

variable (g : p.Hall d) {z : Hy (V 4)}
include g

omit g in
lemma fixed_axis (b : ‖z‖ ≲ 1) :
    TameAt .base (fun z ↦ tx (n := 3) (z 0) 0) z :=
  tame_map (x := z) (.id (by ugrow [b])) ((contDiff_apply ℝ ℝ 0).tx contDiff_const)

lemma slant (i) :
    Far p.cost d (fun z ↦ p.c.slant i (shorten z)) := by
  refine shortened fun z hz b ↦ ?_
  have e := fixed_axis b
  have l := g.margin (hz.mono fun h ↦ Shell.here h)
  have l' := g.chart (hz.mono fun h ↦ Shell.here h)
  have c := g.core.chart l
  have s := e.comp_left (jacmat_tame c)
  have v := (e.comp_left c).comp_left (g.core.base l')
  have r : TameAt .base (fun z ↦ z) z := .id (by ugrow [b])
  apply ((s.prodMk v).prodMk r).comp_left (g := rake i)
  obtain ⟨_,ne,j⟩ := g.core.chart_det l
  obtain ⟨_,nv,o⟩ := g.core.base_good l'
  obtain ⟨_,nz⟩ := shadow r
  refine JAt.of_near ?_ ((ne.prodMk nv).prodMk nz)
  filter_upwards [continuous_fst.fst.matrix_det.continuousAt.eventually (eventually_ne_nhds j),
    continuous_fst.snd.continuousAt.eventually (Reduced.isOpen_good.mem_nhds o)] with _ h v
  exact rake_cd _ h v

lemma factor_inv : Far p.cost d (fun z ↦ (p.c.factor (z 0))⁻¹) := by
  refine (shortened (f := fun z ↦ (p.c.factor (z 0))⁻¹) ?_).congr
    (.of_forall (by simp [shorten]))
  intro z hz b
  have e := fixed_axis b
  have l := hz.mono fun h ↦ Shell.here h
  have u : TameAt .base (fun z ↦ p.c.factor (z 0)) z :=
    (e.comp_left (g.core.chart (g.margin l))).comp_left (g.core.psScale (g.chart l))
  have v : 1 ≲ p.c.factor (z 0) := g.core.psScale_lower (g.chart l)
  exact (u.inv (by ugrow [v]) (by ugrow [v])).mono (by ugrow [])

end Pier.Hall

/-! ### Phase response -/

namespace Cove

def tangent (c : Cove) (i : Half) (S : Res) (u : MeanFn) (z : V 4) :=
  (c.factorE i (z 0))⁻¹ * (-S.1 i z - c.slant i (shorten z) (u z))

open Classical in
def tangentPhase (c : Cove) (d : ℝ) (n : ℕ) (S : Res) (u : MeanFn) : Phases :=
  if Odd n then 0 else fun i ↦ farPrim d (c.tangent i S u)

def EvenColor (d : ℝ) (n : ℕ) (S : Res) (u : MeanFn) :=
  Odd n → u = 0 ∧ ∀ i z, fringeZone d z → S.1 i z = 0

def Tilted (c : Cove) (d : ℝ) (S : Res) (u : MeanFn) (i : Half) (ψ : PhaseFn) :=
  (∀ z, fringeZone d z →
    c.factorE i (z 0) * radial ψ z + c.innerTilt i z (u z) = -S.1 i z) ∧
  ∀ z, slab d z → (∀ x, u (tx (z 0) x) = 0) →
    (∀ x, S.1 i (tx (z 0) x) = 0) → ψ z = 0

lemma tangent_phase_odd (hn : Odd n) (S u) : c.tangentPhase d n S u = 0 :=
  ite_eq_left hn

lemma zero_tilted (g : c.Shell d) {S u} (h : EvenColor d n S u) (hn : Odd n) (i) :
    c.Tilted d S u i 0 := by
  refine ⟨fun z hz ↦ ?_,fun _ _ _ _ ↦ rfl⟩
  rw [(h hn).1,(h hn).2 i z hz,← slant_shorten (g.fringe_gt hz)]
  simp [radial]

lemma tilted (g : c.Shell d) {S u i ψ}
    (h : ∀ z, slab d z →
      (1 < rz z → radial ψ z = c.tangent i S u z) ∧
      ((∀ x, c.tangent i S u (tx (z 0) x) = 0) → ψ z = 0)) :
    c.Tilted d S u i ψ := by
  constructor
  · intro z hz
    have e := g.fringe_gt hz
    have f : c.factorE i (z 0) ≠ 0 := by
      cases i <;> simp [factorE, Half.sign,(g.factor_pos hz.1).ne']
    rw [(h z hz.1).1 e,tangent,slant_shorten e,mul_inv_cancel_left₀ f,sub_add_cancel]
  · intro z hz v w
    apply (h z hz).2
    simp [tangent,v,w]

end Cove

namespace Pier

lemma phase_service [Passages] (g : p.Hall d) {S : Hy Res} {u : Hy MeanFn} (i)
    (h : Far p.cost d (fun z ↦ kap 1 z * S.1 i z)) (w : Far p.cost d (dress u))
    (a : Ev (EvenColor d n S u)) :
    Far p.cost d (p.c.tangentPhase d n S u i) ∧
      Ev (p.c.Tilted d S u i (p.c.tangentPhase d n S u i)) := by
  by_cases hn : Odd n
  · simp only [tangent_phase_odd hn]
    refine ⟨Far.zero,?_⟩
    filter_upwards [a,g.shell] with _ a g
    exact zero_tilted g a hn i
  simp only [tangentPhase,ite_eq_right hn]
  have t : Far p.cost d (fun z ↦ kap 1 z * p.c.tangent i S u z) := by
    refine (((g.factor_inv.mul (Far.standard ((-2*i.sign)⁻¹))).mul
      (h.neg.sub ((g.slant i).clm_apply w)))).congr ?_
    refine .of_forall ?_
    intro _ z _
    rw [dress,map_smul,smul_eq_mul,Cove.tangent,factorE,mul_inv_rev]
    ring
  obtain ⟨v,r⟩ := Passages.far_primitive g.pos t
  refine ⟨v,?_⟩
  filter_upwards [g.shell,r] with _ g r
  exact tilted g r

end Pier

lemma trig_limit {v : ℝ → ℝ} (h : Trig m v) (β : Budget) (θ : Hy ℝ) :
    ‖v θ‖ ≲[β] 1 := by
  obtain ⟨C,r⟩ := (h.periodic.isBounded_of_continuous (by positivity) h.continuous).exists_norm_le
  ugrow [show Ev (‖v θ‖ ≤ C) from .of_forall (r _ (Set.mem_range_self _))]

/-! ### Interior coefficient correction -/

open Classical in
def standardIndex (P : ℕ → Prop) :=
  if h : ∃ i, P i then Nat.find h else 0

lemma standard_index {P : Hy (ℕ → Prop)} (h : ∃ i : ℕ, Ev (P i)) :
    ∃ i : ℕ, Ev (P i) ∧ Ev (standardIndex P = i) := by
  classical
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  have a : Ev (∀ j ∈ Finset.range (Nat.find h), ¬P j) :=
    (eventually_all_finset _).mpr fun j hj ↦ ev_not.mpr (Nat.find_min h (Finset.mem_range.mp hj))
  filter_upwards [Nat.find_spec h,a] with _ b a
  rw [standardIndex,dite_eq_left (show ∃ i, P i from ⟨_,b⟩)]
  exact le_antisymm (Nat.find_min' _ b) (le_of_not_gt fun f ↦
    a _ (Finset.mem_range.mpr f) (Nat.find_spec _))

namespace Bed

variable [JointSolver]

def both (w : Bed) (d e : ℝ) (S : Res) (k : ℤ) (i : SymIx) :=
  JointSolver.helm e d k innerPhase w.K (fun z ↦ w.c.overtone S k z i)

def raw (w : Bed) (d e : ℝ) (S : Res) (i : SymIx) :=
  JointSolver.mean e d w.K (fun z ↦ w.c.leader S z i)

open Classical in
def polish (n : ℕ) (f : MeanFn) : MeanFn := if Odd n then 0 else f

def keys (w : Bed) (d e : ℝ) (n : ℕ) (S : Res) : Keys :=
  ⟨polish n (fun z i ↦ w.raw d e S i z),
   fun k z i ↦ (w.both d e S k i).1 z,
   fun k z i ↦ (w.both d e S k i).2 z⟩

def tune (w : Bed) (d e : ℝ) (n : ℕ) (S : Res) : State × Screen :=
  let k := w.keys d e n S
  let m := standardIndex (PitchBound d S)
  (k.plus m n (w.c.tangentPhase e n S k.base), k.screen m n)

end Bed

def Ash (t : ℝ) (S : Res) :=
  ∀ x θ, S.2 (tx t x,θ) = 0

namespace Cove

variable {S : Res}

lemma ash_leader (h : Ash t S) (i) : (fun x ↦ c.leader S (tx t x) i) = 0 := by
  funext x
  unfold leader strike
  simp [h x,circleMean_zero]

lemma ash_overtone (h : Ash t S) (i) : (fun x ↦ c.overtone S k (tx t x) i) = 0 := by
  funext x
  unfold overtone strike
  simp [h x,harmon_zero]

def Mends (c : Cove) (d : ℝ) (S : Res) (u : State) :=
  (∀ i z, fringeZone d z → (c.normal u).1 i z = -S.1 i z) ∧
  (∀ z θ, slab d z → (c.normal u).2 (z,θ) = -S.2 (z,θ)) ∧
  ∀ P, Night P S → ∀ t, |t| < d → P t → Dull u t

end Cove

namespace Pier

structure Comb (p : Pier) (d : ℝ) (n : ℕ) (S : Hy Res) : Prop
    extends InnerSource p d n S where
  ash (t : Hy ℝ) : Ev (|t| < d) → Away t → Ev (Ash t S)
  eligible : p.Eligible d S

lemma ScreenOK.of_ev {β : Budget} {B B' : Hy Screen}
    (h : p.ScreenOK β d n B) (l : Ev (B = B')) :
    p.ScreenOK β d n B' where
  musical := by
    obtain ⟨m,t⟩ := h.musical
    use m
    filter_upwards [t,l] with _ t l
    exact l ▸ t
  tame θ u hu := (h.tame θ u hu).congr (l.mono fun v ↦ by
    refine Eventually.of_forall ?_
    intro; simp only [v])
  support u hu b := by
    filter_upwards [h.support u hu b,l] with _ a v
    exact v ▸ a

namespace Comb

variable {S : Hy Res} (h : p.Comb d n S) (g : p.Tighten d e)

include h

lemma scale :
    ∃ m : ℕ, Ev (p.c.Scale d m n S) ∧ Ev (standardIndex (PitchBound d S) = m) :=
  let ⟨m,t,r⟩ := standard_index (P := PitchBound d S) h.trig
  ⟨m,(h.parity.and t).mono fun b ↦ ⟨b.1,b.2⟩,r⟩

include g

lemma struck (θ : ℝ) :
    Far p.cost d (fun z ↦ kap 1 z ^ 3 • p.c.strike S z θ) :=
  (g.hall.factor_inv.smul (h.wave θ)).congr (.of_forall (by intros; exact smul_comm ..))

lemma far_leader :
    Far p.cost d (fun z ↦ kap 1 z ^ 3 • p.c.leader S z) := by
  obtain ⟨m,t,_⟩ := h.scale
  apply (Far.sum (t := Finset.univ) (fun (i : Trig.Index m) _ ↦
    (Far.standard (circleMean (Trig.wt i))).smul (h.struck g (Trig.node i)))).congr
  filter_upwards [t] with _ a z hz
  simp_rw [smul_comm (circleMean _),← Finset.smul_sum,mean_notes (a.trig hz)]
  rfl

lemma far_overtone (k) :
    Far p.cost d (fun z ↦ kap 1 z ^ 3 • p.c.overtone S k z) := by
  obtain ⟨m,t,_⟩ := h.scale
  apply (Far.sum (t := Finset.univ) (fun (i : Trig.Index m) _ ↦
    (h.struck g (Trig.node i)).map (atHarm k i))).congr
  filter_upwards [t] with _ a z hz
  simp only [overtone,map_smul,← Finset.smul_sum,atHarm_reconstruct (a.trig hz)]

variable [JointSolver] [JointTheory]

lemma base_slot (i) :
    let r : Hy (V 4 → ℝ) := fun z ↦ (p.bed.keys d e n S).base z i
    Far p.cost e (dress r) ∧
      Ev (∀ t, |t| < e → lap3 (vSec r t) = (fun x ↦ p.c.leader S (tx t x) i) ∧
        (Ash t S → vSec r t = 0)) := by
  intro r
  obtain ⟨a,b⟩ := JointTheory.solve_mean (f := fun z ↦ p.c.leader S z i) g.inner.pos g.lt
    p.ω.huge ((h.far_leader g).apply i)
  obtain ⟨m,l,_⟩ := h.scale
  have u : Ev (∀ t, |t| < e → vSec r t = vSec (p.bed.raw d e S i) t) := by
    filter_upwards [l,b] with _ j b t ht
    by_cases hn : Odd n
    · trans 0
      · simp only [r,Bed.keys,Bed.polish,ite_eq_left hn]; rfl
      · refine ((b t ht).2 ?_).symm
        funext x
        rw [vSec,j.odd_leader (by simpa [slab] using ht.trans g.lt) hn]
        rfl
    · simp only [r,Bed.keys,Bed.polish,ite_eq_right hn]
  constructor
  · apply a.congr
    filter_upwards [u] with _ u z hz
    have k := congrFun (u _ hz) (sp z)
    simp only [vSec,tx_sp] at k
    rw [dress,k]
    rfl
  · filter_upwards [u,b] with _ u b t ht
    rw [u t ht]
    exact ⟨(b t ht).1,fun x ↦ (b t ht).2 (ash_leader x i)⟩

lemma base_far : Far p.cost e (dress (p.bed.keys d e n S).base) :=
  Far.pi fun i ↦ (h.base_slot g i).1

lemma wave_slot (hk : k ≠ 0) (i) :
    let u : Hy (V 4 → ℂ) := fun z ↦ (p.bed.keys d e n S).strings k z i
    let A : Hy (V 4 → ℂ) := fun z ↦ (p.bed.keys d e n S).amps k z i
    Far p.cost e (dress u) ∧
    (∀ z : Hy (V 4), ‖z‖ ≲ 1 → TameAt p.cost A z) ∧
    Ev (∀ t, |t| < e →
      helm k (ph innerPhase k (vSec u t)) =
        ph innerPhase k (fun x ↦ p.c.overtone S k (tx t x) i) ∧
      (Ash t S → vSec u t = 0) ∧
      (∀ v, rad v = 1 →
        Tendsto (fun r : ℝ ↦ r⁻¹ • u (tx t (r⁻¹ • v))) (𝓝[>] 0) (𝓝 (A (tx t v))))) ∧
    ∀ δ : ℝ, 0 < δ → Ev (∀ t, |t| < e →
      RapidOff (δ*p.width) (vSec u t) ∧
      ∀ v, rad v = 1 → v 2 < 1 - δ*p.width → A (tx t v) = 0) := by
  obtain ⟨a,b,c,r⟩ := JointTheory.solve (f := fun z ↦ p.c.overtone S k z i)
    g.inner.pos g.lt hk blend p.ω.huge g.inner.core.width_mem ((h.far_overtone g k).apply i)
    (fun δ hδ ↦ (h.eligible δ hδ).mono fun v ↦ v k hk i)
  refine ⟨a,b,?_,r⟩
  filter_upwards [c] with _ c t ht
  exact ⟨(c t ht).1,fun x ↦ (c t ht).2.1 (ash_overtone x i),(c t ht).2.2⟩

lemma strings (hk : k ≠ 0) :
    Far p.cost e (dress ((p.bed.keys d e n S).strings k)) :=
  Far.pi fun i ↦ (h.wave_slot g hk i).1

lemma amps (hk : k ≠ 0) {z : Hy (V 4)} (hz : ‖z‖ ≲ 1) :
    TameAt p.cost ((p.bed.keys d e n S).amps k) z :=
  JAt.pi fun i ↦ (h.wave_slot g hk i).2.1 z hz

lemma wave_std (m : ℕ) (θ : ℝ) :
    Far p.cost e (dress (sliceWave ((p.bed.keys d e n S).wave m n) θ)) := by
  apply (Far.sum (t := notes m n) (fun k hk ↦
    (h.strings g (note_pos hk).ne').map (carrierL k θ))).congr
  refine .of_forall ?_
  intro _ z _
  simp only [dress,map_smul,← Finset.smul_sum]; rfl

lemma wave_far (m : ℕ) (θ : Hy ℝ) :
    Far p.cost e (dress (sliceWave ((p.bed.keys d e n S).wave m n) θ)) := by
  apply (Far.sum (t := Finset.univ) (fun (i : Trig.Index m) _ ↦
    (Far.const (trig_limit (Trig.trig_wt i) p.cost θ)).smul
      (h.wave_std g m (Trig.node i)))).congr
  refine .of_forall ?_
  intro _ z _
  simp_rw [dress,sliceWave,smul_comm _ (kap 1 z),← Finset.smul_sum]
  rw [(Cove.tune _ _ _ _).trig.reconstruct]

lemma tame (m : ℕ) (θ : ℝ) :
    DomeTame p.cost e (fun x ↦ (p.bed.keys d e n S).screen m n (x,θ)) := by
  intro x hx
  have b : ‖x‖ ≲[Budget.base] 1 := by
    have l : Ev (‖x‖ ≤ max e 1) := by
      filter_upwards [hx] with _ hx
      exact max_le_max (by rw [Real.norm_eq_abs]; exact hx.1.le)
        ((norm_le_rad _).trans_eq hx.2)
    ugrow [l]
  have c : TameAt .base (fun x ↦ tx x.1 x.2) x :=
    tame_map (.id b) (contDiff_fst.tx contDiff_snd)
  exact (JAt.sum (t := notes m n) (fun k hk ↦
    ((c.mono_budget (Budget.base_le _)).comp_left
      (h.amps g (note_pos hk).ne' (by ugrow [c.val]))).map (carrierL k θ)) :)

lemma base_rule :
    let w : Hy Keys := p.bed.keys d e n S
    Ev (∀ i t, |t| < e →
      lap3 (fun x ↦ w.base (tx t x) i) = (fun x ↦ p.c.leader S (tx t x) i) ∧
        (Ash t S → (fun x ↦ w.base (tx t x) i) = 0)) :=
  eventually_all.mpr fun i ↦ (h.base_slot g i).2

lemma wave_rule (m : ℕ) :
    let w : Hy Keys := p.bed.keys d e n S
    Ev (∀ k ∈ notes m n, ∀ i t, |t| < e →
      helm k (ph innerPhase k (fun x ↦ w.strings k (tx t x) i)) =
        ph innerPhase k (fun x ↦ p.c.overtone S k (tx t x) i) ∧
      (Ash t S → (fun x ↦ w.strings k (tx t x) i) = 0) ∧
      (∀ v, rad v = 1 →
        Tendsto (fun r : ℝ ↦ r⁻¹ • w.strings k (tx t (r⁻¹ • v)) i)
          (𝓝[>] 0) (𝓝 (w.amps k (tx t v) i)))) :=
  (eventually_all_finset _).mpr fun _ hk ↦
    eventually_all.mpr fun i ↦ (h.wave_slot g (note_pos hk).ne' i).2.2.1

lemma rapid_rule (m : ℕ) {δ : ℝ} (hd : 0 < δ) :
    let w : Hy Keys := p.bed.keys d e n S
    Ev (∀ k ∈ notes m n, ∀ i t, |t| < e →
      RapidOff (δ*p.width) (fun x ↦ w.strings k (tx t x) i) ∧
      ∀ v, rad v = 1 → v 2 < 1 - δ*p.width → w.amps k (tx t v) i = 0) :=
  (eventually_all_finset _).mpr fun _ hk ↦
    eventually_all.mpr fun i ↦ (h.wave_slot g (note_pos hk).ne' i).2.2.2 δ hd

lemma trail (m : ℕ) :
    let w : Hy Keys := p.bed.keys d e n S
    Ev (Trail e (w.wave m n) (w.screen m n)) := by
  intro w
  filter_upwards [h.wave_rule g m] with _ a t x θ ht hx
  simp only [Keys.screen,Keys.wave,sustain,Finset.smul_sum,← carrier_smul]
  refine tendsto_finsetSum _ fun k hk ↦ ?_
  exact (carrierL k θ).continuous.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun i ↦ (a k hk i t ht).2.2 x hx)

lemma pale (m : ℕ) :
    let w : Hy Keys := p.bed.keys d e n S
    Ev (∀ t, |t| < e → Ash t S → (∀ x, w.base (tx t x) = 0) ∧
      ∀ x θ, w.wave m n (tx t x,θ) = 0) := by
  intro w
  filter_upwards [h.wave_rule g m,h.base_rule g] with _ a b t ht l
  refine ⟨fun x ↦ funext fun i ↦ congrFun ((b i t ht).2 l) x,?_⟩
  intro x θ
  simp only [Keys.wave,sustain]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have r : w.strings k (tx t x) = 0 :=
    funext fun i ↦ congrFun ((a k hk i t ht).2.1 l) x
  rw [r]
  exact map_zero (carrierL k θ)

lemma screen (m : ℕ) :
    p.ScreenOK p.cost e n ((p.bed.keys d e n S).screen m n) where
  musical :=
    ⟨m,.of_forall (by
      intro _ x _
      simp only [Keys.screen]; exact sustain_music ..)⟩
  tame := h.tame g m
  support u hu b := by
    by_cases j : Away u.1
    · filter_upwards [h.pale g m,h.trail g m,hu,
        h.ash _ (hu.mono fun v ↦ v.1.trans g.lt) j] with _ a t hu s θ
      exact t.pale hu.1 (a _ hu.1 s).2 hu.2 θ
    obtain ⟨δ,hd,l⟩ := gap_of_blind g.hall.core (hu.mono fun v ↦ v.2)
      (by simpa [Away,near_zero_iff] using j) b
    filter_upwards [h.rapid_rule g m hd,l,hu] with _ r l hu θ
    simp only [Keys.screen,sustain]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [show (p.bed.keys d e n S).amps k (tx u.1 u.2) = 0 from
      funext fun i ↦ (r k hk i _ hu.1).2 _ hu.2 (by linarith)]
    exact map_zero (carrierL k θ)

lemma shy (m : ℕ) {δ : ℝ} (hd : 0 < δ) :
    let w : Hy Keys := p.bed.keys d e n S
    Ev (∀ θ, Shy e (δ*p.width) (sliceWave (w.wave m n) θ)) := by
  intro w
  filter_upwards [h.rapid_rule g m hd] with _ a θ
  change Shy _ _ (fun z ↦ ∑ k ∈ notes m n, carrier k (w.strings k z) θ)
  refine Shy.sum fun k hk ↦ ?_
  have s : Shy e (δ*p.width) (w.strings k) :=
    Shy.pi fun i z hz ↦ (a k hk i _ hz).1 (sp z)
  exact s.clm (carrierL k θ)

lemma play (a : Ev (p.c.Scale e m n S)) :
    Ev (p.c.ScalePlay e m n S (p.bed.keys d e n S)) := by
  have v : Ev (∀ θ z, slab e z →
      ContDiffAt ℝ ∞ (sliceWave ((p.bed.keys d e n S).wave m n) θ) z) :=
    ev_forall.mpr fun θ ↦ (undress (h.wave_far g m θ)).smooth
  filter_upwards [a,h.base_rule g,h.wave_rule g m,(undress (h.base_far g)).smooth,v] with _ a r s b w
  exact ⟨a,fun hz ↦ b _ hz,fun hz θ ↦ w θ _ hz,
    fun ht i ↦ (r i _ ht).1,fun ht k hk i ↦ (s k hk i _ ht).1⟩

variable [Passages]

theorem service :
    let q : Hy (State × Screen) := p.bed.tune d e n S
    p.Cache e n q.1 q.2 ∧ Ev (p.c.Mends e S q.1) := by
  intro q
  let w : Hy Keys := p.bed.keys d e n S
  obtain ⟨m,a,l⟩ := h.scale
  have a' : Ev (p.c.Scale e m n S) := by
    filter_upwards [a] with _ a
    exact ⟨⟨fun hn i z hz ↦ a.parity.odd hn i z (hz.mono g.lt.le),
      fun z θ hz ↦ a.parity.wave z θ (hz.mono g.lt.le)⟩,
      fun z hz ↦ a.bound z (hz.mono g.lt.le)⟩
  have col : Ev (EvenColor e n S w.base) := by
    filter_upwards [a'] with _ a hn
    exact ⟨by simp [w,Bed.keys,Bed.polish,hn],a.parity.odd hn⟩
  have v i := phase_service g.inner (S := S) i ((h.phase i).mono g.lt.le) (h.base_far g) col
  constructor
  · refine ⟨h.base_far g,fun θ ↦ (h.wave_far g m θ).congr ?_,fun i ↦ (v i).1,?_,
      ⟨m,?_⟩,?_,?_,(h.screen g m).of_ev ?_,?_⟩
    · filter_upwards [l] with _ l
      rw [← l]; intros; rfl
    · intro t ht b
      filter_upwards [ht,h.ash _ (ht.mono fun v ↦ v.trans g.lt) b,h.pale g m,l]
        with _ ht a r l
      rw [← l] at r
      exact r _ ht a
    · filter_upwards [l] with _ l z _
      rw [← l]
      exact Cove.tune w _ n z
    · intro hn
      filter_upwards [col] with _ col
      exact ⟨(col hn).1,tangent_phase_odd hn S w.base⟩
    · intro δ hd
      filter_upwards [h.shy g m hd,l] with _ r l z hz hs θ
      rw [← l] at r
      exact r θ z hz hs.1 hs.2
    · filter_upwards [l] with _ l
      rw [← l]; rfl
    · filter_upwards [h.trail g m,l] with _ r l
      rw [← l] at r; exact r
  have til : Ev (∀ i, p.c.Tilted e S w.base i (q.1.2.1 i)) :=
    eventually_all.mpr fun i ↦ (v i).2
  filter_upwards [g.inner.shell,h.play g a',til,h.pale g m,l] with _ g a r b l
  rw [← l] at a b
  refine ⟨fun i z hz ↦ (r i).1 z hz, fun z θ hz ↦ a.normal_wave q.1.2.1 g hz θ,?_⟩
  intro P hp t ht pt
  have nite x := hp (tx t x) (by simpa)
  have j := b t ht (fun x ↦ (nite x).2)
  refine ⟨j,fun i x ↦ (r i).2 _ (by simpa [slab]) ?_ ?_⟩
  · simpa only [tx_zero] using j.1
  · simpa only [tx_zero] using fun v ↦ (nite v).1 i

end Comb

end Pier

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef
