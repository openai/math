module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Build.Audit
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.GaugeRead
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Build.Para

open scoped Names

open_stabilization_methods

/-!
# Single-page cancellation gain — Hc4 paradifferential residual

After the finite-dimensional calculation ('audit'), apply it here to
parameter boxes. Work at a fixed time; estimate residuals in spatial
Sobolev norms, through order 'reward'. For actual multiplication the
finite-dimensional gain enters. For paradifferential multiplication
the gain survives by two interpolations using the paraproduct
remainder estimate.

Lean organization: a 'Cell' contains the data of a calculation at
time t, with **two** payloads (jet from play; jet from variation of
play in engine/path input; both linear in tape). Single-page estimates culminate in
`Studio.redeem`. Input page regularity through order S⁴ suffices
throughout. `Studio.settle` extends by summation and passage to the
limit. The last part of the file sets up actual cells and constructs
`ParaAPI`.

More precisely, after box tests:

* `Studio.actual`: high payment (`smooth`) in Sobolev order zero,
  using the audit gain. Here "high payment" means a strong bound
  (rapid decay in delay).
* `Studio.actual_high`: crude payment, losing a delay-decay power
  for each spatial derivative. Holds for actual multiplication
  through twice an intermediate order (`mid`).
* `Studio.para_high`: crude payment through a much higher order,
  for paraproduct. The time-time coefficient needs to be held
  constant in space.
* `Studio.diff_mid`: para/actual difference through the intermediate
  order, paying as if costing only 6 order loss.

Interpolation transfers the high payment (with some loss) to the
intermediate order for actual multiplication, then adding in the
difference cost still does much better than crude payment at that
order. One more interpolation with the very high order crude payment
lands us at order `reward` with a summable price `bonus`.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar

section
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame Branching.EAlg SmoothBranching.EAlg Set Filter Branching.WJ SmoothBranching.WJ Branching.Ultra SmoothBranching.Ultra GaugeRead Branching.Micro SmoothBranching.Micro
open SmoothBranching.Gauge (ofNorm)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Fast
sb_fix_matrix

open scoped SmoothBranching.FilterAll

open scoped SmoothBranching.Weyl.Fast Quick
open SmoothBranching.Ultra.Budget (base)
variable {θ : Turf} (hθ : θ.Valid)

abbrev Tape := ℤ → Page
abbrev J := Jet2 (Ten ℝ)
abbrev Prog := Tape →ₗ[ℝ] (V 3 → J)

local instance fdJ : FiniteDimensional ℝ J := inferInstance
local instance fdLead : FiniteDimensional ℝ Lead := inferInstance

/-- A fixed-time test; the engine/path variation may instead be
the formal zero variation with the second book repeating the first. -/
structure Cell (θ : Turf) where
  a : Eye θ
  v : Eye θ
  l : Book
  m : Book
  y : Prog
  z : Prog

namespace Cell

variable (u : Cell θ)
abbrev w (x : V 3) : Scan θ := (x, u.a)
abbrev d : Scan θ := (0, u.v)
def response (q : WaveChoice 3) : Tape →ₗ[ℝ] (V 3 → Ten ℝ) :=
  q.resid u.l.2 ∘ₗ u.z + q.resid u.m.2 ∘ₗ u.y
end Cell

abbrev Core : Set (V 3) := {x | ‖x‖ < 0.6}

structure Fit [Engine] (t cut P R : ℝ) (u : Cell θ) : Prop where
  tt_l : ∀ x, (u.l.2 x).a 0 0 = -u.l.1
  tt_m : ∀ x, (u.m.2 x).a 0 0 = -u.m.1
  py : ∀ p, TPer (u.y p)
  pz : ∀ p, TPer (u.z p)
  place {p x} : Page.In R p → x ∈ Core → ∀ j : ℤ,
    let s := Pi.single j p
    let g := loadJet hθ t cut (j * P) p
    u.y s x = g (u.w x) ∧ u.z s x = fderiv ℝ g (u.w x) u.d ∧
      u.response .actual s x =
        fderiv ℝ (fault hθ t cut (j * P) p u.l) (u.w x) u.d +
          fault hθ t cut (j * P) p u.m (u.w x)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Sob (s : ℝ) : Gauge (V 3 → E) := torGauge (sob s)
abbrev Rough (b : Budget) (B : Hy Box) (s : ℝ) (f : HC (V 3 → E)) (A : Hy ℝ) :=
  f ≲g[b, (Sob s).box B] A

lemma roughV {B : Hy Box} {s : ℝ} : EvValid ((Sob (E := E) s).box B) :=
  (torGauge_evValid _).box _

variable [FiniteDimensional ℝ E] {k : ℕ}

lemma reduced_cube {f : V 3 → E} {a} (hf : ofNorm.cube (k + 1) Core f a) (hp : TPer f) (x) :
    ContDiffAt ℝ k f x ∧ jnorm k f x ≤ a := by
  have ho : IsOpen Core := isOpen_lt continuous_norm continuous_const
  obtain ⟨n, e⟩ := PDE.exists_reduce x
  let z := PDE.latt n
  have hx : x + z ∈ Core :=
    show ‖x + PDE.latt n‖ < _ by rw [← e]; exact (PDE.norm_reduce_le x).trans_lt (by norm_num)
  have c := (Ground.cube_contDiffOn hf ho).contDiffAt (ho.mem_nhds hx)
  have j := Ground.cube_jnorm hf ho hx
  rw [← show (fun y => f (y + z)) = f from funext fun y => hp y n]
  refine ⟨c.comp x (contDiffAt_id.add contDiffAt_const), jnorm_le_iff.mpr fun i hi => ?_⟩
  rw [iteratedFDeriv_comp_add_right]
  exact jnorm_le_iff.mp j _ hi

lemma rough_cube [TorBoxAPI] {b : Budget} {B : Hy Box} {A : Hy ℝ} {f : HC (V 3 → E)}
    (hf : f ≲g[b, (ofNorm.cube (k + 1) Core).box B] A)
    (hp : Ev (B.At (TPer f))) :
    Rough b B k f A := by
  refine (torGauge_evValid _).box_iff.mpr fun F hF => ?_
  have p := filter_all _ => (¡hF).coeff_closure TPer
    (fun _ _ hu hv x z => congrArg₂ (· - ·) (hu x z) (hv x z))
    (fun a _ hu x z => congrArg (a • ·) (hu x z)) ¡hp
  obtain ⟨_, h, m⟩ := hf.face_coeff hF
  exact TorBoxAPI.tor_of_jetAt p (fun x => .of_bound m (filter_all _ => reduced_cube ¡h ¡p x))

end

abbrev Weight (θ : Turf) : Gauge Book := ofNorm.prod (Sob (buffer θ))

lemma weightV : EvValid (Weight θ) :=
  Ev.of_forall (Gauge.ofNorm_valid.prod (torGauge_valid _))

structure Studio [Engine] (b : Budget) (B : Hy Box) (t : Hy ℝ) (cut P R : ℝ) (u : HC (Cell θ)) (r : Hy ℝ) : Prop where
  cut_pos : 0 < cut
  radius : 0 < R
  fit : Ev (B.At (Fit hθ t cut P R u))
  compact : ∃ H : Set (Eye θ), IsCompact H ∧ (∀ a ∈ H, a.Fine) ∧ Ev (B.At (u.a ∈ H))
  eyes : Sq b B u.a 1
  dir : Sq b B u.v r
  lhs : u.l ≲g[b, (Weight θ).box B] 1
  rhs : u.m ≲g[b, (Weight θ).box B] r

variable {b : Budget} {B : Hy Box} {cut P R : ℝ} {o t : Hy ℝ} {u : HC (Cell θ)} {r : Hy ℝ} {p : Hy Page} {j : Hy ℤ}

def bill (θ : Turf) (T q A : ℝ) := fee θ |T| q * A
abbrev pay (θ : Turf) (t cutover : ℝ) (p : Page) (q A : ℝ) :=
  bill θ (cutover - t) q (font θ p * A)
def rough (θ : Turf) (k : ℕ) : ℝ := θ.S - k - θ.B - 30
def smooth (θ : Turf) : ℝ := θ.S + extra θ

section
include hθ

lemma late_pay {T : Hy ℝ} (ht : Late T) {m q : ℝ} (hm : q ≤ m) : fee θ T m ≲[b] fee θ |T| q := by
  refine (ht.fee_fixed hθ hm).trans ?_
  rcases ht with ⟨t, h⟩ | h
  · exact b.of_bound ((near_bound (h.map_nhds (f := fun t => fee θ t q) (by unfold fee; fun_prop))).trans
     (near_unit (h.map_nhds (f := fun t => fee θ |t| q) (by unfold fee; fun_prop)) (fee_pos ..).ne'))
  · exact .of_ev_eq ((near_atTop.mp h 0).mono fun h => by rw [abs_of_nonneg h])

lemma weight_thin [TorBoxAPI] {e : Hy Book}
    (he : e ≲g[b, Weight θ] r) : Thin θ b e r := by
  have h : (depth θ : ℝ) + 3 / 2 < buffer θ := by unfold depth buffer N; upar at hθ.tower
  obtain ⟨hc, hl⟩ := (validN.prod_iff (torGauge_evValid _)).mp he
  refine ⟨?_, fun x => (hl.tor_jetAt h x).congr ((hl.tor_cd h).mono (fun h => by rw [paper_id h]))⟩
  have g := gbound_ofNorm_iff.mp hc
  simp only [Real.norm_eq_abs] at g
  exact (b.of_bound (abs_same _).2).trans g

section
variable [Engine] [LocatorAPI] (hc : 0 < cut) (hR : 0 < R) (hp : Ev (Page.In R p)) {w : Hy (Scan θ)} (hw : SumView w)
include hc hR hp hw

lemma early_load (ht : ¬Late (o - t)) : Ev (loadJet hθ t cut o p =ᶠ[𝓝 w] 0) := by
  obtain ⟨A, g⟩ := early_flash hθ hc hR
  have e : Ev (¬ A ≤ o - t) := ev_not.mpr (fun he => ht (late he))
  filter_upwards [hw.good, hp, e] with _ hw hp he
  filter_upwards [continuousAt_snd.eventually (local_eye hw)] with v hv
  let z : Sample θ := (tx t v.1, v.2.view)
  have near := g p hp o z (by simpa [z, Sample.delay] using lt_of_not_ge he) hv
  have path : Tendsto (pathProbe hθ t v.2) (𝓝 (tx t v.1)) (𝓝 z) := by
     have h := (cd_pathProbe hθ hv t v.1).continuousAt.tendsto
     simpa only [Function.comp_def, Function.uncurry, pathProbe_here] using!
       h.comp ((tendsto_const_nhds (x := v.2)).prodMk_nhds tendsto_id)
  refine (j2_congr (near.comp_tendsto path)).trans ?_
  simpa only [zero_smul, Pi.zero_apply] using! jscale (0 : ℝ) (0 : V 4 → Ten ℝ) (tx t v.1)

variable [TransportAPI]

lemma load_bill {k} (hk : k ≤ 3 * θ.S) :
    JetAt b (θ.B + (k + 1) + 1) (pay θ t o p (rough θ k) 1) (loadJet hθ t cut o p) w := by
  by_cases ht : Late (o - t)
  · unfold pay bill; simp only [mul_one]
    have d : θ.B + (k + 1) + 1 ≤ 4 * θ.S := by
      have : θ.B + 2 ≤ θ.S := by upar at hθ.tower
      omega
    refine (coarse_load hθ hw hc hR hp ht d).mono (.mul (late_pay hθ ht ?_) .rfl)
    unfold rough; push_cast; linarith
  · exact JetAt.zero.congr (early_load hθ hc hR hp hw ht)

variable [FlashAPI] [AlignAPI] [SupportAPI] [LiftAPI] [RowAPI] [FlowAPI] [TorBoxAPI]

lemma fault_bill {e : Hy Book} (he : e ≲g[b, Weight θ] r) :
    JetAt b (θ.B + 1 + 1) (pay θ t o p (smooth θ) r) (fault hθ t cut o p e) w := by
  by_cases ht : Late (o - t)
  · obtain ⟨a, g, m⟩ := he
    have s : e ≲g[base, Weight θ] a := ⟨_, g, .rfl⟩
    have j := audit hθ hc hR hp ht (weight_thin hθ s) hw
    refine ((j.of_le (.of_forall (show θ.B + 1 + 1 ≤ seek θ by unfold seek; omega))).mono_budget b.base_le).mono ?_
    refine .trans (.of_ev_eq (.of_forall ?_)) (.mul (late_pay hθ ht le_rfl) (.mul .rfl m))
    intro; rw [mul_comm, mul_assoc]; rfl
  · apply JetAt.zero.congr
    exact (early_load hθ hc hR hp hw ht).mono fun ez => ez.mono fun v hv => by rw [fault, hv, Pi.zero_apply, map_zero]
end

end
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reduce a box estimate linear in a book to estimates with the
book held constant. -/
lemma fix_book {f : HC (Book → E)} (hd : b.PowClosed B.dim)
    (hl : Ev (B.At (IsLinearMap ℝ f))) {e : HC Book} (he : e ≲g[b, (Weight θ).box B] r)
    {A : Hy ℝ} (h : ∀ z : Hy Book, z ≲g[b, Weight θ] r → Sq b B (f z) A) :
    Sq b B (f e) A := by
  classical
  let L : HC (Book →ₗ[ℝ] E) := if h : IsLinearMap ℝ f then h.mk' _ else 0
  have eq (x : HC Book) : Ev (B.At (L x = f x)) := hl.mono (fun h _ hv => by simp only [L, dite_eq_left (h hv)]; rfl)
  exact (apply_box hd weightV validN L he (fun z hz =>
    (h z hz).box_congr ((eq z).mono fun h _ hv => (h hv).symm))).box_congr (eq e)

end

namespace Studio

variable {hθ} [Engine] (s : Studio hθ b B t cut P R u r)
include s

lemma good : Ev (B.At (u.a.Fine)) := by
  obtain ⟨_, _, h, m⟩ := s.compact
  exact m.mono fun g _ hv => h _ (g hv)

lemma crop {D : Hy Box} (hd : Ev (B.Block D)) : Studio hθ b D t cut P R (B.crop u) r where
  cut_pos := s.cut_pos
  radius := s.radius
  fit := crop_at s.fit
  compact := by obtain ⟨H, hk, h, g⟩ := s.compact; exact ⟨H, hk, h, crop_at g⟩
  eyes := s.eyes.box_crop validN hd
  dir := s.dir.box_crop validN hd
  lhs := s.lhs.box_crop weightV hd
  rhs := s.rhs.box_crop weightV hd

section
variable {x : HC (V 3)} {n : ℕ} (hd : Ev (B.dim ≤ n))
 (hx : Swing b B x) (hc : Ev (B.At (x ∈ Core)))
include hd hx hc

lemma scan {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (Scan θ → E)} {A : Hy ℝ}
    (h : ∀ v : Hy (Scan θ), SumView v → JetAt b n A f v) :
    Sq b B (f (u.w x)) A := by
  have pow : b.PowClosed B.dim := (Budget.PowClosed.const _).of_le hd
  refine gbound_box_of_N (cube_of_jet_near ?_ (.const n) hd (hx.prod (s.eyes.swing pow)))
  intro a ha v hv
  apply h
  obtain ⟨H, hk, g, m⟩ := s.compact
  obtain ⟨y, ny⟩ := exists_near_of_norm_le (x := vertex a x) (C := 0.6)
     ((hc.and ha).mono fun ⟨h, e⟩ => (show ‖_‖ < _ from h.vertex e).le)
  obtain ⟨z, hz, nz⟩ := hk.exists_near (x := (vertex a u).a)
    ((m.and ha).mono fun ⟨h, e⟩ => h.vertex e)
  exact ⟨(y, z), g _ hz, beside (ny.prodMk nz) hv.strict.little⟩

end

lemma apply_dir {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : HC (Scan θ →L[ℝ] E)} {q : ℝ}
    (h : Sq b B f (pay θ t o p q 1)) (hd : b.PowClosed B.dim) :
    Sq b B (f u.d) (pay θ t o p q r) := by
  have q : Sq b B u.d r := Sq.zero.prod s.dir
  refine gbound_box_of_N (.trans
     (.of_le (.of_forall (Box.N_nonneg ..)) (.of_forall (B.N_clm_apply_le ..)))
     (((h.box_N hd).mul (q.box_N hd)).trans (.of_ev_eq (.of_forall ?_))))
  intro; unfold pay bill; rw [mul_one, mul_assoc]

variable [TorBoxAPI]

lemma lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : Ev (B.dim ≤ θ.B))
    (f : Hy (Cell θ → V 3 → E)) (hp : Ev (B.At (TPer (f u)))) {k : ℕ} {A : Hy ℝ}
    (test : ∀ {D : Hy Box} {v : HC (Cell θ)}, Studio hθ b D t cut P R v r →
      Ev (D.dim ≤ θ.B + (k + 1)) → ∀ {x : HC (V 3)}, Swing b D x → Ev (D.At (x ∈ Core)) → Sq b D (f v x) A) :
    Rough b B k (f u) A := by
  refine rough_cube (validN.flatten_iff.mpr (fun C he hw x hx hc => ?_)) hp
  have hx := (Swing.affine (b := b) ((Budget.PowClosed.const _).of_le hw) hx).crop (he.mono Box.block_merge_right)
  refine test (s.crop left) ?_ hx (crop_at hc)
  filter_upwards [he, hd, hw] with _ he hd hw
  rw [Box.dim_merge he]; exact Nat.add_le_add hd hw

variable [LocatorAPI] [TransportAPI]

variable (hd : Ev (B.dim ≤ θ.B)) (hp : Ev (Page.In R p)) {k : ℕ} (hk : k ≤ 3 * θ.S)
include hd hp
include hk in
lemma crude_y :
    Rough b B k (u.y (Pi.single j p)) (pay θ t (j * P) p (rough θ k) 1) := by
  refine s.lift hd (fun v => v.y (Pi.single j p)) (s.fit.mono fun h _ ha => (h ha).py _) ?_
  intro D v d he x hx hc
  refine (d.scan he hx hc (fun w hw =>
     (load_bill hθ d.cut_pos d.radius hp hw hk).of_le (.of_forall (Nat.le_succ _)))).box_congr ?_
  filter_upwards [d.fit, hp, hc] with _ h hp hc _ ha
  exact ((h ha).place hp (hc ha) j).1.symm

include hk in
lemma crude_z :
    Rough b B k (u.z (Pi.single j p)) (pay θ t (j * P) p (rough θ k) r) := by
  refine s.lift hd (fun v => v.z (Pi.single j p)) (s.fit.mono fun h _ ha => (h ha).pz _) ?_
  intro D v d he x hx hc
  refine (d.apply_dir (d.scan he hx hc (fun w hw =>
     (load_bill hθ d.cut_pos d.radius hp hw hk).fderiv)) ((Budget.PowClosed.const _).of_le he)).box_congr ?_
  filter_upwards [d.fit, hp, hc] with _ h hp hc _ ha
  exact ((h ha).place hp (hc ha) j).2.1.symm

variable [FlashAPI] [AlignAPI] [SupportAPI] [LiftAPI] [RowAPI] [FlowAPI]

lemma actual :
    Rough b B 0 (u.response .actual (Pi.single j p)) (pay θ t (j * P) p (smooth θ) r) := by
  rw [← Nat.cast_zero]
  refine s.lift hd (fun v => v.response .actual (Pi.single j p)) ?_ ?_
  · filter_upwards [s.fit, s.lhs.mem, s.rhs.mem] with _ h hl hm _ ha
    rcases hl with ⟨_, hl⟩; rcases hm with ⟨_, hm⟩
    have a := TorBall.per (Gauge.box_at hl ha).2
    have b := TorBall.per (Gauge.box_at hm ha).2
    intro x z
    simp only [Cell.response, LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply,
     WaveChoice.resid_actual, a x z, b x z, (h ha).py _ x z, (h ha).pz _ x z]
  intro D v d he x hx hc
  let F : Hy (Book → Scan θ → Ten ℝ) := fault hθ t cut (j * P) p
  have pow : b.PowClosed D.dim := (Budget.PowClosed.const _).of_le he
  have val : Sq b D (F v.m (v.w x)) (pay θ t (j * P) p (smooth θ) r) :=
    fix_book (f := fun m => F m (v.w x)) pow (.of_forall (fun _ => fault_ext ..)) d.rhs fun _ hl =>
     d.scan he hx hc fun w hw => (fault_bill hθ d.cut_pos d.radius hp hw hl).of_le (.of_forall (Nat.le_succ _))
  have fd : Sq b D (fderiv ℝ (F v.l) (v.w x)) (pay θ t (j * P) p (smooth θ) 1) :=
    fix_book (f := fun l => fderiv ℝ (F l) (v.w x)) pow
      (d.good.mono fun h _ ha => fault_fd_ext hθ _ _ _ _ (h ha)) d.lhs fun _ hl =>
     d.scan he hx hc fun w hw => (fault_bill hθ d.cut_pos d.radius hp hw hl).fderiv
  refine ((d.apply_dir fd pow).add val).box_congr ?_
  filter_upwards [d.fit, hp, hc] with _ h hp hc _ ha
  exact ((h ha).place hp (hc ha) j).2.2.symm
end Studio

/-! ## Trading spatial regularity for gain -/

open SmoothBranching.Micro.WaveChoice Branching.Micro.WaveChoice SmoothBranching.Micro.ParaCfg
variable {e f : Hy (ParaCfg 3)}

section
variable {A D : Hy ℝ} {l : HC Book} {z : HC (V 3 → J)} {s q : ℝ}
 (hl : l ≲g[b, (Weight θ).box B] A)
 (hz : Rough b B s z D)
 (hd : b.PowClosed B.dim)
include hl hz hd

lemma payActual [TorBoxAPI] (hp : SobProd 3 (buffer θ) s s) :
    Rough b B s (WaveChoice.actual.resid l.2 z) (A * D) := by
  obtain ⟨_, hk⟩ := (validN.box_prod_iff (torGauge_evValid _)).mp hl
  refine (hk.box_tor_bilin hz (LC.residL _ _) hp hd).congr (.of_forall ?_)
  intro; funext _ x; exact (resid_actual l.2 z x).symm

variable [WaveRegAPI]
 (he : SmallCfg b e) (hf : SmallCfg b f)
 (hs : 5 ≤ s)
include he hf hs
lemma payDiff (hp : ParaGain 3 (buffer θ) s q 0) :
    Rough b B q ((para e f).resid l.2 z - WaveChoice.actual.resid l.2 z) (A * D) := by
  obtain ⟨_, hk⟩ := (validN.box_prod_iff (torGauge_evValid _)).mp hl
  refine (hk.box_sub_map₂ hz (torGauge_evValid _) (torGauge_evValid _) (torGauge_evValid _) hd
    WaveChoice.actual.physAccel (para e f).physAccel ?_).congr (.of_forall ?_)
  · obtain ⟨a, ha⟩ := he.1
    obtain ⟨c, hc⟩ := hf.1
    obtain ⟨C, _, n, h⟩ := bd_physAccel_diff (I := SymIx) (K := ℝ) a c hp
    rintro _ _ ⟨_, hx, u⟩ ⟨_, hy, v⟩
    exact ⟨_, filter_all _ => h ¡ha ¡hc ¡hx ¡hy ⟨_, TorBall.wmono ¡hy (sob_mono hs)⟩,
      (((Budget.Bound.const C).mul_left (he.add_pow hf n)).mul_left u).mul v⟩
  · intro; funext _ x; simp only [Pi.sub_apply, resid_apply, sub_sub_sub_cancel_left]

lemma payPara
    (ht : Ev (B.At (∀ x, (l.2 x).a 0 0 = -l.1)))
    (h6 : 6 ≤ (buffer θ : ℝ)) :
    Rough b B s ((para e f).resid l.2 z) (A * D) := by
  obtain ⟨hw, hk⟩ := (validN.box_prod_iff (torGauge_evValid _)).mp hl
  have a : Rough b B s ((para e f).physAccel l.2 z) (A * D) := by
    refine (hk.box_tor_of_le h6).box_map₂ hz (torGauge_evValid _) (torGauge_evValid _)
      (torGauge_evValid _) hd (para e f).physAccel ?_
    obtain ⟨a, ha⟩ := he.1
    obtain ⟨c, hc⟩ := hf.1
    obtain ⟨C, _, n, h⟩ := bd_physAccel_para (I := SymIx) (K := ℝ) a c s
    rintro _ _ ⟨_, hx, u⟩ ⟨_, hy, v⟩
    exact ⟨_, filter_all _ => h ¡ha ¡hc ¡hx ¡hy ⟨_, TorBall.wmono ¡hy (sob_mono hs)⟩,
      (((Budget.Bound.const C).mul_left (he.add_pow hf n)).mul_left u).mul v⟩
  let L : J →ₗ[ℝ] Ten ℝ := {toFun := fun j => j.2 0 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
  have c : Rough b B s (l.1 • fun x => (z x).2 0 0) (A * D) :=
    (torGauge_evValid _).box_smul_left hd hw (hz.box_tor_clm L.toContinuousLinearMap)
  refine (roughV.sub c a).box_congr ?_
  filter_upwards [ht] with _ ht _ hv
  funext x
  rw [resid_apply, ht hv, neg_smul, neg_neg]
  rfl

end

lemma bill_abs (θ : Turf) (T q A : ℝ) : |bill θ T q A| = fee θ |T| q * |A| :=
  by unfold bill; rw [abs_mul, abs_of_pos (fee_pos ..)]

lemma bill_mono (θ : Turf) (T : ℝ) {q q' : ℝ} (h : q' ≤ q) (A : ℝ) :
    |bill θ T q A| ≤ |bill θ T q' A| := by
  rw [bill_abs, bill_abs]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold fee
  gcongr

lemma bill_half (θ : Turf) (T q v A : ℝ) :
    |bill θ T q A| ^ (1 - (1 / 2 : ℝ)) * |bill θ T v A| ^ (1 / 2 : ℝ) =
    |bill θ T ((q + v) / 2) A| := by
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← Real.sqrt_eq_rpow]
  apply (Real.sqrt_eq_iff_eq_sq (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)).mpr
  rw [bill_abs, bill_abs, bill_abs, mul_mul_mul_comm, mul_pow, ← fee_add, sq, sq, ← fee_add, add_halves]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {A T : Hy ℝ} {u : HC (V 3 → E)} {g i s k q v : ℝ}

lemma half_rough
    (x : Rough b B s u (bill θ T q A)) (y : Rough b B k u (bill θ T v A))
    (hi : i ≤ (1 - 1 / 2) * s + 1 / 2 * k) (hg : g ≤ (q + v) / 2) :
    Rough b B i u (bill θ T g A) := by
  refine ((x.box_tor_interp y (show 1 / 2 ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)).box_tor_of_le hi).trans
    (.of_abs_le (.of_forall ?_))
  intro; rw [bill_half, abs_abs]; exact bill_mono θ _ hg _

end

lemma combine {z y : HC (V 3 → Ten ℝ)} {k q : ℝ}
    (hz : Rough b B k z (1 * pay θ t o p q r))
    (hy : Rough b B k y (r * pay θ t o p q 1)) :
    Rough b B k (z + y) (pay θ t o p q r) := by
  simp only [one_mul] at hz
  refine roughV.add hz (hy.trans (.of_ev_eq (.of_forall ?_)))
  intro; unfold pay bill; rw [mul_one, mul_comm, mul_assoc]

/-- Intermediate and extrapolating spatial orders. -/
def mid (θ : Turf) := 100000000 * θ.B
def top (θ : Turf) := 2 * θ.S - 50000000 * θ.B
/-- Final summable surplus (before paying tape growth). -/
def bonus (θ : Turf) : ℝ := 1000000 * θ.B

namespace Studio

variable {hθ} [Engine] [LocatorAPI] [TransportAPI] [TorBoxAPI]
 (s : Studio hθ b B t cut P R u r)
 (hd : Ev (B.dim ≤ θ.B)) (hp : Ev (Page.In R p)) (j : Hy ℤ)
include s hd hp

lemma actual_high :
    Rough b B (↑(2 * mid θ : ℕ)) (u.response .actual (Pi.single j p))
      (pay θ t (j * P) p (rough θ (2 * mid θ)) r) := by
  have d : b.PowClosed B.dim := (Budget.PowClosed.const _).of_le hd
  have hk : 2 * mid θ ≤ 3 * θ.S := by unfold mid; upar at hθ.tower
  have hs : SobProd 3 (buffer θ) (↑(2 * mid θ : ℕ)) (↑(2 * mid θ : ℕ)) := by
    unfold mid buffer N; apply SobProd.self_right <;> upar at hθ.tower
  exact combine (payActual s.lhs (s.crude_z hd hp hk) d hs)
    (payActual s.rhs (s.crude_y hd hp hk) d hs)

variable [WaveRegAPI] (he : SmallCfg b e) (hf : SmallCfg b f)
include he hf

lemma diff_mid :
    Rough b B (mid θ)
      (u.response (para e f) (Pi.single j p) - u.response .actual (Pi.single j p))
      (pay θ t (j * P) p (rough θ 6) r) := by
  have d : b.PowClosed B.dim := (Budget.PowClosed.const _).of_le hd
  have hk : 6 ≤ 3 * θ.S := by upar at hθ.tower
  have hh : (5 : ℝ) ≤ ↑(6 : ℕ) := by norm_num
  have hs : ParaGain 3 (buffer θ) (↑(6 : ℕ)) (mid θ) 0 := by
    unfold buffer N mid; constructor <;> upar at hθ.tower
  refine (combine (payDiff s.lhs (s.crude_z (j := j) hd hp hk) d he hf hh hs)
    (payDiff s.rhs (s.crude_y hd hp hk) d he hf hh hs)).congr (.of_forall ?_)
  intro; funext; exact sub_add_sub_comm ..

lemma para_high :
    Rough b B (top θ) (u.response (para e f) (Pi.single j p))
      (pay θ t (j * P) p (rough θ (top θ)) r) := by
  have d : b.PowClosed B.dim := (Budget.PowClosed.const _).of_le hd
  have hk : top θ ≤ 3 * θ.S := by unfold top; omega
  have hh : (5 : ℝ) ≤ top θ := by unfold top; upar at hθ.tower
  have hs : (6 : ℝ) ≤ buffer θ := by unfold buffer N; upar at hθ.tower
  exact combine (payPara s.lhs (s.crude_z hd hp hk) d he hf hh (s.fit.mono fun h _ ha => (h ha).tt_l) hs)
    (payPara s.rhs (s.crude_y hd hp hk) d he hf hh (s.fit.mono fun h _ ha => (h ha).tt_m) hs)

variable [FlashAPI] [AlignAPI] [SupportAPI] [LiftAPI] [RowAPI] [FlowAPI]

/-- First interpolation, then pass to paraproduct at the intermediate order. -/
lemma para_mid :
    Rough b B (mid θ) (u.response (para e f) (Pi.single j p))
      (pay θ t (j * P) p (rough θ 6) r) := by
  refine (roughV.add (s.diff_mid hd hp j he hf)
     (half_rough (s.actual hd hp) (s.actual_high hd hp j) ?_ ?_)).congr
    (.of_forall (by intro; funext; exact sub_add_cancel ..))
  · push_cast; exact le_of_eq (by ring)
  · unfold rough smooth mid extra burst N; upar at hθ.tower

/-- Single-page smoothing estimate in terms of the page's own fee. -/
lemma redeem :
    Rough b B (reward θ) (u.response (para e f) (Pi.single j p))
      (pay θ t (j * P) p (bonus θ) r) := by
  refine half_rough (s.para_mid hd hp j he hf) (s.para_high hd hp j he hf) ?_ ?_
  · unfold reward mid top; upar at hθ.tower
  · unfold rough top bonus; upar at hθ.tower

end Studio

/-! ## Summation -/

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
 [ContinuousConstSMul ℝ E]
 {I : Type} {l : Filter I}

lemma coeff_limit {B : Box} {x : Cu E} {y : I → Cu E}
    (h : B.At (Tendsto (fun i => y i) l (𝓝 x)))
    {F : Face} (hf : F.In B.axes) :
    Tendsto (fun i => B.coeff F.axes (F.pull (y i))) l (𝓝 (B.coeff F.axes (F.pull x))) := by
  let z : Cu (Option I → E) := fun i => Option.elim i x (fun j => y j)
  have g := hf.coeff_closure (x := z) (fun g => Tendsto (fun i => g (some i)) l (𝓝 (g none)))
    (fun _ _ hu hv => hu.sub hv)
    (fun c _ hu => hu.const_smul c)
    h
  simp only [Box.coeff, Pi.smul_apply, cdif_apply] at g
  exact g

end

open Branching.Ground (RegAPI)
open Ground.RegAPI (WS_closed)
open SmoothBranching.Ground (WS WS_zero_iff WS_apply)

lemma limit_one [RegAPI] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {I : Type} {l : Filter I} [l.NeBot]
    {x : V 3 → E} {y : I → V 3 → E} {s a : ℝ}
    (hs : 2 ≤ s)
    (h : Tendsto y l (𝓝 x))
    (g : ∀ i, Sob s (y i) a) :
    Sob s x a := by
  have c : Tendsto (fun i _ => y i) l (𝓝 (fun _ : ℝ => x)) := tendsto_pi_nhds.mpr (fun _ => h)
  have k : WS s 0 univ (fun _ => x) a := (WS_closed hs 0 univ a).mem_of_tendsto c
    (.of_forall fun i => WS_zero_iff.mpr ⟨TorBall.nonneg (g i), fun _ _ => g i⟩)
  exact WS_apply k (mem_univ 0)

lemma limit_sob [RegAPI] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {I : Type} {l : Filter I} [l.NeBot]
    {B : Box} {x : Cu (V 3 → E)} {y : I → Cu (V 3 → E)} {s a : ℝ}
    (hs : 2 ≤ s)
    (h : B.At (Tendsto (fun i => y i) l (𝓝 x)))
    (g : ∀ i, (Sob s).box B (y i) a) :
    (Sob s).box B x a := by
  intro F hf
  exact limit_one hs (coeff_limit (y := y) h hf) (fun i => g i F hf)

def cutback (p : Tape) (I : Finset ℤ) : Tape := ∑j ∈ I, Pi.single j (p j)

/-- Pointwise density of clipped tapes suffices in view of Sobolev
bounds on clipped responses. -/
def Endures (u : Cell θ) (p : Tape) : Prop :=
  Tendsto (fun I => u.y (cutback p I)) atTop (𝓝 (u.y p)) ∧
  Tendsto (fun I => u.z (cutback p I)) atTop (𝓝 (u.z p))

lemma tends_resid [WaveRegAPI] {I : Type} {q : Filter I}
    {j : I → V 3 → J} {a : V 3 → J} {l : Slice} {r s : ℝ}
    (h : Tendsto j q (𝓝 a)) (g : ∀ i, Sob 6 (j i) r) (b : Sob 7 l s) (e : WaveChoice 3) :
    Tendsto (fun i => e.resid l (j i)) q (𝓝 (e.resid l a)) := by
  have v := e.tendsto_physAccel (.of_forall (fun _ => b)) (.of_forall g) tendsto_const_nhds h
  refine tendsto_pi_nhds.mpr fun x => ?_
  simp only [resid_apply]
  have m : Tendsto (fun i => (j i x).2) q (𝓝 (a x).2) := (continuous_snd.tendsto _).comp (tendsto_pi_nhds.mp h x)
  have u := tendsto_pi_nhds.mp m 0
  have p := tendsto_pi_nhds.mp u 0
  exact (p.const_smul ((l x).a 0 0)).neg.sub (tendsto_pi_nhds.mp v x)

variable {η : ℝ}

include hθ in
lemma deck_pay (hm : ParaReach θ η)
    {p : Tape} {M : ℝ} (hp : Cusp.tape θ P η R p M) (t r : ℝ) (j : ℤ) :
    |pay θ t (j * P) (p j) (bonus θ) r| ≤
       deck θ P t j * (Real.exp (η * |t|) * (M * |r|)) := by
  have hv : 0 ≤ M := (tape_valid ..).nonneg hp
  have ha : η * |j * P| ≤ η * (|j * P - t| + |t|) :=
    mul_le_mul_of_nonneg_left (by simpa using abs_sub_le (j * P) t 0) hm.nonneg
  have hc : -(bonus θ) * (|j * P - t| / θ.S) + η * |j * P| ≤ -(θ.S : ℝ)⁻¹ * |j * P - t| + η * |t| := by
    have g : η ≤ (bonus θ) / θ.S - (θ.S : ℝ)⁻¹ := hm.small.trans (by unfold bonus; upar at hθ.tower)
    have h := mul_le_mul_of_nonneg_right g (abs_nonneg (j * P - t))
    rw [div_eq_mul_inv] at h ⊢
    linarith only [ha, h]
  unfold pay
  rw [bill_abs, abs_mul, abs_of_nonneg (show 0 ≤ font θ (p j) from Weyl.size_nonneg ..)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hp j).2 (abs_nonneg _)) (fee_pos ..).le).trans ?_
  unfold fee deck
  rw [mul_comm M, mul_assoc _ M, ← mul_assoc, ← Real.exp_add, ← mul_assoc (Real.exp (_ * |j * P - t|)), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hc) (mul_nonneg hv (abs_nonneg _))

variable {p0 : Hy Tape} {A : Hy ℝ}

include hθ in
lemma accumulate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : HC (Tape →ₗ[ℝ] (V 3 → E))} {s q : ℝ}
    (hP : 0 < P) (hm : ParaReach θ η)
    (ht : Real.exp (η * |t|) ≲[b] 1)
    (hp : p0 ≲g[b, Cusp.tape θ P η R] A)
    (hq : bonus θ ≤ q)
    (h : ∀ j : Hy ℤ, ∀ x : Hy Page, Ev (Page.In R x) →
       Rough b B s (L (Pi.single j x)) (pay θ t (j * P) x q r)) :
    ∃ z : Hy ℝ, z ≲[b] A * r ∧ Ev (∀ I, (Sob s).box B (L (cutback p0 I)) z) := by
  obtain ⟨M, hp, ha⟩ := hp
  obtain ⟨C, bc, hc, g⟩ := roughV.uniform (R := b.Bound) (fun _ : ℤ => True)
    (fun j => fun [_i : CIdx] => L (Pi.single j (p0 j))) (fun j => pay θ t (j * P) (p0 j) q r)
    (fun j _ => h j (p0 j) (hp.mono fun h => (h j).1))
  obtain ⟨d, bd⟩ := deck_cap hθ hP
  refine ⟨C * (d * (Real.exp (η * |t|) * (M * |r|))),
    bc.mul_left ((Budget.Bound.const _).mul_left (ht.mul_left (ha.mul (b.of_bound (abs_same _).1)))), ?_⟩
  filter_upwards [hp, hc, g] with _ hp hc g
  intro I
  have m : 0 ≤ M := (tape_valid ..).nonneg hp
  let U := Real.exp (η * |t|) * (M * |r|)
  let f (j : ℤ) : Cu (V 3 → E) := L (Pi.single j (p0 j))
  have eq : (fun [_i : CIdx] => L (cutback p0 I)) = (@Finset.sum _ _ _ I f) := by
     funext v
     rw [cutback, map_sum, Finset.sum_apply]
  rw [eq]
  have v : ((Sob (E := E) s).box B).Valid := (torGauge_valid _).box _
  have x (j : ℤ) : (Sob s).box B (f j) (C * (deck θ P t j * U)) :=
    v.mono (g j trivial) (mul_le_mul_of_nonneg_left
       ((bill_mono θ _ hq _).trans (deck_pay hθ hm hp t r j)) hc.le)
  refine v.mono (v.sum (t := I) (f := f) (fun j _ => x j)) ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left
     (mul_le_mul_of_nonneg_right
      (((bd t).1.sum_le_tsum _ (fun _ _ => (deck_pos ..).le)).trans (bd t).2)
      (by unfold U; positivity)) hc.le

namespace Studio

variable {hθ} [Engine] [TorBoxAPI] [RegAPI] [WaveRegAPI] [LocatorAPI] [TransportAPI]
 [AlignAPI] [SupportAPI] [RowAPI] [LiftAPI] [FlashAPI] [FlowAPI]
 (s : Studio hθ b B t cut P R u r) (hd : Ev (B.dim ≤ θ.B))
 (he : SmallCfg b e) (hf : SmallCfg b f)
 (hP : 0 < P) (hm : ParaReach θ η)
 (ht : Real.exp (η * |t|) ≲[b] 1)
 (hc : Ev (B.At (∀ p, (Cusp.tape θ P η R).mem p → Endures u p)))
include s hd he hf hP hm ht hc

lemma settle_fixed (hp : p0 ≲g[b, Cusp.tape θ P η R] A) :
    Rough b B (reward θ) (u.response (para e f) p0) (A * r) := by
  obtain ⟨w, g, a⟩ := accumulate hθ hP hm ht hp le_rfl (fun j x hx => s.redeem hd hx j he hf)
  have hq : bonus θ ≤ rough θ 6 := by unfold bonus rough; upar at hθ.tower
  have hs : 6 ≤ 3 * θ.S := by upar at hθ.tower
  obtain ⟨y, _, c⟩ := accumulate hθ hP hm ht hp hq (fun j x hx => s.crude_y hd hx hs)
  obtain ⟨z, _, d⟩ := accumulate hθ hP hm ht hp hq (fun j x hx => s.crude_z hd hx hs)
  refine ⟨w, ?_, g⟩
  filter_upwards [a, c, d, s.lhs.mem, s.rhs.mem, hc, hp.mem] with _ a c d hl hm hc hp
  refine limit_sob (l := atTop) (by unfold reward; upar at hθ.tower) ?_ a
  intro _ hv
  obtain ⟨g, k⟩ := hc hv p0 hp
  obtain ⟨_, hl⟩ := hl; obtain ⟨_, hm⟩ := hm
  have h : (7 : ℝ) ≤ buffer θ := by unfold buffer N; upar at hθ.tower
  norm_num only [Nat.cast_ofNat] at c d
  exact (tends_resid k (fun I => Gauge.box_at (d I) hv)
    (TorBall.wmono (Gauge.box_at hl hv).2 (sob_mono h)) (para e f)).add
    (tends_resid g (fun I => Gauge.box_at (c I) hv) (TorBall.wmono (Gauge.box_at hm hv).2 (sob_mono h)) (para e f))

lemma settle {p : HC Tape} (hp : p ≲g[b, (Cusp.tape θ P η R).box B] A) :
    Rough b B (reward θ) (u.response (para e f) p) (A * r) :=
  apply_box ((Budget.PowClosed.const _).of_le hd) Soundcheck.tapeV (torGauge_evValid _) (u.response (para e f)) hp
    (fun _ => s.settle_fixed hd he hf hP hm ht hc)

end Studio

end

section
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame Branching.EAlg SmoothBranching.EAlg Set Filter Branching.WJ SmoothBranching.WJ Branching.Ultra SmoothBranching.Ultra GaugeRead Branching.Micro SmoothBranching.Micro
open SmoothBranching.Gauge (ofNorm)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Fast
sb_fix_matrix

open scoped SmoothBranching.Weyl.Fast Quick
open SmoothBranching.Ultra.Budget (base)
variable {θ : Turf} (hθ : θ.Valid)

open SmoothBranching.Ground (Span WS)
open SmoothBranching.Micro.WaveChoice Branching.Micro.WaveChoice
variable [Engine]
section
variable {T : Set ℝ} {t cut P R : ℝ} {i v : Input θ} {l m : Coeff}

/-! ### Actual cells

Construct a pair of cells. `first` has both books set by the actual
operator (time-time coefficient -1), and direction and variation set
to zero. Its response is the wave operation. `second` involves the
tangent; varying the tape too costs the response of a `first` on
the tape variation.
-/

open Classical in
def jets (t : ℝ) (u : Tape →ₗ[ℝ] Ground (Ten ℝ)) : Prog :=
  let f p := (u p).j2 t
  if h : IsLinearMap ℝ f then h.mk' _ else 0

omit [Engine] in
lemma jets_eq {u : Tape →ₗ[ℝ] Ground (Ten ℝ)} (hu : ∀ p, (u p).Class 2 T) (ht : t ∈ T) (p) :
    jets t u p = (u p).j2 t := by
  classical
  have hf : IsLinearMap ℝ (fun p => (u p).j2 t) :=
    ⟨fun x y => by rw [map_add]; exact (hu x).j2_add (hu y) ht,
     fun c x => by rw [map_smul, Ground.j2_smul]; rfl⟩
  unfold jets; dsimp only; rw [dite_eq_left hf]; rfl

def Y (t cut P : ℝ) (i : Input θ) := jets t (i.play cut P)
def Z (t cut P : ℝ) (i v : Input θ) := jets t (i.dplay₁ cut P v)
def first (t cut P : ℝ) (i : Input θ) (l : Coeff) : Cell θ :=
  ⟨study i t, 0, (1, l t), (1, l t), Y t cut P i, 0⟩
def second (t cut P : ℝ) (i v : Input θ) (l m : Coeff) : Cell θ :=
  ⟨study i t, dstudy i v t, (1, l t), (0, m t), Y t cut P i, Z t cut P i v⟩

omit [Engine] in
lemma track (t) (u : Ground (Ten ℝ)) : u.j2 t = scanJet t u := by
  funext x; rw [scanJet, ← Ground.uncurry_j2, Ground.uncurry_tx]

structure Seat (T : Set ℝ) (t cut P : ℝ) (i : Input θ) (l : Coeff) : Prop where
  valid : θ.Valid
  span : Span T
  mem : t ∈ T
  period : 0 < P
  motion : i.Motion T
  well : i.Well cut T
  agree : i.Match T l
  cd : ContDiff ℝ (depth θ) (l t)

structure Plus (T : Set ℝ) (t : ℝ) (i v : Input θ) (m : Coeff) : Prop where
  motion : i.DMotion v T
  agree : i.DMatch v T m
  cd : ContDiff ℝ (depth θ) (m t)

lemma voice (i v : Input θ) (cut P p) : i.dplay₁ cut P v p = i.dplay v cut P p 0 := by simp [Input.dplay]

namespace Seat

variable (s : Seat T t cut P i l) (d : Plus T t i v m)
include s

lemma view : (i.view t).Well cut := s.well.view s.mem

lemma germ : l t =ᶠ[𝓝 (site (study i t))] slice t i.lc := by
  rw [← show sp (i.tip t) = site (study i t) from sp_tx ..]; exact s.agree.germ t s.mem

include d in
lemma dgerm : m t =ᶠ[𝓝 (site (study i t))] slice t (i.dlc v) := by
  rw [← show sp (i.tip t) = site (study i t) from sp_tx ..]; exact d.agree.germ t s.mem

variable [EmitAPI]

lemma field (p) : (i.play cut P p).Class 2 T :=
  (EmitAPI.class_play s.valid s.period ((plays_three s.valid P p).mono (by decide)) s.well
     (s.motion.reg.of_le (by unfold buffer N; upar at s.valid.tower)).u s.motion.qclass).1

include d in
lemma dfield (p) : (i.dplay₁ cut P v p).Class 2 T := by
  rw [voice]
  exact (EmitAPI.class_dplay s.valid s.period (plays_three s.valid P p)
    ((plays_three s.valid P 0).mono (by decide)) s.well
    (s.motion.reg.of_le (by unfold buffer N; upar at s.valid.tower)).u s.motion.qclass
    (d.motion.reg.of_le (by unfold buffer N; upar at s.valid.tower)).u d.motion.qclass).1

lemma scan (p) : Y t cut P i p = scanJet t (i.play cut P p) := (jets_eq s.field s.mem p).trans (track ..)

include d in
lemma dscan (p) : Z t cut P i v p = scanJet t (i.dplay v cut P p 0) :=
  (jets_eq (s.dfield d) s.mem p).trans (by rw [voice, track])

lemma period_y (p) : TPer (Y t cut P i p) :=
  s.scan p ▸ (periodically s.valid s.motion s.mem s.period s.view i p 0).1

lemma value (q p) : (first t cut P i l).response q p = q.op l (i.play cut P p) t := by
  simp only [first, Cell.response, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    map_zero, zero_add, op_apply, Y, jets_eq s.field s.mem]

include d in
lemma both (q p dp) :
    (second t cut P i v l m).response q p + (first t cut P i l).response q dp =
    q.op m (i.play cut P p) t + q.op l (i.dplay v cut P p dp) t := by
  rw [s.value]
  simp only [second, Cell.response, LinearMap.add_apply, LinearMap.comp_apply, Y, Z,
    jets_eq s.field s.mem, jets_eq (s.dfield d) s.mem, op_apply, Input.dplay,
    (s.dfield d p).j2_add (s.field dp) s.mem, Pi.add_apply, map_add]
  rw [add_assoc, add_left_comm]

variable [LocatorAPI] [FlashAPI]

lemma starts (hR : 0 < R) : Fit s.valid t cut P R (first t cut P i l) where
  tt_l := s.agree.tt t s.mem
  tt_m := s.agree.tt t s.mem
  py := s.period_y
  pz := fun _ _ _ => rfl
  place := by
    intro p x hp hx j
    have g : scanJet t (i.play cut P (Pi.single j p)) x = _ :=
      (single_jets s.valid s.span s.motion s.mem s.view s.period hR hp j hx).1
    dsimp only
    rw [s.value, op_apply, resid_actual, track, g]
    simp only [first, Cell.w, Cell.d, LinearMap.zero_apply, Prod.mk_zero_zero, map_zero,
      zero_add, Pi.zero_apply, s.scan, g]
    rw [fault_eq s.valid s.motion s.mem s.cd s.germ]; exact ⟨trivial, trivial, rfl⟩

include d in
lemma continues (hR : 0 < R) : Fit s.valid t cut P R (second t cut P i v l m) where
  tt_l := s.agree.tt t s.mem
  tt_m := fun x => (d.agree.tt t s.mem x).trans (neg_zero.symm)
  py := s.period_y
  pz := fun p => show TPer (Z t cut P i v p) from s.dscan d p ▸
    (periodically s.valid s.motion s.mem s.period s.view v p 0).2
  place := by
    intro p x hp hx j
    obtain ⟨g, k⟩ := single_jets s.valid s.span s.motion s.mem s.view s.period hR hp j hx
    simp only [second, Cell.w, Cell.d, Cell.response, LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply,
      resid_actual, s.scan, s.dscan d, scanJet, g, k v d.motion]
    exact ⟨trivial, trivial, (dfault_eq s.valid s.motion s.mem s.cd s.germ d.motion d.cd (s.dgerm d) ..).symm⟩
end Seat
end

/-! ### Pointwise approximation of the payloads by cuts -/

variable {T : Set ℝ} {cut P R η : ℝ}

section
omit [Engine]
section
variable {ι E F G : Type} {l : Filter ι}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Jets vanishing in the limit (at a point). -/
structure Decay (l : Filter ι) (k : ℕ) (f : ι → E → F) (x : E) : Prop where
  cd (i) : ContDiffAt ℝ k (f i) x
  tends : Tendsto (fun i => jnorm k (f i) x) l (𝓝 0)

variable {k : ℕ} {f : ι → E → F} {x : E}

lemma Decay.comp {g : G → E} {y : G} (h : Decay l k f (g y)) (d : ContDiffAt ℝ k g y) :
    Decay l k (fun i => f i ∘ g) y :=
  ⟨fun i => (h.cd i).comp _ d, squeeze_zero (fun _ => jnorm_nonneg ..) (fun i => jnorm_comp (h.cd i) d)
     (by simpa using ((h.tends.const_mul (k.factorial : ℝ)).mul_const (max 1 (jnorm k g y) ^ k)))⟩

lemma Decay.down {n} (h : Decay l k f x) (le : n ≤ k) : Decay l n f x :=
  ⟨fun i => (h.cd i).of_le (by exact_mod_cast le),
    squeeze_zero (fun _ => jnorm_nonneg ..) (fun _ => jnorm_mono le) h.tends⟩

lemma Decay.diff (h : Decay l (k + 1) f x) : Decay l k (fun i => fderiv ℝ (f i)) x :=
  ⟨fun i => (h.cd i).fderiv_right le_rfl, squeeze_zero (fun _ => jnorm_nonneg ..) (fun _ => jnorm_fderiv_le) h.tends⟩

lemma Decay.apply {u : ι → E → F →L[ℝ] G} {g : E → F} (h : Decay l k u x) (d : ContDiffAt ℝ k g x) :
    Decay l k (fun i y => u i y (g y)) x :=
  ⟨fun i => (h.cd i).clm_apply d, squeeze_zero (fun _ => jnorm_nonneg ..) (fun i => jnorm_clm_apply (h.cd i) d)
    (by simpa using ((h.tends.const_mul ((2 : ℝ) ^ k)).mul_const (jnorm k g x)))⟩

lemma j2_le {f : V 4 → F} {y} (d : ContDiffAt ℝ (2 : ℕ) f y) : ‖j2 f y‖ ≤ jnorm 2 f y := by
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le (max_le (show ‖f y‖ ≤ jnorm 2 f y from norm_le_jnorm ..)
     ((pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr
     (fun i => norm_pds_le_jnorm (l := [i]) d (by simp))))
    ((pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr fun j => norm_pds_le_jnorm (l := [i, j]) d le_rfl)

lemma Decay.jet {v : ι → V 4 → F} {z} (h : Decay l 2 v z) : Tendsto (fun i => j2 (v i) z) l (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun i => j2_le (h.cd i)) h.tends)
end

def tail (p : Tape) (I : Finset ℤ) : Tape := p - cutback p I

include hθ in
lemma tail_price {p : Tape} (hP : 0 < P) (hm : ParaReach θ η) (hp : (Cusp.tape θ P η R).mem p) :
    ∃ a : Finset ℤ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ I, Cusp.tape θ P 0.001 R (tail p I) (a I) := by
  let d := deck θ P 0
  obtain ⟨M, b⟩ := hp
  have hm0 : 0 ≤ M := (tape_valid ..).nonneg b
  let s (I : Finset ℤ) := ∑' j : {j // j ∉ I}, d j
  refine ⟨fun I => M * s I, by simpa using (tendsto_tsum_compl_atTop_zero d).const_mul M, ?_⟩
  intro I j
  have sn : 0 ≤ s I := tsum_nonneg (fun _ => (deck_pos ..).le)
  by_cases hj : j ∈ I
  · rw [show tail p I j = 0 by simp [tail, cutback, Pi.single_apply, hj]]
    exact (Page.ink_valid ..).mono (Page.ink_valid ..).zero (by positivity)
  rw [show tail p I j = p j by simp [tail, cutback, Pi.single_apply, hj], mul_assoc]
  have hd : d j ≤ s I :=
     ((summable_deck hθ hP 0).subtype (fun j => j ∉ I)).le_tsum ⟨j, hj⟩ (fun _ _ => (deck_pos ..).le)
  refine (Page.ink_valid ..).mono (b j) (mul_le_mul_of_nonneg_left
    (LE.le.trans ?_ (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le)) hm0)
  unfold d deck; rw [sub_zero, ← Real.exp_add, ← add_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hm.small.trans (by upar at hθ.tower)) (abs_nonneg _))

lemma payload_limit (L : Prog) (p : Tape)
    (h : ∀ x, Tendsto (fun I => L (tail p I) x) atTop (𝓝 0)) :
    Tendsto (fun I => L (cutback p I)) atTop (𝓝 (L p)) := by
  have g : Tendsto (fun I => L (tail p I)) atTop (𝓝 0) := tendsto_pi_nhds.mpr h
  simpa only [tail, map_sub, sub_zero, sub_sub_cancel] using tendsto_const_nhds (x := L p) |>.sub g

end
namespace Seat

variable [EmitAPI]
 {i v : Input θ} {l m : Coeff} {t : ℝ} {p : Tape}
 (s : Seat T t cut P i l) (d : Plus T t i v m)
include s

omit [EmitAPI] in
lemma point (x) : (i.sampleZ (tx t x)).2.Well cut := by simpa [Input.sampleZ] using s.view

omit [EmitAPI] in
lemma path (x) : ContDiffAt ℝ (2 : ℕ) i.sampleZ (tx t x) :=
  contDiffAt_id.prodMk (ContDiffAt.comp (f := fun y : V 4 => y 0) (tx t x)
     (show ContDiffAt ℝ (2 : ℕ) i.view _ from by simpa using view_valid s.valid s.motion s.mem) (by fun_prop))

variable (hR : 0 < R) (hm : ParaReach θ η) (hp : (Cusp.tape θ P η R).mem p)
include hR hm hp

lemma decay (x) : Decay atTop 3 (fun I => emit θ cut P (tail p I)) (i.sampleZ (tx t x)) := by
  set z := i.sampleZ (tx t x)
  obtain ⟨a, ha, h⟩ := tail_price s.valid s.period hm hp
  obtain ⟨C, g⟩ := EmitAPI.bound s.valid s.period hR isCompact_singleton (fun w (e : w = z.2) => e ▸ s.point x)
     (show Reach θ 3 0.001 from ⟨by norm_num, le_rfl, by upar at s.valid.tower⟩)
  refine ⟨fun _ => EmitAPI.cd s.valid s.period (plays_three s.valid P _) (s.point x) _, ?_⟩
  exact squeeze_zero (fun _ => jnorm_nonneg ..) (fun I => jnorm_le_iff.mpr (g _ rfl z.1 _ _ (h I)))
    (by simpa using ha.const_mul (C * Real.exp (0.001 * |z.1 0|)))

lemma limit_y :
    Tendsto (fun I => Y t cut P i (cutback p I)) atTop (𝓝 (Y t cut P i p)) := by
  refine payload_limit _ _ fun x =>
    (((s.decay hR hm hp x).down (show 2 ≤ 3 by decide)).comp (s.path x)).jet.congr (fun I => ?_)
  simp only [s.scan, scanJet]
  congr 1
  funext y
  rw [Function.comp_apply, Ground.uncurry_apply, EmitAPI.play, tx_sp]
  rfl

include d in
lemma limit_z :
    Tendsto (fun I => Z t cut P i v (cutback p I)) atTop (𝓝 (Z t cut P i v p)) := by
  apply payload_limit
  intro x
  have g : ContDiffAt ℝ (2 : ℕ) (fun y : V 4 => i.delta v (y 0)) (tx t x) :=
   contDiffAt_const.prodMk (ContDiffAt.comp (f := fun y : V 4 => y 0) (tx t x)
     (show ContDiffAt ℝ (2 : ℕ) (i.dview v) _ from by simpa using dview_valid s.valid s.motion d.motion s.mem)
     (by fun_prop))
  refine ((((s.decay hR hm hp x).diff).comp (s.path x)).apply g).jet.congr (fun I => ?_)
  simp only [s.dscan d, scanJet]
  apply j2_congr
  filter_upwards [(s.path x).snd.continuousAt.eventually (s.point x).eventually] with y hy
  rw [Function.comp_apply, Ground.uncurry_apply, EmitAPI.dplay s.valid s.period _ _ hy,
    tx_sp, map_zero, Pi.zero_apply, add_zero]
  rfl

end Seat

/-! ### Reading off the para estimate -/

open SmoothBranching.Micro.ParaCfg

structure Test (b : Budget) (B : Hy Box) (T : Set ℝ) (t : Hy ℝ) (cut P R η : ℝ)
    (e f : Hy (ParaCfg 3)) (i : HC (Input θ)) (l : HC Coeff) : Prop where
  valid : θ.Valid
  dim : Ev (B.dim ≤ θ.B)
  span : Span T
  atTime : Ev (t ∈ T)
  period : 0 < P
  radius : 0 < R
  window : Window η T
  reach : ParaReach θ η
  cfgE : SmallCfg b e
  cfgF : SmallCfg b f
  scene : Scene b B T cut i l

namespace Test

variable {b : Budget} {B : Hy Box} {t : Hy ℝ} {e f : Hy (ParaCfg 3)} {i v : HC (Input θ)} {l m : HC Coeff} {r : Hy ℝ}
 (a : Test b B T t cut P R η e f i l)
 (d : DScene b B T i v m r)
include a

lemma reg : Ev (B.At (i.Class (buffer θ) T)) := a.scene.motion.mono (fun h _ hv => (h hv).reg)

lemma scaled : Sized b B T (0 + buffer θ) 0 i 1 := by rw [zero_add]; exact a.scene.sized

lemma factor : Real.exp (η * |t|) ≲[b] 1 := by
  rcases a.window with g | h
  · simp only [g, zero_mul, Real.exp_zero]; exact .rfl
  obtain ⟨_, _, h⟩ := h.isCompact_closure.exists_near (a.atTime.mono (fun ht => subset_closure ht))
  exact Soundcheck.bounded_exp _ h

lemma margin : (depth θ : ℝ) + (↑(3 : ℕ)) / 2 < buffer θ := by unfold depth buffer N; upar at a.valid.tower

variable [TorBoxAPI]

lemma seat : Ev (B.At (Seat T t cut P i l)) := by
  have w := a.scene.sleeve.visor.well a.span.nontrivial.nonempty
  have c := (a.scene.bound.box_cube_apply a.atTime).box_tor_cd a.margin
  filter_upwards [a.atTime, a.scene.motion, w, a.scene.matched, c] with _ h g w m c _ hv
  exact ⟨a.valid, a.span, h, a.period, g hv, w hv, m hv, c hv⟩

include d in
lemma plus : Ev (B.At (Plus T t i v m)) := by
  filter_upwards [d.motion, d.matched, (d.bound.box_cube_apply a.atTime).box_tor_cd a.margin] with _ h g c _ hv
  exact ⟨h hv, g hv, c hv⟩

variable [EmitAPI] [LocatorAPI] [FlashAPI]

lemma arrange : Studio a.valid b B t cut P R (first t cut P i l) 1 := by
  have one : Sq (E := ℝ) b B 1 1 := by
    refine ⟨1, .of_forall ?_, .rfl⟩
    intro; exact Gauge.ofNorm_valid.box_const (x := (1 : ℝ)) (r := 1) (show ‖(1 : ℝ)‖ ≤ 1 by simp) B
  have bound : (1, l t) ≲g[b, (Weight θ).box B] 1 :=
    (validN.box_prod_iff (torGauge_evValid _)).mpr ⟨one, a.scene.bound.box_cube_apply a.atTime⟩
  refine ⟨?_, a.radius, a.seat.mono (fun h _ hv => (h hv).starts a.radius), ?_,
    (lens_focus a.valid a.dim a.span a.reg a.scaled).box_cube_apply a.atTime,
    Sq.zero, bound, bound⟩
  · obtain ⟨_, h⟩ := a.seat.exists_point
    exact (h.vertex (Finset.empty_subset _)).well.pos
  · obtain ⟨H, k, h, g⟩ := a.scene.sleeve.focused
    exact ⟨H, k, h, (g.and a.atTime).mono (fun ⟨g, t⟩ _ hv => g hv _ t)⟩

include d in
lemma arrange2 : Studio a.valid b B t cut P R (second t cut P i v l m) r where
  cut_pos := a.arrange.cut_pos
  radius := a.radius
  fit := (a.seat.and (a.plus d)).mono (fun ⟨h, g⟩ _ hv => (h hv).continues (g hv) a.radius)
  compact := a.arrange.compact
  eyes := a.arrange.eyes
  dir := (dlens_focus a.valid a.dim a.span a.reg a.scaled (d.motion.mono fun h _ hv => (h hv).reg)
    (by rw [zero_add]; exact d.sized)).box_cube_apply a.atTime
  lhs := a.arrange.lhs
  rhs := (validN.box_prod_iff (torGauge_evValid _)).mpr ⟨Sq.zero, d.bound.box_cube_apply a.atTime⟩

variable [TransportAPI] [AlignAPI] [SupportAPI] [LiftAPI] [RowAPI] [FlowAPI] [Ground.RegAPI] [WaveRegAPI]
 {p dp : HC Tape}

lemma direct (hp : p ≲g[b, (Cusp.tape θ P η R).box B] r) :
    Rough b B (reward θ) ((first t cut P i l).response (para e f) p) r := by
  have g := a.arrange.settle a.dim a.cfgE a.cfgF a.period a.reach a.factor
     (a.seat.mono fun h _ hv _ hp => ⟨(h hv).limit_y a.radius a.reach hp, tendsto_const_nhds⟩) hp
  simpa only [mul_one] using g

lemma played (hp : p ≲g[b, (Cusp.tape θ P η R).box B] r) :
    Rough b B (reward θ) ((para e f).op l (i.play cut P p) t) r :=
  (a.direct hp).box_congr (a.seat.mono fun h _ hv => (h hv).value _ _)

include d in
lemma dplayed (hp : p ≲g[b, (Cusp.tape θ P η R).box B] 1) (hdp : dp ≲g[b, (Cusp.tape θ P η R).box B] r) :
    Rough b B (reward θ) ((para e f).op m (i.play cut P p) t + (para e f).op l (i.dplay v cut P p dp) t) r := by
  have c := a.seat.and (a.plus d)
  have g := (a.arrange2 d).settle a.dim a.cfgE a.cfgF a.period a.reach a.factor
   (c.mono fun ⟨h, g⟩ _ hv _ hp => ⟨(h hv).limit_y a.radius a.reach hp, (h hv).limit_z (g hv) a.radius a.reach hp⟩) hp
  simp only [one_mul] at g
  exact (roughV.add g (a.direct hdp)).box_congr (c.mono fun ⟨h, g⟩ _ hv => (h hv).both (g hv) _ _ _)

end Test

theorem provider [EmitAPI] [TorBoxAPI] [LocatorAPI] [FlashAPI]
    [TransportAPI] [AlignAPI] [SupportAPI] [LiftAPI] [RowAPI] [FlowAPI] [Ground.RegAPI] [WaveRegAPI] : ParaAPI where
  play := by
    intro θ hθ b B hd T hT e f he hf P cut η R hP hR hw hm i l hs p r hp
    refine .box_ws_zero (fun t ht => ?_)
    have a : Test b B T t cut P R η e f i l :=
      ⟨hθ, hd, hT, ht, hP, hR, hw, hm, ⟨he.stencil, he.scale⟩, ⟨hf.stencil, hf.scale⟩, hs⟩
    exact a.played hp
  dplay := by
    intro θ hθ b B hd T hT e f he hf P cut η R hP hR hw hm i v l m r hs d p dp hp hdp
    refine .box_ws_zero (fun t ht => ?_)
    have a : Test b B T t cut P R η e f i l :=
      ⟨hθ, hd, hT, ht, hP, hR, hw, hm, ⟨he.stencil, he.scale⟩, ⟨hf.stencil, hf.scale⟩, hs⟩
    exact a.dplayed d hp hdp

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.Build.Para.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Build.Para
