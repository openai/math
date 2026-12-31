module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Inversion
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.BoxProof
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Instant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBoxCube
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ResetProof

open scoped Names

open_stabilization_methods

/-!
# Box estimates for the reset inverse

Here we finish the proof of `ResponseAPI`.

* The correction B is supported in the middle of the period; we show it
  vanishes in the inner chamber for incoming states, by inward locality of
  the undamped operator and damping supported elsewhere.
* B maps rough phase boxes to smooth forces at any spatial level if the
  coefficients are just controlled at low level, thanks to our use
  of the paraproduct. Likewise for its periodic application, portrait.
* This also gives the ordinary estimates and existence by the inversion
  argument.
* Finally we freeze at a corner and control commutator terms exactly as
  in `BoxProof`, now for the operator with correction. This supplies the
  remaining input for boxed inversion as developed in `ResponseAPI`.
-/

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.Micro SmoothBranching.Micro Drum Machine Inversion Branching.Ultra SmoothBranching.Ultra
open scoped ContDiff

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] {s : ℝ} {j : ℕ}

/-! ## Smooth time multipliers -/

def lamp (P : ℝ) (t : ℝ) := Real.smoothTransition (2 - 3 * t / P)

theorem lamp_smooth (P : ℝ) : ContDiff ℝ ∞ (lamp P) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem χsmooth {D : Drum} : ContDiff ℝ ∞ D.χ := lamp_smooth _

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Ground E} {a : ℝ → ℝ} {T : Set ℝ} {D : Drum}

def taper (a : ℝ → ℝ) : Ground E →ₗ[ℝ] Ground E :=
  LinearMap.pi fun t => a t • LinearMap.proj t

theorem taper_class (ha : ContDiff ℝ ∞ a) (hu : u.Class j T) :
    (taper a u).Class j T := by
  intro t ht x
  have h : ContDiff ℝ j (fun z : V 4 => a (z 0)) :=
    (ha.of_le (WithTop.coe_le_coe.mpr le_top)).comp (by fun_prop)
  exact h.contDiffAt.smul (hu t ht x)

theorem taper_dt (ha : ContDiff ℝ ∞ a) (hu : u.Class 1 T) :
    EqOn (taper a u).dt (taper a u.dt + taper (deriv a) u) T :=
  fun _ ht => funext fun x =>
    ((ha.differentiable (by simp) _).hasDerivAt.smul (hu.hasDerivAt ht x)).deriv

theorem taper_dt2 (ha : ContDiff ℝ ∞ a) (hu : u.Class 2 T) (hT : Span T) :
    EqOn (taper a u).dt.dt
      (taper a u.dt.dt + taper (deriv a) u.dt +
        (taper (deriv a) u.dt + taper (deriv (deriv a)) u)) T := by
  have hd : ContDiff ℝ ∞ (deriv a) := ha.deriv'
  have h₁ := hu.of_le (by decide : 1 ≤ 2)
  have hb := taper_class ha hu.dt
  have hc := taper_class hd h₁
  exact ((taper_class ha hu).dt.dt_congr (hb.add hc) hT (taper_dt ha h₁)).trans
    ((hb.dt_add hc).trans (fun _ ht => congrArg₂ (·+·) (taper_dt ha hu.dt ht) (taper_dt hd h₁ ht)))

theorem taper_cube (ha : ContDiff ℝ ∞ a) {P : ℝ} (hp : 0 < P) (j : ℕ) :
    (Gauge.ofNorm.cube j (Icc 0 P)).mem a := by
  have hi := uniqueDiffOn_Icc hp
  choose C hC using fun k : ℕ => isCompact_Icc.exists_bound_of_continuousOn
    (ha.contDiffOn.continuousOn_iteratedFDerivWithin (m := k) (WithTop.coe_le_coe.mpr le_top) hi)
  obtain ⟨M, hM⟩ := ((finite_Iic j).image C).bddAbove
  refine ⟨_, Gauge.cube_ofNorm_iff.mpr ⟨le_max_left 0 M, ?_⟩⟩
  simpa using axBound_of_contDiffOn (n := j) (M := fun _ => max 0 M) (convex_Icc ..) hi
    (ha.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun k hk x hx => le_max_of_le_right ((hC k x hx).trans (hM ⟨_, hk, rfl⟩))) 1 1

theorem taper_ws (ha : ContDiff ℝ ∞ a) (hp : 0 < D.period) (hu : (WS s j D.slab).mem u) :
    (WS s j D.slab).mem (taper a u) := by
  obtain ⟨_, ha⟩ := taper_cube ha hp j
  obtain ⟨_, hu⟩ := hu
  exact ⟨_, (torGauge_valid _).cube_smul ha hu⟩

theorem taper_wave (ha : ContDiff ℝ ∞ a) (hp : 0 < D.period)
    (hu : (Wave s D.slab).mem u) :
    (Wave s D.slab).mem (taper a u) := by
  obtain ⟨_, hu⟩ := hu
  obtain ⟨hu, hv, hw⟩ := Wave_iff.mp hu
  obtain ⟨M, hb⟩ := taper_ws ha hp ⟨_,hv⟩
  have hd : ContDiff ℝ ∞ (deriv a) := ha.deriv'
  obtain ⟨N, hc⟩ := WS_valid.add_mem (taper_ws ha hp ⟨_,hw⟩)
    (taper_ws hd hp ⟨_,WS_of_le hv (sub_le_self s zero_le_one) le_rfl⟩)
  exact ⟨max M N, Wave_iff.mpr ⟨taper_class ha hu,
    WS_valid.mono hb (le_max_left ..),
    WS_valid.mono (WS_congr hc (taper_dt ha hu).symm) (le_max_right ..)⟩⟩
end

/-! ## Echo and gate -/

section
variable {D : Drum} {l : Machine I} {c : Shop}
  {x : Phase (I → ℝ)} {u : Ground (I → ℝ)}

theorem span (hp : 0 < D.period) : Span D.slab := .Icc hp

theorem gate_fits (hu : u.Class 1 D.slab) (hf : c.FitsOn D.slab u) :
    c.FitsOn D.slab (taper D.χ u) := by
  intro t ht
  rw [taper_dt χsmooth hu ht]
  obtain ⟨ha, hb⟩ := hf t ht
  exact ⟨ha.smul _, (hb.smul _).add (ha.smul _)⟩

theorem B_eq (D : Drum) (l : Machine I) (c : Shop) (x : Phase (I → ℝ)) :
    D.B l c x =
      l.op (taper D.χ (D.echo l c x)) - taper D.χ (l.op (D.echo l c x)) := rfl

theorem χ_left (hp : 0 < D.period) {t : ℝ} (ht : t ≤ D.period / 4) : D.χ t = 1 :=
  Real.smoothTransition.one_of_one_le (le_sub_comm.mp ((div_le_iff₀ hp).mpr (by linarith)))

theorem χ_right (hp : 0 < D.period) {t : ℝ} (ht : D.period - D.period / 4 ≤ t) : D.χ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hp).mpr (by linarith)))

theorem zone (hp : 0 < D.period) {t : ℝ} (ht : t ∈ D.slab)
    (hz : t < D.period / 4 ∨ D.period - D.period / 4 < t) :
    ∃ T ⊆ D.slab, Span T ∧ t ∈ T ∧ ∀ y ∈ T, D.χ y = D.χ t := by
  rcases hz with h|h
  · exact ⟨Icc 0 _, Icc_subset_Icc le_rfl (by linarith), .Icc (by linarith), ⟨ht.1,h.le⟩,
      fun _ hy => by rw [χ_left hp hy.2, χ_left hp h.le]⟩
  · exact ⟨Icc _ _, Icc_subset_Icc (by linarith) le_rfl, .Icc (by linarith), ⟨h.le,ht.2⟩,
      fun _ hy => by rw [χ_right hp hy.1, χ_right hp h.le]⟩

theorem frozen [RunAPI] (h : D.Open l c) (hu : u.Class 2 D.slab) {t : ℝ} (ht : t ∈ D.slab)
    (hz : t < D.period / 4 ∨ D.period - D.period / 4 < t) :
    (taper D.χ u).pair t = D.χ t • u.pair t ∧
    l.op (taper D.χ u) t = D.χ t • l.op u t := by
  obtain ⟨T,hT,hs,ht,he⟩ := zone h.positive ht hz
  have eq : EqOn (taper D.χ u) (D.χ t • u) T :=
    fun y hy => congrArg (· • u y) (he _ hy)
  have ha := hu.mono hT
  have hb := taper_class (a := D.χ) χsmooth ha
  have hc := ha.smul (D.χ t)
  constructor
  · let hd : 1 ≤ (2 : ℕ) := by decide
    rw [(hb.of_le hd).pair_congr (hc.of_le hd) hs eq ht, (ha.of_le hd).pair_smul _ ht]
  · rw [(h.ready.mono (subset_univ _)).op_congr h.para.2.window hb hc
        (hb.j2_congr hc hs eq) ht, map_smul, Pi.smul_apply]

variable [RunAPI] [StateAPI]

theorem echo_state (h : D.Open l c) (hx : (c.state 20 0).mem x) :
    l.Sol c 20 D.slab 0 (D.echo l c x) ∧ (D.echo l c x).pair 0 = D.low c x :=
  (can h).solve h.positive aligned_zero le_rfl (StateAPI.low_state h.ready.shop h.good hx 20)
    Shop.force_valid.zero_mem

theorem echo_erase (h : D.Open l c) (hx : (Phase.gauge 20).mem x) :
    l.Sol c.erase 20 D.slab 0 (D.echo l c x) :=
  ((can h.erase).solve h.positive aligned_zero le_rfl
    (StateAPI.low_erase_state h.ready.shop hx D 20 0) Shop.force_valid.zero_mem).1

theorem quiet (h : D.Open l c) (hx : (Phase.gauge 20).mem x) {t : ℝ} (ht : t ∈ D.slab)
    (hz : t < D.period / 4 ∨ D.period - D.period / 4 < t) :
    D.B l c x t = 0 := by
  rw [B_eq, Pi.sub_apply]
  exact sub_eq_zero.mpr (frozen h (echo_erase h hx).smooth ht hz).2

theorem shadow (h : D.Open l c) (hx : (c.state 20 0).mem x) :
    ∃ v, l.Sol c 20 D.slab (D.B l c x) v ∧ v.pair 0 = D.low c x ∧ v.pair D.period = 0 := by
  obtain ⟨hu, he⟩ := echo_state h hx
  have hp := h.positive
  refine ⟨taper D.χ (D.echo l c x), ⟨taper_wave χsmooth hp hu.wave, gate_fits hu.class_one hu.fits,
    taper_class χsmooth hu.smooth, ?_⟩, ?_, ?_⟩
  · intro t ht y hy
    rw [B_eq, Pi.sub_apply, Pi.sub_apply]
    change _ = _ - D.χ t • l.op (D.echo l c x) t y
    rw [hu.eqn _ ht hy, Pi.zero_apply, Pi.zero_apply, smul_zero, sub_zero]
  · rw [(frozen h hu.smooth (a0 hp) (.inl (by linarith))).1, χ_left hp (by linarith), one_smul, he]
  · rw [(frozen h hu.smooth (a1 hp) (.inr (by linarith))).1, χ_right hp (by linarith), zero_smul]

end

/-! ## Inner-chamber vanishing -/

section
open SmoothBranching.Extensions
variable {l : Machine I} {c : Shop} {u : Ground (I → ℝ)}
  {T : Set ℝ} {D : Drum} {t : ℝ}

theorem jet_zero {O : Set (V 3)} (ho : IsOpen O) (hu : u.Class 2 T) (ht : t ∈ T)
    (ha : EqOn (u t) 0 O) (hb : EqOn (u.dt t) 0 O) :
    EqOn (u.j2x t) 0 O := by
  have dx {v : Ground (I → ℝ)} (hv : EqOn (v t) 0 O) (i : Fin 3) :
      EqOn (v.derivSlice i.succ t) 0 O := by
    rw [derivSlice_succ]
    intro y hy
    have he := (hv.eventuallyEq_of_mem (ho.mem_nhds hy)).pd_eq (i := i)
    exact he.trans (by simp [pd])
  have hd (i : Fin 4) : EqOn (u.derivSlice i t) 0 O := Fin.cases hb (dx ha) i
  intro y hy
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (funext fun i => funext fun j => ?_)
  · exact ha hy
  · exact ((hu.of_le (by decide)).grad ht y i).trans (hd i hy)
  · change (if i = 0 ∧ j = 0 then 0 else (u.j2 t y).2 i j) = 0
    split
    · rfl
    cases i using Fin.cases with
    | succ i => exact (hu.hess ht ..).trans (dx (hd j) i hy)
    | zero =>
      cases j using Fin.cases with
      | zero => contradiction
      | succ j => rw [hu.hess_symm ht, hu.hess ht]; exact dx (hd _) j hy

variable [He.DampAPI]

theorem damp_safe (h : l.Ready c threshold T)
    (hw : (Wave 20 T).mem u) (ht : t ∈ T) :
    c.Safe t (l.damp.op l.k u t) := by
  by_cases hk : l.k = 0
  · rw [hk, He.Damp.op_off]
    exact Shop.safe_zero
  obtain ⟨_, h⟩ := h
  obtain ⟨_, hp, hd⟩ := h.damp
  obtain ⟨_, hw⟩ := hw
  obtain ⟨ha,hb⟩ := Phase.gauge_of_le (hw.pair t ht) (by norm_num : (5:ℝ) ≤ 20)
  norm_num at hb
  suffices hs : ∀ S : He.Damp.SpOp (I → ℝ), l.damp.Est S →
      c.Safe t (l.damp.run l.k S (u, u.dt) t) from
    (congrArg (fun w => c.Safe t (w t)) (He.Damp.op_eq ..)).mpr
      (hs _ (hd.est hp (He.Damp.real _)))
  intro S hS
  rw [He.Damp.run_apply]
  refine Shop.Safe.smul _ (fun y hy => hS.supp l.k ha hb ?_)
  exact image_eq_zero_of_notMem_tsupport ((disjoint_left.mp ((h.pad hk).2 t ht).symm) hy)

variable [RegAPI] [ParaPhysAPI]

theorem rest_safe (h : l.Ready c threshold T) (hn : l.NoDelay)
    (hu : u.Class 2 T) (hw : (Wave 20 T).mem u) (hf : c.FitsOn T u)
    (ht : t ∈ T) :
    c.Safe t (l.rest u t) := by
  have hz : l.delay.actL u t = 0 := by
    simp [Delay.actL, show l.delay.count = 0 from hn]
  rw [BoxProof.rest_eq h hu ht, Pi.sub_apply, Pi.add_apply, hz, add_zero]
  apply (damp_safe h hw ht).sub
  obtain ⟨_,ho⟩ := h.shop.inner t
  have he := jet_zero ho.torOpen.1 hu ht (fun y => (hf t ht).1.2 y) (fun y => (hf t ht).2.2 y)
  have hi : ∀ a b, l.choice = .para a b →
      a.stencil.Inward (c.inner t) ∧ b.stencil.Inward (c.inner t) := by
    obtain ⟨_,h⟩ := h
    intro a b hab
    exact (h.stencil a b hab).imp (·.inner t) (·.inner t)
  exact fun _ hy =>
    Instant.accel_local hi (Instant.lc_mem h ht) (Instant.jet_mem hu hw ht) (.inr he) hy

end

section
variable {D : Drum} {l : Machine I} {c : Shop} {x : Phase (I → ℝ)}

def side (D : Drum) (l : Machine I) (u : Ground (I → ℝ)) : Ground (I → ℝ) :=
  l.rest (taper D.χ u) - taper D.χ (l.rest u) +
  taper (deriv D.χ) u.dt + (taper (deriv D.χ) u.dt + taper (deriv (deriv D.χ)) u)

theorem B_side (hp : 0 < D.period) (hu : (D.echo l c x).Class 2 D.slab) :
    EqOn (D.B l c x) (side D l (D.echo l c x)) D.slab := by
  intro t ht
  rw [B_eq, side, rest, rest, map_sub]
  simp only [Pi.add_apply, Pi.sub_apply, taper_dt2 χsmooth hu (span hp) ht]
  abel

variable [He.DampAPI] [RegAPI] [ParaPhysAPI] [StateAPI] [RunAPI]

theorem B_safe (h : D.Open l c) (hx : (c.state 20 0).mem x) {t : ℝ} (ht : t ∈ D.slab) :
    c.Safe t (D.B l c x t) := by
  obtain ⟨hu, -⟩ := echo_state h hx
  have hr := h.ready.mono (subset_univ D.slab)
  have ha := rest_safe hr h.para.2 hu.smooth hu.wave hu.fits ht
  have hb := rest_safe hr h.para.2 (taper_class χsmooth hu.smooth)
    (taper_wave χsmooth h.positive hu.wave) (gate_fits hu.class_one hu.fits) ht
  obtain ⟨⟨-,hd⟩,-,he⟩ := hu.fits t ht
  rw [B_side h.positive hu.smooth ht]
  exact ((hb.sub (ha.smul _)).add (he.smul _)).add ((he.smul _).add (hd.smul _))

theorem marks (h : D.Open l c) : Marks D l c :=
  ⟨fun hx _ ht => quiet h hx ht, fun hx _ ht => B_safe h hx ht, fun hx => shadow h hx⟩
end

theorem B_cont [StateAPI] [RunAPI] [BoxAPI] {D : Drum} {l : Machine I} {c : Shop}
    {x : Phase (I → ℝ)}
    (h : D.Open l c) (hx : (Phase.gauge 20).mem x) :
    ContinuousOn (D.B l c x) D.slab := by
  have con (u : Ground (I → ℝ)) (hu : u.Class 2 D.slab) (hw : (Wave 20 D.slab).mem u) :
      ContinuousOn (l.op u) D.slab := by
    rw [← sub_add_cancel (l.op u) u.dt.dt]
    exact (BoxAPI.rest_cont (h.ready.mono (subset_univ _)) h.para.2.window
      (span h.positive) hu hw).add
        (continuousOn_pi.mpr fun x _ ht =>
          (hu.dt.dt.time ht x).continuousAt.continuousWithinAt)
  have hu := echo_erase h hx
  rw [B_eq]
  exact (con _ (taper_class χsmooth hu.smooth) (taper_wave χsmooth h.positive hu.wave)).sub
    (χsmooth.continuous.continuousOn.smul (con _ hu.smooth hu.wave))

/-! ## Box estimates on the seam correction -/

variable {b : Budget} {D : Hy Drum} {Q : Hy Box} {c : Hy Shop}
  {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] {A : Hy ℝ}
  {l : HC (Machine I)} {n : ℕ}

theorem bottom (h : Ensemble b Q D l c) : Mild b D (vertex ∅ l) c :=
  h.mild ∅ (.of_forall (by simp))

theorem low_bound [StateAPI] {l : Hy (Machine I)} (h : Mild b D l c) (hs : 20 ≤ s) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧
      Ev (∀ x : Phase (I → ℝ), ∀ A : ℝ,
        Phase.gauge 20 x A → c.erase.state s 0 (D.low c x) (C * A)) := by
  obtain ⟨st,hst⟩ := h.gentle.st
  obtain ⟨S,hS⟩ := h.stencil
  obtain ⟨C,hC,hb⟩ := StateAPI.low_bound I st S hs
  let N := ⌈s - 20⌉₊
  refine ⟨C * ((2:ℝ) ^ (D.n + D.len)) ^ N, ?_, ?_⟩
  · simpa using (b.of_bound (.const C)).mul (h.scale.pow N)
  filter_upwards [h.operates, hst, hS] with _ h he he' x A hx
  have hg := h.ready.shop
  refine ⟨(Shop.state_mem.mp (StateAPI.low_erase_state hg ⟨_,hx⟩ _ s 0)).1,
    Phase.gauge_valid.mono (hb hg he he' hx) ?_⟩
  gcongr
  · exact Phase.gauge_valid.nonneg hx
  · rw [← Real.rpow_natCast _ N]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (Nat.le_ceil _)

theorem box_map {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {p : Hy (Gauge E)} {q : Hy (Gauge F)} {x : HC E} {C : Hy ℝ} {L : Hy (E →ₗ[ℝ] F)}
    (hx : GBound R (p.box Q) x A) (hc : C ≲[b] 1)
    (h : Ev (∀ y : E, ∀ B : ℝ, p y B → q (L y) (C * B))) :
    GBound R (q.box Q) (L x) A := by
  obtain ⟨M,hx,hm⟩ := hx
  refine ⟨C * M, ?_, by simpa using GRel.mul_right hc hm⟩
  filter_upwards [hx,h] with _ hx h f hf
  exact (Q.map_coeff_linear f.axes L (f.pull x)) ▸ h _ _ (hx f hf)

theorem taper_box {u : HC (Ground (I → ℝ))}
    (h : Ensemble b Q D l c)
    (hu : GBound R ((WS s j D.slab).box Q) u A)
    {a : ℝ → ℝ → ℝ} (ha : ∀ P, ContDiff ℝ ∞ (a P)) :
    GBound R ((WS s j D.slab).box Q) (taper (a D.period) u) A := by
  obtain ⟨P,hP⟩ := (bottom h).period
  obtain ⟨_,he,ho⟩ := (hP.and (bottom h).operates).exists
  obtain ⟨M,hM⟩ := taper_cube (ha P) (he ▸ ho.positive) j
  apply box_map hu (b.of_bound (.const (2 ^ j * M)))
  filter_upwards [hP] with _ hP u B hu
  rw [← hP] at hM
  rw [mul_assoc]
  exact (torGauge_valid _).cube_smul hM hu

theorem slab_sync (h : Ensemble b Q D l c) : Sync b Q l c D.slab :=
  h.sync.restrict (.of_forall (fun _ => trivial))

theorem echo_wave [StateAPI] [BoxAPI] [RunAPI] (h : Ensemble b Q D l c)
    (hn : Ev (Q.dim ≤ n)) (hs : 20 ≤ s)
    {x : HC (Phase (I → ℝ))} (hx : GBound R ((Phase.gauge 20).box Q) x A) :
    GBound R ((Wave s D.slab).box Q) (D.echo l c x) A := by
  obtain ⟨_,hc,hc'⟩ := low_bound (bottom h) (hs.trans (show s ≤ s+n by simp))
  exact h.erase.planned.solve (x := D.low c x) (f := 0) (.inl (slab_sync h.erase))
    (by filter_upwards [h.operates] with _ h _ hv using Or.inr (h hv).para)
    hs le_rfl hn (box_map hx hc hc') (EvValid.zero (.box (.of_forall Shop.force_valid) Q))

theorem side_box [BoxAPI] (h : Ensemble b Q D l c)
    (ht : Turns b Q l c s j D.slab) (hs : 12 ≤ s)
    (hT : Ev (Span D.slab)) (hn : Ev (Q.dim ≤ n))
    {u : HC (Ground (I → ℝ))} (hu : Ev (Q.At (u.Class 2 D.slab)))
    (hw : GBound R ((WS (s + 2) j D.slab).box Q) u A)
    (hv : GBound R ((WS (s + 1) j D.slab).box Q) u.dt A) :
    GBound R ((WS s j D.slab).box Q) (side D l u) A := by
  have hd : ∀ P, ContDiff ℝ ∞ (deriv (lamp P)) := fun P => (lamp_smooth P).deriv'
  have hdd : ∀ P, ContDiff ℝ ∞ (deriv (deriv (lamp P))) := fun P => (hd P).deriv'
  have ha := BoxAPI.rest ht h.planned.fleet hs hT hn hu hw hv
  have hb : GBound R ((WS s j D.slab).box Q) (l.rest (taper D.χ u)) A := by
    refine BoxAPI.rest ht h.planned.fleet hs hT hn ?_ (taper_box (a := lamp) h hw lamp_smooth) ?_
    · filter_upwards [hu] with _ hu _ hz using taper_class χsmooth (hu hz)
    · apply ((WS_evValid.box Q).add (taper_box h hv lamp_smooth)
        ((taper_box h hw hd).box_ws_of_le (by linarith) le_rfl)).box_ws_congr
      filter_upwards [hu] with _ hu _ hz
      exact (taper_dt χsmooth ((hu hz).of_le (by decide))).symm
  have hg := (taper_box h hv hd).box_ws_of_le (by linarith : s ≤ _) le_rfl
  have hk := (taper_box h hw hdd).box_ws_of_le (by linarith : s ≤ _) le_rfl
  have hm : EvValid ((WS (E := I → ℝ) s j D.slab).box Q) := WS_evValid.box Q
  have hh := hm.add (hm.add (hm.sub hb (taper_box h ha lamp_smooth)) hg) (hm.add hg hk)
  exact hh

section
variable [RegAPI] [StateAPI] [BoxAPI] [RunAPI]
variable (h : Ensemble b Q D l c) (hn : Ev (Q.dim ≤ n))
    (hl : l.lc ≲g[b, (WS 20 j D.slab).box Q] 1)
include h hn hl

theorem B_ws {x : HC (Phase (I → ℝ))}
    (hx : GBound R ((Phase.gauge 20).box Q) x A) (s : ℝ) :
    GBound R ((WS s j D.slab).box Q) (D.B l c x) A := by
  have ht (q : ℝ) (i : ℕ) (hi : i ≤ j) : Turns b Q l c.erase q i D.slab :=
    Or.inl ⟨slab_sync h.erase, hl.box_ws_of_le (by norm_num) hi⟩
  let t := max 20 s
  have ht₀ : 20 ≤ t := le_max_left _ _
  have hw := echo_wave h hn (show 20 ≤ t + j + 2 by linarith) hx
  have hv : Ev (Q.At (l.Sol c.erase 20 D.slab 0 (D.echo l c x))) := by
    filter_upwards [h.operates, hx.mem] with _ h hx _ hz
    obtain ⟨_,hx⟩ := hx
    exact echo_erase (h hz) ⟨_, Gauge.box_vertex hx hz⟩
  have hT : Ev (Span D.slab) :=
    (bottom h).operates.mono (fun h => span h.positive)
  have hb := BoxAPI.boot (j := j) (fun i hi => ht _ i hi) h.erase.planned.fleet
    (by linarith) hT hn hv hw (Tri_evValid.box Q).zero
  have hd := hb.box_tri_dt (by filter_upwards [hv] with _ hv _ hz using (hv hz).class_one) hT
  have he := side_box h.erase (ht t j le_rfl) (by linarith) hT hn
    (by filter_upwards [hv] with _ hv _ hz using (hv hz).smooth)
    (hb.box_tri_ws (by linarith) (by omega))
    (hd.box_tri_ws (by linarith) (by omega))
  apply (he.box_ws_of_le (le_max_right ..) le_rfl).box_ws_congr
  filter_upwards [hv, h.operates] with _ hv ho _ hz
  exact (B_side (ho hz).positive (hv hz).smooth).symm
end

theorem box_erase_force {T : Hy (Set ℝ)} {f : HC (Ground (I → ℝ))}
    (hc : Ev (Q.At (ContinuousOn f T)))
    (hf : GBound R ((WS s j T).box Q) f A) :
    GBound R ((c.erase.force s T).box Q) f A := by
  apply hf.map
  filter_upwards [hc] with _ hc _ hf F hF
  refine ⟨fun _ _ => Shop.safe_erase, ?_, WS_of_le (hf F hF) (by linarith) (Nat.zero_le j)⟩
  exact Q.coeff_closed (fun g => ContinuousOn g T) continuousOn_const
    (fun h g => h.add g) (fun _ _ h => h.const_smul _) (fun _ _ => hF.pull hc)

variable [RegAPI] [StateAPI] [BoxAPI] [RunAPI]

theorem B_force (h : Ensemble b Q D l c) (hn : Ev (Q.dim ≤ n))
    (hl : l.lc ≲g[b, (WS 20 j D.slab).box Q] 1)
    {x : HC (Phase (I → ℝ))}
    (hx : GBound R ((Phase.gauge 20).box Q) x A) (s : ℝ) :
    GBound R ((c.erase.force s D.slab).box Q) (D.B l c x) A := by
  refine box_erase_force ?_ (B_ws h hn hl hx s)
  filter_upwards [h.operates, hx.mem] with _ h hx _ hz
  obtain ⟨_,hx⟩ := hx
  exact B_cont (h hz) ⟨_, Gauge.box_vertex hx hz⟩

/-! ## Price -/

theorem B_op {l : Hy (Machine I)} (h : Mild b D l c) (s : ℝ) :
    (fun x => D.B l c x) ≲g[b,
      (Phase.gauge 20).op (c.erase.force s D.slab)] 1 := by
  let Q : Box := default
  have he := h.ensemble Q
  refine EvValid.op_of_unit (.of_forall Phase.gauge_valid) (.of_forall Shop.force_valid)
    (.of_forall (fun a x _ => map_smul _ _ _)) (fun x hx => ?_)
  have hx' : x ≲g[b, Phase.gauge 20] 1 := ⟨1, hx, .refl _⟩
  exact GBound.of_const_box (B_force he (.of_forall le_rfl) he.lc
    (hx'.const_box (.of_forall Phase.gauge_valid) Q) s)

theorem mild_band {l : Hy (Machine I)} (h : Mild b D l c) (hs : 20 ≤ s) :
    ∃ L : Hy ℝ, L ≲[b] 1 ∧ Ev (Band D l c s L) := by
  obtain ⟨C,hc,hC⟩ := low_bound h hs
  obtain ⟨K,hk,hK⟩ := h.plan.bid s (by linarith) (h.gentle.para.mono (fun hp => Or.inr hp))
  obtain ⟨M,hM,hm⟩ := B_op h s
  have h1 : 1 ≲[b] 1 := b.of_bound (.const 1)
  refine ⟨_, (h1.max hc).max (hk.max hm), ?_⟩
  filter_upwards [h.plan.order, hC,hK,hM] with _ hp hC hK hM
  exact
    { pos := lt_max_of_lt_left (lt_max_of_lt_left zero_lt_one)
      ivp := hK.mono hp.le (le_max_of_le_right (le_max_left ..))
      low := fun hx => Phase.gauge_valid.mono (hC _ _ hx).2
        (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right ..))
          (Phase.gauge_valid.nonneg hx))
      bound := fun hx => Shop.force_valid.mono (hM.2 hx)
        (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right ..))
          (Phase.gauge_valid.nonneg hx)) }

omit [RegAPI] [StateAPI] [BoxAPI] in
theorem mild_const {l : Machine I} {c : Shop} {D : Drum} (h : D.Open l c) (b : Budget) :
    Mild b D l c where
  operates := .of_forall h
  gentle := {
    para := .of_forall h.para
    damp := ⟨_,.of_forall rfl⟩
    st := ⟨_,.of_forall rfl⟩
    soft := by
      cases he : l.choice with
      | actual => exact (h.para.1 he).elim
      | para g p =>
        exact ⟨g,p,.of_forall rfl,⟨_,.of_forall rfl⟩,⟨_,.of_forall rfl⟩,
          b.of_bound (.const _), b.of_bound (.const _)⟩
    lc := by
      obtain ⟨C,hr⟩ := h.ready
      refine ⟨‖Instant.re I‖ * C, .of_forall (WS_zero_iff.mpr ⟨?_,?_⟩), b.of_bound (.const _)⟩
      · exact mul_nonneg (norm_nonneg _) (hr.path.tor 0 trivial).nonneg
      · intro t ht
        dsimp only
        rw [← Instant.re_w]
        exact ((hr.path.tor t ht).wmono (Phase.sob_mono (by norm_num [threshold]))).clm _ }
  stencil := ⟨_,.of_forall rfl⟩
  scale := b.of_bound (.const _)
  period := ⟨_,.of_forall rfl⟩
  plan := by
    obtain ⟨_,hr⟩ := h.ready.mono (subset_univ D.slab)
    exact plan_basic b (.of_forall hr) (.of_forall h.positive) (.of_forall aligned_zero) (.const _)
      ⟨_,.of_forall rfl⟩ ⟨_,.of_forall rfl⟩ ⟨_,.of_forall rfl⟩
      ⟨1, zero_lt_one, .of_forall (fun hn => (hn h.para.2).elim)⟩

variable [He.DampAPI] [ParaPhysAPI]

theorem price {l : Hy (Machine I)} (h : Mild b D l c) (hs : 20 ≤ s) :
    ∃ K : Hy ℝ, K ≲[b] 1 ∧ Ev (D.Price l c s K) := by
  obtain ⟨L,hl,hL⟩ := mild_band h hs
  have hp : D.period ≲[b] 1 := by simpa using h.plan.span
  have hh : 1 + L ≲[b] 1 := (b.of_bound (.const _)).add hl
  have hk : D.period * (1 + L) ≲[b] 1 := by simpa using hp.mul hh
  refine ⟨L * (1 + L + D.period * (1 + L)), by simpa using hl.mul (hh.add hk), ?_⟩
  filter_upwards [h.operates,hL] with _ ho hL using Inversion.price ho (marks ho) hs hL

theorem price_exists {l : Machine I} {D : Drum} {c : Shop}
    (h : D.Open l c) (hs : 20 ≤ s) :
    ∃ K, D.Price l c s K := by
  obtain ⟨_,_,hp⟩ := price (mild_const h .base) hs
  obtain ⟨_,hp⟩ := hp.exists
  exact ⟨_,hp⟩

/-! ## Portrait -/

open GridProof (edge)

omit [BoxAPI] in
theorem paste {D : Drum} {c : Shop} {T : Set ℝ} {Q : Box} {M : ℝ}
    {l : Cu (Machine I)} {u : Cu (Ground (I → ℝ))}
    (h : Q.At (D.Open l c)) (ht : D.Block T)
    (hu : Q.At ((Wave 20 T).mem u)) (hm : 0 ≤ M)
    (hf : ∀ i, edge D.period i ∈ T →
      (WS s j D.slab).box Q (D.B l c (samples D u i)) M) :
    (WS s j T).box Q (D.portrait l c u) M := by
  have hp := (h.vertex (Finset.empty_subset _)).positive
  have hc : Convex ℝ T := by
    obtain rfl|⟨_,_,_,rfl⟩ := ht
    · exact convex_univ
    · exact convex_Icc ..
  intro F hF
  refine BoxProof.cube_local (torGauge_valid _) hc hm (fun y hy => ?_)
  let i := slabNo D.period y
  rcases cover hp y with hz|hz
  · let V := mute D.period i
    refine ⟨V, isOpen_Ioo, hz, ?_⟩
    have hw : (WS (E := I → ℝ) s j (T ∩ V)).box Q 0 M :=
      (WS_valid.box Q).mono (WS_valid.box Q).zero hm
    refine WS_congr (hw F hF) (hF.eqOn_coeff (fun _ hv => EqOn.symm ?_))
    rw [portrait_strip]
    exact strip_mute hp (marks (h hv)) ht (sample_mem (hu hv)) i
  · refine ⟨mid D.period i, isOpen_Ioo, hz, ?_⟩
    let L : Ground (I → ℝ) →ₗ[ℝ] Ground (I → ℝ) := {
      toFun := Ground.advance (-edge D.period i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    have hw : WS s j (mid D.period i)
        (L (Q.coeff F.axes (F.pull (D.B l c (samples D u i))))) M :=
      WS_advance (hf i (seam_mem hp ht hy) F hF) (mid_maps hp i)
    rw [Q.map_coeff_linear] at hw
    have he : Q.At (EqOn (D.portrait l c u) (L (D.B l c (samples D u i))) (mid D.period i)) :=
      fun _ _ => by dsimp only; rw [portrait_strip]; exact strip_mid hp i
    exact WS_mono (WS_congr hw (hF.eqOn_coeff he).symm) inter_subset_right

theorem portrait_box (h : Ensemble b Q D l c) (hn : Ev (Q.dim ≤ n))
    (hl : l.lc ≲g[b, (WS 20 j D.slab).box Q] 1)
    {T : Hy (Set ℝ)} (ht : Ev (D.Block T))
    {u : HC (Ground (I → ℝ))} (hu : GBound R ((Wave 20 T).box Q) u A) (s : ℝ) :
    GBound R ((c.erase.force s T).box Q) (D.portrait l c u) A ∧
    GBound R ((WS s j T).box Q) (D.portrait l c u) A := by
  have hm : Ev (Q.At ((Wave 20 T).mem u)) := by
    filter_upwards [hu.mem] with _ hu _ hv
    obtain ⟨_,hu⟩ := hu
    exact ⟨_, Gauge.box_vertex hu hv⟩
  suffices hw : GBound R ((WS s j T).box Q) (D.portrait l c u) A from
    ⟨box_erase_force (by
      filter_upwards [ht,hm,h.operates] with _ ht hu ho _ hv
      obtain ⟨_,hp⟩ := price_exists (ho hv) le_rfl
      obtain ⟨_,hu⟩ := hu hv
      exact (hp.portrait ht hu).cont) hw, hw⟩
  have hb (i : Hy ℤ) (hi : Ev (edge D.period i ∈ T)) :
      GBound R ((WS s j D.slab).box Q) (D.B l c (samples D u i)) A := by
    refine B_ws h hn hl (hu.map ?_) s
    filter_upwards [hi] with _ hi _ hu F hF
    have hs := sample_bound (hu F hF) i hi
    rw [samples, Q.map_coeff_linear] at hs
    exact hs
  obtain ⟨M,hM,h0,hb⟩ := (WS_evValid.box Q).uniform_const (fun i => edge D.period i ∈ T)
    (fun i => D.B l c (samples D u i)) A hb
  refine ⟨M, ?_, hM⟩
  filter_upwards [ht,hm,h.operates,h0,hb] with _ ht hu ho h0 hb
  exact paste ho ht hu h0 hb

/-! ## Top difference -/

open BoxProof

omit [RegAPI] [StateAPI] [BoxAPI] [RunAPI] [He.DampAPI] [ParaPhysAPI] in
theorem coeff_response {Q : Box} {D : Drum} {c : Shop}
    {l : Cu (Machine I)} {f u : Cu (Ground (I → ℝ))}
    (hu : Q.At (D.Response l c 20 f u)) :
    D.Response (vertex ∅ l) c 20
      (Q.coeff Q.axes f - Q.coeff Q.axes (l.op (fill Q u)) +
        Q.coeff Q.axes (D.portrait l c (fill Q u)))
      (Q.coeff Q.axes u) := by
  have he : D.portrait (vertex ∅ l) c (Q.coeff Q.axes u) =
      Q.coeff Q.axes (D.portrait l c u) - Q.coeff Q.axes (D.portrait l c (fill Q u)) :=
    fill_comm Q u (D.portrait l c)
  have ha : Q.coeff Q.axes (f + D.portrait l c u) =
      Q.coeff Q.axes f + Q.coeff Q.axes (D.portrait l c u) := by
    simp only [Box.coeff, cdif_add, smul_add]
  rw [response_iff, he, add_assoc, add_sub_cancel, sub_add_eq_add_sub, ← ha]
  exact coeff_sol (fun _ hv => (hu hv).sol)

variable [WaveRegAPI] [TorBoxAPI] [DelayAPI]

theorem rim_response (h : Ensemble b Q D l c) (hn : Ev (Q.dim ≤ n)) (hs : 20 ≤ s)
    {f u : HC (Ground (I → ℝ))}
    (hu : Ev (Q.At (D.Response l c 20 f u)))
    (hw : Rim R Q (Wave (s + 1) univ) u A)
    (hf : GBound R (c.erase.force s univ) (Q.coeff Q.axes f) A) :
    ∃ g : Hy (Ground (I → ℝ)), GBound R (c.erase.force s univ) g A ∧
      Ev (D.Response (vertex ∅ l) c 20 g (Q.coeff Q.axes u)) := by
  have hv := rim_fill (.of_forall Wave_valid) hw (.of_le (.const _) hn)
  have hp := (portrait_box h hn h.lc (.of_forall block_univ)
    (hv.box_wave_of_le (.of_forall (hs.trans (le_add_of_nonneg_right zero_le_one)))) s).1
  have hm := coeff_miss (.inl h.sync) h.fleet hs (.of_forall .univ) hn
    (by filter_upwards [hu] with _ hu _ hx using (hu hx).smooth) hw
  have hg : EvValid (c.erase.force (E := I → ℝ) s univ) := .of_forall Shop.force_valid
  refine ⟨_, hg.add (hg.sub hf hm) (hp.coeff .subset_fin_rfl), ?_⟩
  filter_upwards [hu] with _ hu using coeff_response hu

public theorem make : ResponseAPI where
  portrait_slab h _ hu := Inversion.portrait_slab h.positive (marks h) hu
  portrait_safe h _ _ ht hu hf := Inversion.portrait_safe h (marks h) ht hu hf
  B_safe h _ hx := (marks h).safe hx
  advance_portrait l c hp _ hu i := advance_portrait l c hp hu i
  endpoint h _ _ hu := Inversion.endpoint h (marks h) hu
  price_exists h _ hs := price_exists h hs
  exists_response h _ _ hs ht hd _ hf := by
    obtain ⟨_,hp⟩ := price_exists h hs
    exact Inversion.exists_response h (marks h) hs ht hp hd hf
  wave h _ _ _ _ _ _ _ hr hs ht h₀ hd hα hC hC' _ _ _ hu hf :=
    Inversion.wave h hr hs ht h₀ hd hα hC hC' hu hf
  unique h _ hr h₀ _ _ _ hu hv := Inversion.unique h (marks h) hr h₀ hu hv
  price h _ hs := price h hs
  B_box h _ _ hn hl _ _ _ _ hx s := ⟨B_force h hn hl hx s, B_ws h hn hl hx s⟩
  portrait_box h _ _ hn hl _ ht _ _ _ _ hu s := portrait_box h hn hl ht hu s
  rim h _ hn _ ht _ _ _ _ _ hu hw hf := rim_response h hn ht hu hw hf

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.ResetProof.make

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ResetProof
