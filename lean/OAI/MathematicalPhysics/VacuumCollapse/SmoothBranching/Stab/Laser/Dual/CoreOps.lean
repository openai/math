module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual.CoreBase
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Dual front calculus
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Extensions.Matrix Ultra.Grow

open Cross WJ Ultra
open Filter Topology
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4

open scoped FastInstances.Normed
open MeasureTheory

variable {ω : Scale} {m : ℕ} {x p : X} {S : Set X}
variable {ι : Type} [Fintype ι]
variable {v : Hy (Price ι)} {e d : Hy (Eqn ι)} {u f g : Hy (Signal ι)}
variable {b : Hy ℝ} {q : Hy X}

public section

/-! ## The wave operator -/

theorem wave_germ {u v : Signal ι} (h : u =ᶠ[𝓝 x] v) (e : Eqn ι) :
    wave e u x = wave e v x :=
  congrArg (e x).resid (j2_congr h)

theorem wave_zero (e : Eqn ι) : wave e 0 = 0 := by
  funext x
  have p0 (i : Fin 4) : pd i (0 : Signal ι) = 0 := funext fun _ => pd_zero
  have j : j2 (0 : Signal ι) x = 0 := by
    refine Prod.ext (Prod.ext rfl (funext fun i => pd_zero)) (funext fun i => funext fun k => ?_)
    change pd i (pd k (0 : Signal ι)) x = _
    rw [p0, pd_zero]
    rfl
  change LC.residL ι ℂ (e x) (j2 0 x) = 0
  rw [j, map_zero]

theorem tsupport_wave (e : Eqn ι) (u : Signal ι) : tsupport (wave e u) ⊆ tsupport u := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  by_contra h
  exact hx ((wave_germ (notMem_tsupport_iff_eventuallyEq.mp h) e).trans
    (congrFun (wave_zero e) x))

theorem Fits.wave (h : Fits u S) (e : Hy (Eqn ι)) : Fits (wave e u) S :=
  h.of_subset (.of_forall fun h => tsupport_wave _ _ h)

theorem wave_op_sub (e d : Eqn ι) (u : Signal ι) :
    wave (e - d) u = wave e u - wave d u := by
  funext x
  change LC.residL ι ℂ (e x - d x) _ = _
  rw [map_sub]
  rfl

theorem jet_j2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Budget} {r : Hy ℝ} {y : Hy X} {u : Hy (X → E)}
    (hu : JetAt α (m+2) r u y) : JetAt α m r (j2 u) y :=
  ((hu.of_le (.of_forall (Nat.le_add_right ..))).prodMk
    (JetAt.pi (p := grad u) fun i => (hu.pd i).of_le (.of_forall (Nat.le_succ _)))).prodMk
      (JetAt.pi (p := hess u) fun i =>
        JetAt.pi (p := fun x => hess u x i) fun j => (hu.pd j).pd i)

theorem jet_wave {α : Budget} {r t : Hy ℝ} {y : Hy X}
    (hu : JetAt α (m+2) t u y) (he : JetAt α m r e y) :
    JetAt α m (r*t) (wave e u) y :=
  he.bilinear (LC.residL ι ℂ) (jet_j2 hu) (.const _)

theorem Reg.wave (hu : Reg ω (m+2) u S) (he : Reg ω m e S) :
    Reg ω m (wave e u) S :=
  fun y hy => by simpa only [one_mul] using jet_wave (hu y hy) (he y hy)

theorem Slow.wave (hu : Slow ω u S) (he : Slow ω e S) : Slow ω (wave e u) S :=
  fun y hy n => by simpa only [one_mul] using jet_wave (hu y hy _) (he y hy n)

theorem Mist.wave_diff (h : Mist ω m (e-d) S) (hu : Reg ω (m+2) u S) :
    Mist ω m (wave e u - wave d u) S := by
  simp only [← wave_op_sub]
  intro y hy
  apply tiny_jet (h y hy).tiny
  simpa only [mul_one] using jet_wave (hu y hy) (tiny_view (h y hy))

theorem Solves.change (h : Solves ω v e m S) (hv : Sound ω v m S)
    (k : Mist ω m (e-d) S) : Solves ω v d m S := by
  intro u hs hu
  have diff := hv.mist ((hs.wave e).sub (hs.wave d)) (k.wave_diff hu)
  simpa only [sub_sub_cancel] using (h u hs hu).sub diff

/-! ## Launch calculus -/

section
variable {E : Type*} [NormedAddCommGroup E] {α : Budget} {z : E} {y : Hy E}

theorem near_iff : Near (𝓝 z) y ↔ ‖y - z‖ ≺ 1 := by
  constructor
  · intro h
    apply little_one_iff.mp
    intro C hp
    simp only [abs_norm, abs_one, mul_one]
    exact (show Ev (dist y z < C) from Metric.tendsto_nhds.mp h C hp).mono
      fun h => by rw [dist_eq_norm] at h; exact h.le
  · intro h
    refine Metric.tendsto_nhds.mpr fun ε hp => ?_
    show Ev (dist y z < ε)
    simpa only [dist_eq_norm, abs_norm, abs_one, mul_one] using h.lt_mul hp

theorem near_budget (h : Near (𝓝 z) y) : ‖y‖ ≲[α] 1 := by
  obtain ⟨C, p, k⟩ := h.bounded
  ugrow [k]

end

theorem Here.budget {y : Hy X} (h : Here S y) {α : Budget} : ‖y‖ ≲[α] 1 := by
  obtain ⟨_, _, k⟩ := h
  exact near_budget k

theorem kick_iff : Kick ω.sub x f ↔ Fits f {x} ∧ Slow ω f {x} :=
  ⟨fun h => ⟨fun y hy => here_pt (near_iff.mpr (h.supp y hy)), fun y _ => h.jets y⟩,
   fun h => ⟨fun y hy => near_iff.mp (h.1 y hy).near, h.2.all h.1⟩⟩

@[expose] def dotX : X →L[ℝ] X →L[ℝ] ℝ :=
  bundle₂ dotProduct add_dotProduct (fun _ _ _ => smul_dotProduct ..)
    dotProduct_add (fun _ _ _ => dotProduct_smul ..)

@[expose] def cis (s : ℝ) : ℂ := Complex.exp (Complex.I * s)

theorem cis_add (s t : ℝ) : cis (s+t) = cis s * cis t := by
  rw [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

theorem norm_cis (s : ℝ) : ‖cis s‖ = 1 := by
  rw [cis, mul_comm, Complex.norm_exp_ofReal_mul_I]

omit [Fintype ι] in
theorem start_cis (b : ℝ) (ξ : X → ℝ) (c : Signal ι) :
    start b ξ c = fun x => cis (b⁻¹ * ξ x) • c x := by
  funext x
  rw [start, cis, Complex.ofReal_mul, mul_assoc]

theorem cis_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) cis :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem cis_jet {α : Budget} (s : Hy ℝ) : AllJetAt α 1 cis s := by
  have iden : AllJetAt α 1 (fun x => x - s) s := by
    simpa only [sub_eq_add_neg, add_comm] using
      (AllJetAt.comp_add_left (-s) (x := s) (AllJetAt.id (by simp; exact .zero)))
  have h : AllJetAt α 1 (fun x => cis (x-s)) s :=
    iden.comp_left (.of_near cis_cd.contDiffAt (by simpa using Near.const (0 : ℝ)))
  have k : AllJetAt α 1 (fun _ : ℝ => cis s) s :=
    .const (by simp only [norm_cis]; exact .rfl)
  simpa only [one_mul, ← cis_add, sub_add_cancel] using h.mul k

theorem plane_jet {α : Budget} {n : Hy ℝ} {y : Hy X} (hn : n ≲[α] 1)
    (hq : ‖q‖ ≲[α] 1) (hy : ‖y‖ ≲[α] 1) :
    AllJetAt α 1 (fun x => cis (n * (q ⬝ᵥ x))) y := by
  have h := ((AllJetAt.const hq).bilinear dotX (.id hy)).const_smul hn
  simp only [one_mul] at h
  exact h.comp_left (cis_jet _)

theorem Beamlet.congr (h : Beamlet ω x p f) (he : Ev (f = g)) :
    Beamlet ω x p g := by
  obtain ⟨b,q,c,hb,hq,hc,e⟩ := h
  exact ⟨b,q,c,hb,hq,hc,(he.and e).mono fun h => h.1.symm.trans h.2⟩

theorem beamlet_start (hb : Mid ω b) (hq : Near (𝓝 p) q) (hf : Kick ω.sub x f) :
    Beamlet ω x p (start b (q ⬝ᵥ ·) f) :=
  ⟨b,q,f,hb,hq,hf,.of_forall rfl⟩

theorem Beamlet.fits (h : Beamlet ω x p f) : Fits f {x} := by
  obtain ⟨b,q,c,_,_,hc,e⟩ := h
  simp only [start_cis] at e
  exact ((kick_iff.mp hc).1.smul_left (fun y => cis (b⁻¹ * (q ⬝ᵥ y)))).congr
    (e.mono fun h => h.symm)

theorem Beamlet.reg (h : Beamlet ω x p f) (m : ℕ) (S : Set X) :
    Reg ω m f S := by
  obtain ⟨b,q,c,hb,hq,hc,e⟩ := h
  simp only [start_cis] at e
  intro y hy
  have n : b⁻¹ ≲[ω.poly] 1 := by ugrow [hb.lower]
  have j := (plane_jet n (near_budget hq) hy.budget).bilinear
    (ContinuousLinearMap.lsmul ℝ ℂ) ((hc.jets y).mono_budget ω.sub_le)
  simp only [one_mul] at j
  exact (j m).congr (e.mono fun h => EventuallyEq.of_eq h)

theorem Beamlet.scale (h : Beamlet ω x p f) {r : ℝ} (hr : 0 < r) :
    Beamlet ω x (r • p) f := by
  obtain ⟨b,q,c,hb,hq,hc,e⟩ := h
  refine ⟨r*b, r • q, c, ⟨?_,?_,?_⟩, (.smul (.const r) hq), hc, ?_⟩
  · ugrow [hr, hb.pos]
  · ugrow [hr, hb.small]
  · ugrow [hr, hb.lower]
  · simp only [start_cis] at e ⊢
    filter_upwards [e] with i e
    simpa only [smul_dotProduct, smul_eq_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left₀ hr.ne'] using e

theorem Front.scale (h : Front ω v x p) {r : ℝ} (hr : 0 < r) :
    Front ω v x (r • p) := by
  obtain ⟨hp, f, hf, ne⟩ := h
  exact ⟨smul_ne_zero hr.ne' hp, f, hf.scale hr, ne⟩

theorem FrontOf.scale (h : FrontOf ω u x p) {r : ℝ} (hr : 0 < r) :
    FrontOf ω u x (r • p) := by
  obtain ⟨hp, f, hf, ne⟩ := h
  exact ⟨smul_ne_zero hr.ne' hp, f, by simpa only [smul_neg] using hf.scale hr, ne⟩

theorem Front.not_safe (h : Front ω v x p) (m : ℕ) : ¬Safe ω v m {x} := by
  obtain ⟨_, f, hf, ne⟩ := h
  exact fun k => ne (k f hf.fits (hf.reg m _))

/-! ## Shifts -/

theorem Fits.shift {E : Type*} [Zero E] {f : Hy (X → E)} (h : Fits f S) (d : X)
    {T : Set X} (ht : ∀ x ∈ S, x - d ∈ T) : Fits (fun y => f (y + d)) T := by
  intro y hy
  obtain ⟨x, hx, n⟩ := h (y+d) (hy.mono fun hy =>
    tsupport_comp_subset_preimage f (continuous_id.add_const d) hy)
  refine ⟨x-d, ht x hx, ?_⟩
  simpa only [add_sub_cancel_right] using n.sub (.const d)

theorem Beamlet.shift (h : Beamlet ω x p f) (d : X) :
    Beamlet ω (x-d) p (fun y => f (y+d)) := by
  obtain ⟨b,q,c,hb,hq,hc,e⟩ := h
  let z : Hy ℂ := cis (b⁻¹ * (q ⬝ᵥ d))
  refine ⟨b, q, fun y => z • c (y+d), hb, hq, kick_iff.mpr ⟨?_,?_⟩, ?_⟩
  · exact ((kick_iff.mp hc).1.shift d (by rintro _ rfl; rfl)).smul_left (fun _ => z)
  · intro y _
    have hz : ‖z‖ ≲[ω.sub] 1 := by simp only [z, norm_cis]; exact .rfl
    have j := (AllJetAt.const hz).bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
      ((hc.jets _).comp_add_left (x := y) d)
    simp only [one_mul, add_comm d] at j
    exact j
  · simp only [start_cis] at e ⊢
    filter_upwards [e] with i e
    funext y
    simp only [e, dotProduct_add, mul_add, cis_add, mul_smul, z]

theorem Front.shift {d : X} {z : Hy ℂ} (h : Front ω v x p) (hv : Echo v z d)
    (hz : 1 ≲[ω.poly] ‖z‖) : Front ω v (x-d) p := by
  obtain ⟨hp, f, hf, ne⟩ := h
  refine ⟨hp, _, hf.shift d, fun k => ne ?_⟩
  have e : Ev (‖v (fun y => f (y+d))‖ = ‖z‖ * ‖v f‖) :=
    (hv f (hf.fits.mono (Set.subset_univ _))).mono fun e => by rw [e, norm_mul]
  unfold Cheap at *
  ugrow [k, e, hz]

theorem Front.shift_back {d : X} {z : Hy ℂ} (h : Front ω v x p) (hv : Echo v z d)
    (hz : ‖z‖ ≲[ω.poly] 1) : Front ω v (x+d) p := by
  obtain ⟨hp, f, hf, ne⟩ := h
  have j := hf.shift (-d)
  rw [sub_neg_eq_add] at j
  refine ⟨hp, _, j, fun k => ne ?_⟩
  have e := hv _ (j.fits.mono (Set.subset_univ _))
  simp only [add_neg_cancel_right] at e
  have l : Ev (‖v f‖ = ‖z‖ * ‖v (fun y => f (y + -d))‖) :=
    e.mono fun e => (congrArg norm e).trans (norm_mul ..)
  unfold Cheap at *
  ugrow [k, l, hz]

theorem FrontOf.shift (h : FrontOf ω u x p) (d : X) :
    FrontOf ω (fun y => u (y+d)) (x-d) p := by
  obtain ⟨hp, f, hf, ne⟩ := h
  refine ⟨hp, _, hf.shift d, fun k => ne ?_⟩
  have h (u f : Signal ι) :
      duality (fun y => u (y+d)) (fun y => f (y+d)) = duality u f :=
    integral_add_right_eq_self (fun y => u y ⬝ᵥ f y) d
  simpa only [h] using k

end

/-! ## Bilinear pairing

An auxiliary total extension of the integral so that bilinearity is unconditional.
-/

theorem exists_int : ∃ l : (X → ℂ) →ₗ[ℂ] ℂ, ∀ f, Integrable f → l f = ∫ x, f x := by
  let p : Submodule ℂ (X → ℂ) :=
    { carrier := {f | Integrable f volume}
      zero_mem' := integrable_zero _ _ _
      add_mem' := fun hf hg => Integrable.add hf hg
      smul_mem' := fun c _ hf => Integrable.smul c hf }
  let I : (↥p) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f.val x
      map_add' := fun f g => integral_add f.property g.property
      map_smul' := fun c f => integral_smul c f.val }
  obtain ⟨l, e⟩ := I.exists_extend
  exact ⟨l, fun f hf => LinearMap.congr_fun e ⟨f, hf⟩⟩

def L : (X → ℂ) →ₗ[ℂ] ℂ := exists_int.choose

public section

/-- Totalized volume pairing. -/
def pair (u : Signal ι) : Price ι where
  toFun f := L fun y => u y ⬝ᵥ f y
  map_add' f g := by
    simp only [Pi.add_apply, dotProduct_add]
    exact L.map_add (fun y => u y ⬝ᵥ f y) (fun y => u y ⬝ᵥ g y)
  map_smul' c f := by
    simp only [Pi.smul_apply, dotProduct_smul, RingHom.id_apply]
    exact L.map_smul c (fun y => u y ⬝ᵥ f y)

theorem pair_congr {f g u w : Signal ι} (h : ∀ y, u y ⬝ᵥ f y = w y ⬝ᵥ g y) :
    pair u f = pair w g :=
  congrArg L (funext h)

theorem pair_symm (u f : Signal ι) : pair u f = pair f u :=
  pair_congr fun y => dotProduct_comm (u y) (f y)

theorem pair_duality {u f : Signal ι} (h : Integrable (fun y => u y ⬝ᵥ f y)) :
    pair u f = duality u f :=
  exists_int.choose_spec _ h

theorem Fits.dot (hs : Fits f S) (u : Hy (Signal ι)) :
    Fits (fun y => u y ⬝ᵥ f y) S :=
  hs.of_subset (.of_forall (by
    intro i
    apply closure_mono
    intro y hy hf
    apply hy
    change u y ⬝ᵥ f y = 0
    rw [hf, dotProduct_zero]))

theorem Reg.dot (hu : Reg ω m u S) (hf : Reg ω m f S) :
    Reg ω m (fun y => u y ⬝ᵥ f y) S := by
  intro y hy
  have j := (hu y hy).bilinear dotL (hf y hy) (.const _)
  simp only [one_mul] at j
  exact j

theorem Mist.dot (hu : Mist ω m u S) (hf : Reg ω m f S) :
    Mist ω m (fun y => u y ⬝ᵥ f y) S := by
  intro y hy
  apply tiny_jet (hu y hy).tiny
  have j := (tiny_view (hu y hy)).bilinear dotL (hf y hy) (.const _)
  simp only [mul_one] at j
  exact j

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Hy (X → E)}

theorem Reg.cd (h : Reg ω m F S) (hs : Fits F S) : Ev (ContDiff ℝ m F) := by
  have j : Ev (∀ y, ContDiffAt ℝ m F y) := ev_forall.mpr fun y => (h.all hs y).cd
  exact j.mono fun j => contDiff_iff_contDiffAt.mpr j

theorem Reg.integrable (h : Reg ω m F S) (hs : Fits F S) : Ev (Integrable F) :=
  ((h.cd hs).and hs.hasCompactSupport).mono fun p =>
    p.1.continuous.integrable_of_hasCompactSupport p.2

theorem Fits.int_witness (hs : Fits F S) :
    ∃ y : Hy X, ‖∫ x, F x‖ ≲ ‖F y‖ := by
  obtain ⟨K, k, hk⟩ := hs.enclose'
  let C := volume.real K + 1
  have p : 0 < C := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  have j : Ev (∃ y, ‖∫ x, F x‖ ≤ C * ‖F y‖) := by
    filter_upwards [hk] with i hk
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hk h)))]
    by_contra! l
    have a := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := F) k.measure_lt_top (fun x _ => ((lt_div_iff₀' p).mpr (l x)).le)

    have hp := (mul_nonneg p.le (norm_nonneg _)).trans_lt (l 0)
    have b := a.trans_lt (mul_lt_mul_of_pos_left (show volume.real K < C from lt_add_one _)
      (div_pos hp p))
    rwa [div_mul_cancel₀ _ p.ne', lt_self_iff_false] at b
  obtain ⟨y, hy⟩ := ev_exists.mp j
  exact ⟨y, C, p, by simpa only [abs_norm] using hy⟩

theorem Reg.integral (h : Reg ω m F S) (hs : Fits F S) :
    ‖∫ x, F x‖ ≲[ω.poly] 1 := by
  obtain ⟨y, hy⟩ := hs.int_witness
  exact (ω.poly.of_bound hy).trans (h.all hs y).val

theorem Mist.integral (h : Mist ω m F S) (hs : Fits F S) :
    ‖∫ x, F x‖ ≺[ω.poly] 1 := by
  obtain ⟨y, hy⟩ := hs.int_witness
  exact fun k => (h.all hs y).tiny
    ((k.trans (ω.poly.of_bound hy)).trans (tiny_view (h.all hs y)).val)

end

theorem pair_eq (hu : Reg ω 0 u S) (hs : Fits f S) (hf : Reg ω 0 f S) :
    Ev (pair u f = duality u f) :=
  ((hu.dot hf).integrable (hs.dot u)).mono fun h => pair_duality h

theorem pair_cheap_iff (hu : Reg ω 0 u S) (hs : Fits f S) (hf : Reg ω 0 f S) :
    Cheap ω (pair u) f ↔ ‖duality u f‖ ≺[ω.poly] 1 := by
  have e : Ev (‖pair u f‖ = ‖duality u f‖) := (pair_eq hu hs hf).mono (fun h => congrArg norm h)
  unfold Cheap
  constructor <;> intro h <;> ugrow [h,e]

theorem pair_sound (hu : Reg ω 0 u S) : Sound ω (pair u) 0 S := by
  intro f hs hf
  have e : Ev (‖pair u f‖ = ‖duality u f‖) := (pair_eq hu hs hf).mono (fun h => congrArg norm h)
  have k : ‖duality u f‖ ≲[ω.poly] 1 := (hu.dot hf).integral (hs.dot u)
  ugrow [e,k]

theorem Mist.safe (hu : Mist ω 0 u S) : Safe ω (pair u) 0 S :=
  fun _ hs hf => (pair_cheap_iff hu.reg hs hf).mpr ((hu.dot hf).integral (hs.dot u))

theorem frontOf_iff (hu : Reg ω 0 u {x}) :
    FrontOf ω u x p ↔ Front ω (pair u) x (-p) := by
  constructor
  · rintro ⟨hp, f, hf, ne⟩
    exact ⟨neg_ne_zero.mpr hp, f, hf, fun k => ne ((pair_cheap_iff hu hf.fits
      (hf.reg 0 _)).mp k)⟩
  · rintro ⟨hp, f, hf, ne⟩
    exact ⟨neg_ne_zero.mp hp, f, hf, fun k => ne ((pair_cheap_iff hu hf.fits
      (hf.reg 0 _)).mpr k)⟩

theorem FrontOf.not_mist (h : FrontOf ω u x p) : ¬ Mist ω 0 u {x} :=
  fun hu => ((frontOf_iff hu.reg).mp h).not_safe 0 hu.safe

theorem FrontOf.shades (h : FrontOf ω u x p) : Shades u x := by
  by_contra k
  apply h.not_mist
  intro y hy
  exact tiny_gone ((ev_not.mpr fun j => k ⟨y,hy.near,j⟩).mono
    notMem_tsupport_iff_eventuallyEq.mp)

theorem pair_swap (u f : Hy (Signal ι)) :
    Cheap ω (pair u) f ↔ Cheap ω (pair f) u := by
  unfold Cheap
  conv_lhs => arg 2; ext; rw [pair_symm]

theorem pair_cheap (h : ¬FrontOf ω u x p) (hu : Reg ω 0 u {x}) (hp : p ≠ 0)
    (hf : Beamlet ω x (-p) f) : Cheap ω (pair f) u := by
  rw [pair_swap]
  by_contra k
  exact h ((frontOf_iff hu).mpr ⟨neg_ne_zero.mpr hp, _, hf, k⟩)

theorem FrontOf.price (h : FrontOf ω u x p) (hu : Reg ω 0 u {x}) :
    ∃ f : Hy (Signal ι), Beamlet ω x (-p) f ∧ ¬ Cheap ω (pair f) u := by
  obtain ⟨_, f, hf, k⟩ := (frontOf_iff hu).mp h
  exact ⟨f,hf,by rwa [pair_swap]⟩

theorem FrontOf.of_add (h : FrontOf ω (f + g) x p)
    (hf : Reg ω 0 f {x}) (hg : Reg ω 0 g {x}) :
    FrontOf ω f x p ∨ FrontOf ω g x p := by
  obtain ⟨_, k, ne⟩ := h.price (hf.add hg)
  by_contra j
  exact ne ((pair_cheap (fun l => j (.inl l)) hf h.1 k).add
    (pair_cheap (fun l => j (.inr l)) hg h.1 k))

theorem FrontOf.of_sub (h : FrontOf ω (f - g) x p)
    (hf : Reg ω 0 f {x}) (hg : Reg ω 0 g {x}) :
    FrontOf ω f x p ∨ FrontOf ω g x p := by
  obtain ⟨_, k, ne⟩ := h.price (hf.sub hg)
  by_contra j
  exact ne ((pair_cheap (fun l => j (.inl l)) hf h.1 k).sub
    (pair_cheap (fun l => j (.inr l)) hg h.1 k))

theorem FrontOf.transfer (h : FrontOf ω f x p) (hg : Reg ω 0 g {x}) (he : Mist ω 0 (f-g) {x}) :
    FrontOf ω g x p := by
  have k : FrontOf ω (f-g + g) x p := by simpa only [sub_add_cancel] using h
  exact (k.of_add he.reg hg).resolve_left fun l => l.not_mist he

theorem FrontOf.no_zero : ¬ FrontOf (ι := ι) ω 0 x p :=
  fun h => h.not_mist fun _ _ => tiny_gone (.of_forall EventuallyEq.rfl)

theorem FrontOf.of_neg (h : FrontOf ω (-f) x p) (hf : Reg ω 0 f {x}) :
    FrontOf ω f x p := by
  have k : FrontOf ω (0 - f) x p := by simpa only [zero_sub] using h
  exact (k.of_sub .zero hf).resolve_left no_zero

theorem FrontOf.congr (h : FrontOf ω f x p)
    (e : ∀ y : Hy X, Near (𝓝 x) y → Ev (f y = g y)) :
    FrontOf ω g x p := by
  obtain ⟨hp, c, hc, ne⟩ := h
  refine ⟨hp, c, hc, fun k => ne ?_⟩
  have j : Ev (∀ y, f y ⬝ᵥ c y = g y ⬝ᵥ c y) := by
    refine ev_forall.mpr fun y => ?_
    by_cases hy : Here {x} y
    · exact (e y hy.near).mono fun e => by rw [e]
    filter_upwards [hc.fits.gone hy] with i hi
    rw [show c y = 0 from hi.self_of_nhds, dotProduct_zero, dotProduct_zero]
  have j' : Ev (‖duality f c‖ = ‖duality g c‖) :=
    j.mono fun j => by simp only [duality, j]
  ugrow [k,j']

/-- Apply a fixed indexing of a finite sum. -/
theorem Reg.sum {J : Type*} (s : Finset J) {u : Hy (J → Signal ι)}
    (hu : ∀ j ∈ s, Reg ω m (u j) S) :
    Reg ω m (fun y => ∑ j ∈ s, u j y) S :=
  fun y hy => JetAt.sum (f := u) fun j hj => hu j hj y hy

theorem FrontOf.of_sum {J : Type*} {s : Finset J} {u : Hy (J → Signal ι)}
    (h : FrontOf ω (fun y => ∑ j ∈ s, u j y) x p) (hu : ∀ j ∈ s, Reg ω 0 (u j) {x}) :
    ∃ j ∈ s, FrontOf ω (u j) x p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty] at h
    exact (no_zero h).elim
  | @insert i s hi ih =>
    have k : ∀ j ∈ s, Reg ω 0 (u j) {x} := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi] at h
    change FrontOf ω (u i + fun y => ∑ j ∈ s, u j y) x p at h
    rcases h.of_add (hu i (Finset.mem_insert_self ..)) (.sum s k) with h|h
    · exact ⟨i, Finset.mem_insert_self .., h⟩
    · obtain ⟨j,hj,l⟩ := ih h k
      exact ⟨j, Finset.mem_insert_of_mem hj, l⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (B : E →L[ℝ] (ι → ℂ) →L[ℝ] (ι → ℂ)) {a : Hy (X → E)}

theorem Reg.action (ha : Reg ω m a S) (hu : Reg ω m u S) :
    Reg ω m (fun y => B (a y) (u y)) S :=
  fun y hy => by simpa only [one_mul] using (ha y hy).bilinear B (hu y hy) (.const _)

theorem kick_action (ha : Slow ω a {x}) (hu : Kick ω.sub x u) :
    Kick ω.sub x (fun y => B (a y) (u y)) := by
  obtain ⟨hs,h⟩ := kick_iff.mp hu
  refine kick_iff.mpr ⟨hs.of_subset ?_, ?_⟩
  · refine .of_forall ?_
    intro i
    apply closure_mono
    intro y hy hf
    exact hy (by change B (a y) (u y) = _; rw [hf, map_zero])
  · intro y hy
    simpa only [one_mul] using (ha y hy).bilinear B (h y hy)

theorem Beamlet.action (hf : Beamlet ω x p f) (ha : Slow ω a {x})
    (hb : ∀ z (c : ℂ) y, B z (c • y) = c • B z y) :
    Beamlet ω x p (fun y => B (a y) (f y)) := by
  obtain ⟨b,q,c,hb',hq,hc,e⟩ := hf
  refine ⟨b,q,_,hb',hq,kick_action B ha hc, e.mono fun e => ?_⟩
  funext y
  simp only [e,start,hb]

theorem FrontOf.of_action (h : FrontOf ω (fun y => B (a y) (u y)) x p)
    (T : E →L[ℝ] (ι → ℂ) →L[ℝ] (ι → ℂ))
    (e : ∀ z y w, B z y ⬝ᵥ w = y ⬝ᵥ T z w)
    (t : ∀ z (c : ℂ) y, T z (c • y) = c • T z y) (ha : Slow ω a {x}) :
    FrontOf ω u x p := by
  obtain ⟨hp, f, hf, ne⟩ := h
  exact ⟨hp, _, hf.action T ha t, by simpa only [duality,e] using ne⟩

end

open ContinuousLinearMap

theorem FrontOf.of_smul {a : Hy (X → ℝ)} (h : FrontOf ω (fun y => a y • u y) x p)
    (ha : Slow ω a {x}) : FrontOf ω u x p :=
  FrontOf.of_action (lsmul ℝ ℝ) h (lsmul ℝ ℝ)
    (fun z y w => (smul_dotProduct z y w).trans (dotProduct_smul z y w).symm)
    (fun z c y => smul_comm z c y) ha

@[expose] def mvL : Matrix ι ι ℂ →L[ℝ] (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  bundle₂ Matrix.mulVec Matrix.add_mulVec
    (fun _ _ _ => Matrix.smul_mulVec ..) Matrix.mulVec_add
    (fun _ _ _ => Matrix.mulVec_smul ..)

theorem FrontOf.of_matrix {a : Hy (X → Matrix ι ι ℂ)}
    (h : FrontOf ω (fun y => a y *ᵥ u y) x p)
    (ha : Slow ω a {x}) : FrontOf ω u x p :=
  FrontOf.of_action mvL h mtL mt_pair (fun _ _ _ => Matrix.mulVec_smul ..) ha

/-! ## Differentiation -/

theorem Fits.pd (hf : Fits f S) (i : Fin 4) : Fits (pd i f) S :=
  hf.of_subset (.of_forall fun h => tsupport_fderiv_apply_subset ℝ _ h)

abbrev plane (b : ℝ) (q : X) (f : Signal ι) := start b (q ⬝ᵥ ·) f

@[expose] def transportCoeff (b : ℝ) (q : X) (i : Fin 4) (f : Signal ι) : Signal ι :=
  b • pd i f + (Complex.I * q i) • f

theorem pd_plane {b : ℝ} (hb : b ≠ 0) (q : X) (i : Fin 4) (f : Signal ι)
    (hf : Differentiable ℝ f) :
    b • pd i (plane b q f) = plane b q (transportCoeff b q i f) := by
  let r : X →L[ℝ] ℂ := (Complex.I * ↑(b⁻¹ : ℝ)) • Complex.ofRealCLM.comp (dotX q)
  have e : r (Pi.single i 1) = (Complex.I * ↑(b⁻¹ : ℝ)) * q i := by
    change (Complex.I * ↑(b⁻¹ : ℝ)) * ↑(q ⬝ᵥ Pi.single i 1) = _
    rw [dotProduct_single, mul_one]
  funext y
  change b • pd i ((fun y => Complex.exp (r y)) • f) y =
    Complex.exp (r y) • (b • pd i f y + (Complex.I * q i) • f y)
  rw [pd, (r.hasFDerivAt.cexp.smul (hf y).hasFDerivAt).fderiv]

  change b • (Complex.exp (r y) • pd i f y +
    (Complex.exp (r y) * r (Pi.single i 1)) • f y) = _
  rw [e, mul_smul, smul_add, smul_add, smul_comm b (Complex.exp _),
    smul_comm b (Complex.exp _) (_ • _),
    ←Complex.coe_smul b (_ • _), ←mul_smul (b : ℂ)]

  rw [←mul_assoc, mul_comm Complex.I, ←mul_assoc, ←Complex.ofReal_mul,
    mul_inv_cancel₀ hb, Complex.ofReal_one, one_mul]

theorem kick_diff (hf : Kick ω.sub x f) : Ev (Differentiable ℝ f) := by
  obtain ⟨s, h⟩ := kick_iff.mp hf
  exact ((h.reg 1).cd s).mono fun j => j.differentiable (by decide)

theorem ev_pd_plane (hb : Mid ω b) (q : Hy X) (i : Fin 4) (hf : Kick ω.sub x f) :
    Ev (b • pd i (plane b q f) = plane b q (transportCoeff b q i f)) :=
  (hb.pos.and (kick_diff hf)).mono fun p => pd_plane p.1.ne' _ _ _ p.2

theorem kick_add (hf : Kick ω.sub x f) (hg : Kick ω.sub x g) :
    Kick ω.sub x (f+g) := by
  obtain ⟨s,h⟩ := kick_iff.mp hf
  obtain ⟨t,k⟩ := kick_iff.mp hg
  exact kick_iff.mpr ⟨s.add t, h.add k⟩

theorem kick_transport (hb : Mid ω b) (hq : Near (𝓝 p) q) (i : Fin 4) (hf : Kick ω.sub x f) :
    Kick ω.sub x (transportCoeff b q i f) := by
  obtain ⟨s,h⟩ := kick_iff.mp hf
  apply kick_add
  · exact kick_action (lsmul ℝ ℝ)
      (a := fun _ => b) (fun _ _ => .const (by ugrow [hb.small]))
      (kick_iff.mpr ⟨s.pd i, h.pd i⟩)

  · have n := (Near.const Complex.I).mul
      ((hq.apply i).map_nhds Complex.continuous_ofReal.continuousAt)
    exact kick_action (lsmul ℝ ℂ)
      (a := fun _ => Complex.I * q i) (fun _ _ => .const (near_budget n)) hf

theorem Beamlet.pd (h : Beamlet ω x p f) (i : Fin 4) :
    ∃ b : Hy ℝ, Mid ω b ∧ Beamlet ω x p (b • pd i f) := by
  obtain ⟨b,q,c,hb,hq,hc,e⟩ := h
  refine ⟨b,hb,b,q,_,hb,hq,kick_transport hb hq i hc,?_⟩
  filter_upwards [e, ev_pd_plane hb q i hc] with i e j
  rw [e]
  exact j

theorem duality_pd (hu : Reg ω 1 u S) (hs : Fits f S) (hf : Reg ω 1 f S) (i : Fin 4) :
    Ev (duality u (pd i f) = -duality (pd i u) f) := by
  have d : Ev (∀ y ∈ tsupport f, DifferentiableAt ℝ u y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy =>
      (hu y (hs y hy)).cd.mono fun h => h.differentiableAt (by decide)
  filter_upwards [d, hf.cd hs,
    ((hu.pd i).dot (hf.le (Nat.zero_le 1))).integrable (hs.dot _),
    ((hu.le (Nat.zero_le 1)).dot (hf.pd i)).integrable ((hs.pd i).dot _),
    (hu.dot hf).integrable (hs.dot _)] with _ d cd i₁ i₂ i₃
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := dotL) (f := u) (g := f) (v := Pi.single i 1)
    i₁ i₂ i₃ d (fun y _ => cd.differentiable (by decide) y)

theorem FrontOf.of_pd {i : Fin 4} (h : FrontOf ω (pd i u) x p) (hu : Reg ω 1 u {x}) :
    FrontOf ω u x p := by
  obtain ⟨hp,f,hf,k⟩ := h
  obtain ⟨b,hb,j⟩ := hf.pd i
  refine ⟨hp,_,j,fun ne => k ?_⟩
  have e : Ev (‖duality u (b • pd i f)‖ = ‖b‖ * ‖duality (pd i u) f‖) :=
    (duality_pd hu hf.fits (hf.reg 1 _) i).mono fun e => by
      unfold duality at *
      simp only [Pi.smul_apply, dotProduct_smul, integral_smul, norm_smul, e, norm_neg]
  ugrow [hb.lower,e,ne]

/-- Package absence with regularity, to manipulate local differential expressions. -/
@[expose] def Clear (ω : Scale) (m : ℕ) (u : Hy (Signal ι)) (x p : X) : Prop :=
  Reg ω m u {x} ∧ ¬ FrontOf ω u x p

namespace Clear

theorem le (h : Clear ω m u x p) {n} (hn : n ≤ m) : Clear ω n u x p :=
  ⟨h.1.le hn, h.2⟩

theorem pd (h : Clear ω (m+1) u x p) (i : Fin 4) : Clear ω m (pd i u) x p :=
  ⟨h.1.pd i, fun j => h.2 (j.of_pd (h.1.le (Nat.succ_le_succ (Nat.zero_le _))))⟩

theorem add (h : Clear ω m f x p) (k : Clear ω m g x p) :
    Clear ω m (f + g) x p :=
  ⟨h.1.add k.1, fun j =>
    (j.of_add (h.1.le (Nat.zero_le _)) (k.1.le (Nat.zero_le _))).elim h.2 k.2⟩

theorem sub (h : Clear ω m f x p) (k : Clear ω m g x p) :
    Clear ω m (f - g) x p :=
  ⟨h.1.sub k.1, fun j =>
    (j.of_sub (h.1.le (Nat.zero_le _)) (k.1.le (Nat.zero_le _))).elim h.2 k.2⟩

theorem neg (h : Clear ω m f x p) : Clear ω m (-f) x p :=
  ⟨fun y hy => (h.1 y hy).neg, fun j => h.2 (j.of_neg (h.1.le (Nat.zero_le _)))⟩

theorem smul {a : Hy (X → ℝ)} (h : Clear ω m f x p) (ha : Slow ω a {x}) :
    Clear ω m (fun y => a y • f y) x p :=
  ⟨(ha.reg m).smul h.1, fun j => h.2 (j.of_smul ha)⟩

theorem matrix {a : Hy (X → Matrix ι ι ℂ)} (h : Clear ω m f x p) (ha : Slow ω a {x}) :
    Clear ω m (fun y => a y *ᵥ f y) x p :=
  ⟨Reg.action mvL (ha.reg m) h.1, fun j => h.2 (j.of_matrix ha)⟩

theorem sum {J : Type*} {s : Finset J} (u : Hy (J → Signal ι))
    (h : ∀ j ∈ s, Clear ω m (u j) x p) : Clear ω m (fun y => ∑ j ∈ s, u j y) x p := by
  refine ⟨Reg.sum s (fun j hj => (h j hj).1), fun k => ?_⟩
  obtain ⟨j,hj,l⟩ := k.of_sum (fun j hj => (h j hj).1.le (Nat.zero_le _))
  exact (h j hj).2 l

end Clear

theorem Slow.aij (h : Slow ω e S) (i j : Fin 4) :
    Slow ω (fun y => (e y).a i j) S :=
  fun y hy => (h y hy).fst.map ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap)

theorem Slow.bi (h : Slow ω e S) (i : Fin 4) : Slow ω (fun y => (e y).b i) S :=
  fun y hy => (h y hy).snd.fst.apply i

theorem Slow.c (h : Slow ω e S) : Slow ω (fun y => (e y).c) S :=
  fun y hy => (h y hy).snd.snd

theorem Clear.wave_slow (h : Clear ω (m+2) u x p) (he : Slow ω e {x}) :
    Clear ω m (wave e u) x p := by
  have ha := Clear.sum (s := Finset.univ)
    (fun i y => ∑ j, (e y).a i j • SmoothBranching.pd i (SmoothBranching.pd j u) y)
    (fun i _ => Clear.sum (fun j y => (e y).a i j • SmoothBranching.pd i (SmoothBranching.pd j u) y)
      (fun j _ => ((h.pd j).pd i).smul (he.aij i j)))
  have hb := Clear.sum (s := Finset.univ) (fun i y => (e y).b i *ᵥ SmoothBranching.pd i u y)
    (fun i _ => ((h.pd i).le (Nat.le_succ m)).matrix (he.bi i))
  exact (ha.add (hb.add ((h.le (Nat.le_add_right m 2)).matrix he.c))).neg

theorem Clear.wave (h : Clear ω (m+2) u x p) (he : Soft ω m e {x}) :
    Clear ω m (wave e u) x p := by
  obtain ⟨d,hds,hd⟩ := he x rfl
  have k := h.wave_slow hds
  refine ⟨h.1.wave he.reg, fun j => k.2 ?_⟩
  exact j.transfer (k.1.le (Nat.zero_le _)) ((hd.wave_diff h.1).le (Nat.zero_le _))

theorem impl_of_wave (h : FrontOf ω (wave e u) x p) (he : Soft ω 0 e {x})
    (hu : Reg ω 2 u {x}) : FrontOf ω u x p := by
  by_contra k
  exact (Clear.wave ⟨hu,k⟩ he).2 h

end

/-! ## Ellipticity

Here we divide the launch by the clean principal symbol. Applying the operator to
this new plane test (times wavelength squared) leaves a test gaining a wavelength,
still in the same class after removing that factor. Iterating gives negligibility.
-/

namespace Elliptic

open ContinuousLinearMap

def sym (e : Eqn ι) (q : X) (y : X) : ℝ :=
  q ⬝ᵥ ((e y).a *ᵥ q)

def err₂ (b : ℝ) (q : X) (i j : Fin 4) (f : Signal ι) : Signal ι :=
  pd i (transportCoeff b q j f) + (Complex.I * q i) • pd j f

def loss (b : ℝ) (q : X) (e : Eqn ι) (f : Signal ι) : Signal ι :=
  fun y => (∑ i, ∑ j, (e y).a i j • err₂ b q i j f y)
    + ((∑ i, (e y).b i *ᵥ transportCoeff b q i f y)
    + b • ((e y).c *ᵥ f y))

theorem err₂_eq (b : ℝ) (q : X) (f : Signal ι) (i j : Fin 4) :
    transportCoeff b q i (transportCoeff b q j f) =
      b • err₂ b q i j f - (q i * q j) • f := by
  rw [err₂, transportCoeff]
  conv_lhs => rhs; rw [transportCoeff, smul_add, smul_comm _ b, smul_smul]

  rw [mul_mul_mul_comm, Complex.I_mul_I, neg_one_mul, ← Complex.ofReal_mul,
    neg_smul, Complex.coe_smul, smul_add, sub_eq_add_neg, add_assoc]

theorem identity_at (b : ℝ) (q : X) (e : Eqn ι) (f u : Signal ι) (y : X) (z : ℂ)
    (h : u y = z • f y)
    (hu : ∀ i, b • pd i u y = z • transportCoeff b q i f y)
    (hv : ∀ i j, b • b • pd i (pd j u) y =
      z • transportCoeff b q i (transportCoeff b q j f) y) :
    b • b • wave e u y = z • (sym e q y • f y) - b • z • loss b q e f y := by
  change b • b • -(
      (∑ i, ∑ j, (e y).a i j • pd i (pd j u) y)
      + ((∑ i, (e y).b i *ᵥ pd i u y) + (e y).c *ᵥ u y)) = _
  have ij (i j : Fin 4) :
      b • b • (e y).a i j • pd i (pd j u) y =
      b • z • (e y).a i j • err₂ b q i j f y - z • (q i * ((e y).a i j * q j)) • f y := by
    rw [smul_comm b ((e y).a i j), smul_comm b ((e y).a i j),
      hv, err₂_eq, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_comm _ z,
      smul_sub, smul_sub, smul_comm _ b, smul_comm z b, smul_smul ((e y).a i j) (q i*q j),
      mul_left_comm ((e y).a i j)]

  have low (i : Fin 4) : b • ((e y).b i *ᵥ pd i u y) =
      z • ((e y).b i *ᵥ transportCoeff b q i f y) := by
    rw [← Matrix.mulVec_smul, hu, Matrix.mulVec_smul]
  have pot : b • ((e y).c *ᵥ u y) = z • b • ((e y).c *ᵥ f y) := by
    rw [h, Matrix.mulVec_smul, smul_comm]
  have sy : sym e q y = ∑ i, ∑ j, q i * ((e y).a i j * q j) := by
    simp only [sym, dotProduct, Matrix.mulVec, Finset.mul_sum]
  simp only [smul_neg, smul_add, Finset.smul_sum, ij, low, pot, loss, sy, Finset.sum_smul,
    Finset.sum_sub_distrib]
  abel

theorem identity (hb : Mid ω b) (hq : Near (𝓝 p) q) (hf : Kick ω.sub x f)
    (e : Hy (Eqn ι)) :
    Ev (b • b • wave e (plane b q f) =
      plane b q (fun y => sym e q y • f y) - b • plane b q (loss b q e f)) := by
  have d : Ev (∀ i, Differentiable ℝ (transportCoeff b q i f)) := by
    exact Filter.eventually_all.mpr (fun i => kick_diff (kick_transport hb hq i hf))

  filter_upwards [hb.pos, d, kick_diff hf] with _ bp d f'
  have h i := pd_plane bp.ne' q i f f'
  funext y
  let z := Complex.exp (Complex.I * ↑(b⁻¹ : ℝ) * ↑(q ⬝ᵥ y))
  refine identity_at b q e f _ y z rfl (fun i => congrFun (h i) y) ?_
  intro i j
  have g := pd_plane bp.ne' q i _ (d j)
  rw [←h j] at g
  have aux : pd i (b • pd j (plane b q f)) = b • pd i (pd j (plane b q f)) := by
    funext x
    rw [pd, fderiv_const_smul_field]
    rfl
  rw [aux] at g
  exact congrFun g y

local notation "K" => Kick ω.sub x

theorem pdK (i : Fin 4) (h : K f) : K (pd i f) := by
  obtain ⟨s,k⟩ := kick_iff.mp h
  exact kick_iff.mpr ⟨s.pd i, k.pd i⟩

theorem sumK {u : Hy (Fin 4 → Signal ι)} (s : Finset (Fin 4)) (h : ∀ i, K (u i)) :
    K (fun y => ∑ i ∈ s, u i y) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine kick_iff.mpr ⟨?_, .zero⟩
    change Fits (E := ι → ℂ) 0 {x}
    exact .of_compact isCompact_singleton (.of_forall (by
      intro
      rw [tsupport_zero]; exact Set.empty_subset _))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact kick_add (h i) ih

theorem lossK (hb : Mid ω b) (hq : Near (𝓝 p) q) (he : Slow ω e {x}) (hf : K f) :
    K (loss b q e f) := by
  have kt i := kick_transport hb hq i hf
  have er i j : K (err₂ b q i j f) := by
    have n := (Near.const Complex.I).mul
      ((hq.apply i).map_nhds Complex.continuous_ofReal.continuousAt)
    exact kick_add (pdK i (kt j)) (kick_action (lsmul ℝ ℂ) (a := fun _ => Complex.I * q i)
      (fun _ _ => .const (near_budget n)) (pdK j hf))
  have aa := sumK (u := fun i y => ∑ j, (e y).a i j • err₂ b q i j f y)
    Finset.univ (fun i => sumK (u := fun j y => _)
      Finset.univ (fun j => kick_action (lsmul ℝ ℝ) (he.aij i j) (er i j)))
  have bb := sumK Finset.univ (fun i => kick_action mvL (he.bi i) (kt i))
  exact kick_add aa (kick_add bb (kick_action (lsmul ℝ ℝ) (a := fun _ => b)
    (fun _ _ => .const (by ugrow [hb.small])) (kick_action mvL he.c hf)))

def mvX : Mat 4 4 →L[ℝ] X →L[ℝ] X :=
  bundle₂ Matrix.mulVec Matrix.add_mulVec
    (fun _ _ _ => Matrix.smul_mulVec ..) Matrix.mulVec_add
    (fun _ _ _ => Matrix.mulVec_smul ..)

variable {a : Mat 4 4}

theorem divide (he : Slow ω e {x}) (ha : ∀ y : Hy X, Near (𝓝 x) y → Near (𝓝 a) (e y).a)
    (hn : p ⬝ᵥ (a *ᵥ p) ≠ 0) (hq : Near (𝓝 p) q) (hf : K f) :
    ∃ g : Hy (Signal ι), K g ∧ Ev ((fun y => sym e q y • g y) = f) := by
  have near (y : Hy X) (hy : Near (𝓝 x) y) :
      Near (𝓝 (p ⬝ᵥ (a *ᵥ p))) (sym e q y) :=
    ((Near.const dotX).clm_apply hq).clm_apply (((Near.const mvX).clm_apply (ha y hy)).clm_apply hq)
  have slow : Slow ω (fun y => (sym e q y)⁻¹) {x} := by
    intro y hy
    have j : AllJetAt ω.sub 1 (fun _ => q) y := .const (near_budget hq)
    have t : AllJetAt ω.sub 1 (sym e q) y := by
      have l := j.bilinear dotX ((he y hy).fst.bilinear mvX j)
      simp only [one_mul] at l
      exact l
    exact t.comp_left (.of_near (contDiffAt_inv ℝ hn) (near y hy.near))
  refine ⟨_, kick_action (lsmul ℝ ℝ) slow hf, ?_⟩

  have s := (kick_iff.mp hf).1
  exact ((s.smul_left (fun y => (sym e q y)⁻¹)).smul_left (sym e q)).eq s fun y hy =>
    ((near y hy.near).ev_ne (.const _) hn).mono fun ne => smul_inv_smul₀ ne _

theorem bound (hv : Sound ω v m {x}) (hb : Mid ω b) (hq : Near (𝓝 p) q) :
    ∃ n : ℕ, ∀ f : Hy (Signal ι), K f → Ev (‖v (plane b q f)‖ ≤ ω.K ^ n) := by
  by_contra! h
  obtain ⟨N,hN,j⟩ := overspill (fun n => ∃ f : Signal ι,
    tsupport f ⊆ Metric.ball x ((n:ℝ)+1)⁻¹ ∧
    (∀ y, ContDiffAt ℝ m f y ∧ jnorm m f y ≤ ω.K) ∧
    ¬‖v (plane b q f)‖ ≤ ω.K ^ n) (fun n => by
      obtain ⟨f,hf,k⟩ := h n
      refine ev_exists.mpr ⟨f,
        ((kick_iff.mp hf).1.pt (Metric.ball_mem_nhds x (by positivity))).and
          (Ev.and ?_ (ev_not.mpr k))⟩
      refine ev_forall.mpr fun y => (hf.jets y m).cd.and ?_
      ugrow [(hf.jets y m).bound, ω.K_sub, ω.K_pos])
  obtain ⟨f,j⟩ := ev_exists.mp j

  have r : Near (𝓝 0) (((N:ℝ)+1)⁻¹) := hN.map (by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have s : Fits f {x} := by
    intro y hy
    refine here_pt (Metric.tendsto_nhds.mpr fun ε hp => ?_)
    filter_upwards [r.ev_lt (.const _) hp, j.left, hy] with i l k hy
    exact (Metric.mem_ball.mp (k hy)).trans l
  have fr : Reg ω m f {x} :=
    fun y _ => JetAt.of_bound ω.K_poly.1 (j.right.left.all y)
  have ar : Reg ω m (fun y => cis (b⁻¹ * (q ⬝ᵥ y))) {x} :=
    fun y hy => plane_jet (by ugrow [hb.lower]) (near_budget hq) hy.budget m
  have k : ‖v (plane b q f)‖ ≲[ω.poly] 1 := by
    simp only [plane, start_cis]
    exact hv _ (s.smul_left _) (Reg.action (lsmul ℝ ℂ) ar fr)
  obtain ⟨n,l⟩ := ω.poly_iff.mp k
  simp only [abs_norm, abs_one, mul_one] at l
  apply ev_not.mp j.right.right
  filter_upwards [l, ω.huge.one_lt, near_atTop.mp hN n] with i l p n
  exact l.trans (pow_le_pow_right₀ p.le n)

theorem b_pow (hb : Mid ω b) (N : ℕ) : b ^ N ≐[ω.poly] 1 := by
  induction N with
  | zero => ugrow []
  | succ n ih => simp only [pow_succ]; ugrow [hb.poly, ih]

theorem absent (hv : Sound ω v m {x}) (hs : Solves ω v e m {x}) (he : Slow ω e {x})
    (ha : ∀ y : Hy X, Near (𝓝 x) y → Near (𝓝 a) (e y).a)
    (hn : p ⬝ᵥ (a *ᵥ p) ≠ 0) : ¬Front ω v x p := by
  rintro ⟨_,u,⟨b,q,c,hb,hq,hc,eq⟩,k⟩
  obtain ⟨n,l⟩ := bound hv hb hq
  have t (N : ℕ) (f : Hy (Signal ι)) (hf : K f) :
      ‖v (plane b q f)‖ ≲[ω.sub] b^N * ω.K^n := by
    induction N generalizing f with
    | zero =>
      simp only [pow_zero, one_mul]
      ugrow [l f hf]
    | succ N ih =>
      obtain ⟨g,hg,eg⟩ := divide he ha hn hq hf
      have j := beamlet_start hb hq hg
      have t : ‖v (wave e (plane b q g))‖ ≺[ω.poly] 1 :=
        hs _ j.fits (j.reg _ _)
      have lg := ih _ (lossK hb hq he hg)
      have ineq : Ev (‖v (plane b q f)‖ ≤ ‖b‖ * (‖b‖ * ‖v (wave e (plane b q g))‖) +
          ‖b‖ * ‖v (plane b q (loss b q e g))‖) := by
        filter_upwards [eg, identity hb hq hg e] with i k h
        rw [k] at h
        rw [← eq_sub_iff_add_eq.mp h]
        rw [map_add]
        exact (norm_add_le _ _).trans (by simp only [LinearMap.map_smul_of_tower, norm_smul, le_refl])
      have p : b ^ N ≐[ω.poly] 1 := by
        exact b_pow hb _
      simp only [pow_succ]
      ugrow [t, lg, ineq, p, hb.poly, ω.Kpow_poly n, ω.sub_le]
  have cheap : Cheap ω v (plane b q c) :=
    hb.negl_of_poly (ω.Kpow_poly n).1 (fun N => t N _ hc)
  exact k (cheap.congr (eq.mono fun h => h.symm))

end Elliptic

public theorem impl_characteristic {a : Mat 4 4} (h : Front ω v x p) (hv : Sound ω v m {x})
    (hs : Solves ω v e m {x}) (he : Soft ω m e {x})
    (ha : ∀ y : Hy X, Near (𝓝 x) y → Near (𝓝 a) (e y).a) :
    p ⬝ᵥ (a *ᵥ p) = 0 := by
  obtain ⟨d,k,l⟩ := he x rfl
  by_contra hn
  refine Elliptic.absent hv (hs.change hv l) k ?_ hn h
  intro y hy
  have n : Near (𝓝 0) (e y - d y) :=
    near_iff.mpr (by simpa only [sub_zero, Pi.sub_apply] using (l.val y (here_pt hy)).strict)
  have n' : Near (𝓝 0) ((e y).a - (d y).a) := n.fst
  simpa only [sub_zero, sub_sub_cancel] using (ha y hy).sub n'

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual
