module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Low
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Fringe
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

/-!
# Entrance to the inner face

Prescribe just inner limits of a regular lift, both for the inner
leading-response calculation and for the offset reading used in the
low-order laws.

* `Inlay`: limit of a story, a state `u`.
* `normal`: order-zero interior normal operator on it, giving
  the response `Image` against any background fit to order two.
* `frond`: the limit for the pin starter of Fringe: mean and
  amplitude zero, phase encoding the prescribed dome shift. The
  normal operator annihilates this state on the required set.
* `Tilt`: leading phase of such a frond. Yields `TintSky`.

Then build the lift. The input, `Cache`, has the decay and screen
property of an inner solution. `plant` lifts it. Key points:

* `bury` injects an inner profile through the substitution x ↦ x/b⁴,
  with a cutoff localizing near the axis. An inverse-radius gain makes
  this appear on the outer side only four orders later.
* For wave, subtract off `rind`: the inner contribution from a
  Fringe lift of a free outgoing wave. The difference can then be
  treated by `bury`, without disturbing that outer wave.
* `Cache.silent`: near focus at cold points the ray of this
  substitution is off both caps, so the stipulated rapid decay of
  the inner wave gives outer flatness.
* `Cache.image`, `.cue`, `.bolt`, `.seen`, `.dark`: effectiveness and
  bookkeeping.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open SmoothBranching.Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Shop Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Cove hiding diamond
open SmoothBranching.Stab.Laser.Columns

variable {c : Cove} {p : Pier} {d : ℝ} {z : V 4} {n m : ℕ}

lemma Expands.limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g : ℕ → ℝ → E} {u : E} (h : Expands f g)
    (hl : Tendsto f (𝓝[≠] 0) (𝓝 u)) (ℓ : ℝ) : g 0 ℓ = u := by
  have ht : Tendsto Real.exp atBot (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨Real.tendsto_exp_atBot, Eventually.of_forall fun _ => Real.exp_ne_zero _⟩
  have hz := ((hl.sub h.leading.err.tendsto).sub_const u).comp ht
  obtain ⟨_,hp⟩ := h.leading.poly
  exact sub_eq_zero.mp ((hp.sub (P1.const u)).eq_zero_of_tendsto_atBot
    (by simpa [Function.comp_def] using hz) ℓ)

structure Inlay (d : ℝ) (H : Story) (u : State) : Prop where
  mean (z : V 4) : slab d z →
    Tendsto (fun b ↦ (H b).1 (sh (b^4) z)) (𝓝[≠] 0) (𝓝 (u.1 z))
  phase (i) (z : V 4) : fringeZone d z →
    Tendsto (fun b ↦ (H b).2.1 i (sh (b^4) z) / b^4) (𝓝[≠] 0) (𝓝 (u.2.1 i z))
  wave (z : V 4) (θ) : slab d z →
    Tendsto (fun b ↦ b^4 • (H b).2.2 (sh (b^4) z, θ)) (𝓝[≠] 0) (𝓝 (u.2.2 (z,θ)))

def innerField (u : State) (t : ℝ) (x : V 4) : Ten ℝ :=
  u.1 (tx t (sp x)) + u.2.2 (tx t (sp x), x 0 + innerPhase (sp x))

def radial (ψ : PhaseFn) (z : V 4) :=
  fderiv ℝ ψ z (tx 0 (dir (sp z)))

namespace Cove
open Stabilization

def factorE (c : Cove) (i : Half) (t : ℝ) := -2 * i.sign * c.factor t

def normal (c : Cove) (u : State) : Res :=
  (fun i z ↦ c.factorE i (z 0) * radial (u.2.1 i) z + c.innerTilt i z (u.1 z),
   fun (z,θ) ↦ (-c.factor (z 0)) • surface (innerField u (z 0))
     (tx (θ - innerPhase (sp z)) (sp z)))

variable {D H : Story} {u : State}

lemma Free.U_var {r : Roll duo} (h : c.Free d m r) (hz : slab d z) (T : ℝ) :
    column r.U true 0 (z,T) = column r.M true 0 z + column r.A true 0 (z,T + innerPhase (sp z)) := by
  let f (w : duo × ℝ) := r.A (w.1,z,w.2)
  let a p := T + r.χ (p,z)
  have hc : ContDiffAt ℝ ∞ a 0 := contDiffAt_const.add (cd_fix (h.χs hz))
  have hf x : ContDiffAt ℝ ∞ f (0,x) := (h.As hz x).laser_comp
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)) rfl
  rw [← h.χz]
  refine (jetCol_add (cd_fix (h.Ms hz))
    ((hf _).laser_comp (contDiffAt_id.prodMk hc) rfl)).trans ?_
  exact congrArg (_ + ·) (moving hf hc (by
    rintro (_|_) (_|_) _ e x <;> simp_all [column, jetCol_zero, f, h.Az]))

lemma fringe_open (hz : fringeZone d z) : ∀ᶠ y in 𝓝 z, fringeZone d y :=
  (((continuous_apply 0).abs.continuousAt).eventually (gt_mem_nhds hz.1)).and
    ((kapOneCd.continuous.continuousAt.inv₀ (kap_one_pos z).ne').eventually (gt_mem_nhds hz.2))

namespace ShowTime

variable {k : ℕ} {f : MeanFn} {r : Roll (Panel k)} (h : c.ShowTime d m f H D r)
  (i : Inlay d D u)
include h i

lemma inlay_mean (ℓ : ℝ) (hz : slab d z) : column (r.slice ℓ).M true 0 z = u.1 z :=
  (h.toLifted.expand_M h.room hz true).limit (i.mean z hz) ℓ

lemma inlay_probe (ℓ : ℝ) {t} (ht : |t| < d) :
    column ((r.slice ℓ).probe t) true 0 = innerField u t := by
  ext1 x
  have hz : slab d (tx t (sp x)) := ht
  have e θ := (h.toLifted.expand_A hz true θ).limit (i.wave _ _ hz) ℓ
  refine ((h.toFree.slice ℓ).U_var hz (x 0)).trans ?_
  rw [h.inlay_mean i ℓ hz,e,sp_tx]; rfl

lemma inlay_image [Reduced.ReducedAPI] :
    Image d .int 0 (c.dResidual f H D) (fun _ ↦ c.normal u) := by
  apply Hit.full
  · intro j z hz
    change fringeZone d z at hz
    refine (h.normal_eik hz j).congr' (fun _ ↦ rfl) (fun ℓ ↦ ?_)
    have e : column ((r.slice ℓ).o j) true 0 =ᶠ[𝓝 z] u.2.1 j :=
      (fringe_open hz).mono fun _ hy ↦
        (h.toLifted.expand_o h.room hy.1 j).limit (i.phase j _ hy) ℓ
    rw [e.fderiv_eq,h.inlay_mean i ℓ hz.1]; rfl
  · intro z θ hz
    change slab d z at hz
    have hh := h.normal_wave hz (tx (θ - innerPhase (sp z)) (sp z))
    simp only [sp_tx,tx_zero,tx_sp,sub_add_cancel] at hh
    exact hh.congr' (fun _ ↦ rfl) fun ℓ ↦ by rw [h.inlay_probe i ℓ hz]; rfl

end ShowTime

end Cove

section

variable {s : Face} {P : Prop} {R R' S : ℝ → Res}

lemma Hit.near (h : Hit d s P n R S) (k : Order d (n+1) (R' - R)) :
    Hit d s P n R' S := by
  simpa using (Hit.through (k s)).add h

lemma Hit.mon (h : Hit d s P n R S) (m) :
    Hit d s P (m+n) (fun b ↦ b^m • R b) S where
  eik i z hz := by simpa using (Trace.mon m).smul (h.eik i z hz)
  residual z hz := by
    obtain ⟨M,a,b⟩ := h.residual z hz
    exact ⟨M,a,fun θ ↦ by simpa using (Trace.mon m).smul (b θ)⟩

lemma Cove.Runs.pulse [Reduced.ReducedAPI] {H D : Story}
    (h : c.Runs d 1 H) (g : c.Shell d) (v : c.Soft d D)
    (k : Hit d s P n (c.dResidual 0 H D) S) (m) :
    Hit d s P (m+n) (c.dResidual 0 H (Reef.pulse m D)) S :=
  (k.mon m).near (h.variation_scale g v _ _)

end

namespace Pier

variable [Reduced.ReducedAPI] {H D : Hy Story} {u : Hy State}

lemma normal_image (g : p.Hall d) (h : p.Fit d 2 H) (v : p.Reg d D)
    (i : Ev (Inlay d D u)) :
    Ev (Image d .int 0 (p.c.dResidual 0 H D) (fun _ ↦ p.c.normal u)) := by
  obtain ⟨_,hh⟩ := showTime (f := 0) g h.first v (.of_forall Oil.zero)
  filter_upwards [hh,i] with _ ⟨_,_,hh⟩ i using hh.inlay_image i

lemma normal_pulse (g : p.Hall d) (h : p.Fit d 2 H) (v : p.Reg d D)
    (i : Ev (Inlay d D u)) (n) :
    Ev (Image d .int n (p.c.dResidual 0 H (pulse n D)) (fun _ ↦ p.c.normal u)) := by
  filter_upwards [g.shell,h.first.runs g,v.soft g,normal_image g h v i] with _ g h v i
  exact h.pulse g v i n

lemma inside_safe (g : p.Hall d) (h : p.Fit d 2 H) :
    Ev (At d .int 1 (p.c.residual H)) := by
  obtain ⟨_,hh⟩ := showTime (f := 0) (D := 0) g h.first Reg.zero (.of_forall Oil.zero)
  filter_upwards [hh] with _ ⟨_,_,hh⟩ using hh.safe_base

end Pier

/-! ## The axial offset at order zero in variations -/

def frond (y : SkyFace) : State := (0, fun i z ↦ y (sight i z), 0)

def Tilt (d : ℝ) (D : Story) (y : SkyFace) :=
  ∀ i z, fringeZone d z → Trace 0
    (fun b ↦ (D b).2.1 i (sh (b^4) z) / b^4) (fun _ ↦ y (sight i z))

lemma Tilt.add_zero {D H : Story} {y} (h : Tilt d D y) (k : Tilt d H 0) :
    Tilt d (D + H) y := by
  intro i z hz
  simpa [add_div] using (h i z hz).add (k i z hz)

lemma Tilt.mono {D : Story} {y e} (h : Tilt d D y) (he : e ≤ d) : Tilt e D y :=
  fun i z hz ↦ h i z (Face.Rim.mono (s := .int) hz he)

namespace Cove

lemma radial_sight (z : V 4) (i : Half) (y : SkyFace) :
    radial (fun w ↦ y (sight i w)) z = 0 := by
  let f w := y (sight i w)
  unfold radial
  by_cases h : DifferentiableAt ℝ f z
  · have e : (fun t ↦ f (sh t z)) =ᶠ[𝓝 (1:ℝ)] fun _ ↦ f z :=
      (lt_mem_nhds zero_lt_one).mono fun t ht ↦ by simp [f,sight,dir_smul ht]
    have hj : HasDerivAt (fun t ↦ sh t z) (tx 0 (sp z)) 1 := by
      simpa only [← tx_smul,← tx_add,mul_zero,add_zero,zero_add,one_smul] using!
        ((hasDerivAt_id' (1:ℝ)).smul_const (tx 0 (sp z))).const_add (tx (z 0) 0)
    have hd : HasFDerivAt f (fderiv ℝ f z) (sh 1 z) := by simpa using h.hasFDerivAt
    have w := ((hd.comp_hasDerivAt _ hj).congr_of_eventuallyEq e.symm).unique
      (hasDerivAt_const _ _)
    change fderiv ℝ f z (tx 0 ((rz z)⁻¹ • sp z)) = _
    rw [show tx 0 ((rz z)⁻¹ • sp z) = (rz z)⁻¹ • tx 0 (sp z) by rw [← tx_smul,mul_zero],
      map_smul,w,smul_zero]
  · rw [fderiv_zero_of_not_differentiableAt h]; rfl

lemma normal_frond (c : Cove) (y : SkyFace) : c.normal (frond y) = 0 := by
  refine Prod.ext (funext fun i ↦ funext fun z ↦ ?_) (funext fun ⟨z,θ⟩ ↦ ?_)
  · simp [normal,frond,radial_sight,innerTilt,symb,← boxJetL_apply]
  · have e (t) : innerField (frond y) t = fun _ ↦ 0 := funext fun x ↦ zero_add _
    simp [normal,surface,e,j2_const,← boxJetL_apply]

lemma blend_feather {x : V 3} (hx : x ≠ 0) {r} (hr : r ≤ 7/10) (y : SkyFace) (t) :
    Shop.blend r x (fun i ↦ y (sight i (tx t x))) = feather y (t, Quart.label x) := by
  rw [Shop.blend]
  rcases sheet_choice hx with ⟨-,l,h⟩ | ⟨-,l,h⟩
  · rw [mix_eq_zero (show aim .back x ≤ _ by rw [aim_back]; linarith),l]
    simp [sight,Half.sign,feather,mix,fringe_eq_one hr, cap, aim_out,dir_dir]
  · rw [mix_eq_zero (show aim .out x ≤ _ by rw [aim_out]; linarith),l]
    simp [sight,Half.sign,feather,mix,fringe_eq_one hr, cap, aim_out,aim_back,dir_dir]

end Cove

lemma Tilt.sky {D : Story} {y} (h : Tilt d D y)
    (hs : ∀ u, Dome d u → ContDiffAt ℝ ∞ y u) : TintSky d D (feather y) where
  smooth t ht x hx :=
    ((Real.smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_const.mul (aim_cd .out (rad_pos_iff.mp (by rw [hx]; exact one_pos)))).sub
        contDiffAt_const))).mul
        ((hs (t,x) ⟨ht,hx⟩).comp x (contDiffAt_const.prodMk contDiffAt_id))
  offset t ht x hx := by
    have hr : (kap 1 (tx t x))⁻¹ < 1/2 := by
      rw [inv_lt_comm₀ (kap_one_pos _) (by norm_num)]
      linarith [rz_le_kap 1 (tx t x),rz_tx t x]
    have hz : fringeZone d (tx t x) := ⟨ht,by unfold Shop.guard; linarith [abs_nonneg t]⟩
    rw [← blend_feather (horizon_avoid hx) (hr.le.trans (by norm_num))]
    let s i := mix i (kap 1 (tx t x))⁻¹ x
    refine (((h .out _ hz).const_smul (s .out)).add
      ((h .back _ hz).const_smul (s .back))).congr ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    change b ≠ 0 at hb
    rw [weave, sp_sh, sp_tx, frac_inner hb, blend_smul (pow_four_pos hb)]
    simp only [Shop.blend,pom,rho_inner,smul_eq_mul,s]
    field_simp [(kap_one_pos _).ne']

namespace Pier

lemma Fit.tilt {D : Hy Story} (h : p.Fit d 2 D) : Ev (Tilt d D 0) := by
  filter_upwards [h.first.molds] with _ h i z hz
  apply Trace.trace_zero_iff.mpr
  refine (((Weak.mon 1).smul
    ((Expands.of_shape (h.p i) hz.1).leading.weak)).const_smul (kap 1 z)).congr ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  change b ≠ 0 at hb
  simp [pom,lower,rho_inner]
  field_simp [(kap_one_pos _).ne']

lemma Fit.sky {D : Hy Story} (h : p.Fit d 2 D) : Ev (TintSky d D 0) :=
  h.tilt.mono fun t ↦ by
    rw [show (0 : SkyFace) = feather 0 by funext u; simp [feather]]
    exact t.sky (fun _ _ ↦ contDiffAt_const)

namespace InOrder

variable [Passages] {m : Hy OrderForm} {y : Hy SkyFace}
  (h : p.InOrder d y m) (g : p.Hall d)
include h g

lemma line (i) : Axis p.cost d (fun z ↦ (m.ψ i z - y (sight i z)) / rz z) := by
  have e := (Passages.shift i g.core g.range h.face).2.2.2.2
    (fun _ ↦ 1) contDiff_const rfl
  apply ((h.phase i).add e).congr
  exact .of_forall fun _ _ ↦ by rw [one_mul,← add_div,sub_add_sub_cancel]

lemma tilt : Ev (Tilt d (press 4 m) y) := by
  apply eventually_all.mpr
  intro i
  filter_upwards [g.shell,((h.line g i).outer fringe_good fringe_ends).shape p.a_pos]
    with _ g h z hz
  have hr := zero_lt_one.trans (g.fringe_gt hz)
  refine (Trace.const _).of_sub (((((Weak.mon 4).smul
    (Expands.of_shape h hz.1).leading.weak).const_smul (rz z)).mono (by decide)).congr ?_)
  filter_upwards [self_mem_nhdsWithin] with b hb
  change b ≠ 0 at hb
  simp [press,pulse,hum,pressPhase,shade,frac_inner hb,fringe_eq_one (g.fringe_small hz).le,
    sight,rz_sh (pow_four_pos hb).le,dir_smul (pow_four_pos hb)]
  field_simp

lemma inlay : Ev (Inlay d (press 4 m) (frond y)) := by
  filter_upwards [h.tilt g,h.pressed.shape p.a_pos] with _ t h
  exact {
    mean := fun z hz ↦ (((Weak.mon 4).smul (Expands.of_shape h hz).leading.weak).mono
      (by decide)).tendsto
    phase := fun i z hz ↦ (show Weak 1 (fun _ ↦ _) from
      by simpa [frond] using (t i z hz).err).tendsto_of_sub
    wave := fun z θ _ ↦ by simp [press,pulse,hum,frond]
  }

lemma start_inside [Reduced.ReducedAPI] {H : Hy Story} (hh : p.Fit d 2 H) :
    Ev (At d .int 1 (p.c.dResidual 0 H (press 4 m))) := by
  filter_upwards [normal_image g hh (h.starter g).reg (h.inlay g)] with _ a
  exact Hit.next (by simpa [normal_frond] using! a)

end InOrder
end Pier

/-! ## Localizing the inner gain -/

lemma transition_tame {β} (x : Hy ℝ) : TameAt β Real.smoothTransition x := by
  rcases ev_or.mp (show Ev (x < 0 ∨ 0 ≤ x) from .of_forall (lt_or_ge ..)) with h | h
  · exact (JAt.const (.const ‖(0:ℝ)‖)).congr
      (h.mono fun e ↦ (ge_mem_nhds e).mono fun _ ↦ Real.smoothTransition.zero_of_nonpos)
  rcases ev_or.mp (show Ev (1 < x ∨ x ≤ 1) from .of_forall (lt_or_ge ..)) with k | k
  · exact (JAt.const (.const ‖(1:ℝ)‖)).congr
      (k.mono fun e ↦ (le_mem_nhds e).mono fun _ ↦ Real.smoothTransition.one_of_one_le)
  obtain ⟨_,_,e⟩ := isCompact_Icc.exists_near (h.and k)
  exact .of_near (.of_forall fun _ ↦ Real.smoothTransition.contDiff.contDiffAt) e

def crack (K : ℝ) (z : V 4) :=
  Real.smoothTransition (2 - Real.log K * rz z^2)

lemma crack_inner (K) (z : V 4) :
    ∀ᶠ b in 𝓝[≠] (0:ℝ), crack K (sh (b^4) z) = 1 := by
  let f (b : ℝ) := 2 - Real.log K * (b^4 * rz z)^2
  have tc : Continuous f := by unfold f; fun_prop
  filter_upwards [(tc.continuousWithinAt).eventually (le_mem_nhds
    (show 1 < f 0 by simp [f]))] with b hb
  apply Real.smoothTransition.one_of_one_le
  rwa [rz_sh (by positivity)]

namespace Pier
open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.Grow

lemma crack_b : B p.cost p.a d (fun _ ↦ crack p.ω.K) := by
  apply B.of_tame
  intro z hz
  obtain ⟨_,e⟩ := dia_center hz
  have cd : ContDiff ℝ ∞ (fun z ↦ rz z^2) := by
    simp only [rz,rad_sq]; exact contDiff_sp.dotProduct contDiff_sp
  have t : TameAt p.cost (fun z ↦ rz z^2) z :=
    .of_near (.of_forall fun _ ↦ cd.contDiffAt) e
  have k : ‖Real.log p.ω.K‖ ≲[p.cost] 1 := by ugrow [p.ω.huge.log_subpow]
  have y : TameAt p.cost (fun z ↦ 2 - Real.log p.ω.K * rz z^2) z :=
    (JAt.const (.const _)).sub ((JAt.const k).mul1 t)
  exact y.comp_left (transition_tame _)

lemma crack_shuts {z : Hy (V 4)} (hz : Ev (Polar.diamond d z)) (ha : Away (rz z)) :
    Ev (crack p.ω.K z = 0) := by
  obtain ⟨w,e⟩ := dia_center hz
  have e := e.map_nhds continuous_rz.continuousAt
  have yp := (rz_nonneg w).lt_of_ne (fun h ↦ ha (h ▸ e))
  filter_upwards [p.ω.huge.log (2/(rz w/2)^2) (.const _), p.ω.huge.log.pos,
    e.mem (le_mem_nhds (half_lt_self yp))] with _ h p he
  apply Real.smoothTransition.zero_of_nonpos
  exact sub_nonpos.mpr (((div_lt_iff₀ (by positivity)).mp h).le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos yp).le he _) p.le))

end Pier

/-- Planting a gain: this gives inner value f, and occupies an exterior
slot four orders later. -/
def bury {E : Type} [SMul ℝ E] (K : ℝ) (f : V 4 → E) (b : ℝ) (z : V 4) :=
  crack K z • f (sh (b^4)⁻¹ z)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma bury_inner (K : ℝ) (f : V 4 → E) (z : V 4) :
    ∀ᶠ b in 𝓝[≠] (0:ℝ), bury K f b (sh (b^4) z) = f z := by
  filter_upwards [crack_inner K z,self_mem_nhdsWithin] with b h hb
  rw [bury,h,one_smul,sh_sh,inv_mul_cancel₀ (pow_ne_zero _ hb),sh_one]

lemma frac_weak (hz : punct d z) : Weak 4 (fun b ↦ frac b z) := by
  simpa [frac,div_eq_mul_inv] using (Weak.mon 4).mul (thread_cd hz)

def dress (f : V 4 → E) (z : V 4) := kap 1 z • f z

lemma bury_dressed (K : ℝ) (f : V 4 → E) {b : ℝ} (hb : b ≠ 0) (z : V 4) :
    bury K (dress f) b z = (rho b z / b^4) • bury K f b z := by
  rw [bury,bury,dress,smul_comm]
  congr 1
  rw [eq_div_iff (pow_ne_zero _ hb), mul_comm, ← rho_inner, sh_sh,
    mul_inv_cancel₀ (pow_ne_zero _ hb),sh_one]

namespace Pier

variable {f : Hy (V 4 → E)}

lemma buried (h : Far p.cost d f) : B p.cost p.a d (bury p.ω.K f) :=
  crack_b.smul h.inner

lemma shallow (h : Far p.cost d f) : Ev (OutWeak d 0 (bury p.ω.K f)) := by
  filter_upwards [(buried h).shape p.a_pos] with _ s z hz using
    (s.outer.choose_spec z hz).jet.leading.weak

lemma deep (h : Far p.cost d (dress f)) : Ev (OutWeak d 4 (bury p.ω.K f)) := by
  filter_upwards [shallow h] with _ h z hz
  apply ((frac_weak hz).smul (h z hz)).congr
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [bury_dressed _ _ hb,smul_smul,frac,← inv_div (rho b z),
    inv_mul_cancel₀ (div_ne_zero (rho_pos hb _).ne' (pow_ne_zero _ hb)),one_smul]

end Pier

end

lemma undress {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {β : Budget}
    (h : Far β d (dress f)) : Far β d f :=
  (Far.inv_radius.smul h).congr (.of_forall fun z _ ↦ inv_smul_smul₀ (kap_one_pos z).ne' _)

/-! ## Cache and lift -/

def sliceWave (v : WaveFn) (θ : ℝ) : MeanFn := fun z ↦ v (z,θ)

/-- The limit datum for an outgoing wave. -/
def Trail (d : ℝ) (v : WaveFn) (B : Screen) :=
  ∀ t x θ, |t| < d → rad x = 1 →
    Tendsto (fun r : ℝ ↦ r⁻¹ • v (tx t (r⁻¹ • x),θ)) (𝓝[>] 0) (𝓝 (B ((t,x), θ)))

def Pale (u : State) (t : ℝ) :=
  (∀ x, u.1 (tx t x) = 0) ∧ (∀ x θ, u.2.2 (tx t x,θ) = 0)

def Dull (u : State) (t : ℝ) :=
  Pale u t ∧ ∀ i x, u.2.1 i (tx t x) = 0

namespace Pier

/-- Inner solution data at order n. -/
structure Cache (p : Pier) (d : ℝ) (n : ℕ) (u : Hy State) (B : Hy Screen) : Prop where
  mean : Far p.cost d (dress u.1)
  wave (θ : Hy ℝ) : Far p.cost d (dress (sliceWave u.2.2 θ))
  phase (i) : Far p.cost d (u.2.1 i)
  pale (t : Hy ℝ) : Ev (|t| < d) → Away t → Ev (Pale u t)
  music : ∃ m : ℕ, Ev (∀ z, slab d z → Musical m n (fun θ ↦ u.2.2 (z,θ)))
  odd : Odd n → Ev (u.1 = 0 ∧ u.2.1 = 0)
  rapid (ε : ℝ) : 0 < ε → Ev (∀ z, slab d z → stray (ε*p.width) z →
    ∀ θ, FarFlat (sliceWave u.2.2 θ) z)
  screen : p.ScreenOK p.cost d n B
  trail : Ev (Trail d u.2.2 B)

end Pier

/-- Subtraction in the wave field to make a gain. -/
def rind (B : Screen) : WaveFn :=
  fun (z,θ) ↦ (fringe ((kap 1 z)⁻¹) / rz z) • B (sight .out z, θ)

def sinkMean (K : ℝ) (u : State) : Story :=
  hum (bury K u.1) (fun b i z ↦ b^4 * bury K (u.2.1 i) b z)

def sinkWave (K : ℝ) (v : WaveFn) (b : ℝ) : WaveFn :=
  fun (z,θ) ↦ (b^4)⁻¹ • bury K (sliceWave v θ) b z

def sink (K : ℝ) (u : State) (B : Screen) : Story :=
  sinkMean K u + fun b ↦ song (sinkWave K (u.2.2 - rind B) b)

namespace Cove

/-- Inner correction, before scaling by a power of b. -/
def seedling (c : Cove) (K : ℝ) (u : State) (B : Screen) : Story :=
  sink K u B + fun b ↦ song (haloWave (c.beam B) b)

def plant (c : Cove) (K : ℝ) (n : ℕ) (u : State) (B : Screen) : Story :=
  Reef.pulse n (c.seedling K u B)

end Cove

variable {v : WaveFn} {S : Screen}

lemma Trail.pale {t} (h : Trail d v S) (ht : |t| < d)
    (hp : ∀ x θ, v (tx t x, θ) = 0) {x} (hx : rad x = 1) (θ) :
    S ((t,x),θ) = 0 :=
  tendsto_nhds_unique (h _ _ θ ht hx) (by simp [hp])

lemma rind_zero (h : rz z = 0) (θ) : rind S (z, θ) = 0 := by simp [rind,h]

lemma sight_out (z : V 4) : sight .out z = (z 0,dir (sp z)) := by simp [sight,Half.sign]

lemma rind_pale {t} (h : Trail d v S) (ht : |t| < d)
    (hp : ∀ x θ, v (tx t x, θ) = 0) (x θ) : rind S (tx t x,θ) = 0 := by
  by_cases hx : x = 0
  · exact rind_zero (by simp [hx]) θ
  simp [rind,sight_out,h.pale ht hp (rad_dir hx)]

lemma rind_trail : Trail d (rind S) S := by
  intro t x θ _ hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with r hr hr'
  change 0 < r at hr
  have rp := inv_pos.mpr hr
  have m : rz (tx t (r⁻¹ • x)) = r⁻¹ := by simp [rad_smul,hx,abs_of_pos rp]
  have k := rz_le_kap 1 (tx t (r⁻¹ • x))
  have e := fringe_eq_one ((one_div_le_one_div_of_le (by rwa [m]) k).trans
    (by rw [m,one_div,inv_inv]; exact hr'.le.trans (by norm_num)))
  simp only [one_div] at e
  have dx : dir x = x := by simp [dir,hx]
  rw [rind,m,e,sight_out,sp_tx,tx_zero,dir_smul rp,dx,smul_smul]
  simp [hr.ne']

lemma Trail.difference (h : Trail d v S) : Trail d (v - rind S) 0 := by
  intro t x θ ht hx
  simpa [smul_sub] using (h _ _ θ ht hx).sub (rind_trail (S := S) _ _ θ ht hx)

lemma Trail.fades (h : Trail d v 0) (θ) : Fades d (dress (sliceWave v θ)) := by
  intro z hz he
  have hr : 0 < rz z := by
    simpa using (lt_max_iff.mp ((by norm_num : (0:ℝ)<1/2).trans he.1))
  have p : Tendsto (fun r ↦ r / rz z) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (show Tendsto (fun r:ℝ ↦ r) (𝓝[>] 0) (𝓝 0) from
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div_const (rz z),
      eventually_mem_nhdsWithin.mono fun _ e ↦ div_pos e hr⟩
  have a := (h _ _ θ hz (rad_dir (rad_pos_iff.mp hr))).comp p
  have c : Tendsto (fun r ↦ kap r z / rz z) (𝓝[>] 0) (𝓝 (kap 0 z / rz z)) := by
    unfold kap
    apply Continuous.continuousWithinAt
    fun_prop
  have w := c.smul a
  rw [Pi.zero_apply,smul_zero] at w
  refine w.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr'
  change 0 < r at hr'
  have k := kap_sh (inv_pos.mpr hr').le r z
  have e : (r / rz z)⁻¹ • dir (sp z) = r⁻¹ • sp z := by
    unfold dir
    rw [smul_smul,inv_div,div_mul_eq_mul_div,← rz, mul_inv_cancel₀ hr.ne',one_div]
  rw [inv_mul_cancel₀ hr'.ne'] at k
  rw [Function.comp_apply,e,← sh,dress,k,sliceWave,smul_smul,inv_div,
    ← mul_div_assoc, div_mul_cancel₀ _ hr.ne',div_eq_inv_mul]

def Rings (d : ℝ) (w : WaveFn) (S : Screen) :=
  ∀ z, slab d z → ∀ θ,
    Tendsto (fun b : ℝ ↦ b^4 • haloWave w b (sh (b^4) z,θ)) (𝓝[≠] 0)
      (𝓝 (rind S (z,θ)))

lemma Rings.inlay {S : Screen} (h : Rings d (c.beam S) S)
    (K : ℝ) (u : State) : Inlay d (c.seedling K u S) u where
  mean z _ := tendsto_const_nhds.congr' (by
    simpa [seedling,sink,sinkMean,song,Reef.hum] using!
      (bury_inner K u.1 z).mono fun _ e ↦ e.symm)
  phase i z _ := tendsto_const_nhds.congr' (by
    filter_upwards [bury_inner K (u.2.1 i) z,self_mem_nhdsWithin] with b e hb
    simp [seedling,sink,sinkMean,song,Reef.hum,e,mul_div_cancel_left₀ _ (pow_ne_zero 4 hb)])
  wave z θ hz := by
    let f := sliceWave (u.2.2 - rind S) θ
    have t := (tendsto_const_nhds (x := f z)).add (h z hz θ)
    simp only [f,sliceWave,Pi.sub_apply,sub_add_cancel] at t
    apply t.congr'
    filter_upwards [bury_inner K f z,self_mem_nhdsWithin] with b e hb
    simp [seedling,sink,sinkMean,song,Reef.hum,sinkWave,smul_add,show bury K f b _ = _ from e,
      smul_inv_smul₀ (pow_ne_zero 4 hb),f,sliceWave]

namespace Pier

variable {w : Hy WaveFn} {S : Hy Screen}

lemma Streams.rings (h : p.Streams .out p.cost d n S w) : Ev (Rings d w S) := by
  have t : Tendsto (fun b : ℝ ↦ b^4) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (continuous_pow 4).tendsto (0:ℝ)),
      eventually_mem_nhdsWithin.mono fun _ hb ↦ pow_four_pos hb⟩
  filter_upwards [stream_limit h] with _ l z hz θ
  rcases (rz_nonneg z).eq_or_lt with e|e
  · rw [rind_zero e.symm]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with b hb
    have s : shade b (sh (b^4) z) = 0 := by
      by_contra c
      have v := shade_ne hb c
      rw [rz_sh (pow_four_pos hb).le,← e] at v
      simp at v
    simp [haloWave,s]
  · unfold rind sight
    refine (((l _ hz _ (rad_pos_iff.mp e) θ).comp t).const_smul _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [Function.comp_apply,along,← sh,rz_sh (pow_four_pos hb).le,haloWave,
      shade,frac_inner hb,smul_smul,smul_smul]
    congr 1
    field_simp

lemma Bolt.base {D : Hy Story} (h : p.Bolt d n (pulse n D)) : p.Reg d D :=
  Reg.congr h.shift (.of_forall fun _ hb ↦ inv_smul_smul₀ (pow_ne_zero n hb.1) _)

lemma Streams.rind_far (h : p.Streams .out p.cost d n S w) (hn : 0 < n) (θ : Hy ℝ) :
    Far p.cost d (dress (sliceWave (rind S) θ)) := by
  have b := (h.regular.sound.strikes hn).base.wave θ
  apply (b.inside_far p.a_pos (.const 0)).congr
  filter_upwards [b.shape p.a_pos,h.rings] with _ s r z hz
  refine (Expands.of_shape s hz).limit (((r z hz θ).const_smul (kap 1 z)).congr' ?_) 0
  exact .of_forall fun b ↦ by simp [rho_inner,song,smul_smul,mul_comm]

end Pier

namespace Cove

lemma sink_cue {K} {u : State}
    (hm : OutWeak d 4 (bury K u.1))
    (hp : ∀ i, OutWeak d 0 (bury K (u.2.1 i)))
    (hw : ∀ θ, OutWeak d 4 (bury K (dress (sliceWave (u.2.2 - rind S) θ)))) (n) :
    Cue d n (n+4) (c.plant K n u S) (song (c.beam S)) := by
  have k : Drop d 4 (sink K u S) := {
    slow z hz := by simpa [sink,sinkMean,song,Reef.hum] using hm z hz
    phase z i hz := by simpa [sink,sinkMean,song,Reef.hum] using (Weak.mon 4).mul (hp i z hz)
    wave z θ hz := by
      simp [sink,sinkMean,song,Reef.hum,sinkWave]
      apply (weak_smul (thread_cd hz) (hw θ z hz)).congr
      filter_upwards [self_mem_nhdsWithin] with b hb
      rw [bury_dressed _ _ hb, smul_smul,div_eq_mul_inv,inv_mul_cancel_left₀ (rho_pos hb _).ne']
  }
  rw [Cue]
  have t : c.plant K n u S = Reef.pulse n (sink K u S) + Reef.strike n (c.beam S) :=
    funext fun _ ↦ smul_add ..
  rw [t,add_sub_assoc]
  exact (k.scale (.mon n)).add (strike_cue _ n _)

end Cove

namespace Pier

variable {z : Hy (V 4)}

lemma gap_of_blind (g : p.Core) {u : Hy SkyPt} (hu : Ev (rad u.2 = 1))
    (ht : u.1 ≺ 1) (h : ¬p.Spotted u) :
    ∃ ε : ℝ, 0 < ε ∧ Ev (ε * p.width < 1 - u.2 2) := by
  have b : p.width ≲ 1 - u.2 2 :=
    not_not.mp fun e ↦ h ((spotted_gap hu).mpr ⟨ht,e⟩)
  have he : Ev (0 ≤ 1 - u.2 2) := hu.mono fun hu ↦ by
    have s := north_gap _ hu
    linarith only [s,sq_nonneg (rad (u.2 - skyDir 0))]
  obtain ⟨C,hC,b⟩ := b
  refine ⟨C⁻¹/2,by positivity,?_⟩
  filter_upwards [he,b,g.spread_mem] with _ e b w
  rw [abs_of_nonneg e] at b
  exact (mul_lt_mul_of_pos_right (half_lt_self (inv_pos.mpr hC))
    (pow_pos w.1 2)).trans_le (by rw [inv_mul_le_iff₀ hC]; exact (le_abs_self _).trans b)

lemma both_gaps (g : p.Core) (ht : z 0 ≺ 1) (hp : Ev (0 < rz z))
    (h : ∀ i, ¬p.Spotted (sight i z)) :
    ∃ ε : ℝ, 0 < ε ∧ Ev (|dir (sp z) 2| < 1 - ε * p.width) := by
  have hr i : Ev (rad (sight i z).2 = 1) := hp.mono fun hp ↦ by
    simp [sight,rad_smul,Half.abs_sign,rad_dir (rz_pos_iff.mp hp)]
  obtain ⟨a,ha,x⟩ := gap_of_blind g (hr .back) ht (h _)
  obtain ⟨b,hb,y⟩ := gap_of_blind g (hr .out) ht (h _)
  refine ⟨min a b, lt_min ha hb, ?_⟩
  filter_upwards [x,y] with i x y
  simp only [sight,Pi.smul_apply,smul_eq_mul,Half.sign] at x y
  have hn : 0 ≤ p.width := sq_nonneg _
  rw [abs_lt]
  constructor
  · linarith only [x,mul_le_mul_of_nonneg_right (min_le_left a b) hn]
  · linarith only [y,mul_le_mul_of_nonneg_right (min_le_right a b) hn]

namespace Cache

variable {u : Hy State} {S : Hy Screen} (h : p.Cache d n u S)
include h

lemma sleep (hz : Ev (Polar.diamond d z)) (ha : Away z) :
    Ev (∀ b,
      bury p.ω.K u.1 b z = 0 ∧
      ∀ θ, sinkWave p.ω.K (u.2.2 - rind S) b (z,θ) = 0) := by
  by_cases hr : Away (rz z)
  · filter_upwards [crack_shuts (p := p) hz hr] with _ c
    simp [sinkWave,bury,c]
  have ht : Ev (|z 0| < d) := hz.mono fun hz ↦ hz.slab
  have t := (time_away hz ha (not_not.mp hr))
  filter_upwards [ht,h.pale _ ht t,h.trail] with _ ht v t b
  simp [sinkWave,bury,sh,sliceWave,v.1,v.2,rind_pale t ht v.2]

lemma silent (g : p.Hall d) (hz : Ev (punct d z)) (hc : p.Cold z) (θ : Hy ℝ) :
    Ev (∀ k, Weak k (fun b ↦ rho b z • sinkWave p.ω.K (u.2.2 - rind S) b (z,θ))) := by
  by_cases ha : Away z
  · filter_upwards [h.sleep (hz.mono fun v ↦ v.1) ha] with _ h k
    exact Weak.zero.congr' fun b ↦ by rw [(h b).2,smul_zero]
  have a : Near (𝓝 0) z := not_not.mp ha
  have hr := a.map_nhds continuous_rz.continuousAt
  simp [rz] at hr
  have hp := hz.mono fun w ↦ w.2
  have blind i : ¬p.Spotted (sight i z) :=
    fun s ↦ hc hp i ((g.core.active_sight g.range hz (near_zero_iff.mp hr)).mpr s)
  obtain ⟨ε,hε,gap⟩ := both_gaps g.core (near_zero_iff.mp (a.apply 0)) hp blind
  have hd : Ev (Dome d (sight .out z)) := hz.mono fun hz ↦
    ⟨hz.1.slab,by simp [sight_out,rad_dir (rz_pos_iff.mp hz.2)]⟩
  filter_upwards [hz,h.screen.support _ hd (blind .out),gap,h.rapid ε hε]
    with _ hz s gap f k
  have st : stray (ε*p.width) (sh (rz z)⁻¹ z) :=
    ⟨by rw [rz_sh (inv_nonneg.mpr hz.2.le),inv_mul_cancel₀ hz.2.ne'],
      by rw [sp_sh]; exact gap⟩
  have t := (f (sh (rz z)⁻¹ z) hz.1.slab st θ).scale hz.2
  rw [sh_sh, mul_inv_cancel₀ hz.2.ne', sh_one, FarFlat, FlatAlong.right_iff_fourth] at t
  change Face.ext.Site d z at hz
  refine (weak_smul (trace_cd hz.smooth).weak ((flat_iff_weak.mp
    (t.invPow 4 le_rfl) k).const_smul (crack p.ω.K z))).congr ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  simp [Face.size,sliceWave,sinkWave,bury,rind,sight_scale _ (inv_pos.mpr (pow_four_pos hb)),s,
    smul_comm (crack p.ω.K z) ((b^4)⁻¹)]

lemma humble : p.Reg d (sinkMean p.ω.K u) := by
  refine Reg.hum (buried (undress h.mean)) (.halo fun z hz ha ↦ ?_) (fun i ↦ ?_)
  · exact (h.sleep hz ha).mono fun h b _ ↦ (h b).1
  · apply (B.fraction.mul (buried (h.phase i))).congr
    exact .of_forall fun _ _ _ _ ↦ by rw [frac,div_mul_eq_mul_div]

lemma odd_humble (hn : Odd n) : Ev (sinkMean p.ω.K u = 0) := by
  filter_upwards [h.odd hn] with _ ⟨hm,hp⟩
  ext <;> simp [sinkMean,hum,bury,hm,hp]

lemma bolt_mean (hn : 0 < n) : p.Bolt d n (pulse n (sinkMean p.ω.K u)) := by
  rcases Nat.even_or_odd n with e|o
  · have h₂ : 2 ≤ n := by obtain ⟨_,rfl⟩ := e; omega
    have lo := h.humble.pulse n
    exact ⟨lo, .of_reg lo (.of_forall fun b _ z _ ↦ by
      simp [pulse,sinkMean,hum,bury,fourth_neg,e.neg_pow]) h₂ h₂⟩
  · exact Bolt.zero.congr ((h.odd_humble o).mono fun h ↦ by rw [h]; funext; simp [pulse])

lemma sink_music :
    ∃ m : ℕ, Ev (∀ z, slab d z → Musical m n (fun θ ↦ (u.2.2 - rind S) (z,θ))) := by
  obtain ⟨m,v⟩ := h.music
  obtain ⟨k,k'⟩ := h.screen.musical
  refine ⟨max m k, ?_⟩
  filter_upwards [v,k'] with _ v t z hz
  refine ((v z hz).mono (le_max_left ..)).sub ?_
  rcases (rz_nonneg z).eq_or_lt with e|e
  · simp only [rind_zero e.symm]
    exact .zero
  exact ((t (sight .out z) ⟨hz, by simp [sight_out,rad_dir (rz_pos_iff.mp e)]⟩).mono
    (le_max_right ..)).const_smul _

variable [Transit] (g : p.Hall d) (hn : 0 < n)
include g

lemma streams : p.Streams .out p.cost d n S (p.c.beam S) :=
  Transit.homogeneous _ g.core g.range h.screen

include hn

lemma gained (θ : Hy ℝ) :
    Far p.cost d (dress (dress (sliceWave (u.2.2 - rind S) θ))) :=
  Far.gain
    (((h.wave θ).sub ((h.streams g).rind_far hn θ)).congr
      (.of_forall fun _ _ ↦ (smul_sub ..).symm))
    (h.trail.mono fun t ↦ t.difference.fades _)

lemma bolt_wave : p.Bolt d n (pulse n (fun b ↦ song (sinkWave p.ω.K (u.2.2 - rind S) b))) := by
  apply wave_bolt hn
  · exact .of_forall fun b ↦ funext fun z ↦ by simp [sinkWave,bury,fourth_neg]
  · intro θ
    apply (buried (undress (h.gained g hn θ))).congr
    exact .of_forall fun b hb z _ ↦ by
      rw [bury_dressed _ _ hb.1,sinkWave,div_eq_mul_inv,smul_smul]
  · exact h.sink_music.imp fun _ m ↦ m.mono fun m b _ z hz ↦
      ((m (sh (b^4)⁻¹ z) hz.slab).const_smul (crack _ z)).const_smul _
  · exact fun _ hz ha _ ↦ (h.sleep hz ha).mono fun h b _ ↦ (h b).2
  · exact fun θ _ hz hc ↦ h.silent g hz hc θ

lemma bolt : p.Bolt d n (p.c.plant p.ω.K n u S) :=
  (((h.bolt_mean hn).add (h.bolt_wave g hn)).add
    ((h.streams g).regular.sound.strikes hn)).congr
      (.of_forall (funext fun _ ↦ by simp [pulse,strike,plant,seedling,sink,smul_add]))

lemma cue : Ev (Cue d n (n+4) (p.c.plant p.ω.K n u S) (song (p.c.beam S))) := by
  have hp : Ev (∀ i, OutWeak d 0 (bury p.ω.K (u.2.1 i))) :=
    eventually_all.mpr fun i ↦ shallow (h.phase i)
  have hw : Ev (∀ θ, OutWeak d 4 (bury p.ω.K (dress (sliceWave (u.2.2 - rind S) θ)))) :=
    ev_forall.mpr fun θ ↦ deep (h.gained g hn θ)
  filter_upwards [deep h.mean,hp,hw] with _ hm hp hw using sink_cue hm hp hw _

lemma image [Reduced.ReducedAPI] {H : Hy Story} (hh : p.Fit d 2 H) :
    Ev (Image d .int n (p.c.dResidual 0 H (p.c.plant p.ω.K n u S)) (fun _ ↦ p.c.normal u)) :=
  normal_pulse g hh (h.bolt g hn).base ((h.streams g).rings.mono fun r ↦ r.inlay ..) _

omit hn

lemma seen : p.Seen d (p.c.plant p.ω.K n u S) (note n (song (p.c.beam S))) := by
  refine Seen.trans ?_ ((h.streams g).regular.sound.seen g)
  exact {
    mean := fun z hz ha ↦ (h.sleep hz ha).mono fun v b _ ↦ by
      simp [plant,seedling,pulse,strike,sink,sinkMean,hum,song,(v b).1]
    wave := fun z hz ha ↦ (h.sleep hz ha).mono fun v b _ θ ↦ by
      simp [plant,seedling,pulse,strike,sink,sinkMean,hum,song,(v b).2]
    phase := fun z hz ha ↦ (crack_shuts (p := p) hz ha).mono fun v b _ i ↦ by
      simp [plant,seedling,pulse,strike,sink,sinkMean,hum,song,bury,v] }

lemma dark {P : Hy (ℝ → Prop)} (q : Ev (Stream.Past P))
    (s : Ev (∀ t, |t| < d → P t → Dull u t)) :
    p.Dark d P (p.c.plant p.ω.K n u S) := by
  have a := strike_dark (w := (p.c.beam S : Hy WaveFn)) (d := d) (P := P) (p := p) n (by
    filter_upwards [(h.streams g).past rfl,q,s,h.trail] with _ a q s t
    exact a _ q fun v hv hp ↦ t.pale hv.1 (s _ hv.1 hp).1.2 hv.2)
  have v : p.Dark d P (pulse n (sink p.ω.K u S)) := by
    filter_upwards [s,h.trail] with _ s t b _ z hz hp
    obtain ⟨⟨m,w⟩,i⟩ := s _ hz.slab hp
    simp [pulse,sink,sinkMean,sinkWave,song,hum,bury,sliceWave,sh,
      rind_pale t hz.slab w,m,w,i]
  exact (v.add a).congr (.of_forall (funext fun _ ↦ (smul_add ..).symm))

end Cache
end Pier

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef
