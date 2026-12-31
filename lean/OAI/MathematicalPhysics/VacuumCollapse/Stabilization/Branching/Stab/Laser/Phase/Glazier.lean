module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Tiling
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Badge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WKBTranslate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.StabLaserFastJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase

/-!
# Certifying the input to the phase-shift parametrix

At a point with a regular WKB representation, we take as carrier
the angular derivative of the amplitude. The matching between the
spike in the potential and the leading derivative of this carrier
is crucial. Also, it nearly solves the equation: this follows
by angle differentiation of the profile residual.

We permit somewhat unbounded phases (the uniformity used near
the red ray). The required geometry of these phases is an external
input.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set SmoothBranching.Ultra SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

namespace Glazier
open SmoothBranching.Extensions

local notation "X" => V 4
local notation "U" => Ten ℝ
local notation "A" => Reduced.Param
local notation "Z" => Jet2 U
local notation "psym" => Reduced.psym
local notation "lin" => Reduced.form.lin

/-! ## Smooth functions near compact sets -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma near_replace {x : E} {y z : Hy E} (h : Near (𝓝 x) y) (d : ‖y-z‖ ≺ 1) :
    Near (𝓝 x) z := by
  rw [near_nhds_iff] at *
  have : Ev (dist z x ≤ ‖y-z‖ + dist y x) :=
    filter_all _ => by rw [← dist_eq_norm,dist_comm y z]; exact dist_triangle ..
  vgrow [this,h,d]

lemma near_lip [NormedSpace ℝ E] [NormedSpace ℝ F] {x : E} {f : E → F}
    (c : ContDiffAt ℝ 1 f x) {y z : Hy E} (h : Near (𝓝 x) y) (d : ‖y-z‖ ≺ 1) :
    ‖f y-f z‖ ≲ ‖y-z‖ := by
  obtain ⟨K,_,t,l⟩ := c.exists_lipschitzOnWith
  have b : Ev (‖f y-f z‖ ≤ K * ‖y-z‖) :=
    filter_all _ => l.norm_sub_le ¡(h t) ¡(near_replace h d t)
  vgrow [b]

lemma sub_prod_left (y : Hy E) (u v : Hy F) :
    ‖(y,u)-(y,v)‖ ≲ ‖u-v‖ := by
  simp only [Prod.mk_sub_mk, sub_self]; vgrow []

lemma sub_prod_right (u v : Hy E) (z : Hy F) :
    ‖(u,z)-(v,z)‖ ≲ ‖u-v‖ := by
  simp only [Prod.mk_sub_mk, sub_self]; vgrow []

end

def Warm (u : Hy U) := ∃ u₀, Reduced.Good u₀ ∧ Near (𝓝 u₀) u

namespace Warm

variable {u v : Hy U}

lemma good (h : Warm u) : Ev (Reduced.Good u) :=
  let ⟨_,g,n⟩ := h; n (Reduced.isOpen_good.mem_nhds g)

lemma replace (h : Warm u) (d : ‖u-v‖ ≺ 1) : Warm v :=
  let ⟨_,g,n⟩ := h; ⟨_,g,near_replace n d⟩

lemma matrix (h : Warm u) (d : ‖u-v‖ ≺ 1) :
    ‖psym u - psym v‖ ≲ ‖u-v‖ :=
  let ⟨_,g,n⟩ := h
  near_lip (Reduced.psym_cd contDiffAt_id g) n d

end Warm

structure Placid (p : Hy A) (j : Hy Z) : Prop where
  param : ‖p‖ ≲ 1
  jet : ‖j‖ ≲ 1
  value : Warm j.1.1

lemma low_diff (j k : Hy Z) : ‖j.1.1-k.1.1‖ ≲ ‖j-k‖ := by
  change ‖(j-k).1.1‖ ≲ ‖j-k‖; vgrow []

namespace Placid

variable {p q : Hy A} {j k : Hy Z}

lemma replace (h : Placid p j) (dj : ‖j-k‖ ≺ 1) : Placid p k :=
  ⟨h.param,by vgrow! [h.jet,dj],h.value.replace (by ugrow [low_diff j k,dj])⟩

lemma near (h : Placid p j) : ∃ z : A × Z,
    Reduced.Good z.2.1.1 ∧ Near (𝓝 z) (p,j) := by
  obtain ⟨p₀,hp⟩ := has_limit h.param
  obtain ⟨k,n⟩ := has_limit h.jet
  obtain ⟨y,g,m⟩ := h.value
  have e : y = k.1.1 := tendsto_nhds_unique m.tendsto (n.map continuousAt_fst.fst).tendsto
  exact ⟨(p₀,k),e ▸ g,hp.prodMk n⟩

lemma lc (h : Placid p j) : ‖lin (p,j)‖ ≲ 1 :=
  let ⟨_,g,n⟩ := h.near
  near_bdd (n.map (Reduced.lin_cd g).continuousAt)

lemma c (h : Placid p j) : ‖(lin (p,j)).c‖ ≲ 1 := by
  unfold LC.c; vgrow [h.lc]

lemma lip (h : Placid p j) (dj : ‖j-k‖ ≺ 1) :
    ‖lin (p,j)-lin (p,k)‖ ≲ ‖j-k‖ := by
  obtain ⟨_,g,n⟩ := h.near
  have d := sub_prod_left p j k
  exact (near_lip ((Reduced.lin_cd g).of_le (by decide)) n (by ugrow [dj,d])).trans d

lemma near_c (h : Placid p j) (dq : ‖p-q‖ ≺ 1) (dj : ‖j-k‖ ≺ 1) :
    ‖(lin (p,j)).c-(lin (q,k)).c‖ ≺ 1 := by
  obtain ⟨_,g,n⟩ := h.near
  have d : ‖(p,j)-(q,k)‖ ≺ 1 := by
    simp only [Prod.mk_sub_mk]; vgrow [dj,dq]
  change ‖(lin (p,j) - lin (q,k)).2.2‖ ≺ 1
  vgrow [near_lip ((Reduced.lin_cd g).of_le (by decide)) n d,d]

end Placid

/-! ## The acoustic covector -/

def acoustic (u : U) (ξ : X) := Reduced.form.acoustic (0,u) ξ

lemma acoustic_cd {u : U} {ξ : X} (h : Reduced.Good u) :
    ContDiffAt ℝ ∞ (fun z => acoustic z.1 z.2) (u,ξ) := by
  have s : Reduced.form.smoothAt (0,u) := Reduced.form_smoothAt h
  exact (s.acoustic ξ).comp (u,ξ) ((contDiffAt_const.prodMk contDiffAt_fst).prodMk
    contDiffAt_snd)

lemma acoustic_param (p : A) (u : U) (ξ : X) :
    Reduced.form.acoustic (p,u) ξ = acoustic u ξ := by
  have e : (fun z => Reduced.form.a (z + (p,0))) = Reduced.form.a := by
    funext z; change psym (z.2 + 0) = _; rw [add_zero]; rfl
  have d := fderiv_comp_add_right (𝕜 := ℝ) (f := Reduced.form.a) (x := (0,u)) (p,0)
  rw [e,Prod.mk_add_mk,zero_add,add_zero] at d
  unfold acoustic Form.acoustic
  rw [d]

lemma symb_eq (a : Mat 4 4) (ξ : X) : symb a ξ = ξ ⬝ᵥ (a *ᵥ ξ) := by
  simp only [symb,boxJet,Matrix.mulVec,dotProduct,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma acoustic_smul (u : U) (t : ℝ) (ξ : X) :
    acoustic u (t • ξ) = t^2 • acoustic u ξ := by
  funext i
  simp [acoustic, Form.acoustic, symb_eq, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, sq, mul_assoc]

lemma acoustic_restore (u : U) {t : ℝ} (h : t ≠ 0) (ξ : X) :
    t^2 • acoustic u (t⁻¹ • ξ) = acoustic u ξ := by
  rw [← acoustic_smul,smul_inv_smul₀ h]

lemma Warm.acoustic_lip {u v : Hy U} (h : Warm u) (d : ‖u-v‖ ≺ 1)
    {L : Hy ℝ} (n : Ev (L ≠ 0)) {ξ : Hy X} (b : ‖ξ‖ ≲ L) :
    ‖acoustic u ξ - acoustic v ξ‖ ≲ L^2 * ‖u-v‖ := by
  let y : Hy X := L⁻¹ • ξ
  obtain ⟨_,ny⟩ := has_limit (show ‖y‖ ≲ 1 by unfold y; vgrow [b,n])
  obtain ⟨_,g,nu⟩ := h
  have s := sub_prod_right u v y
  have d' : ‖(u,y)-(v,y)‖ ≺ 1 := by ugrow [s,d]
  have l : ‖acoustic u y - acoustic v y‖ ≲ ‖u-v‖ :=
    (near_lip ((acoustic_cd g).of_le (by decide)) (nu.prodMk ny) d').trans s
  apply transfer_norm (g := L^2 • (acoustic u y - acoustic v y))
  · vgrow [l]
  · unfold y
    filter_upwards [n] with i n
    rw [smul_sub,acoustic_restore _ n,acoustic_restore _ n]

lemma Warm.acoustic_jet {u : Hy (X → U)} {ξ : Hy (X → X)} {x : Hy X}
    (h : Warm (u x)) (ju : JetAt .base 2 1 u x)
    {L : Hy ℝ} (n : Ev (L ≠ 0)) (j : JetAt .base 2 L ξ x) :
    JetAt .base 2 (L^2) (fun z => acoustic (u z) (ξ z)) x := by
  have sc : JetAt .base 2 1 (fun z => L⁻¹ • ξ z) x :=
    (j.const_smul (.refl _)).mono (by ugrow [n])
  obtain ⟨_,nx⟩ := has_limit (Budget.bound_base.mp sc.val)
  obtain ⟨_,g,nu⟩ := h
  have je := (ju.prodMk sc).comp_left
    (JetAt.of_near ((acoustic_cd g).of_le (by decide)) (nu.prodMk nx)) (.const _)
  apply ((je.const_smul (.refl (L^2))).mono (by ugrow [])).congr
  filter_upwards [n] with i n
  exact .of_forall fun z => (acoustic_restore _ n _).symm

/-! ## Potential of a WKB jet -/

def burst (K : ℝ) (j : Z) (ξ : X) (D : U) : Z :=
  (j.1,j.2 + K • topHess ξ D)

def strike (K : ℝ) (D μ : U) := K • Matrix.vecMulVec D μ

lemma lin_burst (K : ℝ) (p : A) (j : Z) (ξ : X) (D : U) :
    lin (p, burst K j ξ D) =
      lin (p, j) + (0,0,strike K D (acoustic j.1.1 ξ)) := by
  refine Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm ?_)
  change (lin (p, burst K j ξ D)).c = (lin (p,j)).c + _
  have e : beat K⁻¹ j (ξ,0) (0,0,D) = j := by
    have z : crossJet (ξ,0) (0 : Jet1 U) = 0 := by
      simp [crossJet]; exact ⟨funext fun _ => smul_zero _,rfl⟩
    simp [beat,z]
  have h := Reduced.form.lin_beatFull_c K⁻¹ p j (ξ,0) (0,0,D)
  simpa only [beatFull,e,inv_inv,Prod.fst_zero,smul_zero,add_zero,acoustic_param,
    burst,strike] using h

lemma strike_bound (K : Hy ℝ) (D μ : Hy U) :
    ‖strike K D μ‖ ≲ K * ‖D‖ * ‖μ‖ := by
  have h : Ev (‖Matrix.vecMulVec D μ‖ ≤ ‖D‖ * ‖μ‖) := by
    apply Ev.of_forall
    intro
    apply (Matrix.norm_le_iff (by positivity)).mpr
    intro i j
    rw [Matrix.vecMulVec_apply,norm_mul]
    gcongr <;> exact norm_le_pi_norm _ _
  unfold strike
  vgrow [h]

lemma strike_sub (K : ℝ) (D μ ν : U) :
    strike K D μ - strike K D ν = strike K D (μ-ν) := by
  rw [strike,strike,strike,Matrix.vecMulVec_sub,smul_sub]

def rate (s : Scale) : Hy ℝ := s.K ^ (1/1000000 : ℝ)

variable {s : Scale}

lemma rate_pos : Ev (0 < rate s) := s.huge.rpow_pos _

lemma strike_lip {u v D : Hy U} {ξ : Hy X} (h : Warm u)
    (d : ‖u-v‖ ≺ 1) (b : ‖ξ‖ ≲ rate s) (m : ‖D‖ ≲ small s) :
    ‖strike s.K D (acoustic u ξ) - strike s.K D (acoustic v ξ)‖
      ≲ s.K * ‖u-v‖ := by
  have j := h.acoustic_lip d (rate_pos.mono ne_of_gt) b
  have l : small s * rate s ^ 2 ≲ 1 := by
    unfold small rate; ugrow [s.K_pos,s.K_sub]
  simp only [strike_sub]
  ugrow [strike_bound s.K D (acoustic u ξ-acoustic v ξ),j,l,m]

lemma Placid.burst_lip {p : Hy A} {j k : Hy Z} {ξ : Hy X} {D : Hy U}
    (h : Placid p j) (dj : ‖j-k‖ ≺ 1)
    (b : ‖ξ‖ ≲ rate s) (m : ‖D‖ ≲ small s) :
    ‖lin (p, burst s.K j ξ D) - lin (p, burst s.K k ξ D)‖ ≲ s.K * ‖j-k‖ := by
  have d : ‖j.1.1-k.1.1‖ ≺ 1 := by ugrow [dj,low_diff j k]
  simp only [lin_burst, add_sub_add_comm, Prod.mk_sub_mk, sub_self]
  vgrow [strike_lip h.value d b m,h.lip dj,s.K_sub,low_diff j k]

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma pair_est {x : Hy E} {y : Hy F} {r : Hy ℝ}
    (hx : ‖x‖ ≲ r) (hy : ‖y‖ ≲ r) : ‖(x,y)‖ ≲ r := by vgrow [hx,hy]

lemma component {ι : Type} [Fintype ι] (x : Hy (ι → E)) (i : ι) :
    Ev (‖x i‖ ≤ ‖x‖) := .of_forall (norm_le_pi_norm ..)

variable [NormedSpace ℝ E]

lemma cross_bound (ξ : Hy Cov) (w : Hy (Jet1 E)) :
    ‖crossJet ξ w‖ ≲ ‖ξ‖ * ‖w‖ := by
  unfold crossJet modGrad
  refine pair_est (pair_est (by simp only [norm_zero]; exact .zero)
    (Core.pi_est (fun i => ?_))) (Core.pi_est (fun i => Core.pi_est (fun j => ?_)))
  · vgrow [component ξ.1 i]
  · vgrow [component ξ.1 i,component ξ.1 j,component ξ.2 i,component (ξ.2 i) j,
      component w.2 i, component w.2 j]

lemma top_bound (ξ : Hy X) (u : Hy E) : ‖topHess ξ u‖ ≲ ‖ξ‖^2 * ‖u‖ := by
  unfold topHess
  apply Core.pi_est; intro i
  apply Core.pi_est; intro j
  vgrow [component ξ i,component ξ j]

lemma beat_bound (p : Hy ℝ) (g : Hy (Jet2 E)) (ξ : Hy Cov) (v : Hy (Fast E)) :
    ‖beat p g ξ v - g‖ ≲ (|p|+‖ξ‖) * ‖v‖ := by
  simp only [beat, add_assoc, add_sub_cancel_left]
  vgrow [cross_bound ξ v.2.1]

def modulate (K : ℝ) (g : Jet2 E) (ξ : Cov) (v : Fast E) := beatFull K⁻¹ g ξ v

lemma modulate_bound (K : Hy ℝ) (k : 1 ≲ K) (g : Hy (Jet2 E)) (ξ : Hy Cov)
    {L : Hy ℝ} (l : 1 ≲ L) (b : ‖ξ‖ ≲ L) (v : Hy (Fast E)) :
    ‖modulate K g ξ v - g‖ ≲ K * L^2 * ‖v‖ := by
  have e : Ev (modulate K g ξ v - g = beat K⁻¹ g ξ v - g +
      (0,K • topHess ξ.1 v.2.2)) := by
    apply Ev.of_forall
    intro
    rw [sub_add_eq_add_sub,modulate,beatFull,inv_inv]
    exact congrArg (· - g) (Prod.ext (add_zero _).symm rfl)
  vgrow [beat_bound K⁻¹ g ξ v, top_bound ξ.1 v.2.2,e,k,l,b]

variable {f : Hy (Next.Pad → E)} {q : Hy Next.Pad} {M : Hy ℝ}

lemma dTheta_jet {m : ℕ} (h : JetAt .base (m+1) M f q) :
    JetAt .base m M (dTheta f) q := by
  exact (h.fderiv.clm_comp (L := ContinuousLinearMap.apply ℝ E ((0,1) : Next.Pad))
    (.const _)).mono (by ugrow [])

lemma angle_error (h : JetAt .base 1 M f q) :
    Ev (ContDiffAt ℝ 1 f q) ∧ ‖dTheta f q‖ ≲ M :=
  ⟨h.cd, Budget.bound_base.mp (dTheta_jet (m := 0) h).val⟩

lemma jFast_bound (h : JetAt .base 2 M f q) : ‖jFast f q‖ ≲ M :=
  Budget.bound_base.mp ((reads_jFast.jetAt (k := 0) h).val)

end

/-! ## The pointwise input -/

def angleAt (r : Next.Rep) (K : ℝ) (x : X) := angle r.φ K⁻¹ x

def defect (r : Next.Rep) (K : ℝ) (p : X → A) :=
  r.defect Reduced.qform K p

def model (r : Next.Rep) (K : ℝ) (p : X → A) (x : X) :=
  lin (p x,j2 (r.eval K) x)

def backdrop (r : Next.Rep) (p : X → A) (x : X) :=
  lin (p x,j2 r.g x)

def waveVec (r : Next.Rep) (x : X) := sp (grad r.φ x)

def glass (r : Next.Rep) (K : ℝ) (m : X → ℝ) : Glass SymIx where
  r := m
  φ := r.φ
  g := psym ∘ r.g
  μ x := acoustic (r.g x) (grad r.φ x)
  B := dTheta r.amp ∘ angleAt r K
  D := dTheta (dTheta r.amp) ∘ angleAt r K

def dust (s : Scale) : Hy ℝ := (s.K ^ 8)⁻¹

/-- WKB representation. Still no size assumption on the carrier. -/
structure Paint (s : Scale) (p : Hy (X → A)) (u : Hy Next.TenField)
    (r : Hy Next.Rep) (P : Hy (Coeff SymIx)) (x : Hy X) : Prop where
  g : JetAt .base 2 1 r.g x
  warm : Warm (r.g x)
  param : ‖p x‖ ≲ 1
  lin_eq : Ev (P x = lin (p x,j2 u x))
  eval : JetAt .base 2 (dust s) (u - r.eval s.K) x

/-- Bounds for a lit packet. -/
structure Ink (s : Scale) (p : Hy (X → A)) (u : Hy Next.TenField)
    (r : Hy Next.Rep) (P : Hy (Coeff SymIx)) (x : Hy X) (strict : Prop := True) : Prop
    extends Paint s p u r P x where
  cdg : Ev (ContDiffAt ℝ 6 r.g x)
  cdφ : Ev (ContDiffAt ℝ 7 r.φ x)
  phase : JetAt .base 3 (rate s) r.φ x
  amp : JetAt .base 3 (small s) r.amp (angleAt r s.K x)
  del : Ev (ContDiffAt ℝ 1 (defect r s.K p).1 (angleAt r s.K x)) ∧
    ‖dTheta (defect r s.K p).1 (angleAt r s.K x)‖ ≲ dust s
  eik : JetAt .base 1 (dust s) (defect r s.K p).2 x
  nz : 1 ≲ H s * ‖waveVec r x‖
  curvature : strict → ∀ y z : Hy (V 3), Ev (y ⬝ᵥ waveVec r x = 0) → Ev (z ⬝ᵥ waveVec r x = 0) →
    z ⬝ᵥ fderiv ℝ (waveVec r) x (tx 0 y) ≲ ‖waveVec r x‖ * ‖y‖ * ‖z‖

def raw (r : Next.Rep) (K : ℝ) (x : X) := jFast r.amp (angleAt r K x)
def bulk (r : Next.Rep) (K : ℝ) (x : X) :=
  beat K⁻¹ (j2 r.g x) (jCov r.φ x) (raw r K x)
def tip (r : Next.Rep) (K : ℝ) (x : X) := (raw r K x).2.2

variable {p : Hy (X → A)} {u : Hy Next.TenField} {r : Hy Next.Rep}
  {P : Hy (Coeff SymIx)} {x : Hy X} {m : Hy (X → ℝ)}

lemma k_nonzero : Ev ((s.K)⁻¹ ≠ 0) := by ugrow [s.K_pos]

lemma dust_negl : dust s ≺ 1 := by unfold dust; ugrow [s.K_sub]

lemma rates (s : Scale) :
    (1 ≲ rate s) ∧ (rate s ^ 2 ≲ H s) ∧
    (H s ≺ s.K) ∧ (rate s ^ 2 * small s ≺ 1) ∧
    (1 ≲ small s * s.K) := by
  unfold rate H small
  ugrow [s.K_pos, s.K_sub]

lemma eval_cd
    (g : Ev (ContDiffAt ℝ 2 r.g x)) (c : Ev (ContDiffAt ℝ 2 r.φ x))
    (a : Ev (ContDiffAt ℝ 2 r.amp (angleAt r s.K x))) :
    Ev (ContDiffAt ℝ 2 (r.eval s.K) x) :=
  filter_all _ => (¡g).add (contDiffAt_const.smul ((¡a).comp x (cd_angle ¡c _)))

lemma eval_jet
    (g : Ev (ContDiffAt ℝ 2 r.g x)) (c : Ev (ContDiffAt ℝ 2 r.φ x))
    (a : Ev (ContDiffAt ℝ 2 r.amp (angleAt r s.K x))) :
    Ev (j2 (r.eval s.K) x =
      modulate s.K (j2 r.g x) (jCov r.φ x) (raw r s.K x)) :=
  filter_all _ => jet_modulated ¡(k_nonzero (s := s)) ¡g ¡c ¡a

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Hy (X → E)} {ρ : Hy ℝ}

lemma recover {m : Hy ℕ}
    (e : JetAt .base m ρ (u-v) x)
    (t : JetAt .base m 1 v x) (sm : ρ ≺ 1) :
    JetAt .base m 1 u x :=
  ((e.mono (by ugrow [sm])).add t).congr
    (filter_all _ => .of_forall (fun _ => (sub_add_cancel ..).symm))

lemma diff_value {m : Hy ℕ}
    (e : JetAt .base m ρ (u-v) x) (sm : ρ ≺ 1) :
    ‖v x - u x‖ ≺ 1 := by
  have d : ‖u x - v x‖ ≲ ρ := Budget.bound_base.mp e.val
  have n : Ev (‖v x-u x‖ = ‖u x-v x‖) := .of_forall (norm_sub_rev ..)
  ugrow [d,n,sm]

lemma diff_jet (e : JetAt .base 2 ρ (u-v) x)
    (cv : Ev (ContDiffAt ℝ 2 v x)) :
    ‖j2 v x - j2 u x‖ ≲ ρ := by
  apply transfer_bound (j2_of_jet e)
  filter_upwards [e.cd,cv] with i ce cv
  rw [norm_sub_rev, j2_sub _ cv]
  have c : ContDiffAt ℝ 2 (u-v + v) x := ce.add cv
  rwa [sub_add_cancel] at c

lemma diff_grad (e : JetAt .base 2 ρ (u-v) x)
    (cv : Ev (ContDiffAt ℝ 2 v x)) (sm : ρ ≺ 1) :
    ‖grad v x - grad u x‖ ≺ 1 := by
  change ‖(j2 v x - j2 u x).1.2‖ ≺ 1
  vgrow [diff_jet e cv,sm]

end

namespace Paint

variable (h : Paint s p u r P x)
include h

lemma placid : Placid (p x) (j2 r.g x) :=
  ⟨h.param,j2_of_jet h.g,h.warm⟩

lemma diff (c : Ev (ContDiffAt ℝ 2 (r.eval s.K) x)) :
    ‖j2 (r.eval s.K) x - j2 u x‖ ≲ dust s := diff_jet h.eval c

/-- If the eval jet is already near the backdrop we need no spike. -/
lemma bare (c : Ev (ContDiffAt ℝ 2 (r.eval s.K) x))
    (b : ‖j2 (r.eval s.K) x - j2 r.g x‖ ≺ 1) :
    ‖(P x).c - (backdrop r p x).c‖ ≺ 1 := by
  have d : ‖j2 r.g x - j2 u x‖ ≺ 1 := by
    have e : Ev (j2 r.g x - j2 u x =
        (j2 (r.eval s.K) x - j2 u x) - (j2 (r.eval s.K) x - j2 r.g x)) :=
      filter_all _ => by abel
    vgrow [e,b,h.diff c,dust_negl (s := s)]
  have l := h.placid.near_c (q := p x) (by simp; ugrow []) d
  have e : Ev (‖(P x).c - (backdrop r p x).c‖ =
      ‖(lin (p x,j2 r.g x)).c - (lin (p x,j2 u x)).c‖) := by
    filter_upwards [h.lin_eq] with i hi
    rw [hi,norm_sub_rev]; rfl
  ugrow [e,l]

end Paint

lemma cov_bound {φ : Hy (X → ℝ)} {L : Hy ℝ} (j : JetAt .base 2 L φ x) :
    ‖jCov φ x‖ ≲ L :=
  Budget.bound_base.mp ((reads_jCov.jetAt (k := 0) j).val)

namespace Ink

variable {strict : Prop} (h : Ink s p u r P x strict)
include h

lemma phase2 : JetAt .base 2 (rate s) r.φ x := h.phase.of_le (filter_all _ => by decide)

lemma amp2 : JetAt .base 2 (small s) r.amp (angleAt r s.K x) :=
  h.amp.of_le (filter_all _ => by decide)

lemma eval_cd : Ev (ContDiffAt ℝ 2 (r.eval s.K) x) :=
  Glazier.eval_cd h.g.cd h.phase2.cd h.amp2.cd

lemma front : Ev (j2 (r.eval s.K) x = burst s.K (bulk r s.K x)
    (grad r.φ x) (tip r s.K x)) := by
  simpa only [modulate,beatFull,inv_inv,bulk,tip,jCov,burst] using
    eval_jet h.g.cd h.phase2.cd h.amp2.cd

lemma raw_bound : ‖raw r s.K x‖ ≲ small s := jFast_bound h.amp2

lemma tip_bound : ‖tip r s.K x‖ ≲ small s := by
  unfold tip; vgrow [h.raw_bound]

lemma grad_bound : ‖grad r.φ x‖ ≲ rate s := by
  change ‖(jCov r.φ x).1‖ ≲ rate s; vgrow [cov_bound h.phase2]

lemma bulk_near : ‖bulk r s.K x - j2 r.g x‖ ≺ 1 := by
  unfold bulk
  ugrow [beat_bound s.K⁻¹ (j2 r.g x) (jCov r.φ x) (raw r s.K x), cov_bound h.phase2,
    h.raw_bound,rates s,s.K_pos]

lemma bulk_placid : Placid (p x) (bulk r s.K x) := by
  apply h.placid.replace
  simpa only [norm_sub_rev (j2 _ _)] using h.bulk_near

lemma bulk_low : ‖(bulk r s.K x).1.1 - r.g x‖ ≲ s.K⁻¹ * small s := by
  have e : Ev ((bulk r s.K x).1.1 - r.g x = s.K⁻¹ • (raw r s.K x).1.1.1) :=
    filter_all _ => by rw [bulk,beat_val]; exact add_sub_cancel_left ..
  vgrow [e,h.raw_bound]

lemma eval_good : Ev (Reduced.Good (r.eval s.K x)) := by
  filter_upwards [h.bulk_placid.value.good,h.front] with i g e
  change Reduced.Good (j2 (r.eval s.K) x).1.1
  rw [e]; exact g

omit h in
lemma burst_add (K : ℝ) (j k : Z) (ξ : X) (D : U) :
    burst K (j+k) ξ D = burst K j ξ D + k :=
  Prod.ext rfl (add_right_comm ..)

lemma perturb :
    ‖model r s.K p x - P x‖ ≲ s.K * dust s := by
  let k : Hy Z := bulk r s.K x + (j2 u x - j2 (r.eval s.K) x)
  have d : ‖bulk r s.K x - k‖ ≲ dust s :=
    transfer_norm (h.diff h.eval_cd) (filter_all _ => by unfold k; abel)
  have n : ‖bulk r s.K x - k‖ ≺ 1 := by ugrow [d,dust_negl (s := s)]
  have l := h.bulk_placid.burst_lip n h.grad_bound h.tip_bound
  apply transfer_norm (l.trans (by ugrow [d]))
  filter_upwards [h.lin_eq,h.front] with i e e'
  rw [e,burst_add,← e', add_sub_cancel]; rfl

lemma model_a : Ev ((model r s.K p x).a = psym (bulk r s.K x).1.1) :=
  filter_all _ => by rw [model,¡h.front]; rfl

lemma close : ‖psym (r.g x) - (P x).a‖ ≲ H s / s.K := by
  let v : Hy U := (bulk r s.K x).1.1
  have d : ‖v - r.g x‖ ≺ 1 := by unfold v; ugrow [h.bulk_low,rates s]
  have l : ‖psym v - psym (r.g x)‖ ≲ s.K⁻¹ * small s :=
    (h.bulk_placid.value.matrix d).trans h.bulk_low
  have e : Ev (psym (r.g x) - (P x).a =
      (model r s.K p x - P x).1 - (psym v - psym (r.g x))) := by
    filter_upwards [h.model_a] with i eq
    unfold v
    rw [← eq]
    rw [Prod.fst_sub]; unfold LC.a
    abel
  have j := h.perturb
  unfold dust at j
  vgrow [e,j,l,rates s]

lemma model_c : Ev ((model r s.K p x).c =
    (lin (p x, bulk r s.K x)).c +
    strike s.K (tip r s.K x) (acoustic (bulk r s.K x).1.1 (grad r.φ x))) :=
  filter_all _ => by rw [model,¡h.front,lin_burst]; rfl

lemma gap (m : Hy (X → ℝ)) :
    ‖(P x).c - (glass r s.K m).spike s.K x - (backdrop r p x).c‖ ≺ 1 := by
  let J : Hy (Matrix SymIx SymIx ℝ) := strike s.K (tip r s.K x)
    (acoustic (bulk r s.K x).1.1 (grad r.φ x))
  have d : ‖(bulk r s.K x).1.1-r.g x‖ ≺ 1 := by ugrow [h.bulk_low,rates s]
  have l : ‖J - (glass r s.K m).spike s.K x‖ ≲ small s :=
    (strike_lip h.bulk_placid.value d h.grad_bound h.tip_bound).trans
      (by ugrow [h.bulk_low])
  have b : ‖(lin (p x, bulk r s.K x)).c - (backdrop r p x).c‖ ≺ 1 :=
    h.bulk_placid.near_c (by simp; ugrow []) h.bulk_near
  have e : Ev ((P x).c - (glass r s.K m).spike s.K x - (backdrop r p x).c =
      ((lin (p x, bulk r s.K x)).c - (backdrop r p x).c) +
      (J - (glass r s.K m).spike s.K x) - (model r s.K p x - P x).2.2) := by
    filter_upwards [h.model_c] with i eq
    unfold LC.c at eq ⊢
    rw [Prod.snd_sub,Prod.snd_sub,eq]; unfold J
    abel
  have j := h.perturb
  unfold dust at j
  vgrow [e,j,l,b,rates s]

end Ink

/-! ## The carrier -/

section

variable {M : Hy ℝ}
    (a : JetAt .base 3 M r.amp (angleAt r s.K x))
    (c : JetAt .base 2 (rate s) r.φ x)
    (m : Hy (X → ℝ))

include a

lemma d_amp : JetAt .base 2 M (dTheta r.amp) (angleAt r s.K x) :=
  dTheta_jet (m := 2) a

lemma B_bound : ‖(glass r s.K m).B x‖ ≲ M :=
  Budget.bound_base.mp (d_amp a).val

lemma D_bound : ‖(glass r s.K m).D x‖ ≲ M :=
  Budget.bound_base.mp (dTheta_jet (m := 1) (d_amp a)).val

include c

lemma B_cd : Ev (ContDiffAt ℝ 2 (glass r s.K m).B x) :=
  filter_all _ => (¡(d_amp a).cd).comp x (cd_angle ¡c.cd _)

lemma D_cont : Ev (ContinuousAt (glass r s.K m).D x) := by
  have d := (dTheta_jet (m := 1) (d_amp a)).cd
  exact filter_all _ => (¡d).continuousAt.comp (cd_angle ¡c.cd _).continuousAt

lemma carrier_top :
    ‖j2 (glass r s.K m).B x‖ ≲ s.K^3 * M := by
  let v : Hy (Fast U) := jFast (dTheta r.amp) (angleAt r s.K x)
  have b : ‖v‖ ≲ M := jFast_bound (d_amp a)
  have e : Ev (s.K⁻¹ • j2 (glass r s.K m).B x =
      modulate s.K 0 (jCov r.φ x) v) := by
    filter_upwards [k_nonzero (s := s), c.cd,(d_amp a).cd] with i k pc ac
    have j := jet_modulated (g := 0) k contDiffAt_const pc ac
    rw [zero_add,j2_zero,j2_const_smul] at j
    exact j
  have l := modulate_bound s.K (by ugrow [s.K_sub]) 0 _ (rates s).1 (cov_bound c) v
  simp only [sub_zero] at l
  vgrow [e,l,b,rates s]

lemma carrier_error :
    ‖grad (glass r s.K m).B x -
      s.K • (fun i => grad r.φ x i • (glass r s.K m).D x)‖ ≲ M := by
  let v : Hy (Fast U) := jFast (dTheta r.amp) (angleAt r s.K x)
  have b : ‖v‖ ≲ M := jFast_bound (d_amp a)
  apply transfer_norm (g := v.1.1.2)
  · vgrow [b]
  filter_upwards [c.cd,(d_amp a).cd] with i pc ac
  funext j
  change pd j (dTheta r.amp ∘ angle r.φ s.K⁻¹) x - s.K • (pd j r.φ x •
    dTheta (dTheta r.amp) (angle r.φ s.K⁻¹ x)) = _
  rw [pd_angle (pc.differentiableAt (by decide)) (ac.differentiableAt (by decide)),
    inv_inv,add_sub_cancel_right]
  rfl

end

lemma resid_bound (l : Hy (LC SymIx ℝ)) (j : Hy Z) :
    ‖l.resid j‖ ≲ ‖l‖ * ‖j‖ := by
  change ‖LC.residL SymIx ℝ l j‖ ≲ _
  vgrow []

lemma wave_change {Q : Hy (Coeff SymIx)} :
    ‖wc P u x‖ ≲ ‖wc Q u x‖ + ‖Q x-P x‖ * ‖j2 u x‖ := by
  have e : Ev (wc P u x = wc Q u x - (Q x-P x).resid (j2 u x)) := by
    apply Ev.of_forall
    intro
    change LC.residL _ _ (P x) _ = LC.residL _ _ (Q x) _ - LC.residL _ _ (Q x-P x) _
    rw [map_sub, sub_apply, sub_sub_cancel]
  vgrow [e,resid_bound (Q x-P x) (j2 u x)]

namespace Ink

variable {strict : Prop} (h : Ink s p u r P x strict) (m : Hy (X → ℝ))
include h

lemma wave_eq [Reduced.ReducedAPI] :
    Ev (s.K⁻¹ • wc (model r s.K p) (glass r s.K m).B x =
      dTheta (defect r s.K p).1 (angleAt r s.K x) -
      (s.K * (defect r s.K p).2 x) •
        dTheta (dTheta (dTheta r.amp)) (angleAt r s.K x)) := by
  filter_upwards [k_nonzero (s := s), h.cdg, h.phase.cd, h.amp.cd,
    h.eval_good,h.del.1] with i k cg cφ a g d
  have he := Reduced.qform.dTheta_del_eval (Y := p) 1 k (cg.of_le (by decide)) cφ a
    (by rw [Reduced.qform_one]; exact Reduced.form_smoothAt g)
    (d.differentiableAt (by decide))
  rw [Reduced.qform_one,inv_inv] at he
  exact (eq_sub_iff_add_eq).mpr he.symm

lemma wave_model [Reduced.ReducedAPI] :
    ‖wc (model r s.K p) (glass r s.K m).B x‖ ≲ small s := by
  have d := h.del.2
  have a := Budget.bound_base.mp
    (dTheta_jet (m := 0) (dTheta_jet (m := 1) (d_amp h.amp))).val
  have g := Budget.bound_base.mp h.eik.val
  unfold dust at d g
  vgrow [h.wave_eq m,d,a,g,rates s]

lemma wave [Reduced.ReducedAPI] : ‖wc P (glass r s.K m).B x‖ ≲ small s := by
  apply (wave_change (Q := model r s.K p)).trans
  have j := h.perturb
  unfold dust at j
  ugrow [h.wave_model m,j,carrier_top h.amp h.phase2 m,rates s]

lemma power [Reduced.ReducedAPI]
    (sup : Ev (1 < m x → (glass r s.K m).B x = 0 ∧ (glass r s.K m).D x = 0)) :
    Power s P (glass r s.K m) x where
  cd := B_cd h.amp h.phase2 m
  cont := D_cont h.amp h.phase2 m
  support := sup
  B := B_bound h.amp m
  D := D_bound h.amp m
  wave := h.wave m
  error := carrier_error h.amp h.phase2 m
  potential := by
    have b : ‖(backdrop r p x).c‖ ≲ 1 := h.placid.c
    vgrow! [h.gap m,b]

/-! ## Phase geometry -/

lemma matrix : JetAt .base 2 1 (psym ∘ r.g) x := by
  obtain ⟨_,g,n⟩ := h.warm
  exact h.g.comp_left (JetAt.of_near (Reduced.psym_cd contDiffAt_id g) n) (.const _)

lemma mu_cd : Ev (ContDiffAt ℝ 6 (glass r s.K m).μ x) := by
  filter_upwards [h.cdφ,h.cdg,h.warm.good] with i c b g
  exact ((acoustic_cd g).of_le (by decide : 6 ≤ (∞ : ℕ∞ω))).comp x
    (f := fun y => (r.g y,grad r.φ y)) (b.prodMk (c.grad (by decide)))

lemma mu_jet : JetAt .base 2 (rate s ^ 2) (glass r s.K m).μ x :=
  h.warm.acoustic_jet h.g (rate_pos.mono ne_of_gt) (jet_grad h.phase)

lemma eik_jet : JetAt .base 1 (dust s) (glass r s.K m).eik x := by
  apply h.eik.congr
  apply Ev.of_forall
  intro
  exact .of_forall (fun _ => (symb_eq ..).symm)

lemma beam : Beam s (P x).a (glass r s.K m) x strict where
  cdφ := h.cdφ.mono fun c => c.of_le (by decide)
  cdg := filter_all _ => Reduced.psym_cd ¡h.cdg ¡h.warm.good
  cdμ := h.mu_cd m
  gradφ := (j2_of_jet (jet_grad h.phase)).trans (by ugrow [rates s])
  lowg := grad_of_jet (h.matrix.of_le (filter_all _ => by decide))
  g := (j2_of_jet h.matrix).trans (by ugrow [rates s])
  μ := (j2_of_jet (h.mu_jet m)).trans (rates s).2.1
  good := h.warm.good.mono Reduced.Good.goodA
  close := h.close
  eik := (j1_of_jet (h.eik_jet m)).trans (by unfold dust; ugrow [rates s])
  nonzero := h.nz
  angular := h.curvature

end Ink

lemma null_sp_ne {a : Mat 4 4} {k : X} (null : bil a k k = 0)
    (n : (a *ᵥ k) 0 ≠ 0) : sp k ≠ 0 := by
  intro e
  have zero (i : Fin 3) : k i.succ = 0 := congrFun e i
  have b : k 0 * (a *ᵥ k) 0 = 0 := by
    simpa [bil,dotProduct,Fin.sum_univ_succ (n := 3),zero] using null
  have z : k = 0 := funext (Fin.forall_fin_succ.mpr ⟨(mul_eq_zero.mp b).resolve_right n,zero⟩)
  rw [z,Matrix.mulVec_zero] at n
  exact n rfl

lemma near_nonzero {E : Type} [NormedAddCommGroup E] {x : Hy E} {y : E}
    (h : Near (𝓝 y) x) (n : y ≠ 0) : 1 ≲ ‖x‖ := by
  have b : ‖x-y‖ ≺ 1 := by simpa only [dist_eq_norm] using near_nhds_iff.mp h
  vgrow! [b,n]

lemma angular_bounded {k : Hy (X → V 3)} (j : JetAt .base 1 1 k x) (n : 1 ≲ ‖k x‖)
    (y z : Hy (V 3)) :
    z ⬝ᵥ fderiv ℝ k x (tx 0 y) ≲ ‖k x‖ * ‖y‖ * ‖z‖ := by
  have b : Ev (‖tx 0 y‖ = ‖y‖) := filter_all _ => by simp [norm_tx]
  change dotProductB z (fderiv ℝ k x (tx 0 y)) ≲ _
  have d := (j.fderiv (k := 0)).val
  vgrow [b,n,d]

lemma angular_regular {φ : Hy (X → ℝ)} (j : JetAt .base 2 1 φ x)
    (n : 1 ≲ ‖sp (grad φ x)‖) (y z : Hy (V 3)) :
    z ⬝ᵥ fderiv ℝ (sp ∘ grad φ) x (tx 0 y) ≲ ‖sp (grad φ x)‖ * ‖y‖ * ‖z‖ :=
  angular_bounded (jet_post (m := 1) (jet_grad j) contDiff_sp) n y z

/-! ## Application at a regular site -/

lemma small_negl : small s ≺ 1 := by unfold small; ugrow [s.K_pos,s.K_sub]

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (E → F)} {z : Hy E}

lemma small_jet {k : Hy ℕ} (h : JetAt s.sub k s.a f z) :
    JetAt .base k (small s) f z := by
  refine ⟨h.cd,?_⟩
  unfold small
  ugrow [h.bound,s.K_pos,s.K_sub,s.a_eq]

lemma fades {k : ℕ} (h : Far.FadesAt s f z) : JetAt .base k (dust s) f z := by
  refine ⟨(h k).1,?_⟩
  unfold dust
  ugrow [(h k).2,s.K_poly]

end

open GlobalK

lemma regular_ink {K : Key} (core : K.Core) {y : X} (hy : y ∈ K.zone)
    (spine : y ∈ Far.spine K) (near : Near (𝓝 y) x)
    (h : Far.At K Reduced.qform p u r y x)
    (param : ‖p x‖ ≲ 1) (eqn : Ev (P x = lin (p x,j2 u x))) :
    Ink K.ω p u r P x := by
  have ray : y ∈ Far.rays K 9 := by
    refine ⟨spine.1,?_⟩
    rw [spine.2]
    norm_num [Ray.Fleet.size]
  have b := core.base_cd hy
  have c := core.geometry.smooth.phase spine.1 (Or.inl hy)
  have base (n : ℕ) : JetAt .base n 1 K.base x :=
    JetAt.of_near (b.of_le (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))) near
  have phase (n : ℕ) : JetAt .base n 1 K.fleet.phase x :=
    JetAt.of_near (c.of_le (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))) near
  have err (n : ℕ) : JetAt .base n (small K.ω) (r.g-K.base) x :=
    small_jet ((h.slow n).mono (by ugrow [K.ω.a_sub]))
  have jg (n : ℕ) := recover (err n) (base n) small_negl
  have j (n : ℕ) := recover (small_jet (h.phase ray n)) (phase n) small_negl
  have ny : Near (𝓝 (K.fleet.k y)) (grad r.φ x) :=
    near_replace (near.map (c.grad (k := 0) (by decide)).continuousAt)
      (diff_grad (small_jet (h.phase ray 2)) (phase 2).cd small_negl)
  have w := core.geometry.wav spine.1
  have nz : 1 ≲ ‖waveVec r x‖ :=
    near_nonzero (ny.map continuous_sp.continuousAt) (null_sp_ne w.null w.neg.ne)
  let θ : Hy ℝ := (angleAt r K.ω.K x).2
  exact
    { g := jg 2
      warm := ⟨_,core.base_good hy,
        near_replace (near.map b.continuousAt) (diff_value (err 1) small_negl)⟩
      param := param
      lin_eq := eqn
      eval := fades h.eval
      cdg := (jg 6).cd
      cdφ := (j 7).cd
      phase := (j 3).mono (Budget.bound_base.mpr (rates K.ω).1)
      amp := small_jet (h.amp θ 3)
      del := angle_error (fades (h.del θ))
      eik := fades (h.eik ray)
      nz := by ugrow [nz,rates K.ω]
      curvature := fun _ v w _ _ => angular_regular (j 2) nz v w }

end Glazier

open Glazier

/-- The regular-site certificate. -/
theorem regular_provider [Reduced.ReducedAPI] : RegularAPI where
  light {K} core {p u r y} hy spine h {P} hp he hb := by
    let m : V 4 → ℝ := fun _ => 0
    refine ⟨glass r K.ω.K m,fun x near => ?_⟩
    have i := regular_ink core hy spine near (h x near) (hp x near) (he x near)
    have j : JetAt .base 2 (H K.ω) m x := JetAt.const (by simp; ugrow [])
    exact
      { base := hb x near
        geo := ⟨filter_all _ => contDiffAt_const, j2_of_jet j, fun _ => i.beam m⟩
        power := i.power m (.of_forall (fun h => (not_lt_of_ge zero_le_one h).elim)) }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Phase.regular_provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase
