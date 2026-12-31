module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom.Profiles
import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegArc
import OAI.MathematicalPhysics.NewtonianGravity.Extra

/-!
# Homographic motions

A radius and speed profile (`Track`) gives a reparametrized three-body trajectory
for any central frame. This yields the planar passage claims, and lets us study
linearization using the ordinary flow. For spatial variation we allow isometric
embedding.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom
open Filter Set Triple
open scoped Real Topology

variable {d : ℕ}

/-! ## Ordinary flow in Jacobi coordinates -/

section
variable {m : M} (hm : m.Pos)

def ordinary (hm : m.Pos) : VF (Pt d) where
  dom := Split.A.dom m
  vec := Split.A.vec m
  isOpen := Split.A.isOpen_dom m d
  contDiff := fun _ hz => (Split.A.analyticAt_vec hm hz).contDiffAt.contDiffWithinAt

lemma ordinary_dom : (ordinary (d := d) hm).dom = Split.A.dom m := by exact Eq.refl _

lemma ordinary_vec : (ordinary (d := d) hm).vec = Split.A.vec m := by exact Eq.refl _

lemma pass_flow {x : Pt d} {t : ℝ} (ht : t ∈ (ordinary hm).times x) :
    Split.A.Pass m t x ((ordinary hm).flow t x) := by
  let g := fun s => (ordinary hm).flow s x
  have h0 := (ordinary hm).uIcc_subset_times ht left_mem_uIcc
  have hmem s (hs : s ∈ (ordinary hm).times x) : g s ∈ Split.A.dom m :=
    (ordinary hm).flow_mem hs
  have hp : Split.A.Pass m (t - 0) (g 0) (g t) := by
    refine (Split.A.valid hm d).passOrd_of_deriv ((ordinary hm).ordConnected_times x)
      (g := g) ?_ ?_ h0 ht
    · rw [Split.reg_ordinary]
      exact hmem
    · intro s hs
      rw [Split.reg_vec _ hm (hmem s hs)]
      exact ((ordinary hm).hasDerivAt_flow hs).hasDerivWithinAt
  rw [show g 0 = x from (ordinary hm).flow_zero x, sub_zero] at hp
  exact hp

lemma flow_end {x y : Pt d} {t : ℝ} (ht : t ∈ (ordinary hm).times x)
    (p : Split.A.Pass m t x y) :
    (ordinary hm).flow t x = y :=
  (pass_flow hm ht).unique p hm

end

/-! ## Rotating axes -/

abbrev Lift (d : ℕ) := V 2 →L[ℝ] V d

/-- Co-rotating plane. -/
@[expose] def plane (i : Lift d) (θ : ℝ) : Lift d :=
  i.comp (azimuth 2 θ)

/-- Axes of a central frame in a given plane. -/
@[expose] def basis (o : PFrame) (i : Lift d) : ℂ × ℂ →L[ℝ] Q d :=
  (mapQ i).comp o.push

@[expose] def IsIso (i : Lift d) : Prop :=
  ∀ x, ‖i x‖ = ‖x‖

section
variable {i : Lift d}

lemma yaw_iso (θ : ℝ) : IsIso (azimuth 2 θ) :=
  (isRot_azimuth (.inl rfl) θ).norm_map

lemma IsIso.plane (hi : IsIso i) (θ : ℝ) : IsIso (plane i θ) :=
  fun _ => (hi _).trans (yaw_iso θ _)

lemma basis_plane (o : PFrame) (i : Lift d) (θ : ℝ) (z : ℂ × ℂ) :
    basis o (plane i θ) z = basis o i (Complex.exp (θ * Complex.I) • z) := by
  change mapQ i (mapQ (azimuth 2 θ) (o.push z)) = _
  rw [o.azimuth_push]
  rfl

lemma basis_deriv (o : PFrame) (i : Lift d) {θ : ℝ → ℝ} {c t : ℝ}
    (hθ : HasDerivAt θ c t) (z : ℂ × ℂ) :
    HasDerivAt (fun x => basis o (plane i (θ x)) z)
      (c • basis o (plane i (θ t)) (Complex.I • z)) t := by
  simp only [basis_plane]
  refine ((basis o i).hasFDerivAt.comp_hasDerivAt t
    ((hθ.ofReal_comp.mul_const Complex.I).cexp.smul_const z)).congr_deriv ?_
  rw [mul_left_comm, ← Complex.real_smul, smul_assoc, map_smul, mul_smul]

end

/-! ## Motion -/

namespace Track
variable (P : Track) (o : PFrame) (i : Lift d)

/-- Co-rotating plane along a profile, yaw zero at parameter a. -/
@[expose] def rot (a t : ℝ) : Lift d :=
  plane i (P.fee o.b a t).2

/-- Euler (or Lagrange) mode and its quarter turn. -/
@[expose] def E (a t : ℝ) : Q d :=
  basis o (P.rot o i a t) (1, 0)

@[expose] def F (a t : ℝ) : Q d :=
  basis o (P.rot o i a t) (Complex.I, 0)

/-- Phase point. -/
@[expose] def state (a t : ℝ) : Pt d :=
  ((P.R t)^2 • P.E o i a t,
   (o.b / P.R t * P.V t) • P.E o i a t + (o.b / P.R t * P.S t) • P.F o i a t)

variable {P o i} {a t h j : ℝ}

section
variable (d₀ : P.Reg o.b h j t) (ho : o.Good) (hi : IsIso i)
include d₀ ho hi

lemma Reg.mem (a) : (P.state o i a t).1 ∈ Split.A.domQ o.m := by
  have he : P.E o i a t ∈ Split.A.domQ o.m :=
    (Split.A.mapQ_mem_domQ o.m (hi.plane _)).mpr ho.central.dom
  intro s
  dsimp only [state]
  rw [map_smul, Prod.smul_snd]
  exact smul_ne_zero (pow_ne_zero _ d₀.pos.ne') (he s)

lemma Reg.accel (a) :
    Split.A.accel o.m (P.state o i a t).1 =
      (-o.U / ((P.R t)^2)^2) • P.E o i a t := by
  change Split.A.accel o.m ((P.R t)^2 • mapQ (plane i _) o.full) = _
  rw [Split.accel_smul _ _ (pow_pos d₀.pos _), Split.accel_mapQ _ _ (hi.plane _),
    ho.central.accel, map_smul, ← mul_smul, ← div_eq_inv_mul]
  rfl

end

private lemma deriv_rotating
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {e f : ℝ → X} {x y : ℝ → ℝ} {x' y' c : ℝ}
    (de : HasDerivAt e (c • f t) t) (df : HasDerivAt f (-c • e t) t)
    (dx : HasDerivAt x x' t) (dy : HasDerivAt y y' t) :
    HasDerivAt (fun u => x u • e u + y u • f u)
      ((x' - y t*c) • e t + (x t*c + y') • f t) t := by
  refine ((dx.smul de).add (dy.smul df)).congr_deriv ?_
  rw [← mul_smul, ← mul_smul, mul_neg, add_comm (_ • f t) (_ • e t), add_add_add_comm,
    ← add_smul, ← add_smul, sub_eq_add_neg]

private lemma Reg.unit (d₀ : P.Reg o.b h j t) :
    HasDerivAt (fun x => o.b / P.R x) (-(P.p t * P.V t * (o.b / P.R t))) t := by
  refine ((hasDerivAt_const t o.b).div d₀.dR d₀.pos.ne').congr_deriv ?_
  have := d₀.pos
  field_simp
  rw [zero_sub]

lemma Arc.deriv_basis (D : P.Arc o.b h j a t) (i : Lift d) (z : ℂ × ℂ) :
    HasDerivAt (fun x => basis o (P.rot o i a x) z)
      ((P.p t * (2 * P.S t)) • basis o (P.rot o i a t) (Complex.I • z)) t :=
  basis_deriv o i D.deriv.snd z

private lemma Arc.de (D : P.Arc o.b h j a t) (i : Lift d) :
    HasDerivAt (P.E o i a) ((P.p t * (2 * P.S t)) • P.F o i a t) t := by
  have h : Complex.I • ((1, 0) : ℂ × ℂ) = (Complex.I, 0) := Prod.ext (mul_one _) (mul_zero _)
  exact (D.deriv_basis i (1, 0)).congr_deriv (by rw [h]; rfl)

private lemma Arc.df (D : P.Arc o.b h j a t) (i : Lift d) :
    HasDerivAt (P.F o i a) ((-(P.p t * (2 * P.S t))) • P.E o i a t) t := by
  have h : Complex.I • ((Complex.I, 0) : ℂ × ℂ) = -(1, 0) :=
    Prod.ext Complex.I_mul_I ((mul_zero _).trans (neg_zero).symm)
  exact (D.deriv_basis i (Complex.I, 0)).congr_deriv (by
    rw [h, map_neg, smul_neg, neg_smul]; rfl)

private lemma Reg.rate_unit (d₀ : P.Reg o.b h j t) :
    (P.rate o.b t).1 * (o.b / P.R t) = P.p t * (2 * (P.R t)^2) := by
  change P.p t * (2 * (P.R t)^3 / o.b) * _ = _
  have := d₀.hb
  have := d₀.pos
  field_simp

private lemma Reg.rate_accel (d₀ : P.Reg o.b h j t) (ho : o.Good) :
    (P.rate o.b t).1 * (-o.U / ((P.R t)^2)^2) = -(P.p t * (o.b / P.R t)) := by
  have h : o.U = o.b^2 / 2 := by rw [ho.b_sq, mul_div_cancel_left₀ _ two_ne_zero]
  rw [h]
  change P.p t * (2 * (P.R t)^3 / o.b) * _ = _
  have := d₀.hb
  have := d₀.pos
  field_simp

private lemma Arc.dpos (D : P.Arc o.b h j a t) (i : Lift d) :
    HasDerivAt (fun x => (P.state o i a x).1)
      ((P.rate o.b t).1 • (P.state o i a t).2) t := by
  refine ((D.stop.dR.fun_pow 2).smul (D.de i)).congr_deriv ?_
  dsimp only [state]
  rw [← mul_smul, add_comm, smul_add, ← mul_smul, ← mul_smul,
    ← mul_assoc (P.rate o.b t).1, ← mul_assoc (P.rate o.b t).1,
    D.stop.rate_unit]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  congr 2 <;> est

private lemma rot_coeff (p V S u : ℝ) :
    (-(p*V*u)*V + u*(p*(V^2 + 2*S^2 - 1))) - u*S*(p*(2*S)) = -(p*u) ∧
    u*V*(p*(2*S)) + (-(p*V*u)*S + u*(p*(-(V*S)))) = 0 := by
  constructor <;> est

private lemma Arc.dvel (D : P.Arc o.b h j a t) (ho : o.Good) (hi : IsIso i) :
    HasDerivAt (fun x => (P.state o i a x).2)
      ((P.rate o.b t).1 • Split.A.accel o.m (P.state o i a t).1) t := by
  refine (deriv_rotating (D.de i) (D.df i) (D.stop.unit.fun_mul D.stop.dV)
    (D.stop.unit.fun_mul D.stop.dS)).congr_deriv ?_
  have h := rot_coeff (P.p t) (P.V t) (P.S t) (o.b / P.R t)
  rw [h.1, h.2, zero_smul, add_zero, D.stop.accel ho hi, ← mul_smul, D.stop.rate_accel ho]

lemma Arc.deriv_state (D : P.Arc o.b h j a t) (ho : o.Good) (hi : IsIso i) :
    HasDerivAt (P.state o i a)
      ((P.rate o.b t).1 • Split.A.vec o.m (P.state o i a t)) t :=
  (D.dpos i).prodMk (D.dvel ho hi)

lemma Arc.deriv_time (D : P.Arc o.b h j a t) :
    HasDerivAt (fun x => (P.fee o.b a x).1) (P.rate o.b t).1 t :=
  D.deriv.fst

lemma Arc.flow (D : P.Arc o.b h j a t) (ho : o.Good) (hi : IsIso i) :
    (P.fee o.b a t).1 ∈ (ordinary ho.central.pos).times (P.state o i a a) ∧
    (ordinary ho.central.pos).flow (P.fee o.b a t).1 (P.state o i a a) = P.state o i a t := by
  have h := (ordinary ho.central.pos).of_reparam ordConnected_uIcc
    (f := P.state o i a) (fun _ hx => (D.reg hx).mem ho hi _)
    (fun _ hx => (D.sub hx).deriv_time.hasDerivWithinAt)
    (fun _ hx => ((D.sub hx).deriv_state ho hi).hasDerivWithinAt)
    left_mem_uIcc right_mem_uIcc
  rw [fee_self, Prod.fst_zero, sub_zero] at h
  exact h

/-! ## Crossing cuts -/

variable {s s' : Side} {ρ σ : ℝ} {δ : Pair}

private lemma axis_lin (x y : ℝ) :
    ((⟨x, y⟩, 0) : ℂ × ℂ) = x • (1, 0) + y • (Complex.I, 0) := by
  apply Prod.ext
  · change _ = x • (1 : ℂ) + y • Complex.I
    rw [Complex.real_smul, mul_one, Complex.real_smul]
    exact (Complex.re_add_im ⟨x, y⟩).symm
  · change 0 = x • (0 : ℂ) + y • 0
    rw [smul_zero, smul_zero, add_zero]

lemma Reg.state_eq (D : P.Reg o.b h j t) (ho : o.Good)
    (c : P.Cut t s ρ) (i : Lift d) (a) :
    P.state o i a t = mapPt (P.rot o i a t) (o.cut s ρ h j 0) := by
  have hr : 2*(o.U + h*ρ^2) - (j/ρ)^2 = rad o.b h j ρ := by
    rw [rad, ho.b_sq, mul_add, mul_assoc 2 h]
  rw [o.cut_zero, o.vel_zero, hr, D.signed c, ← c.radius, D.ang, axis_lin]
  rw [mapPt_apply]
  dsimp only
  simp only [map_add, map_smul, smul_add]
  rw [← mul_smul, ← mul_smul, ← mul_assoc, ← mul_assoc, ← div_eq_inv_mul]
  rfl

lemma rot_start (P : Track) (o : PFrame) (i : Lift d) (a : ℝ) :
    P.rot o i a a = i := by
  rw [rot, fee_self, Prod.snd_zero, plane, azimuth_zero]
  rfl

lemma Span.start (D : P.Span o.b h j a t s s' ρ σ δ) (ho : o.Good) (i : Lift d) :
    P.state o i a a = mapPt i (o.cut s ρ h j 0) := by
  rw [D.arc.start.state_eq ho D.source, rot_start]

lemma Span.rot_stop (D : P.Span o.b h j a t s s' ρ σ δ) (i : Lift d) :
    P.rot o i a t = plane i δ.2 := by
  rw [rot, D.fee]

lemma Span.stop (D : P.Span o.b h j a t s s' ρ σ δ) (ho : o.Good) (i : Lift d) :
    P.state o i a t = mapPt (plane i δ.2) (o.cut s' σ h j 0) := by
  rw [D.arc.stop.state_eq ho D.target, D.rot_stop]

end Track

lemma pass_iff {m : M} (hm : m.Pos) {h t : ℝ} {x y : Pt d} :
    Pass m h ((sys m d).ofOrd x) ((sys m d).ofOrd y) t ↔
      Split.A.Pass m t x y ∧ Split.A.H m x = h := by
  rw [← Split.ord_A hm, ← Split.ord_A hm, Split.pass_ord_iff _ hm]

variable {o : PFrame} {h j a t ρ σ : ℝ} {s s' : Side} {δ : Pair}

lemma hop_iff (hm : o.m.Pos) {z w : W} :
    Hop o.m h (o.slice s ρ h (j, z)) (o.slice s' σ h (j, w)) δ ↔
      Split.A.Pass o.m δ.1 (o.cut s ρ h j z)
        (mapPt (azimuth 2 δ.2) (o.cut s' σ h j w)) ∧ Split.A.H o.m (o.cut s ρ h j z) = h := by
  dsimp only [Hop, PFrame.slice]
  rw [← Split.ord_A hm, ← Split.ord_A hm, Split.mapR_ord _ hm (yaw_iso _), Split.pass_ord_iff _ hm]

lemma Track.Span.hop {P : Track} (D : P.Span o.b h j a t s s' ρ σ δ) (ho : o.Good) :
    Hop o.m h (o.slice s ρ h (j, 0)) (o.slice s' σ h (j, 0)) δ := by
  have hf := D.arc.flow ho (i := 1) (fun _ => rfl)
  rw [D.start ho, D.stop ho, D.fee] at hf
  have hp := pass_flow _ hf.1
  rw [hf.2] at hp
  exact (hop_iff ho.central.pos).mpr ⟨hp, ho.cut_H s (D.radial_source.on ho)⟩

/-! ## Variations

We allow endpoint variations given by regularized passages. At the reference
ordinary orbit the ordinary flow exists on the full arc; this persists on perturbation,
so regularized uniqueness lets us just differentiate the ordinary flow.
-/

section
variable {m : M}

private lemma accel_diff (hm : m.Pos) {q : Q d} (hq : q ∈ Split.A.domQ m) :
    DifferentiableAt ℝ (Split.A.accel m) q := by
  have h : DifferentiableAt ℝ (fun q => (q, (0:Q d))) q :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have h1 := (Split.A.analyticAt_vec hm (z := (q, 0)) hq).differentiableAt
  have h2 := h1.comp q h
  have h3 := h2.snd
  dsimp only [Function.comp_apply, Split.vec] at h3
  exact h3

private lemma fderiv_field (hm : m.Pos) {x : Pt d} (hx : x ∈ Split.A.dom m) (y : Pt d) :
    fderiv ℝ (ordinary hm).vec x y =
      (y.2, fderiv ℝ (Split.A.accel m) x.1 y.1) := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).prodMk
    ((accel_diff hm hx).hasFDerivAt.comp x hasFDerivAt_fst)
  exact DFunLike.congr_fun h.fderiv y

/-- A differentiable variation through passages. -/
@[expose] def Joined (m : M) (t : ℝ) (x z dx dz : Pt d) : Prop :=
  ∃ (τ : ℝ → ℝ) (g l : ℝ → Pt d),
    τ 0 = t ∧ g 0 = x ∧ l 0 = z ∧ DifferentiableAt ℝ τ 0 ∧
    HasDerivAt g dx 0 ∧ HasDerivAt l dz 0 ∧
    ∀ᶠ r in 𝓝 0, Split.A.Pass m (τ r) (g r) (l r)

private lemma Joined.end (hm : m.Pos) {x z dx dz : Pt d}
    (H : Joined m t x z dx dz) (ht : t ∈ (ordinary hm).times x) :
    ∃ r : ℝ, fderiv ℝ ((ordinary hm).flow t) x dx + r • Split.A.vec m z = dz := by
  obtain ⟨τ, g, l, rfl, rfl, rfl, hτ, hg, hl, hp⟩ := H
  have hd : HasDerivAt (fun r => (τ r, g r)) (deriv τ 0, dx) 0 := hτ.hasDerivAt.prodMk hg
  have he : (Function.uncurry (ordinary hm).flow ∘ fun r => (τ r, g r)) =ᶠ[𝓝 0] l :=
    ((hd.continuousAt.eventually ((ordinary hm).domain_mem_nhds ht)).and hp).mono
      fun _ h => flow_end hm h.1 h.2
  have eq := (((ordinary hm).differentiableAt_flow ht).hasFDerivAt.comp_hasDerivAt 0 hd).unique
    (hl.congr_of_eventuallyEq he)
  rw [VF.fderiv_uncurry_flow _ ht, flow_end hm ht hp.self_of_nhds] at eq
  exact ⟨_, (add_comm _ _).trans eq⟩

end

namespace Track

/-- Variational solution along the state, at fixed physical time. -/
@[expose] def Variation (P : Track) (o : PFrame) (i : Lift d) (a : ℝ) (y : ℝ → Pt d) : Prop :=
  ∀ t, HasDerivAt y ((P.rate o.b t).1 •
    ((y t).2, fderiv ℝ (Split.A.accel o.m) (P.state o i a t).1 (y t).1)) t

variable {P : Track} {i : Lift d}

lemma Complete.transfer (C : P.Complete o.b h j) (ho : o.Good) (hi : IsIso i)
    {dx dz : Pt d}
    (H : Joined o.m (P.fee o.b a t).1 (P.state o i a a) (P.state o i a t) dx dz) :
    ∃ y, P.Variation o i a y ∧ y a = dx ∧
      ∃ r : ℝ, y t + r • Split.A.vec o.m (P.state o i a t) = dz := by
  have hm := ho.central.pos
  have hf x := (C.arc a x).flow ho hi
  refine ⟨fun x => fderiv ℝ ((ordinary hm).flow (P.fee o.b a x).1) (P.state o i a a) dx,
    fun x => ?_, ?_, H.end hm (hf t).1⟩
  · have h := (ordinary hm).hasDerivAt_fderiv_flow_apply (hf x).1 dx
    rw [(hf x).2, fderiv_field hm ((C.reg x).mem ho hi a)] at h
    exact h.scomp x (C.arc a x).deriv_time
  · dsimp only
    rw [fee_self, Prod.fst_zero, VF.fderiv_flow_zero]
    rfl

/-! ## Testing in normal directions -/

/-- A test vector at one point of the track. -/
structure Test (P : Track) (o : PFrame) (i : Lift d) (a t k : ℝ) (f : Q d) : Prop where
  eigen :
    fderiv ℝ (Split.A.accel o.m) (P.state o i a t).1 f =
      (o.U * (k-1) / P.R t ^ 6) • f
  normalE : pairing d f (P.E o i a t) = 0
  normalF : pairing d f (P.F o i a t) = 0

private lemma d_commute {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A B : X →L[ℝ] Y)
    {f : X → X} {g : Y → Y} {x : X} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (A x)) (he : ∀ u, g (A u) = B (f u)) (v : X) :
    fderiv ℝ g (A x) (A v) = B (fderiv ℝ f x v) :=
  DFunLike.congr_fun ((hg.hasFDerivAt.comp x A.hasFDerivAt).unique
    ((B.hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq (.of_forall he))) v

private lemma deriv_accel_scale {m : M} (hm : m.Pos)
    {q : Q 2} (hq : q ∈ Split.A.domQ m) (hi : IsIso i) {r : ℝ} (hr : 0 < r)
    (hq' : r • mapQ i q ∈ Split.A.domQ m) (v : Q 2) :
    r • fderiv ℝ (Split.A.accel m) (r • mapQ i q) (mapQ i v) =
      (r^2)⁻¹ • mapQ i (fderiv ℝ (Split.A.accel m) q v) := by
  rw [← map_smul]
  exact d_commute (r • mapQ i) ((r^2)⁻¹ • mapQ i) (accel_diff hm hq)
    (accel_diff hm hq') (fun x => by
      simp only [smul_apply]
      rw [Split.accel_smul _ _ hr, Split.accel_mapQ _ _ hi]) v

lemma pairing_basis (ho : o.Good) (hi : IsIso i) (x y : ℂ × ℂ) :
    pairing d (basis o i x) (basis o i y) =
      inner ℝ x.1 y.1 + inner ℝ x.2 y.2 :=
  (pairing_mapQ hi _ _).trans (ho.central.unitary.pairing_push x y)

private lemma cross (ho : o.Good) (hi : IsIso i) (x y : ℂ) :
    pairing d (basis o i (0, x)) (basis o i (y, 0)) = 0 := by
  rw [pairing_basis ho hi]
  simp only [inner_zero_left, inner_zero_right, add_zero]

variable {k : ℝ}

lemma Reg.test_of_basis (D : P.Reg o.b h j t) (ho : o.Good) (hi : IsIso i)
    {i' : Lift d} (hi' : IsIso i') {w : ℂ} (hw : o.mat w = (k-1) • w)
    (he : basis o i' (1, 0) = P.E o i a t)
    (hf : pairing d (basis o i' (0, w)) (P.F o i a t) = 0) :
    P.Test o i a t k (basis o i' (0, w)) := by
  refine ⟨?_, he ▸ cross ho hi' _ _, hf⟩
  have eq : (P.state o i a t).1 = P.R t ^ 2 • mapQ i' o.full := by
    rw [state, ← he]
    rfl
  have mem := D.mem ho hi a
  rw [eq] at mem ⊢
  have hr := pow_pos D.pos 2
  apply (smul_right_inj hr.ne').mp
  refine (deriv_accel_scale ho.central.pos ho.central.dom hi' hr mem (o.push (0, w))).trans ?_
  have hz : ((0, o.mat w) : ℂ × ℂ) = (k-1) • (0, w) :=
    Prod.ext (smul_zero _).symm hw
  rw [ho.central.deriv, hz, map_smul, map_smul, map_smul,
    ← mul_smul, ← mul_smul, ← mul_smul]
  have heq : (((P.R t)^2)^2)⁻¹ * o.U * (k-1) =
      (P.R t)^2 * (o.U * (k-1) / P.R t ^ 6) := by
    have := D.pos
    field_simp
  rw [heq]
  rfl

lemma mat_real (o : PFrame) : o.mat 1 = (o.k₁-1) • (1 : ℂ) :=
  Complex.ext (by rw [Complex.real_smul, mul_one, Complex.ofReal_re]; exact mul_one _)
    (by rw [Complex.real_smul, mul_one, Complex.ofReal_im]; exact mul_zero _)

lemma mat_imag (o : PFrame) : o.mat Complex.I = (o.k₂-1) • Complex.I :=
  Complex.ext (by rw [Complex.smul_re, Complex.I_re, smul_zero]; exact mul_zero _)
    (by rw [Complex.smul_im]; rfl)

lemma Reg.test_in_plane (D : P.Reg o.b h j t) (ho : o.Good) (hi : IsIso i)
    (a) {w : ℂ} (hw : o.mat w = (k-1) • w) :
    P.Test o i a t k (basis o (P.rot o i a t) (0, w)) := by
  have hi' : IsIso (P.rot o i a t) := hi.plane _
  exact D.test_of_basis ho hi hi' hw rfl (cross ho hi' _ _)

lemma Test.normal {f : Q d} (T : P.Test o i a t k f) (D : P.Reg o.b h j t)
    (ho : o.Good) (hi : IsIso i) :
    pairing d f (Split.A.vec o.m (P.state o i a t)).1 = 0 ∧
    pairing d f (Split.A.vec o.m (P.state o i a t)).2 = 0 := by
  dsimp only [Split.vec]
  rw [D.accel ho hi, state]
  simp only [map_add, map_smul, T.normalE, T.normalF, smul_zero, zero_add, and_self]

end Track

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom
