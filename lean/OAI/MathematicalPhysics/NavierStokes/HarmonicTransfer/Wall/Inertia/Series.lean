module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LowRatesAndSpan
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.InertiaOperators
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Wall.Inertia

namespace Cavity

-- Fast instance paths
attribute [local instance 1900] RingHomClass.toAddMonoidHomClass
attribute [local instance 2000] AddMonoidHomClass.toAddHomClass
  AddMonoidHom.instAddMonoidHomClass RingHom.instRingHomClass

open ExteriorPotential (Dir)
open Algebraic

variable {R : Type} [CommRing R]

/-- Negative alignment sign on inner side, positive on outer. -/
@[expose] public def polar : Side → R → R
  | .inner, x => -x
  | .outer, x => x

variable [Algebraic R]

/-- Response of vacuum pressure. Neumann datum here in primitive form. -/
public structure Reply (s : Side) (y f p : R) : Prop where
  inner : s = .inner → Mean y * Mean p = Dt (Mean f)
  outer : s = .outer → Mean p = 0
  angle : Freq p = polar s (Dt (Ang f))

/-- Flat potential response. -/
structure Flat (s : Side) (g ψ : R) : Prop where
  inner : s = .inner → Mean ψ = -2 * Mean g
  outer : s = .outer → Mean ψ = 0
  angle : Freq ψ = -polar s (Ang g)

/-- Immediate from the two model formulas (in terms of the inverse
absolute angular multiplier `i`). -/
lemma flat_pair {g i : R} (h : Mean i = 0) (k : Freq i = Ang g) :
    Flat .inner g (i - (Mean g + Mean g)) ∧ Flat .outer g (-i) := by
  refine ⟨⟨fun _ => ?_, nofun, ?_⟩, ⟨nofun, fun _ => ?_, ?_⟩⟩
  · rw [map_sub, h, map_add, mean_idem, zero_sub, neg_mul, two_mul]
  · rw [map_sub, k, map_add, freq_mean, add_zero, sub_zero, polar, neg_neg]
  · rw [map_neg, h, neg_zero]
  · rw [map_neg, k]; rfl

/-- Rule for a velocity triple, prescribing axial component and polarization. -/
structure Mode (s : Side) (z : R) (v : Dir → R) : Prop where
  axial : v .z = z
  a : Mean (v .a) = 0
  w : Mean (v .w) = 0
  pair : Da (v .a) = polar s (Freq (v .w))

def seed (g ψ : R) : Dir → R
  | .z => Mean ψ
  | .a => Da ψ
  | .w => Ang g

def step (r : R) (v : Dir → R) : Dir → R
  | .z => 0
  | .a => r * Da (v .w) - 2 * v .a
  | .w => r * (-Da (v .a)) - 2 * v .w

variable {s : Side} {g ψ z z' : R} {v v' : Dir → R}

lemma Flat.mode (h : Flat s g ψ) : Mode s (Mean ψ) (seed g ψ) where
  axial := rfl
  a := mean_da _
  w := mean_ang _
  pair := by
    rw [seed, da_sq, h.angle, map_neg, neg_neg]
    cases s <;> simp only [seed, polar, map_neg]

lemma Mode.mul (h : Mode s z v) (x : R) : Mode s (x * z) (fun d => x * v d) where
  axial := by rw [h.axial]
  a := by rw [map_mul, h.a, mul_zero]
  w := by rw [map_mul, h.w, mul_zero]
  pair := by
    rw [da_mul_ang _ h.a, freq_mul_ang _ h.w, h.pair]
    cases s <;> simp only [polar, mul_neg]

lemma Mode.add (h : Mode s z v) (h' : Mode s z' v') :
    Mode s (z + z') (fun d => v d + v' d) where
  axial := by rw [h.axial, h'.axial]
  a := by rw [map_add, h.a, h'.a, zero_add]
  w := by rw [map_add, h.w, h'.w, zero_add]
  pair := by
    rw [map_add, map_add, h.pair, h'.pair]
    cases s <;> simp only [polar, neg_add]

lemma Mode.next (h : Mode s z v) (r : R) : Mode s 0 (step r v) where
  axial := rfl
  a := by rw [step, map_sub, map_mul, map_mul, h.a, mean_da, mul_zero, mul_zero, sub_zero]
  w := by
    rw [step, map_sub, map_mul, map_mul, h.w, map_neg, mean_da, neg_zero, mul_zero,
      mul_zero, sub_zero]
  pair := by
    have ha : Mean (-Da (v .a)) = 0 := by rw [map_neg, mean_da, neg_zero]
    rw [step, step, map_sub, map_sub, da_mul_ang _ (mean_da _), da_mul_ang _ h.a,
      freq_mul_ang _ ha, freq_mul_ang _ h.w, da_sq, map_neg, h.pair]
    cases s <;> simp only [polar, neg_sub, map_neg, neg_neg, mul_neg, sub_neg_eq_add]
    ring

/-- Taylor sequence with arbitrary scalars in place of `1/(n+1)`. -/
def coeff (r : ℕ → R) (g ψ : R) : ℕ → Dir → R
  | 0 => seed g ψ
  | n + 1 => step (r n) (coeff r g ψ n)

lemma Flat.higher (h : Flat s g ψ) (r : ℕ → R) (n) : Mode s 0 (coeff r g ψ (n + 1)) := by
  induction n with
  | zero => exact h.mode.next _
  | succ n ih => exact ih.next _

lemma Flat.sum (h : Flat s g ψ) (r c : ℕ → R) (n) :
    Mode s (c 0 * Mean ψ) (fun d => ∑ i ∈ Finset.range (n + 1), c i * coeff r g ψ i d) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    exact h.mode.mul _
  | succ n ih =>
    have nxt := ih.add ((h.higher r n).mul (c (n + 1)))
    rw [mul_zero, add_zero] at nxt
    simpa only [Finset.sum_range_succ] using nxt

def potential (ψ : R) (i : Dir → R) := ψ + Ang (i .w)

def bern (y : R) (v : Dir → R) :=
  v .w * Dt y - half * v .z ^ 2 - y * (v .a ^ 2 + v .w ^ 2)

lemma ang_bern {y : R} (hy : Mean (Dt y) = 0) (h : Mode s (Mean ψ) v) :
    Ang (bern y v) = 0 := by
  rw [bern, ang_mul_ang h.w hy, sq (v .a), sq (v .w), ang_mul_ang h.a h.a,
    ang_mul_ang h.w h.w, h.axial, add_zero, mul_zero, sub_zero, zero_sub, Ang, map_neg,
    map_mul, mean_half, map_pow, mean_idem, sub_self]

/-- Pressure response from velocity and integrated velocity modes. -/
lemma reply {y f : R} {i : Dir → R}
    (hy : Mean (Dt y) = 0) (h : Flat s g ψ)
    (hv : Mode s (Mean ψ) v) (hi : Mode s ((y - half) * Mean ψ) i)
    (hg : g = f + Mean (i .z) + Da (i .a)) :
    Reply s y f (-Dt (potential ψ i) + Ang (bern y v)) := by
  have hm : Mean (potential ψ i) = Mean ψ := by rw [potential, map_add, mean_ang, add_zero]
  rw [ang_bern hy hv, add_zero]
  refine ⟨fun hs => ?_, fun hs => ?_, ?_⟩
  · have hx := h.inner hs
    rw [hg, map_add, map_add, mean_idem, mean_da, add_zero, hi.axial,
      map_mul, mean_idem, map_sub, mean_half] at hx
    have hflux : Mean y * Mean ψ = -Mean f := by
      apply cancel_two
      linear_combination hx + Mean ψ * (half_spec (R := R))
    have d := congrArg Dt hflux
    rw [dt_mul, ← mean_dt y, hy, zero_mul, zero_add, map_neg] at d
    rw [map_neg, mean_dt, hm, mul_neg, d, neg_neg]
  · rw [map_neg, mean_dt, hm, h.outer hs, map_zero, neg_zero]
  · have hx : Ang g = Ang f + polar s (Freq (i .w)) := by
      rw [hg, Ang, map_add, map_add, mean_idem, mean_da, hi.pair, Ang]
      abel
    rw [map_neg, freq_dt, potential, map_add, h.angle, hx, Ang.eq_1 (i .w),
      map_sub, freq_mean, sub_zero]
    cases s <;> simp [polar]

end Cavity

/-! ## Taylor series in the exterior quotient -/

open Analysis.AsymptoticField Packet
open scoped FastPack

open Filter Topology

variable [Scale] [Challenge] {e : Reach}

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {a : Tile X} [Panel a]

/-- Projection eventually constant along a convergent sequence. -/
lemma limit_shadow {u : ℕ → Duo (Packet a)} {v : ℕ → Cloud e a} {f}
    (h : ∀ n, Shadow e (u n) (v n)) (hl : Tendsto u atTop (𝓝 f)) :
    ∀ᶠ n in atTop, Shadow e f (v n) := by
  have hf := Halo.limit hl (.of_forall fun n => (h n).halo)
  have hd : Tendsto (fun n => duoDiff (u n)) atTop (𝓝 (duoDiff f)) :=
    (duoDiffL.continuous.tendsto f).comp hl
  filter_upwards [Metric.tendsto_nhds.mp hl _ e.pos, Metric.tendsto_nhds.mp hd _ e.pos]
    with n hn hn'
  apply hf.shadow.rewrite
  symm
  refine ((h n).eq_iff hf.shadow).mpr (.of_norm ((h n).halo.sub hf).macro ?_ ?_)
  · exact fun i => (norm_le_pi_norm _ i).trans ((dist_eq_norm ..).symm.trans_le hn.le)
  · rw [duoDiff_sub, ← dist_eq_norm]
    exact hn'.le

lemma series_shadow {u : World → ℕ → Packet a} {v : ℕ → Cloud e a} {f}
    (h : ∀ n, Shadow e (fun i => u i n) (v n)) (hl : ∀ i, HasSum (u i) (f i)) :
    ∀ᶠ n in atTop, Shadow e f (∑ i ∈ Finset.range (n + 1), v i) := by
  have hpart (n) : Shadow e (fun i => ∑ j ∈ Finset.range n, u i j)
      (∑ j ∈ Finset.range n, v j) := by
    induction n with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact .zero
    | succ n ih => simp only [Finset.sum_range_succ]; exact ih.add (h n)
  exact (tendsto_add_atTop_nat 1).eventually
    (limit_shadow hpart (tendsto_pi_nhds.mpr fun i => (hl i).tendsto_sum_nat))

end

lemma half_shadow : Shadow e (fun _ => (ExteriorPotential.half : Skt)) half :=
  Shadow.half.congr fun _ => ExteriorPotential.half_real

omit [Challenge] in
public lemma speed : ‖U‖ ≤ 1 := by tfast

public lemma Shadow.stream {f : Duo Skt} {F} (hf : Shadow e f F) :
    Shadow e (fun i => Packet.dt (f i) + U • Packet.dz (f i)) (Dt F) :=
  (hf.dt.add (hf.dz.smul speed)).rewrite (by rw [mul_zero, add_zero])

namespace Cavity

open ExteriorPotential (Dir Valid)

def r (n : ℕ) : Cloud e slab :=
  number (n + 1 : 𝓡)⁻¹

variable {f y g : Duo Skt} {Y F G φ : Cloud e slab}

lemma r_zero : r 0 = (1 : Cloud e slab) := by
  rw [r, Nat.cast_zero, zero_add, inv_one]
  exact (Shadow.number norm_one.le).transfer .one fun _ => one_smul _ _

lemma inv_shadow (n : ℕ) (hf : Shadow e f F) :
    Shadow e (fun i => (n + 1 : 𝓒)⁻¹ • f i) (r n * F) := by
  unfold r
  have hn : ‖(n + 1 : 𝓡)⁻¹‖ ≤ 1 := by
    rw [norm_inv, ← Nat.cast_succ, norm_natCast_col (Nat.succ_ne_zero n), inv_one]
  apply (hf.smul hn).congr
  intro i
  rw [← algebraMap_smul 𝓒 (n + 1 : 𝓡)⁻¹, map_inv₀, map_add, map_natCast, map_one]

variable [Vacuum] {s : Side}

lemma coeff_shadow (hg : Shadow e g G)
    (hp : Shadow e (fun i => Vacuum.flatPot s (g i)) φ) (n : ℕ) (d : Dir) :
    Shadow e (fun i => ExteriorPotential.coeff s (g i) n d) (coeff r G φ n d) := by
  induction n generalizing d with
  | zero =>
    cases d
    · exact hp.gz
    · exact hp.da
    · exact hg.red
  | succ n ih =>
    cases d
    · exact (inv_shadow n (ih .w).dz).rewrite (mul_zero _)
    · exact (inv_shadow n (ih .w).da).sub (Shadow.two.mul (ih .a))
    · have h := (ih .z).dz.neg.sub (ih .a).da
      rw [neg_zero, zero_sub] at h
      exact (inv_shadow n h).sub (Shadow.two.mul (ih .w))

omit [Vacuum] in
-- Taking sufficiently long partial sums (the quotient is discrete)
-- gives a triple with the desired polarization.
lemma traces (h : Flat s G φ)
    (c : ℕ → Cloud e slab) (z0) (hc : c 0 * Mean φ = z0)
    {u : World → Dir → ℕ → Skt} {w : World → Dir → Skt}
    (hl : ∀ i d, HasSum (u i d) (w i d))
    (hu : ∀ d n, Shadow e (fun i => u i d n) (c n * coeff r G φ n d)) :
    ∃ v, Mode s z0 v ∧ ∀ d, Shadow e (fun i => w i d) (v d) := by
  subst z0
  obtain ⟨n, hn⟩ := (eventually_all.mpr fun d => series_shadow (hu d) (fun i => hl i d)).exists
  exact ⟨_, h.sum _ c n, hn⟩

omit [Vacuum] in
lemma advect_shadow (hf : Shadow e f F) :
    Shadow e (fun i => dt (f i) + (U : 𝓒) • dz (f i)) (Dt F) :=
  hf.stream.congr fun _ => by rw [algebraMap_smul]

lemma bern_shadow (hy : Shadow e y Y) {v}
    (h : ∀ d, Shadow e (fun i => Vacuum.vel s (y i) (f i) d) (v d)) :
    Shadow e (fun i => ExteriorPotential.bern s (y i) (f i)) (bern Y v) :=
  (((h .w).mul (advect_shadow hy)).sub (half_shadow.mul ((h .z).pow 2))).sub
    (hy.mul (((h .a).pow 2).add ((h .w).pow 2)))

lemma graph [ExteriorPotential.API] (hy : Shadow e y Y) (hf : Shadow e f F)
    (hyd : Mean (Dt Y) = 0) (hv : ∀ i, Valid (y i))
    (hg : Shadow e (fun i => Vacuum.cvt s (y i) (f i)) G)
    (hp : Shadow e (fun i => Vacuum.flatPot s (Vacuum.cvt s (y i) (f i))) φ)
    (h : Flat s G φ) :
    ∃ p, Shadow e (fun i => Vacuum.pressure s (y i) (f i)) p ∧ Reply s Y F p := by
  -- Take shadows of the Taylor series for velocity and its integral.
  have step := coeff_shadow hg hp
  have dy := hy.sub half_shadow
  obtain ⟨v, hvm, hv'⟩ := traces h
    (fun n => (Y - half) ^ n) (Mean φ) (by rw [pow_zero, one_mul])
    (fun i d => ExteriorPotential.hasSum_vel s (hv i) (f i) d)
    (fun d n => (dy.pow n).mul (step n d))
  obtain ⟨j, hjm, hj⟩ := traces h
    (fun n => r n * (Y - half) ^ (n + 1)) ((Y - half) * Mean φ)
    (by rw [r_zero, zero_add, pow_one, one_mul])
    (fun i d => ExteriorPotential.hasSum_intVel s (hv i) (f i) d)
    (fun d n => (inv_shadow n ((dy.pow _).mul (step n d))).rewrite (mul_assoc ..).symm)
  -- Bernoulli, potential and flux conversion, as in the quotient algebra.
  have hb := bern_shadow hy hv'
  have hq : Shadow e (fun i => Vacuum.pot s (y i) (f i)) (potential φ j) :=
    (hp.add (hj .w).red).congr fun _ => ExteriorPotential.pot_eq ..
  have hc := hg.transfer ((hf.add (hj .z).gz).add (hj .a).da) fun i =>
    ExteriorPotential.cvt_eq s (hv i) _
  refine ⟨_, ?_, reply hyd h hvm hjm hc⟩
  exact ((advect_shadow hq).neg.add hb.red).congr fun _ => ExteriorPotential.pressure_eq ..

end Cavity

/-! ## Flat asymptotic -/

namespace Leading

open ExteriorPotential (impedance impedance_coeff)

omit [Challenge] in
lemma mean_inv (p : Skt) : mean (amInv p) = 0 := by
  refine Pack.ext fun i => ?_
  rw [mean_apply, amInv_apply, Pack.zero_apply]
  split
  next h => rw [Label.am_eq_zero.mpr h, inv_zero, zero_smul]
  next => rfl

lemma model_flat (s) {g : Duo Skt} {G} (h : Shadow e g G) :
    ∃ ψ, Shadow e (fun i => impedance s (g i)) ψ ∧ Cavity.Flat s G ψ := by
  have t := h.map low_inv
  have zero := t.mean.transfer .zero fun _ => mean_inv _
  have inv := t.am.transfer h.pane fun _ => am_amInv _
  have both := Cavity.flat_pair zero inv
  cases s
  · exact ⟨_, t.sub (h.mean.add h.mean), both.1⟩
  · exact ⟨_, t.neg, both.2⟩

variable [Vacuum] [ExteriorPotential.API] [ExteriorPotential.FarAPI]

omit [Challenge] in
lemma error (s : Side) {p : Skt} {w} (h : Macro w p) (hp : ‖p‖ ≤ 1)
    (hm' : Macro w (impedance s p)) :
    Bnd w e.zone ((Vacuum.flatPot s - impedance s : Skt →L[𝓒] Skt) p) e.ε := by
  have hh : ExteriorPotential.Valid (ExteriorPotential.half : Skt) := by
    rw [ExteriorPotential.Valid, sub_self, norm_zero]
    exact (Real.exp_pos _).le
  have hm : Macro w (ExteriorPotential.half : Skt) := Macro.one.csmul _
  apply bnd (((ExteriorPotential.all_macro hh hm h).flatPot s).sub hm')
  rintro ⟨t, z⟩ hx hz i
  change e.radius < ‖z‖ at hz
  rw [Pack.sub_apply, TrigonometricField.sub_apply, impedance_coeff,
    TrigonometricField.smul_apply, smul_eq_mul]
  refine (ExteriorPotential.flatPot_zero h s i hx.1 (e.large.trans_lt hz)).trans ?_
  refine le_trans ?_ e.tiny
  refine div_le_div₀ (Real.exp_pos _).le
    (mul_le_of_le_one_right (Real.exp_pos _).le hp)
    (lt_min ((Real.exp_pos _).trans_le e.large) (by tfast))
    (min_le_min_right _ hz.le)

-- Transfer flat potential to the exterior quotient. The asymptotic
-- error is tiny even accounting for both worlds and their difference.
lemma flat (s : Side) {g : Duo Skt} {G} (h : Shadow e g G)
    (hb : ∀ i, ‖g i‖ ≤ 1) (hd : ‖duoDiff g‖ ≤ 1) :
    ∃ ψ, Shadow e (fun i => Vacuum.flatPot s (g i)) ψ ∧ Cavity.Flat s G ψ := by
  let L : Skt →L[𝓒] Skt := Vacuum.flatPot s - impedance s
  obtain ⟨_, hm, flat⟩ := model_flat s h
  have herr : Shadow e (fun i => L (g i)) 0 := by
    refine Shadow.zero_iff.mpr (.build
      (fun i => error s (h.halo.macro i) (hb i) (hm.halo.macro i)) ?_)
    rw [duoDiff_mapC]
    apply error s h.halo.diff.macro hd
    rw [← duoDiff_mapC]
    exact hm.halo.diff.macro
  exact ⟨_, ((herr.add hm).rewrite (zero_add _)).congr (fun _ => (sub_add_cancel ..).symm),
    flat⟩

end Leading

/-! ## Converted flux -/

variable [Vacuum] [ExteriorPotential.API]

-- The converted flux stays bounded by one even for the normalized
-- difference: use rigidity (a Schwarz estimate) on the data box.
lemma cvt_bound (s) {y f : Duo Skt}
    (vy : Clear (fun w => y w - ExteriorPotential.half) (Real.exp (-0.30))) (vf : Clear f 1) :
    (fun i => Vacuum.cvt s (y i) (f i)) ∈ duoSet (fun _ => {p | ‖p‖ ≤ 1}) := by
  let ball (r : ℝ) := {p : Skt | ‖p‖ ≤ r}
  let box := ball (Real.exp (-0.30)) ×ˢ ball 1
  have disk {r} (hr : 0 ≤ r) : IsDisk (ball r) := by
    rw [show ball r = Metric.closedBall 0 r by ext; simp [ball]]
    exact .closedBall hr
  have valid (x) (hx : x ∈ box) : ExteriorPotential.Valid (x.1 + ExteriorPotential.half) := by
    rw [ExteriorPotential.Valid, add_sub_cancel_right]
    exact hx.1
  have rig := (ExteriorPotential.all_rigOn (RigOn.id.fst.add (.const _)) RigOn.id.snd valid).cvt s
  let x w := (y w - ExteriorPotential.half, f w)
  have hx : x ∈ duoSet (fun _ => box) :=
    ⟨fun w => ⟨(vy.bound.all w).norm_const, (vf.bound.all w).norm_const⟩,
      vy.bound.diff.norm_const, vf.bound.diff.norm_const⟩
  have bound := mapsTo_duoSet (t := fun _ => ball 1)
    ((disk (Real.exp_pos _).le).prod (disk zero_le_one)) (disk zero_le_one)
    (isClosed_le continuous_norm continuous_const) (.norm_le _) rig
    (fun _ _ hx => (ExteriorPotential.norm_cvt_le s (valid _ hx) _).trans hx.2) hx
  simpa only [x, ball, sub_add_cancel] using bound

/-- Exterior inertia response of one vacuum. -/
public lemma cavity [ExteriorPotential.FarAPI] (s) {y f : Duo Skt} {Y F}
    (hy : Shadow e y Y) (hf : Shadow e f F)
    (hyd : Mean (Dt Y) = 0)
    (vy : Clear (fun w => y w - ExteriorPotential.half) (Real.exp (-0.30)))
    (vf : Clear f 1) :
    ∃ p, Shadow e (fun w => Vacuum.pressure s (y w) (f w)) p ∧ Cavity.Reply s Y F p := by
  have hv (i) : ExteriorPotential.Valid (y i) := (vy.bound.all i).norm_const
  have hm (i : World) :=
    (ExteriorPotential.all_macro (hv i) (hy.halo.macro i) (hf.halo.macro i)).cvt s
  obtain ⟨hb, hd⟩ := cvt_bound s vy vf
  obtain ⟨_, hg⟩ := (Halo.of_norm (e := e) hm hb hd).exists_shadow
  obtain ⟨_, hp, hflat⟩ := Leading.flat s hg hb hd
  exact Cavity.graph hy hf hyd hv hg hp hflat

end HarmonicTransfer.Wall.Inertia

end

end OAI.MathematicalPhysics.NavierStokes
