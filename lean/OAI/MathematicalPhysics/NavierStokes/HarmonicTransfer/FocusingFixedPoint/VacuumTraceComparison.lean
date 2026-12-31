module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.Radius
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LowRatesAndSpan

/-!
# Vacuum trace comparison

A slice bound can be upgraded on quiet packets to full horizontal
estimates, provided uniformity at a given time scale. We routinely
use this after applying the low-rate vacuum laws.

On the outer-vacuum side we always allow flux primitives to be larger on
angular means by the reciprocal time rate σ⁻¹; this costs nothing
in velocity or pressure estimates. This is encoded as a pair of fees.

We compare nominal and actual traces on quiet graphs. Incident costs
and the Lipschitz cost in height go straight to the error budget.
The change of flux primitive is X_t plus a small remainder (in
fee-pair units); its image by the low-rate flat multiplier
is the main term in potential.

For pressure the leading term is therefore the same multiplier on
-X_{tt}. It is exactly accounted for by `inertia`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open ContinuousLinearMap renaming map_add → c_add, map_sub → c_sub

namespace HarmonicTransfer.FocusingFixedPoint
open Analysis.AsymptoticField Memory Packet
open scoped FastPack
variable [Scale]

open Real (exp)

theorem total_star (f : Bulk) : totalV (star f) = star (totalV f) :=
  vert_totalV.star f

section

/-! ## Qualitative rates -/

abbrev Quiet (f : Sea) := Horizontal (fun x => chart.τ x.1) chart.ζ f

theorem quiet {f : Sea} (hr : star f = f)
    {a : ℝ} (h : ∀ x ∈ win.slab.dom, Pays (chart.box x) f a) :
    Quiet f :=
  (chart.horizontal_iff Rectangle.wallOK _).mpr ⟨hr, a, h⟩

variable {f g y : Sea} {a : ℝ} {x : TZ}

abbrev slice := ExteriorPotential.OnSlice (τ := win.tile)

theorem promote (hf : Quiet f) (hx : x ∈ win.slab.dom)
    (h : ∀ t ∈ win.tile.dom, duration t = duration x.1 → slice t f a) :
    Pays (chart.box x) f a := by
  rw [Chart.box, ← chart.square]
  exact hf.promote Rectangle.wallOK hx fun z hz ht _ =>
    Pack.norm_le fun i => h z.1 hz.1 (Rectangle.near_time ht) i z.2

theorem Quiet.light (hf : Quiet f) : ExteriorPotential.Light chart.ζ f :=
  ⟨hf.low, hf.z⟩

theorem space_ok : ExteriorPotential.SpaceOK win.tile chart.ζ where
  rate := Rectangle.wallOK.z
  slow {t} _ {z z'} hz :=
    (chart.ζ_stable
      (by simpa using (inv_nonneg.mpr (chart.τ_pos t).le)) hz.le).le

theorem quiet_output [Vacuum] [ExteriorPotential.Global] [ExteriorPotential.LowQual]
    (h : ExteriorPotential.Valid y) (hy : Quiet y) (hf : Quiet f) :
    ExteriorPotential.Outputs fun op => Quiet (op y f) :=
  ExteriorPotential.all_horizontal Rectangle.wallOK.t space_ok h hy hf

/-! ## Shape (graph height) -/

variable {t : 𝓡}

theorem thin_vac (ht : t ∈ win.tile.dom) :
    ExteriorPotential.Thin win.tile t chart.ζ (chart.τ t) where
  dom := ht
  space := space_ok
  bound z := chart.ζ_le_τ (t, z)
  small := chart.τ_lt_one t

theorem mem (ht : t ∈ win.tile.dom) (z : 𝓡) :
    (t, z) ∈ win.slab.dom := ⟨ht, trivial⟩

theorem sliced (h : ∀ z, Pays (chart.box (t, z)) f a) :
    slice t f a :=
  fun i z => (h z).norm i

theorem half_eq : (ExteriorPotential.half : Sea) = Cub.half := by
  rw [ExteriorPotential.half, Algebra.smul_def, mul_one]
  rfl

structure Shape (y : Sea) : Prop where
  real : star y = y
  edge {x : TZ} : x ∈ win.slab.dom → Pays (chart.box x) (2 * y - 1) thin

namespace Shape

variable (h : Shape y)
include h

theorem paid (hx : x ∈ win.slab.dom) : Pays (chart.box x) y 1 :=
  undouble (at_one (h.edge hx) thin_lt.le)

theorem quiet : Quiet y :=
  FocusingFixedPoint.quiet h.real fun _ => h.paid

theorem half (hx : x ∈ win.slab.dom) :
    Pays (chart.box x) (y - ExteriorPotential.half) thin := by
  apply undouble
  simp only [mul_sub, half_eq, Cub.two_mul_half]
  exact h.edge hx

theorem slice (ht : t ∈ win.tile.dom) :
    FocusingFixedPoint.slice t (y - ExteriorPotential.half) thin :=
  sliced fun z => h.half (mem ht z)

theorem valid : ExteriorPotential.Valid y :=
  (Packet.norm_le fun i _ hx => (h.half hx).norm i).trans (by trop [])

end Shape

/-! ## Normal (balanced flux) -/

/-- Angular fee pair: the loss allowed in full cost is (chart.τ t)⁻¹. -/
structure Balanced (e : Side) (x : TZ) (f : Sea) (a : ℝ) : Prop where
  full : Pays (chart.box x) f ((chart.τ x.1)⁻¹ * a)
  inner : e = .inner → Pays (chart.box x) f a
  pane : Pays (chart.box x) (Packet.pane f) a

namespace Balanced

variable {e : Side}

theorem paid (h : Pays (chart.box x) f a) :
    Balanced e x f a :=
  ⟨h.mono (by trop [h.nonneg]), fun _ => h, h.pane⟩

theorem outer
    (h : Pays (chart.box x) f ((chart.τ x.1)⁻¹ * a))
    (p : Pays (chart.box x) (Packet.pane f) a) :
    Balanced .outer x f a :=
  ⟨h, (fun h => nomatch h), p⟩

theorem add (hf : Balanced e x f a) (hg : Balanced e x g a) :
    Balanced e x (f + g) a where
  full := hf.full.add_same hg.full
  inner he := (hf.inner he).add_same (hg.inner he)
  pane := by rw [ContinuousLinearMap.map_add]; exact hf.pane.add_same hg.pane

theorem mono (h : Balanced e x f a) {b} (hab : a ≤ b) :
    Balanced e x f b where
  full := h.full.mono (mul_le_mul_of_nonneg_left hab (by trop []))
  inner he := (h.inner he).mono hab
  pane := h.pane.mono hab

theorem flux (hf : ∀ z, Balanced e (t, z) f a) :
    ExteriorPotential.SliceFlux e t (chart.τ t) f a := by
  intro i z
  split
  · exact (hf z).full.norm i
  · rename_i hi
    cases e with
    | inner => exact ((hf z).inner rfl).norm i
    | outer =>
        have h := (hf z).pane.norm i
        rw [pane_apply, ite_eq_right (by simpa using hi)] at h
        exact h

end Balanced

abbrev lowFee (t : 𝓡) := thin * chart.τ t

/-- The fee pair adequate to both nominal and actual fluxes. -/
structure Normal (e : Side) (f : Sea) : Prop where
  real : star f = f
  balanced {x : TZ} : x ∈ win.slab.dom → Balanced e x f (lowFee x.1)

namespace Normal

variable {e : Side} (hf : Normal e f)
include hf

theorem paid (hx : x ∈ win.slab.dom) : Pays (chart.box x) f thin := by
  pay (hf.balanced hx).full

theorem quiet : Quiet f :=
  FocusingFixedPoint.quiet hf.real fun _ => hf.paid

theorem flux (ht : t ∈ win.tile.dom) :
    ExteriorPotential.SliceFlux e t (chart.τ t) f (lowFee t) :=
  Balanced.flux fun z => hf.balanced (mem ht z)

variable [Vacuum] [ExRad] [ExteriorPotential.LowSize]

theorem bounds (hy : Shape y) (ht : t ∈ win.tile.dom) :
    ExteriorPotential.ThinBounds e t (chart.τ t) thin (lowFee t) y f :=
  ExteriorPotential.thin (thin_vac ht) hy.valid hy.quiet.light hf.quiet.light
    (hy.slice ht) (hf.flux ht)

variable [ExteriorPotential.Global] [ExteriorPotential.LowQual]

omit [ExRad] [ExteriorPotential.LowSize] in
theorem qualitative (hy : Shape y) :
    ExteriorPotential.Outputs fun op => Quiet (op y f) :=
  quiet_output hy.valid hy.quiet hf.quiet

omit [ExteriorPotential.Global] [ExteriorPotential.LowQual] in
private theorem estimate (hy : Shape y) (hx : x ∈ win.slab.dom)
    (q : Quiet g)
    (b : ∀ t, ExteriorPotential.ThinBounds e t
      (chart.τ t) thin (lowFee t) y f → slice t g (lowFee t)) :
    Pays (chart.box x) g (lowFee x.1) := by
  refine promote q hx fun t ht he => ?_
  rw [show lowFee x.1 = lowFee t by simp [lowFee, τ_rule, he]]
  exact b t (hf.bounds hy ht)

theorem pot (hy : Shape y) (hx : x ∈ win.slab.dom) :
    Pays (chart.box x) (ExteriorPotential.pot e y f) (lowFee x.1) :=
  hf.estimate hy hx ((hf.qualitative hy).pot e) fun _ h => h.pot

theorem potOut (hy : Shape y) (hx : x ∈ win.slab.dom) (he : e = .outer) :
    Pays (chart.box x) (ExteriorPotential.potOut y f) (lowFee x.1) :=
  hf.estimate hy hx (hf.qualitative hy).potOut fun _ h => h.potOut he

theorem vel (hy : Shape y) (hx : x ∈ win.slab.dom) (d) :
    Pays (chart.box x) (ExteriorPotential.vel e y f d) (lowFee x.1) :=
  hf.estimate hy hx ((hf.qualitative hy).vel e d) fun _ h => h.vel d

theorem intVel (hy : Shape y) (hx : x ∈ win.slab.dom) (d) :
    Pays (chart.box x) (ExteriorPotential.intVel e y f d) (lowFee x.1) :=
  hf.estimate hy hx ((hf.qualitative hy).intVel e d) fun _ h i z =>
    (h.intVel d i z).trans (by trop [])

theorem cvt (hy : Shape y) :
    Normal e (ExteriorPotential.cvt e y f) where
  real := ((hf.qualitative hy).cvt e).real
  balanced {x} hx := by
    rw [← sub_add_cancel (ExteriorPotential.cvt e y f) f]
    refine Balanced.add (.paid (hf.estimate hy hx ?_ ?_)) (hf.balanced hx)
    · exact ((hf.qualitative hy).cvt e).sub hf.quiet
    · exact fun _ h i z => (h.cvt_sub i z).trans (by trop [])

end Normal

end

abbrev level (t : 𝓡) := μ t / duration t ^ 2
abbrev strict (t : 𝓡) := gain * level t

open ExteriorPotential (impedance)

/-! ## Vacuum leaders -/

section

variable {f : Sea} {x : TZ} {a : ℝ}

theorem am_star (f : Sea) : amInv (star f) = star (amInv f) := by
  refine Pack.ext fun i => ?_
  simp only [amInv_apply, Pack.star_apply, star_smul, Label.am_neg, star_inv₀, Label.star_am]

private theorem am_pane (f : Sea) : amInv (pane f) = amInv f := by
  refine Pack.ext fun i => ?_
  rw [amInv_apply, pane_apply, amInv_apply]
  split
  · rename_i h
    simp [Label.am_eq_zero.mpr h]
  · rfl

private theorem paid_am (h : Pays (chart.box x) f a) :
    Pays (chart.box x) (amInv f) a :=
  ⟨h.mem, fun i => ((h.test i).smul _).mono
    (mul_le_of_le_one_left (h.test i).nonneg (Label.norm_amInv_le _))⟩

namespace Impedance

theorem paid {e} (h : Balanced e x f a) :
    Pays (chart.box x) (impedance e f) a := by
  have ha : Pays (chart.box x) (amInv f) a :=
    am_pane f ▸ paid_am h.pane
  cases e
  · have m := (h.inner rfl).mean
    exact (ha.sub (m.add_same m)).mono (max_self _).le
  · exact ha.neg

theorem quiet (e) (h : Quiet f) : Quiet (impedance e f) := by
  have g : Quiet (amInv f) :=
    h.coeff (by rw [← am_star, h.real]) fun _ => ⟨_, rfl⟩
  cases e
  · exact g.sub (h.mean.add h.mean)
  · exact g.neg

theorem dt_comm (e) (f : Sea) : dt (impedance e f) = impedance e (dt f) := by
  refine Pack.ext fun i => ?_
  simp only [dt, pd_apply, ExteriorPotential.impedance_coeff, ContinuousLinearMap.map_smul]

theorem difference (f : Sea) :
    impedance .outer f - impedance .inner f = inertia f := by
  change -(amInv f) - (amInv f - (mean f + mean f)) = _
  simp only [inertia_apply, two_smul]
  abel

end Impedance

end

/-! ## Bernoulli calculations -/

/-- Time derivative including the boost U. -/
def traceD : Sea →L[𝓒] Sea := dt + (U : 𝓒) • dz

namespace traceD

theorem formula (f) : traceD f = dt f + (U : 𝓒) • dz f := rfl

theorem paid {f : Sea} {a : ℝ} {x} (h : Pays (chart.box x) f a) :
    Pays (chart.box x) (traceD f) (a * chart.τ x.1) := by
  rw [formula]
  budget h.dt_box.add (h.dz_box.smul (U : 𝓒))
  trop [h.nonneg]

theorem y {y} (h : Shape y) {x} (hx : x ∈ win.slab.dom) :
    Pays (chart.box x) (traceD y) (lowFee x.1) := by
  have g := paid (h.edge hx)
  simp only [c_sub, two_mul, c_add, formula 1, dt, dz, pd_one, smul_zero, add_zero,
    sub_zero] at g
  exact undouble (by simpa only [two_mul] using g)

end traceD

theorem quad_formula (y : Sea) (v : ExteriorPotential.Dir → Sea) :
    ExteriorPotential.bernTerm y v =
      v .w * traceD y - Cub.half * (v .z) ^ 2 - y * ((v .a) ^ 2 + (v .w) ^ 2) := by
  rw [ExteriorPotential.bernTerm, half_eq]
  rfl

theorem paid_quad {y : Sea} {v : ExteriorPotential.Dir → Sea} (hy : Shape y) {x}
    (hx : x ∈ win.slab.dom)
    (hv : ∀ d, Pays (chart.box x) (v d) (lowFee x.1)) :
    Pays (chart.box x) (ExteriorPotential.bernTerm y v) (lowFee x.1 ^ 2) := by
  rw [quad_formula]
  pay (((hv _).mul (traceD.y hy hx)).sub
    ((Pays.half hx).mul ((hv _).pow 2))).sub
    ((hy.paid hx).mul (((hv _).pow 2).add ((hv _).pow 2)))

variable [Vacuum]

namespace ProfileData

variable (p : ProfileData)

abbrev ψ := p.edge.pot p.base
abbrev vel := p.edge.vel p.base
abbrev bern (e) := ExteriorPotential.bernTerm (p.y e) (p.vel e)

theorem pressure_eq (e) :
    p.pressure e = -traceD (p.ψ e) + red (p.bern e) := rfl

end ProfileData

/-! ## Applying to the walls -/

-- Standard data for using the nominal laws on trials
variable [Layout] [LayoutBounds] [Nominal] [Challenge] [WideOnly] [KPop] [DPop] [PadPop]
    [NominalLaw] [NomFacts]

namespace Ref

omit [WideOnly] in
theorem shape (e) : Shape (y e) :=
  ⟨(single_y e).real, paid_y e⟩

omit [WideOnly] in
theorem normal (e) : Normal e (f e) where
  real := (single_f e).real
  balanced {x} hx := by
    cases e with
    | inner => exact .paid (NomFacts.baseline.edge hx).iF
    | outer =>
      refine .outer ((NomFacts.baseline.edge hx).oF.mono (by trop [])) ?_
      rw [(single_f .outer).sole.pane_eq]
      exact (Pays.zero hx).mono (by trop [])

end Ref

abbrev incidental := scalePowerNorm (-0.0012)

variable [Theory] [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual]
    [ExteriorPotential.LowSize]

namespace Bond

variable {w : Wind} {p : ProfileData} (z : Bond w p)
include z

section

omit [Vacuum] [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [NominalLaw] [NomFacts] [Theory] [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize]

theorem real_X : star p.X = p.X := congrArg ProfileData.X z.real

theorem real_seed (j) : star (p.seed j) = p.seed j :=
  congrArg (fun p => p.seed j) z.real

theorem real_base (j) : star (p.base j) = p.base j :=
  congrArg (fun p => p.base j) z.real

theorem real_N : star p.N = p.N := by
  simp only [ProfileData.N, ← total_star, ProfileData.m, z.real_seed]

theorem real_J : star p.J = p.J := by
  simp only [ProfileData.J, ← total_star, star_mul', ProfileData.m,
      ProfileData.u, z.real_seed]

end

omit [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] in
theorem shape (e) : Shape (p.y e) where
  real := by
    have X : p.edge.X = p.X := rfl
    have N : p.edge.N = p.N := rfl
    cases e <;> simp only
      [ProfileData.y, ContinuationToEmission.Wall.y, X, N, ContinuationToEmission.Base.y,
      star_sub, star_add, ← red_star, z.real_base, z.real_X, z.real_N]
  edge hx := z.edge hx e

variable (e : Side)

omit [Vacuum] [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [NominalLaw] [NomFacts] [Theory]
  [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] in
theorem quiet_p : Quiet (p.base.p e) :=
  quiet (z.real_base _) fun _ hx => (z.anchor.fee hx).p e

omit [Vacuum] [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [NominalLaw] [NomFacts] [Theory]
  [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] in
theorem quiet_W : Quiet (p.base.W e) :=
  quiet (z.real_base _) fun _ hx => (z.anchor.fee hx).W e

omit [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowSize] in
theorem incident :
    ExteriorPotential.IncOutputs fun op => Quiet (op (p.y e) (p.base.p e) (p.base.W e)) :=
  ExteriorPotential.inc_horizontal Rectangle.wallOK.t space_ok
    (z.shape e).valid (z.shape e).quiet (z.quiet_p e) (z.quiet_W e)

omit [Vacuum] [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [NominalLaw] [NomFacts] [Theory]
  [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] in
theorem real_current :
    star (ContinuationToEmission.current p.N p.J) = ContinuationToEmission.current p.N p.J := by
  simp only [ContinuationToEmission.current, star_sub, star_smul, ← gz_star, ← mean_star, ← pane_star,
    star_add, dt, dz, ← pd_star, z.real_N, z.real_J, star_trivial]

omit z [Vacuum] [Layout] [LayoutBounds] [Nominal] [Challenge] [WideOnly]
  [KPop] [DPop] [PadPop] [NominalLaw] [NomFacts] [Theory] [ExRad]
  [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] in
private theorem formula :
    p.f e =
      p.base.f e + (dt p.X + U • dz p.X) +
        (if e = .inner then ContinuationToEmission.current p.N p.J else 0) +
        ExteriorPotential.incCorr (p.y e) (p.base.p e) (p.base.W e) :=
  rfl

omit [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowSize] in
theorem real_f : star (p.f e) = p.f e := by
  simp only [formula, star_add, (z.incident e).incCorr.real,
    ContinuationToEmission.Base.f, z.real_base,
    star_smul, dt, dz, ← pd_star, z.real_X, star_trivial]
  split
  · rw [z.real_current]
  · rw [star_zero]

variable {x} (hx : x ∈ win.slab.dom)
include hx

omit [ExteriorPotential.Global] in
theorem inc_cost :
    ExteriorPotential.IncOutputs fun op =>
      Pays (chart.box x) (op (p.y e) (p.base.p e) (p.base.W e)) incidental := by
  have s t (ht : t ∈ win.tile.dom) :
      ExteriorPotential.IncOutputs fun op =>
        slice t (op (p.y e) (p.base.p e) (p.base.W e)) incidental :=
    ExteriorPotential.thin_inc (thin_vac ht) (z.shape e).valid (z.shape e).quiet.light
      (z.quiet_p e).light (z.quiet_W e).light
      (sliced fun y => (z.anchor.fee (mem ht y)).p e)
      (sliced fun y => (z.anchor.fee (mem ht y)).W e)
  exact ExteriorPotential.IncOutputs.core.imp fun _ pick =>
    promote (pick (z.incident e)) hx fun t ht _ => pick (s t ht)

end Bond

/-!
## Flux estimation

`slip`: after also subtracting the anticipated change from the wall
displacement, new minus nominal flux is mostly very small. This is
where we use the extra current estimate on angular means. Exception
for the exterior: we may have appreciable mean offset from incoming
data; use precisely the loss allowed in the balanced fee.
-/

abbrev pulseFee (t : 𝓡) := μ t / duration t
abbrev fineFee (t : 𝓡) := pulseFee t * exp (-0.20)

namespace Bond

variable {w : Wind} {p : ProfileData} (z : Bond w p)
include z

section

omit [ExteriorPotential.Global]

theorem slip (e) {x} (hx : x ∈ win.slab.dom) :
    Balanced e x (p.f e - Ref.f e - dt p.X) (fineFee x.1) := by
  have a := z.anchor.fee hx
  have u : Pays (chart.box x) (U • dz p.X) (fineFee x.1) := by
    pay (z.X hx).dz_box.smul_real U
  have i := (z.inc_cost e hx).incCorr.mono
    (show incidental ≤ fineFee x.1 by trop [duration_le hx.1])
  rw [formula, add_sub_right_comm, add_sub_right_comm _ (ExteriorPotential.incCorr ..)]
  refine Balanced.add ?_ (.paid i)
  cases e with
  | inner =>
    rw [ite_eq_left rfl]
    have step (v : Sea) :
        p.base.f .inner + (dt p.X + U • dz p.X) + v - Ref.f .inner - dt p.X =
          p.base.f .inner - nominal.oF + U • dz p.X + (v - (nominal.iF - nominal.oF)) := by
      simp only [Ref.f]
      abel
    rw [step]
    apply Balanced.paid
    exact ((a.f_inner.mono (by trop [duration_le hx.1])).add_same u).add_same
      ((z.current hx).mono (by trop []))
  | outer =>
    rw [ite_eq_right (by decide), add_zero, add_sub_right_comm, add_sub_assoc,
      add_sub_cancel_left]
    refine Balanced.add (.outer ?_ ?_) (.paid u)
    · pay a.f_outer
    · budget a.f_pane
      trop [duration_le hx.1]

theorem d_flux (e) {x} (hx : x ∈ win.slab.dom) :
    Balanced e x (p.f e - Ref.f e) (pulseFee x.1) := by
  rw [← sub_add_cancel (_ - _) (dt p.X)]
  exact ((z.slip e hx).mono (by trop [])).add (.paid (z.dtX hx))

theorem normal (e) : Normal e (p.f e) where
  real := z.real_f e
  balanced hx := by
    rw [← sub_add_cancel (p.f e) (Ref.f e)]
    exact ((z.d_flux e hx).mono (by trop [])).add ((Ref.normal e).balanced hx)

end

end Bond

namespace Ref

abbrev ψ (e) := ExteriorPotential.pot e (y e) (f e)
abbrev vel (e) := ExteriorPotential.vel e (y e) (f e)
abbrev bern (e) := ExteriorPotential.bernTerm (y e) (vel e)

omit [LayoutBounds] [WideOnly] [NomFacts] [Theory] [ExRad] [ExteriorPotential.Global]
  [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] in
theorem p_eq (e) : p e = -traceD (ψ e) + red (bern e) := by
  have h : p e = ExteriorPotential.pressure e (y e) (f e) := by
    cases e
    · exact NominalLaw.law.ip_eq
    · exact NominalLaw.law.op_eq
  exact h.trans (ExteriorPotential.pressure_eq ..)

end Ref

namespace Bond

variable {w : Wind} {p : ProfileData} (z : Bond w p) {x} (hx : x ∈ win.slab.dom) (e : Side)
include z hx

theorem pot : Pays (chart.box x) (p.ψ e) (lowFee x.1) :=
  ((z.normal e).pot (z.shape e) hx).add_same
    ((z.inc_cost e hx).incPot.mono (by trop [duration_le hx.1]))

theorem vel (d) : Pays (chart.box x) (p.vel e d) (lowFee x.1) :=
  ((z.normal e).vel (z.shape e) hx d).add_same
    (((z.inc_cost e hx).incVel d).mono (by trop [duration_le hx.1]))

theorem bern : Pays (chart.box x) (p.bern e) (lowFee x.1 ^ 2) :=
  paid_quad (z.shape e) hx (z.vel hx e)

theorem pressure : Pays (chart.box x) (p.pressure e) 1 := by
  rw [p.pressure_eq]
  pay (traceD.paid (z.pot hx e)).neg.add (red_box (z.bern hx e))

/-! ## Comparison of self fields -/

private abbrev changeFlux (p : ProfileData) (e : Side) := p.f e - Ref.f e

omit hx [ExteriorPotential.Global] in
private theorem quiet_change : Quiet (changeFlux p e) :=
  (z.normal e).quiet.sub (Ref.normal e).quiet

omit hx [ExteriorPotential.Global] in
private theorem cost_flux {t} (ht : t ∈ win.tile.dom) :
    ExteriorPotential.ThinBounds e t (chart.τ t) thin (pulseFee t) (p.y e) (changeFlux p e) :=
  ExteriorPotential.thin (thin_vac ht) (z.shape e).valid (z.shape e).quiet.light
    (z.quiet_change e).light ((z.shape e).slice ht)
    (Balanced.flux fun _ => z.d_flux e (mem ht _))

omit hx [ExteriorPotential.Global] [ExteriorPotential.LowQual] in
private theorem cost_height {t} (ht : t ∈ win.tile.dom) :
    ExteriorPotential.ThinSub e t (μ t * lowFee t) (p.y e) (Ref.y e) (Ref.f e) :=
  ExteriorPotential.thin_sub (thin_vac ht) (z.shape e).valid (Ref.shape e).valid
    (z.shape e).quiet.light (Ref.shape e).quiet.light (Ref.normal e).quiet.light
    (sliced fun _ => z.d_edge (mem ht _) e)
    ((Ref.normal e).flux ht)

-- Height dependence at the fixed nominal flux.
private theorem height_pot :
    Pays (chart.box x) (ExteriorPotential.pot e (p.y e) (Ref.f e) - Ref.ψ e) (fineFee x.1) :=
  promote
    ((((Ref.normal e).qualitative (z.shape e)).pot e).sub
      (((Ref.normal e).qualitative (Ref.shape e)).pot e))
    hx fun t ht he i y => ((z.cost_height e ht).pot i y).trans (by
      simp only [μ, fineFee, pulseFee, lowFee, τ_rule, he]
      trop [])

-- Error in response to flux change on the trial height.
private theorem flux_pot :
    Pays (chart.box x)
      (ExteriorPotential.pot e (p.y e) (changeFlux p e) - impedance e (changeFlux p e))
        (fineFee x.1) := by
  refine promote
    (((quiet_output (z.shape e).valid (z.shape e).quiet (z.quiet_change e)).pot e).sub
      (Impedance.quiet e (z.quiet_change e))) hx fun t ht he i y => ?_
  rw [Pack.sub_apply, TrigonometricField.sub_apply,
    ExteriorPotential.impedance_coeff, TrigonometricField.smul_apply, smul_eq_mul]
  refine ((z.cost_flux e ht).pot_lead i y).trans ?_
  have hs : exp 1 ≤ ‖ExRad.R‖ :=
    le_trans (Real.exp_le_exp.mpr (by norm_num)) ExRad.large
  rw [show fineFee x.1 = fineFee t by simp [fineFee, pulseFee, μ, he]]
  rw [ExteriorPotential.leadRate]
  split <;> trop [hs]

theorem potential_error :
    Pays (chart.box x) (p.ψ e - Ref.ψ e - impedance e (dt p.X)) (fineFee x.1) := by
  have he : p.ψ e - Ref.ψ e - impedance e (dt p.X) =
      (ExteriorPotential.pot e (p.y e) (changeFlux p e) - impedance e (changeFlux p e)) +
        (ExteriorPotential.pot e (p.y e) (Ref.f e) - Ref.ψ e) +
        impedance e (changeFlux p e - dt p.X) +
        ExteriorPotential.incPot (p.y e) (p.base.p e) (p.base.W e) := by
    change ExteriorPotential.pot e (p.y e) (p.f e) + ExteriorPotential.incPot .. - _ - _ = _
    rw [show p.f e = changeFlux p e + Ref.f e from (sub_add_cancel ..).symm,
      ExteriorPotential.pot_add e (z.shape e).valid, c_sub _ (changeFlux p e)]
    abel
  rw [he]
  exact (((z.flux_pot hx e).add_same (z.height_pot hx e)).add_same
    (Impedance.paid (z.slip e hx))).add_same
    ((z.inc_cost e hx).incPot.mono (by trop [duration_le hx.1]))

private theorem height_vel (d) :
    Pays (chart.box x)
      (ExteriorPotential.vel e (p.y e) (Ref.f e) d - Ref.vel e d) (pulseFee x.1) :=
  promote
    ((((Ref.normal e).qualitative (z.shape e)).vel e d).sub
      (((Ref.normal e).qualitative (Ref.shape e)).vel e d))
    hx fun t ht he i y => ((z.cost_height e ht).vel d i y).trans (by
      simp only [μ, pulseFee, lowFee, τ_rule, he]
      trop [])

private theorem flux_vel (d) :
    Pays (chart.box x) (ExteriorPotential.vel e (p.y e) (changeFlux p e) d) (pulseFee x.1) := by
  refine promote
    ((quiet_output (z.shape e).valid (z.shape e).quiet (z.quiet_change e)).vel e d)
    hx fun t ht he => ?_
  rw [show pulseFee x.1 = pulseFee t by simp [pulseFee, μ, he]]
  exact (z.cost_flux e ht).vel d

theorem velocity_error (d) :
    Pays (chart.box x) (p.vel e d - Ref.vel e d) (pulseFee x.1) := by
  change Pays _ (ExteriorPotential.vel e (p.y e) (p.f e) d + _ - _) _
  rw [show p.f e = changeFlux p e + Ref.f e from (sub_add_cancel ..).symm,
    ExteriorPotential.vel_add e (z.shape e).valid, add_sub_right_comm, add_sub_assoc]
  exact ((z.flux_vel hx e d).add_same (z.height_vel hx e d)).add_same
    (((z.inc_cost e hx).incVel d).mono (by trop [duration_le hx.1]))

theorem d_bern : Pays (chart.box x) (p.bern e - Ref.bern e) (strict x.1) := by
  have rv := (Ref.normal e).vel (Ref.shape e) hx
  have sq (d) : Pays (chart.box x)
      ((p.vel e d) ^ 2 - (Ref.vel e d) ^ 2) (strict x.1) := by
    rw [sq_sub_sq]
    pay ((z.vel hx e d).add (rv d)).mul (z.velocity_error hx e d)
  -- The expensive y contribution here is d(delta y); it gains μ.
  simp only [ProfileData.bern, Ref.bern, quad_formula]
  rw [sub_sub_sub_comm, sub_sub_sub_comm (_ * _), ← mul_sub]
  simp only [delta_mul, ← c_sub, add_sub_add_comm ((p.vel e .a) ^ 2)]
  have first :=
    ((z.vel hx e .w).mul (traceD.paid (z.d_edge hx e))).add
      ((z.velocity_error hx e .w).mul (traceD.y (Ref.shape e) hx))
  have last :=
    (((z.shape e).paid hx).mul ((sq .a).add (sq .w))).add
      ((z.d_edge hx e).mul (((rv .a).pow 2).add ((rv .w).pow 2)))
  pay (first.sub ((Pays.half hx).mul (sq _))).sub last

theorem pressure_error :
    Pays (chart.box x)
      (p.pressure e - Ref.p e + impedance e (dt (dt p.X))) (strict x.1) := by
  have e1 := traceD.paid (z.potential_error hx e)
  simp only [c_sub, traceD.formula (impedance _ _), Impedance.dt_comm] at e1
  have e2 :=
    (Impedance.paid (e := e) (.paid (z.dtX hx))).dz_box.smul (U : 𝓒)
  have h : Pays (chart.box x)
      (traceD (p.ψ e) - traceD (Ref.ψ e) - impedance e (dt (dt p.X))) (strict x.1) := by
    rw [← sub_add_cancel (_ - _) ((U : 𝓒) • dz (impedance e (dt p.X))), sub_sub]
    pay e1.add e2
  simp only [p.pressure_eq, Ref.p_eq, add_sub_add_comm]
  rw [← c_sub, add_right_comm]
  refine Pays.add_same ?_ (red_box (z.d_bern hx e))
  simpa only [neg_sub', sub_neg_eq_add] using h.neg

/-- Inner pressure change costs the actual wall time acceleration bound. -/
theorem pressure_change :
    Pays (chart.box x) (p.pressure .inner - nominal.ip) (level x.1) := by
  change Pays _ (_ - Ref.p .inner) _
  rw [← add_sub_cancel_right (_ - _) (impedance .inner (dt (dt p.X)))]
  pay (z.pressure_error hx _).sub (Impedance.paid (.paid (z.accX hx)))

/-- The inner minus outer change, modulo the inertia approximation,
is small even on that scale. -/
theorem pressure_pair :
    Pays (chart.box x)
      ((p.pressure .inner - nominal.ip) - (p.pressure .outer - nominal.op) -
        inertia (dt (dt p.X))) (strict x.1) := by
  change Pays _ ((_ - Ref.p .inner) - (_ - Ref.p .outer) - _) _
  rw [← Impedance.difference, ← neg_sub (impedance .inner (dt (dt p.X))),
    sub_neg_eq_add, sub_add_sub_comm]
  exact ((z.pressure_error hx _).sub (z.pressure_error hx _)).mono (max_self _).le

end Bond

end HarmonicTransfer.FocusingFixedPoint

end

end OAI.MathematicalPhysics.NavierStokes
