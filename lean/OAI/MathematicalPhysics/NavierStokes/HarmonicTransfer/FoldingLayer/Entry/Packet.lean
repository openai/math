module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.GearingUpForEntryConstruction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Plane

/-!
# A packet before fixing gauges

After fixing common templates in Loom,
we specify the data to handle for each trial swatch.

A packet has a registration displacement and two markers.
Its registered vorticity coefficient is the divergence of a
meridional flux plus an error. The flux is order one but
sparse; the error is small and is itself some divergence.
(Equivalently, working with one-forms, divergence here
records the exterior derivative.)

These specifications allow a further relabeling before
gauging to a vertical primitive. In particular instead of
storing a mass estimate we retain a sparse certificate
based solely on differentiation.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace HarmonicTransfer.FoldingLayer.Entry
open Analysis.AsymptoticField Meridian

variable [Scale]

/-- Exact on the torus with a deck-covariant flux. -/
def Exact (e : Plane → 𝓡) :=
  ∃ f, Regular f ∧ Signed f ∧ div2 f = e

/-- A sparse flux: tested by an exact density which is nonnegative
up to small errors, and big wherever the flux isn't small. -/
def Sparse (m : Plane → Plane) :=
  ∃ f, Exact f ∧ ∀ x,
    (f x < 0 → ‖f x‖ ≤ scalePowerNorm (-2)) ∧
    (scalePowerNorm (-0.95) < ‖m x‖ → 1 ≤ ‖f x‖)

/-- Displaced coordinates. -/
def layer (δ : Plane → Plane) (x) := x + δ x

/-- Before verticalization and gauge. -/
structure Packet where
  /-- Registration displacement. -/
  δ : Plane → Plane
  /-- Weight marker. -/
  a : Plane → 𝓡
  /-- Tangent trimming marker. -/
  g : Plane → 𝓡
  /-- Flux. -/
  m : Plane → Plane
  /-- Error (also exact). -/
  e : Plane → 𝓡

section
variable [Setting]

/-- Angular lift of a meridian after registration. -/
def seat (δ : Plane → Plane) (x) (θ) := MovingLoop.rev θ (world (layer δ x))

/-- Small registration displacement cost. -/
structure Small [Params] (w : Plane → 𝓡) (δ : Plane → Plane) : Prop where
  cheap : Cheap w δ σ
  lip (x y) : ‖δ x - δ y‖ ≤ σ * ‖x - y‖
  signed : Signed δ
  clear {x} (hx : mark x < 90) : δ x = 0

namespace Packet
variable (p : Packet)

/-- Vorticity coefficient in labels: density, specified by divergence plus error. -/
def spin (x) := div2 p.m x + p.e x

/-- After dividing by the area Jacobian: physical vorticity coefficient
(to be multiplied by the angular generator). -/
def vort (x) := p.spin x / (density * jac (layer p.δ) x)

/-- The packet describes a physical layer. -/
structure Represents (f : Raw) : Prop where
  cover : ∀ z ∈ Function.support f, ∃ x, 2 ≤ mark x ∧ ∃ θ, seat p.δ x θ = z
  photo : ∀ x, 2 ≤ mark x → ∀ θ, f (seat p.δ x θ) =
    (p.vort x • O2.spin (seat p.δ x θ), p.g x • O2.spin (seat p.δ x θ), p.a x)

/-- The estimates and constraints to carry. In particular:
* The displacement is small.
* Vorticity and markers are cleared out in low-score territory.
* The flux is cheap and sparse, the error small, both ingredients
  of the density exact. -/
structure Good [Params] (w : Plane → 𝓡) : Prop where
  small : Small w p.δ
  cheap_a : Cheap w p.a 1
  cheap_g : Cheap w p.g 1
  fixed_a : Fixed p.a
  fixed_g : Fixed p.g
  clear {x} (hx : mark x < 90) : p.spin x = 0 ∧ p.a x = 0 ∧ p.g x = 0
  full (x) : p.a x ≠ 0 → p.g x = 1
  cheap_m : Cheap w p.m 1
  signed : Signed p.m
  sparse : Sparse p.m
  cheap_e : Cheap w p.e (scalePowerNorm (-0.95))
  exact : Exact p.e

/-- Analytic dependence. -/
structure Plot (q : 𝓡 → Packet) : Prop where
  δ (x) : Disc fun z => (q z).δ x
  a (x) : Disc fun z => (q z).a x
  g (x) : Disc fun z => (q z).g x
  m (x) : Disc fun z => (q z).m x
  e (x) : Disc fun z => (q z).e x

end Packet
end

/-! ## Pullback and divergence -/

theorem div_dirDerivWithin (f : Plane → Plane) (x) :
    div2 f x = (dirDerivWithin univ dx f x).1 +
      (dirDerivWithin univ dy f x).2 := by rw [dirDerivWithin_univ, dirDerivWithin_univ]; rfl

theorem jac_dirDerivWithin (f : Plane → Plane) (x) :
    jac f x = wedge (dirDerivWithin univ dx f x)
      (dirDerivWithin univ dy f x) := by rw [dirDerivWithin_univ, dirDerivWithin_univ]; rfl

theorem Signed.div {f : Plane → Plane} (hf : Signed f) (hr : Regular f) :
    Fixed (div2 f) := by
  intro d x
  rw [div_dirDerivWithin, hf.cd hr dx d, hf.cd hr dy d, div_dirDerivWithin]

theorem Exact.fixed {e} (he : Exact e) : Fixed e := by
  obtain ⟨_, hr, h, rfl⟩ := he
  exact h.div hr

/-- Flux as in Piola transformation. -/
def back (F m : Plane → Plane) (x : Plane) : Plane :=
  (wedge (m (F x)) (dirDerivWithin univ dy F x), wedge (dirDerivWithin univ dx F x) (m (F x)))

section
variable {F m : Plane → Plane} {x : Plane}

theorem back_regular (hF : Regular F) (hm : Regular m) : Regular (back F m) :=
  ((Asymptotic.RegOn.wedge (hm.after hF) (hF.cd uniqueDiffOn_univ _)).prod
    (Asymptotic.RegOn.wedge (hF.cd uniqueDiffOn_univ _) (hm.after hF)))

theorem back_eq : back F m = fun z => jacAdj F z (m (F z)) := by
  funext z
  rw [back, dirDerivWithin_univ, dirDerivWithin_univ]; rfl

theorem back_div (hF : RegularAt F x) (hm : RegularAt m (F x)) :
    div2 (back F m) x = div2 m (F x) * jac F x := by
  rw [back_eq]
  exact Disk.div_adj_comp hF hm

/-- To check a pullback identity. -/
theorem back_check {v} (hne : jac F x ≠ 0)
    (h : dirDerivWithin univ v F x = jac F x • m (F x)) : back F m x = v := by
  apply (bijective_of_jac hne).1
  rw [back_eq, push_jacAdj]
  exact h.symm.trans (dirDerivWithin_univ ..)

end

/-! ## Small registrations -/

theorem lip_of_axes {δ : Plane → Plane} (hr : Regular δ) {A : ℝ}
    (hx : ∀ x, ‖dirDerivWithin univ dx δ x‖ ≤ A)
    (hy : ∀ x, ‖dirDerivWithin univ dy δ x‖ ≤ A) (x y) :
    ‖δ x - δ y‖ ≤ A * ‖x - y‖ := by
  have h (v z) : ‖dirDerivWithin univ v δ z‖ ≤ A * ‖v‖ := by
    rw [dirDerivWithin_split]
    trop [hx z, hy z, norm_fst_le v, norm_snd_le v]
  simpa only [add_sub_cancel] using hr.ni.segment_le hr.diff (x := y)
    (fun _ _ => trivial) (fun _ _ => h (x - y) _)

variable [Setting]

theorem σ_pos [Tour] : 0 < σ := by trop [Tour.σ_low]

variable [Params]

namespace Small
variable {w : Plane → 𝓡} {δ : Plane → Plane}

theorem regular (h : Small w δ) : Regular (layer δ) :=
  RegularOn.id.add h.cheap.reg

theorem dirDerivWithin_layer (h : Small w δ) (v x) :
    dirDerivWithin univ v (layer δ) x = v + dirDerivWithin univ v δ x :=
  (HasRegularDerivAlongAt.id.add (h.cheap.reg.atPoint.cdat _)).eqn

theorem equiv (h : Small w δ) (d : Shift) (x) :
    layer δ (d.act x) = d.act (layer δ x) := by rw [layer, h.signed d, layer, d.act_add]

theorem dirDerivWithin_fixed (h : Small w δ) (v) : Fixed (dirDerivWithin univ v (layer δ)) := by
  intro d x
  rw [h.dirDerivWithin_layer, h.signed.cd h.cheap.reg v d, h.dirDerivWithin_layer]

theorem jac_fixed (h : Small w δ) : Fixed (jac (layer δ)) := by
  intro d x; rw [jac_dirDerivWithin, h.dirDerivWithin_fixed _ d,
    h.dirDerivWithin_fixed _ d, jac_dirDerivWithin]

theorem fixed_point (h : Small w δ) {x} (hx : mark x < 90) : layer δ x = x := by
  rw [layer, h.clear hx, add_zero]

variable [Tour]

theorem iso (h : Small w δ) (x y) : ‖layer δ x - layer δ y‖ = ‖x - y‖ :=
  (um_perturb Tour.σ_lt h.lip).1 x y

theorem bij (h : Small w δ) : Function.Bijective (layer δ) :=
  (um_perturb Tour.σ_lt h.lip).2

theorem marked (h : Small w δ) (x) : 2 ≤ mark (layer δ x) ↔ 2 ≤ mark x := by
  have b : (2 : 𝓡) < 90 := by norm_num
  rw [← not_lt, ← not_lt, not_iff_not]
  constructor
  · intro l; rwa [h.bij.1 (h.fixed_point (l.trans b))] at l
  · intro l; rwa [h.fixed_point (l.trans b)]

theorem seat_fixed (h : Small w δ) : Fixed (seat δ) := by
  intro d x; funext θ; rw [seat, h.equiv, world_fixed d]; rfl

theorem dirDerivWithin_bound (h : Small w δ) {v} (hv : ‖v‖ ≤ 1) (x) :
    ‖dirDerivWithin univ v δ x‖ ≤ σ := by
  refine (dirDerivWithin_compare_ray_mul (y := x) h.cheap.reg.atPoint.diff RegularAt.id.diff
    (Eventually.of_forall (fun _ => h.lip _ _))).trans ?_
  rw [dirDerivWithin_id_univ]
  trop [σ_pos, hv]

theorem unit_column (h : Small w δ) {v} (hv : ‖v‖ ≤ 1) (x) :
    ‖dirDerivWithin univ v (layer δ) x‖ ≤ 1 := by
  rw [h.dirDerivWithin_layer]; trop [h.dirDerivWithin_bound hv x, hv, Tour.σ_lt]

theorem jac_near (h : Small w δ) (x) : ‖jac (layer δ) x - 1‖ < 1 := by
  rw [jac_dirDerivWithin, h.dirDerivWithin_layer, h.dirDerivWithin_layer, wedge_add_left,
    wedge_add_right dx, wedge_add_right, show wedge dx dy = 1 by simp [wedge],
    add_assoc, add_sub_cancel_left]
  trop [norm_wedge_le dx (dirDerivWithin univ dy δ x), norm_wedge_le (dirDerivWithin univ dx δ x) dy,
    norm_wedge_le (dirDerivWithin univ dx δ x)
      (dirDerivWithin univ dy δ x), h.dirDerivWithin_bound norm_dx.le x,
    h.dirDerivWithin_bound norm_dy.le x, norm_dx, norm_dy, Tour.σ_lt]

theorem jac_pos (h : Small w δ) (x) : 0 < jac (layer δ) x :=
  col_pos zero_le_one (by rw [norm_one]; exact h.jac_near x)

theorem jac_unit (h : Small w δ) (x) : ‖jac (layer δ) x‖ = 1 :=
  um_eq_one (h.jac_near x)

end Small

/-! ## Relabeling -/

def reweight (δ : Plane → Plane) (f : Plane → 𝓡) (x) :=
  f (layer δ x) * jac (layer δ) x

/-- Relabel a packet: compose registrations, lift markers, pull back flux
as one-form (`back`) and error as density (`reweight`). -/
def Packet.relabel (p : Packet) (δ : Plane → Plane) : Packet where
  δ x := δ x + p.δ (layer δ x)
  a x := p.a (layer δ x)
  g x := p.g (layer δ x)
  m := back (layer δ) p.m
  e := reweight δ p.e

/-- Compatible change of label: small, permitting cheap composition
and control of derivative costs (for pulling back forms and densities). -/
structure Slip (w : Plane → 𝓡) (δ : Plane → Plane) : Prop where
  small : Small w δ
  pull {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
      [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
      {f : Plane → Y} {A} (hf : Cheap w f A) (hr : Repeats f) :
    Cheap w (fun x => f (layer δ x)) A
  cd {v} (hv : ‖v‖ ≤ 1) : Cheap w (dirDerivWithin univ v (layer δ)) 1

variable {w : Plane → 𝓡} {δ : Plane → Plane}

theorem Fixed.layer {Y : Type} {f : Plane → Y}
    (hf : Fixed f) (h : Small w δ) : Fixed (fun x => f (layer δ x)) := by
  intro d x; dsimp only; rw [h.equiv, hf d]

theorem signed_back {m} (hm : Signed m) (h : Small w δ) :
    Signed (back (layer δ) m) := by
  intro d x
  rw [back, h.equiv, hm d, h.dirDerivWithin_fixed dx d, h.dirDerivWithin_fixed dy d,
    wedge_smul_left, wedge_smul_right]
  rfl

theorem reweight_exact {e} (he : Exact e) (h : Small w δ) : Exact (reweight δ e) := by
  obtain ⟨f, hr, hf, rfl⟩ := he
  exact ⟨_, back_regular h.regular hr, signed_back hf h, funext fun _ =>
    back_div h.regular.atPoint hr.atPoint⟩

theorem norm_back [Tour] (m) (h : Small w δ) (x) :
    ‖back (layer δ) m x‖ ≤ ‖m (layer δ x)‖ :=
  max_le ((norm_wedge_le ..).trans (by trop [h.unit_column norm_dy.le x]))
    ((norm_wedge_le ..).trans (by trop [h.unit_column norm_dx.le x]))

theorem Sparse.back [Tour] {m} (hm : Sparse m) (h : Small w δ) :
    Sparse (back (layer δ) m) := by
  obtain ⟨f, hf, b⟩ := hm
  refine ⟨_, reweight_exact hf h, fun x => ?_⟩
  rw [reweight, norm_mul, h.jac_unit, mul_one]
  exact ⟨fun l => (b _).1 (lt_of_not_ge (fun k => l.not_ge (mul_nonneg k (h.jac_pos _).le))),
    fun l => (b _).2 (l.trans_le (norm_back m h x))⟩

theorem Slip.jac_cheap (h : Slip w δ) : Cheap w (jac (layer δ)) 1 := by
  rw [funext (jac_dirDerivWithin (layer δ))]
  have x := h.cd norm_dx.le
  have y := h.cd norm_dy.le
  exact ⟨Asymptotic.RegOn.wedge x.reg y.reg,
    fun z => (co_wedge (x.co z) (y.co z)).mono (one_mul _).le⟩

namespace Packet
variable {p : Packet}

theorem Good.fixed_spin (hp : p.Good w) : Fixed p.spin := by
  intro d x; rw [spin, hp.signed.div hp.cheap_m.reg d, hp.exact.fixed d]; rfl

theorem Good.fixed_vort (hp : p.Good w) : Fixed p.vort := by
  intro d x; rw [vort, hp.fixed_spin d, hp.small.jac_fixed d]; rfl

theorem Good.relabel_spin (hp : p.Good w) (h : Small w δ) (x) :
    (p.relabel δ).spin x = reweight δ p.spin x := by
  change div2 (back _ _) _ + reweight _ _ _ = _
  rw [back_div h.regular.atPoint hp.cheap_m.reg.atPoint,
    reweight, ← add_mul]
  rfl

omit [Setting] [Params] in
theorem relabel_layer (p : Packet) (δ) :
    layer (p.relabel δ).δ = fun x => layer p.δ (layer δ x) :=
  funext fun _ => (add_assoc ..).symm

omit [Params] in
theorem relabel_seat (p : Packet) (δ) (x) (θ) :
    seat (p.relabel δ).δ x θ = seat p.δ (layer δ x) θ := by rw [seat, relabel_layer]; rfl

variable [Tour]

theorem Good.relabel_small (hp : p.Good w) (h : Slip w δ) :
    Small w (p.relabel δ).δ where
  cheap := by
    have b := h.pull hp.small.cheap hp.small.signed.repeats
    exact ⟨h.small.cheap.reg.add b.reg, fun x => (h.small.cheap.co x).add_same (b.co x)⟩
  lip x y := by
    dsimp only [relabel]
    have b := hp.small.lip (layer δ x) (layer δ y)
    rw [h.small.iso] at b
    rw [add_sub_add_comm]
    trop [h.small.lip x y, b]
  signed d x := by
    dsimp only [relabel]
    rw [h.small.equiv, hp.small.signed d, h.small.signed d, smul_add]
  clear hx := by
    dsimp only [relabel]
    rw [h.small.fixed_point hx, h.small.clear hx, hp.small.clear hx, add_zero]

theorem Good.relabel (hp : p.Good w) (h : Slip w δ) :
    (p.relabel δ).Good w where
  small := hp.relabel_small h
  cheap_a := h.pull hp.cheap_a hp.fixed_a.repeats
  cheap_g := h.pull hp.cheap_g hp.fixed_g.repeats
  fixed_a := hp.fixed_a.layer h.small
  fixed_g := hp.fixed_g.layer h.small
  clear hx := by
    rw [hp.relabel_spin h.small, reweight]
    dsimp only [Packet.relabel]
    rw [h.small.fixed_point hx, (hp.clear hx).1, zero_mul]
    exact ⟨rfl, (hp.clear hx).2⟩
  full _ := hp.full _
  cheap_m := by
    refine ⟨back_regular h.small.regular hp.cheap_m.reg, fun x => ?_⟩
    have b := (h.pull hp.cheap_m hp.signed.repeats).co x
    exact ((co_wedge b ((h.cd norm_dy.le).co x)).prodMk
      (co_wedge ((h.cd norm_dx.le).co x) b)).mono (by simp)
  signed := signed_back hp.signed h.small
  sparse := hp.sparse.back h.small
  cheap_e := by
    have b := h.pull hp.cheap_e hp.exact.fixed.repeats
    exact ⟨b.reg.mul h.jac_cheap.reg, fun x =>
      ((b.co x).mul (h.jac_cheap.co x)).mono (mul_one _).le⟩
  exact := reweight_exact hp.exact h.small

theorem Good.relabel_vort (hp : p.Good w) (h : Small w δ) (x) :
    (p.relabel δ).vort x = p.vort (layer δ x) := by
  rw [vort, hp.relabel_spin h, reweight, relabel_layer,
    jac_comp hp.small.regular.atPoint.diff h.regular.atPoint.diff,
    ← mul_assoc, mul_div_mul_right _ _ (h.jac_pos x).ne']
  rfl

theorem Represents.relabel {f : Raw} (hf : p.Represents f)
    (hp : p.Good w) (h : Small w δ) :
    (p.relabel δ).Represents f where
  cover z hz := by
    obtain ⟨y, hy, θ, e⟩ := hf.cover z hz
    obtain ⟨x, rfl⟩ := h.bij.2 y
    exact ⟨x, (h.marked x).mp hy, θ, (p.relabel_seat ..).trans e⟩
  photo x hx θ := by
    rw [hp.relabel_vort h, relabel_seat]
    exact hf.photo _ ((h.marked x).mpr hx) θ

end Packet
end HarmonicTransfer.FoldingLayer.Entry

end

end OAI.MathematicalPhysics.NavierStokes
