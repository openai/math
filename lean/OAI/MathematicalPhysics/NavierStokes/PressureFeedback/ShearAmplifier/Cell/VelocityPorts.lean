module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.PortResolventsAndVerticalInverse
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Velocity.SpatialEquivalence
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Basics

/-!
# The two resolvent ports

Explicit inversion of the instantaneous pivot of Snapshot. Includes
regularity, prices and divergence memory. See `Desk.Valid.motion`
(the normal velocity equals the scalar contour RHS); `solve_div` and
`solve_momentum` verify the explicit solution; `reconstruct` gives the
converse at velocity level. `Desk.Tariff` collects the valuation estimates.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell

open Analysis.AsymptoticField SeedResponse Set
open scoped Matrix Matrix.Norms.Elementwise FastCol
open Velocity

variable [Scale]

/-!
## Family regularity of velocity formulas

To integrate in time after reconstruction (also with weights)
we need NI jointly. Here we work on the rack: a channel
with triad, varying frame, strength, fixed pitch. Also
includes the fixed-time case of a single desk.
-/

section

variable {I : Set 𝓡}

namespace Wrap

lemma mapPair {E X Z : Type} {E₀ X₀ Z₀ : ℕ → Type} [Model E E₀] [Model X X₀] [Model Z Z₀]
    {u : Cloth E} {v : Cloth X} (hu : Wrap I u) (hv : Wrap I v)
    (φ : E → X → Z) (h : NearlyInternal (Function.uncurry φ)) :
    Wrap I (fun t y => φ (u t y) (v t y)) :=
  (hu.prod hv).map h

variable {F : Cloth AsymptoticMatrix3} {u v : Cloth AsymptoticVector3} {a : Cloth VecC} {c : Cloth 𝓒}

lemma reVec (h : Wrap I F) (k : Wrap I u) :
    Wrap I (fun t y => F t y *ᵥ u t y) :=
  h.mapPair k Matrix.mulVec (NearlyInternalOn.id.fst.mulVec NearlyInternalOn.id.snd)

lemma cLift (h : Wrap I u) : Wrap I (fun t y => cVec (u t y)) :=
  h.map (φ := cVec) (.pi fun i => (NearlyInternalOn.id.apply i).ofReal)

lemma multiple (h : Wrap I c) (k : Wrap I a) :
    Wrap I (fun t y => c t y • a t y) :=
  h.mapPair k (· • ·) (.pi fun i => NearlyInternalOn.id.fst.mul (NearlyInternalOn.id.snd.apply i))

lemma rePair (h : Wrap I u) (k : Wrap I v) :
    Wrap I (fun t y => u t y ⬝ᵥ v t y) :=
  h.mapPair k dotProduct (NearlyInternalOn.id.fst.dot NearlyInternalOn.id.snd)

lemma mixed (h : Wrap I u) (k : Wrap I a) :
    Wrap I (fun t y => SeedResponse.dot (u t y) (a t y)) :=
  h.mapPair k SeedResponse.dot (by
    unfold Function.uncurry SeedResponse.dot dotProduct
    exact .sum fun i _ => (NearlyInternalOn.id.fst.apply i).ofReal.mul
      (NearlyInternalOn.id.snd.apply i))

lemma postAct (h : Wrap I F) (k : Wrap I a) :
    Wrap I (fun t y => act (F t y) (a t y)) :=
  h.mapPair k act (by
    unfold Function.uncurry act
    exact .mulVec
      (.of_entry fun i j => (NearlyInternalOn.id.fst.entry i j).ofReal) NearlyInternalOn.id.snd)

end Wrap

namespace Velocity

/-- A channel with frame and spin coefficient, for pivoting in time. -/
structure Rack extends Channel where
  tri : GramTriple
  p : Pitch
  F : Cloth AsymptoticMatrix3
  Ω : Cloth 𝓡

namespace Rack

def desk (r : Rack) (t : 𝓡) : Desk :=
  ⟨r.toBed, r.s t, r.p, r.tri, r.F t, r.Ω t⟩

structure Good (r : Rack) (I : Set 𝓡) : Prop where
  ok : r.toChannel.OK I
  pitch : 0 < r.p.ν
  frame : Wrap I r.F
  spin : Wrap I r.Ω

namespace Good
variable {r : Rack} (g : r.Good I)
include g

lemma mono {K} (h : K ⊆ I) : r.Good K :=
  ⟨⟨g.ok.bed, g.ok.ni.mono h, fun _ ht => g.ok.pos _ (h ht)⟩,
    g.pitch, g.frame.mono h, g.spin.mono h⟩

lemma Q : Wrap I (fun t _ => (r.s t).Q) := .liftT g.ok.ni.fst.fst.fst
lemma D : Wrap I (fun t _ => (r.s t).D) := .liftT g.ok.ni.fst.snd
lemma invD : NearlyInternalOn (fun t => (r.s t).D⁻¹) I :=
  g.ok.ni.fst.snd.inv fun t ht => (g.ok.pos t ht).2.ne'
lemma sqD : Wrap I (fun t _ => (r.s t).D⁻¹ ^ 2) := .liftT (g.invD.pow 2)

lemma slope : Wrap I (fun t => r.slope (r.s t)) :=
  .add (.liftT g.ok.ni.fst.fst.snd) (.mul (.liftT g.ok.ni.snd) (.liftY g.ok.loopW))

lemma ik : Wrap I (fun t _ => (r.desk t).ik) := by
  simp only [Desk.ik_eq, div_eq_mul_inv]
  exact .mul (.const r.p.j) (g.Q.mul (.liftT g.invD)).ofReal

lemma out (u) : Wrap I (fun t y => ((r.desk t).leg y).out u) :=
  .sub (.const _) (.smul (.mul (.rePair (g.frame.reVec (.const r.tri.d))
    (g.frame.reVec (.const u))) g.sqD) (.const r.tri.d))

lemma A : Wrap I (fun t y => ((r.desk t).leg y).A) := g.out r.tri.x

lemma B : Wrap I (fun t y => ((r.desk t).leg y).B) :=
  (g.out r.tri.y).sub (g.slope.smul g.A)

variable {b : Lag} {h f : Cloth 𝓒} {σ : 𝓡}
variable (lb : Wrap I b) (lh : Wrap I h) (lf : Wrap I f)
include lb lh

lemma message (σ) : Wrap I (fun t => (r.desk t).message (b t) (h t) σ) := by
  have invD : Wrap I (fun t _ => ((r.s t).D : 𝓒)⁻¹) := by
    simpa only [map_inv₀] using (Wrap.liftT g.invD).ofReal
  exact .sub (.sub (.neg (.mul (.const r.p.j) (g.B.mixed lb.fst))) (g.spin.ofReal.mul lh))
    (.mul (.const _) ((invD.mul lb.snd).sub (g.ik.mul (g.A.mixed lb.fst))))

omit g lb lh in
lemma amplitudes_wrap {u v} (a : Wrap I u) (b : Wrap I v) :
    Wrap I (fun t y => amplitudes (u t y) (v t y)) :=
  .prod ((a.sub b).div_const _) (.mul (.const _) ((a.add b).div_const _))

lemma direct (hs : sign σ) : Wrap I (fun t => (r.desk t).direct (b t) (h t) σ) :=
  (g.message lb lh σ).pipe g.ok g.pitch hs

lemma source : Wrap I (fun t => (r.desk t).source (b t) (h t)) :=
  g.D.smul (amplitudes_wrap (g.direct lb lh (.inl rfl)) (g.direct lb lh (.inr rfl))).snd

include lf

lemma port (hs : sign σ) : Wrap I (fun t => (r.desk t).port (b t) (h t) (f t) σ) :=
  (g.direct lb lh hs).sub (.pipe (.smul (.liftY g.ok.loopEdge) lf) g.ok g.pitch hs)

lemma mix : Wrap I (fun t => (r.desk t).mix (b t) (h t) (f t)) :=
  amplitudes_wrap (g.port lb lh lf (.inl rfl)) (g.port lb lh lf (.inr rfl))

lemma vel : Wrap I (fun t => (r.desk t).vel (b t) (h t) (f t)) := by
  have m := g.mix lb lh lf
  exact .add (.add ((g.Q.smul (m.fst.add (g.A.mixed lb.fst))).multiple g.A.cLift)
    ((g.D.smul m.snd).multiple g.B.cLift))
    ((g.sqD.smul (.mixed (.const r.tri.d) lb.fst)).multiple (.const (cVec r.tri.d)))

end Good
end Rack

namespace Desk

def rack (d : Desk) : Rack :=
  ⟨⟨d.bed, fun _ => d.s⟩, d.tri, d.p, fun _ => d.F, fun _ => d.Ω⟩

namespace Valid
variable {d : Desk} (hd : d.Valid)
include hd

lemma good : d.rack.Good univ :=
  ⟨⟨hd.ok, .const _, fun _ _ => hd.pos⟩, hd.pitch, hd.loopF.wrap, hd.spin.wrap⟩

lemma message {b h} (lb : Loop b) (lh : Loop h) (σ) :
    Loop (d.message b h σ) :=
  (hd.good.message lb.wrap lh.wrap σ).loop (mem_univ 0)

lemma charge {f} (lf : Loop f) : Loop (d.bed.charge f) :=
  hd.ok.loopEdge.smul lf

lemma resid {b a} (lb : Loop b) (la : Loop a) : Loop (d.resid b a) :=
  ((hd.loopF.wrap.map (φ := fun M => Mᵀ * M)
    (NearlyInternalOn.id.transpose.matMul NearlyInternalOn.id)).postAct
      la.wrap |>.sub lb.wrap.fst).loop (mem_univ 0)

end Valid
end Desk
end Velocity

lemma Loop.probe (v : AsymptoticVector3) {a} (la : Loop a) :
    Loop (fun y => SeedResponse.dot v (a y)) :=
  ((Wrap.const v).mixed la.wrap).loop (mem_univ 0)

end

/-!
## Velocity pivot through the two ports

The mixed pair equations diagonalize into the two scalar resolvents.
Hence mixed variables are exactly `mix`; combining with the snapshot
algebra gives exact velocity reconstruction in either direction.
-/

namespace Velocity

/-- The characteristic variable sent through the port of sign σ. -/
def encode (σ : 𝓡) (r v : 𝓒) := σ * r - cI * v

lemma decode (r v) : amplitudes (encode 1 r v) (encode (-1) r v) = (r, v) := by
  simp only [amplitudes, encode, map_one, map_neg, Prod.mk.injEq]
  constructor
  · ring
  · linear_combination -v * cI_sq

lemma encode_plus (p m) : encode 1 (amplitudes p m).1 (amplitudes p m).2 = p := by
  simp only [amplitudes, encode, map_one]
  linear_combination -(p + m) / 2 * cI_sq

lemma encode_minus (p m) : encode (-1) (amplitudes p m).1 (amplitudes p m).2 = m := by
  simp only [amplitudes, encode, map_one, map_neg]
  linear_combination -(p + m) / 2 * cI_sq

lemma Dz.half {ζ} {r : Row} {y A} (h : Dz ζ r y A) :
    Dz ζ (fun y => r y / 2) y (A / 2) := by
  simpa only [div_eq_inv_mul] using h.left 2⁻¹

lemma encode_derivs (ζ) (r v : Row) (y A B) :
    Dz ζ r y A ∧ Dz ζ v y B ↔
      ∀ σ, sign σ → Dz ζ (fun y => encode σ (r y) (v y)) y (encode σ A B) := by
  refine ⟨fun ⟨a, b⟩ _ _ => (a.left _).sub (b.left _), fun h => ?_⟩
  have p := h 1 (.inl rfl)
  have m := h (-1) (.inr rfl)
  let x (a b) := amplitudes (encode 1 a b) (encode (-1) a b)
  have both : Dz ζ (fun y => (x (r y) (v y)).1) y (x A B).1 ∧
      Dz ζ (fun y => (x (r y) (v y)).2) y (x A B).2 :=
    ⟨(p.sub m).half, (p.add m).half.left _⟩
  simpa only [x, decode] using both

namespace Desk
variable (d : Desk)

def prompt (b : Ink) (h f : Row) (σ) :=
  d.message b h σ - d.bed.charge f

/-- The mixed equations decouple into the equations for the two resolvents. -/
lemma decouple (b h f r v) :
    d.DR b h f r v ∧ d.DV b r v ↔
      ∀ σ, sign σ → Resolves d.bed d.s d.p σ (d.prompt b h f σ)
        (fun y => encode σ (r y) (v y)) := by
  rw [DR, DV, ← forall_and]
  simp only [encode_derivs]
  rw [forall_comm]
  refine forall_congr' fun σ => ?_
  rw [forall_comm]
  refine forall_congr' fun s => forall_congr' fun y => ?_
  unfold Dz
  apply iff_of_eq; congr 1
  have sq : (σ : 𝓒) ^ 2 = 1 := by rcases s with rfl|rfl <;> simp
  simp only [prompt, message, Bed.charge, Pi.sub_apply, encode, ik, ζ,
    Pitch.drift, Pitch.j, Algebra.smul_def, map_sub, map_mul]
  linear_combination
    (d.p.k d.s : 𝓒) * r y * cI_sq + ((d.p.k d.s : 𝓒) * r y + cI * d.N b y) * sq

def rWave (b : Ink) (h f : Row) (y) := (d.mix b h f y).1
def vWave (b : Ink) (h f : Row) (y) := (d.mix b h f y).2

lemma encode_wave (b h f) {σ} (s : sign σ) :
    (fun y => encode σ (d.rWave b h f y) (d.vWave b h f y)) = d.port b h f σ := by
  ext
  rcases s with rfl|rfl
  · exact encode_plus _ _
  · exact encode_minus _ _

lemma builds (b h f) :
    d.Build b (d.vel b h f) (d.rWave b h f) (d.vWave b h f) := fun _ => rfl

namespace Valid
variable {d} (hd : d.Valid)
include hd

/-- The key to closing on displacement: reconstructed y-velocity equals the scalar RHS. -/
lemma motion (b h f y) : d.Y (d.vel b h f) y =
    -cI * H d.bed d.s d.p f y + d.source b h y := by
  rw [hd.vy (d.builds b h f)]
  simp only [vWave, H, mix, amplitudes, port, Pi.sub_apply, res, source, Algebra.smul_def]
  ring

variable {σ : 𝓡}

lemma law (s : sign σ) : Laplace.Duct d.bed d.s d.p σ :=
  Laplace.duct hd.ok hd.pos hd.pitch s

variable {b : Ink} {h f : Row} (lb : Loop b) (lh : Loop h) (lf : Loop f)
include lb lh lf

lemma prompt_loop (σ) : Loop (d.prompt b h f σ) :=
  (hd.message lb lh σ).sub (hd.charge lf)

lemma port_eq (s : sign σ) :
    d.port b h f σ = R d.bed d.s d.p σ (d.prompt b h f σ) := by
  unfold port direct res
  rw [sub_eq_iff_eq_add, ← (hd.law s).add (hd.prompt_loop lb lh lf σ) (hd.charge lf),
    prompt, sub_add_cancel]

lemma mixed :
    d.DR b h f (d.rWave b h f) (d.vWave b h f) ∧ d.DV b (d.rWave b h f) (d.vWave b h f) := by
  rw [d.decouple]
  intro σ s
  rw [d.encode_wave _ _ _ s, hd.port_eq lb lh lf s]
  exact (hd.law s).solves (hd.prompt_loop lb lh lf σ)

lemma mix_eq {r v} (lr : Loop r) (lv : Loop v)
    (dr : d.DR b h f r v) (dv : d.DV b r v) (y) :
    d.mix b h f y = (r y, v y) := by
  have e (σ) (s : sign σ) : d.port b h f σ y = encode σ (r y) (v y) := by
    rw [hd.port_eq lb lh lf s]
    exact congrFun ((hd.law s).unique (hd.prompt_loop lb lh lf σ)
      (.sub (.mul (.const _) lr) (.mul (.const _) lv))
      ((d.decouple ..).mp ⟨dr, dv⟩ σ s)).symm y
  rw [mix, e 1 (.inl rfl), e (-1) (.inr rfl), decode]

/-- Reconstructed velocity satisfies the divergence equation. -/
lemma solve_div :
    d.Div (d.vel b h f) (fun y => (b y).2) :=
  (hd.div_iff (d.builds b h f)).mpr (hd.mixed lb lh lf).2

variable {B : 𝓡 → AsymptoticMatrix3} {a q m : Coast} {φ : Row}
variable (c : d.Compatible B) (dq : d.Div q h) (l : d.Launch q m f)
include c dq l

/-- It satisfies momentum too if the memory divergence, launch and pressure are correct. -/
lemma solve_momentum (p : d.Pressure q m φ (d.rWave b h f)) :
    d.Momentum B b (d.vel b h f) q m φ :=
  (hd.mom_iff (d.builds b h f) c dq l p).mpr (hd.mixed lb lh lf).1

/-- Conversely, the system forces velocity to be given by the reconstruction. -/
lemma reconstruct (la : Loop a) (da : d.Div a (fun y => (b y).2))
    (mom : d.Momentum B b a q m φ) :
    d.vel b h f = a := by
  let r y := SeedResponse.dot d.tri.x (d.resid b a y)
  let v y := d.s.D⁻¹ • d.Y a y
  obtain ⟨build, p⟩ := hd.recover (r := r) (v := v) c l.flat mom (fun _ => rfl)
    (fun _ => (smul_inv_smul₀ hd.pos.2.ne' _).symm)
  have lr : Loop r := (hd.resid lb la).probe _
  have lv : Loop v := .smul (.const _) (la.probe _)
  have dr := (hd.mom_iff build c dq l p).mp mom
  have dv := (hd.div_iff build).mp da
  funext y
  rw [Desk.vel, hd.mix_eq lb lh lf lr lv dr dv]
  exact build y

end Valid
end Desk

/-!
## The divergence equation passes under time primitives
-/

variable {a b : 𝓡}

/-- Differentiate in y under a time integral. -/
lemma through_intervalIntegral {ζ} {f g : Cloth 𝓒}
    (hf : Wrap (uIcc a b) f) (hg : Wrap (uIcc a b) g)
    (hd : ∀ t ∈ uIcc a b, ∀ y, Dz ζ (f t) y (g t y)) (y) :
    Dz ζ (fun y => intervalIntegral a b fun s => f s y) y (intervalIntegral a b fun s => g s y) := by
  have hz := (Wrap.const ζ).mul hf
  rw [Dz, ← intervalIntegral_const_mul (hf.time y), ← intervalIntegral_sub (hg.time y) (hz.time y)]
  exact hasDerivWithinAt_univ.mp (derive_intervalIntegral (f := Function.swap f)
    (g := fun y t => g t y - ζ * f t y) ordConnected_univ
    (hf.pull NearlyInternalOn.id.snd NearlyInternalOn.id.fst fun _ h => h.2)
    ((hg.sub hz).pull NearlyInternalOn.id.snd NearlyInternalOn.id.fst fun _ h => h.2)
    (fun _ _ t ht => (hd t ht _ : HasDerivAt _ _ _).hasDerivWithinAt) (mem_univ y))

def dotL (v : AsymptoticVector3) : VecC →L[𝓡] 𝓒 :=
  (dotProductBilin 𝓡 𝓡 (cVec v)).toContinuousLinearMap

lemma dot_intervalIntegral (v) {f} (hf : NearlyInternalOn f (uIcc a b)) :
    intervalIntegral a b (fun s => SeedResponse.dot v (f s)) =
      SeedResponse.dot v (intervalIntegral a b f) :=
  intervalIntegral_clm hf (dotL v)

/-- The memory divergence equation (apply at each terminal time with
the corresponding discounted inputs in the discounted setting). -/
lemma Desk.mem_div (d : Desk) {u : Cloth VecC} {g : Cloth 𝓒}
    (hu : Wrap (uIcc a b) u) (hg : Wrap (uIcc a b) g)
    (hd : ∀ t ∈ uIcc a b, d.Div (u t) (g t)) :
    d.Div (fun y => intervalIntegral a b fun t => u t y)
      (fun y => intervalIntegral a b fun t => g t y) := by
  intro y
  have x := (Wrap.const d.tri.kx).mixed hu
  have jx := (Wrap.const d.p.j).mul x
  unfold Desk.X Desk.Y
  simp_rw [← dot_intervalIntegral _ (hu.time _)]
  rw [← intervalIntegral_const_mul (x.time y), ← intervalIntegral_sub (hg.time y) (jx.time y)]
  exact through_intervalIntegral ((Wrap.const d.tri.ky).mixed hu) (hg.sub jx) hd y

/-!
## Instantaneous prices

One common tolerance for active and dormant tests. All geometric
prices are consequences just of the columns and full frame.
No loss on the input from taking curls. Desk has two prices:
one from the ink pair and divergence memory to the scalar source;
another from these inputs plus displacement to velocity.
-/

open scoped Sharp.Rules

namespace Prices

attribute [scoped trop_rule] norm_cVec norm_dotProduct_ultra

@[scoped trop_rule]
lemma mixed_fee (v a) : ‖SeedResponse.dot v a‖ ≤ ‖v‖ * ‖a‖ := by
  change ‖cVec v ⬝ᵥ a‖ ≤ _
  trop []

@[scoped trop_rule]
lemma act_fee (F a) : ‖act F a‖ ≤ ‖F‖ * ‖a‖ := by
  change ‖cMat F *ᵥ a‖ ≤ _
  trop [norm_cMat F]

@[scoped trop_rule]
lemma j_fee (p : Pitch) : ‖p.j‖ = ‖p.ν‖ := by simp [Pitch.j, norm_cI]

@[scoped trop_rule]
lemma amplitudes_fee (a b) : ‖amplitudes a b‖ ≤ max ‖a‖ ‖b‖ := by
  unfold amplitudes
  trop [norm_cI]

end Prices

open scoped Estimates Prices

variable [p : Params]

abbrev collar := cap 811.8

structure Columns (R : GramTriple) : Prop where
  x : ‖R.x‖ ≤ 1
  y : ‖R.y‖ ≤ 1
  axis : ‖R.d‖ ≤ 1

abbrev radio := cap 800.01
abbrev startFee := cap 811.81

structure Audible (p : Pitch) : Prop where
  pitch : 0 < p.ν
  loud : radio⁻¹ ≤ ‖p.ν‖ ∧ ‖p.ν‖ ≤ radio

lemma harmonic_audible [Separated p] {n} (hn : 1 ≤ n) :
    Audible (harmonic n) := by
  refine ⟨mul_pos (Nat.cast_pos.mpr hn) mu_pos, ?_⟩
  simp only [harmonic]
  constructor <;> trop [norm_natCast_col (𝕜 := ℝ) (show n ≠ 0 from Nat.ne_zero_of_lt hn)]

namespace Desk

/-- Desk with prices for the geometry, spin, edge and pitch. -/
structure Tariff (d : Desk) : Prop extends d.Valid, Columns d.tri, Audible d.p where
  frame (y) : ‖d.F y‖ ≤ collar
  spinFee (y) : ‖d.Ω y‖ ≤ cap 811.801
  edgeFee (y) : ‖d.bed.edge y‖ ≤ cap 742

namespace Tariff

variable {d : Desk} (v : d.Tariff)
include v

variable [Separated p]

private lemma ellipse (y) :
    Sharp.Priced ((d.s.Q, (d.leg y).l), d.s.D) (collar ^ 4) := by
  change Sharp.Priced (((d.leg y).Q, _), (d.leg y).D) _
  rw [← (v.leg y).shape]
  apply Sharp.priced (v.leg y).t (by trop [])
  · change ‖d.F y *ᵥ d.tri.x‖ ≤ _; trop [v.frame y, v.x]
  · change ‖d.F y *ᵥ d.tri.y‖ ≤ _; trop [v.frame y, v.y]
  · change ‖d.F y *ᵥ d.tri.d‖ ≤ _; trop [v.frame y, v.axis]

lemma D : ‖d.s.D‖ ≤ collar ^ 4 ∧ ‖d.s.D⁻¹‖ ≤ collar ^ 4 :=
  ⟨(v.ellipse 0).D, (v.ellipse 0).Di⟩

lemma Q : ‖d.s.Q‖ ≤ collar ^ 4 ∧ ‖d.s.Q⁻¹‖ ≤ collar ^ 4 :=
  ⟨(v.ellipse 0).Q, (v.ellipse 0).Qi⟩

lemma k : ‖d.p.k d.s‖ ≤ cap 811.802 ∧ ‖d.p.k d.s‖⁻¹ ≤ cap 811.802 := by
  change ‖d.p.ν * (d.s.Q / d.s.D)‖ ≤ _ ∧ ‖d.p.ν * (d.s.Q / d.s.D)‖⁻¹ ≤ _
  constructor <;> trop [v.loud, v.Q, v.D]

lemma legs (y) : ‖(d.leg y).A‖ ≤ cap 811.803 ∧ ‖(d.leg y).B‖ ≤ cap 811.803 := by
  have l : ‖(d.leg y).l‖ ≤ collar ^ 4 := (v.ellipse y).eta
  simp only [Leg.B, Leg.A, Leg.out, Desk.leg] at l ⊢
  constructor <;> trop [v.frame y, v.x, v.y, v.axis, v.D, l]

variable {b : Ink} {h f : Row} {σ : 𝓡} {C : ℝ}
variable (cb : ∀ y, ‖b y‖ ≤ C) (ch : ∀ y, ‖h y‖ ≤ C)
include cb ch

lemma message_fee (s : sign σ) (y) : ‖d.message b h σ y‖ ≤ cap 811.804 * C := by
  have m : ‖σ‖ = 1 := by rcases s with rfl|rfl <;> simp
  unfold message M N ik
  trop [cb y, ch y, v.spinFee y, v.k, v.D, v.loud, v.legs y, m, norm_cI]

variable (lb : Loop b) (lh : Loop h)
include lb lh

lemma direct_fee (s : sign σ) (y) : ‖d.direct b h σ y‖ ≤ cap 811.805 * C := by
  exact ((v.law s).bound (v.message lb lh σ) (v.message_fee cb ch s) y).trans (by trop [cb y, v.k])

lemma source_fee (y) : ‖d.source b h y‖ ≤ startFee * C := by
  unfold source
  trop [cb y, v.D, v.direct_fee cb ch lb lh (.inl rfl) y, v.direct_fee cb ch lb lh (.inr rfl) y]

variable (lf : Loop f) (cf : ∀ y, ‖f y‖ ≤ C)
include lf cf

lemma port_fee (s : sign σ) (y) : ‖d.port b h f σ y‖ ≤ cap 811.805 * C := by
  have cost x : ‖d.bed.charge f x‖ ≤ cap 742 * C := by
    unfold Bed.charge
    trop [v.edgeFee x, cf x]
  simp only [port, Pi.sub_apply, res]
  trop [v.direct_fee cb ch lb lh s y, v.k, (v.law s).bound (v.charge lf) cost y]

lemma mix_fee (y) : ‖d.mix b h f y‖ ≤ cap 811.805 * C := by
  unfold mix
  trop [v.port_fee cb ch lb lh lf cf (.inl rfl) y, v.port_fee cb ch lb lh lf cf (.inr rfl) y]

lemma velocity_fee (y) : ‖d.vel b h f y‖ ≤ startFee * C := by
  have legs := v.legs y
  simp only [Desk.vel, Leg.velocity, Desk.leg] at legs ⊢
  trop [cb y, v.mix_fee cb ch lb lh lf cf y, legs, v.axis, v.D, v.Q]

/-- Pressure cost. Seat (launch momentum) gets an extra allowance
for computing it from the launch displacement. -/
lemma pressure_fee (f₀ m : Row) (y) (cf₀ : ‖f₀ y‖ ≤ C) (cm : ‖m y‖ ≤ cap 801 * C) :
    ‖d.press b h f f₀ m y‖ ≤ startFee * C := by
  unfold press
  trop [v.mix_fee cb ch lb lh lf cf y, cf y, cf₀, cm, v.spinFee y, v.loud]

end Tariff
end Desk

end Velocity

end PressureFeedback.ShearAmplifier.Cell

end

end OAI.MathematicalPhysics.NavierStokes
