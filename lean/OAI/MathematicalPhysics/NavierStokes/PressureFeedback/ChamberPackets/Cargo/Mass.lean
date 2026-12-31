module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.UnpricedRegularity
public import OAI.Analysis.AsymptoticField.Pushforward
public import OAI.Analysis.AsymptoticField.Thicken
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.Analysis.AsymptoticField.IncidentVelocity
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Pushed momenta and projection

An important operation is: for each section, push the momentum (label
covector) forward, apply Leray projection, and read the result back
along the section. The section is specified by an arbitrary angle offset
(the phase is added to get the angle). The placement must be one-to-one
within *each* section.

* `Float`, `Still`: hypotheses on a placement and a momentum
  just at a single time, enough to push (`slice`) and read
  (`selfVel`); slice estimates.
* `Still.matching` uses that it suffices to match the placement
  through the active labels (momentum supported there).
* `Play.projection`: through a collar of times. Starting with a
  mild momentum, the pushed field and the round trip have mild
  regularity jointly in all variables. We record regularity of
  the push per section and mildness of `selfVel` jointly.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Cargo

open Analysis.AsymptoticField Set Filter
open Relay hiding Ang probe
open MovingDomain
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-! ## Unpriced jets through a change of coordinates -/

section

variable {W : Type} {W₀ : ℕ → Type} [Model W W₀] [NormedAddCommGroup W] [NormedSpace 𝓡 W]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

lemma Modest.congr {U} {f g : X → Y} (hf : Modest f U) (ho : IsOpen U)
    (h : EqOn g f U) : Modest g U := by
  obtain ⟨_, _, r, H⟩ := hf.size
  exact ⟨hf.reg.congr h, _, _, r, fun x hx =>
    (H x hx).congr (mem_of_superset (ho.mem_nhds hx) h)⟩

lemma Modest.implicit [ModelVectorSpace W W₀] [ModelVectorSpace Y Y₀]
    [ModelVectorSpace Z Z₀] {i : X → Y} {j : X → W}
    {F : W × Y → Z} {S T} {K : ℝ}
    (hi : RegularOn i S) (ho : IsOpen S)
    (hj : Modest j S) (hF : Modest F T) (hm : ∀ x ∈ S, (j x, i x) ∈ T)
    (h : Modest (fun x => F (j x, i x)) S)
    (hK : 0 < K) (hd : ∀ x ∈ S, ∀ v, ‖v‖ ≤ K * ‖dirDerivWithin univ (0, v) F (j x, i x)‖) :
    Modest i S := by
  obtain ⟨r, hr, J⟩ := hF.map one_pos
  obtain ⟨p, hp, P⟩ := hj.map hr
  obtain ⟨q, hq, Q⟩ := h.map one_pos
  let e := min 1 (r / K)
  have he : 0 < e := by unfold e; positivity
  have he' : e * K * 1 ≤ r := by rw [mul_one, ← le_div_iff₀ hK]; exact min_le_right ..
  refine ⟨hi, e * r, _, mul_pos (pow_pos he 2) (lt_min hp hq), fun x hx => ?_⟩
  exact (PositiveOrderJetBound.implicit_ball (hi.regAt (ho.mem_nhds hx))
    ((P x hx).mono_set (cdome_sub (min_le_left ..)))
    (J _ (hm x hx)) ((Q x hx).mono_set (cdome_sub (min_le_right ..)))
    (hd x hx) zero_le_one hK.le he (min_le_left ..) he').toOffset (by positivity)

variable [ModelVectorSpace X X₀] {S : Set (X × AsymptoticVector3)}
  {y : X × AsymptoticVector3 → AsymptoticVector3}

/-- Change of coordinates with unpriced inverse cost. -/
structure Raft (S : Set (X × AsymptoticVector3))
    (y : X × AsymptoticVector3 → AsymptoticVector3) : Prop extends Travel S y where
  modest : Modest y S
  cost : ∃ C, ∀ p ∈ S, ‖(frame y p)⁻¹‖ ≤ C

lemma Raft.inverse (r : Raft S y) {z}
    (hz : ∀ p ∈ S, z (along y p) = p.2) :
    Modest z (along y '' S) := by
  let t := r.toTravel.inverse hz
  obtain ⟨C, H⟩ := r.cost
  refine Modest.implicit t.reg t.isOpen Modest.id.fst r.modest ?_ ?_
    (lt_of_lt_of_le one_pos (le_max_left 1 C)) ?_
  · rintro _ ⟨p, hp, rfl⟩; rw [hz _ hp]; exact hp
  · refine Modest.id.snd.congr t.isOpen ?_
    rintro _ ⟨p, hp, rfl⟩
    dsimp only
    rw [hz _ hp]; rfl
  · rintro _ ⟨p, hp, rfl⟩ v
    rw [hz _ hp, show ((along y p).1, p.2) = p from rfl, ← frame_mulVec (r.regAt hp)]
    exact norm_le_inv_mulVec (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (r.det p hp)))
      ((H p hp).trans (le_max_right ..)) v

/-- Push (including zero extension) jointly, preserving mildness. -/
lemma Mild.put [ModelVectorSpace Y Y₀] {f : X × AsymptoticVector3 → Y} {U K}
    (hf : Mild f S) (r : Raft S y) (hk : Inlage U S K) (hi : Inside S K f) :
    Mild (put2 S y f) (U ×ˢ univ) := by
  let z := put2 S y Prod.snd
  have hz (p) (hp : p ∈ S) : z (along y p) = p.2 := r.put_apply hp
  have h : Mild (put2 S y f) (along y '' S) := by
    refine (hf.comp (Modest.id.fst.prod (r.inverse hz)) ?_).congr r.opImage.isOpen ?_
    · rintro _ ⟨p, hp, rfl⟩
      dsimp only
      rw [hz p hp]
      exact hp
    · rintro _ ⟨p, hp, rfl⟩
      dsimp only
      rw [hz p hp]
      exact r.put_apply hp
  obtain ⟨C, _, p, H⟩ := h.size
  refine ⟨r.reg_put hk hf.reg hi, max C 0, _, p, fun x hx => ?_⟩
  by_cases h : x ∈ along y '' S
  · exact (H x h).mono (le_max_left ..)
  exact ((JetBound.const 0).congr (r.eventually_put_off hk hi hx.1 h)).mono
    (norm_zero.trans_le (le_max_right ..))

end

/-! ## Coordinates in a chamber -/

lemma sea_fringe {w : Watch} (h : w.start ≤ w.stop) (b t) :
    t ∈ w.sea b ↔ Fringe (Real.exp (-b)) w.start t ∧ Fringe (Real.exp (-b)) t w.stop :=
  mem_thicken_Icc (Real.exp_pos _) h

lemma sea_openRep (w : Watch) (b) : OpenRep (w.sea b) :=
  openRep_thicken_Icc (Real.exp_pos _) _ _

abbrev floorplan (s : Scene) (T : Set 𝓡) : Set Pt :=
  T ×ˢ (s.g.W ×ˢ univ)

abbrev radii (T : Set 𝓡) : Set (𝓡 × Relay.Ang) := T ×ˢ univ

abbrev strip (s : Scene) (T : Set 𝓡) := radii T ×ˢ s.g.W

/-- The label-angle point at which to read a field with the given offset. -/
abbrev address (s : Scene) (z : (𝓡 × Relay.Ang) × AsymptoticVector3) : Pt :=
  (z.1.1, z.2, s.g.phase z.2 + z.1.2)

/-- Read off a section, in label space. -/
abbrev cutAt (s : Scene) (t : 𝓡) (β : Relay.Ang)
    {E : Type} (f : Pt → E) (x : AsymptoticVector3) : E :=
  f (address s ((t, β), x))

variable {s : Scene} {p : Placement} {T : Set 𝓡} {t : 𝓡}

lemma address_map : MapsTo (address s) (strip s T) (floorplan s T) :=
  fun _ hz => ⟨hz.1.1, hz.2, trivial⟩

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

variable [Params]

namespace Stagecraft

lemma phase_mild (h : Stagecraft s) : Mild s.g.phase s.g.W := by
  obtain ⟨_, p, _, H⟩ := h.phaseJet
  rw [cdome_ball] at H
  exact ⟨h.phase, _, _, p, H⟩

lemma isOpen (h : Stagecraft s) : IsOpen s.g.W := h.space.isOpen

lemma cut_reg {f : Pt → E}
    (h : Stagecraft s) (hf : RegularOn (freeze f t) (s.g.W ×ˢ univ)) (β) :
    RegularOn (cutAt s t β f) s.g.W :=
  hf.comp (.prod .id (h.phase.add (.const β))) (fun _ hx => ⟨hx, trivial⟩)

lemma address_modest (h : Stagecraft s) : Modest (address s) (strip s T) :=
  .prod Modest.id.fst.fst (.prod Modest.id.snd
    ((h.phase_mild.modest.comp Modest.id.snd (fun _ hz => hz.2)).add Modest.id.fst.snd))

end Stagecraft

/-- Geometry at a single time. -/
structure Float (s : Scene) (p : Placement) (t : 𝓡) : Prop extends Stagecraft s where
  Y : RegularOn (freeze p.Y t) (s.g.W ×ˢ univ)
  F : RegularOn (freeze p.F t) (s.g.W ×ˢ univ)
  det : ∀ x ∈ s.g.W, ∀ θ, ‖(p.F (t, x, θ)).det‖ = 1
  inj : ∀ β, InjOn (cutAt s t β p.Y) s.g.W
  jac : ∀ β, ∀ x ∈ s.g.W, jacobianWithin univ (cutAt s t β p.Y) x = cutAt s t β p.F x

namespace Float

lemma unit (h : Float s p t) {x} (hx : x ∈ s.g.W) (θ) : IsUnit (p.F (t, x, θ)).det :=
  isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (by rw [h.det x hx]; exact one_pos))

lemma chart (h : Float s p t) (β) : IsChange s.g.W (cutAt s t β p.Y) :=
  ⟨h.space, h.cut_reg h.Y β, h.inj β, fun x hx => by
    rw [h.jac β x hx]; exact (h.unit hx _).ne_zero⟩

end Float

/-! ## Pushed momentum -/

variable {k : PacketField}

/-- Vanishes on the workspace off the active labels. -/
def Onboard (s : Scene) (k : PacketField) (t : 𝓡) : Prop :=
  ∀ x ∈ s.g.W \ s.active, ∀ θ, k (t, x, θ) = 0

/-- State in a single picture. -/
structure Still (s : Scene) (p : Placement) (k : PacketField) (t : 𝓡) : Prop
    extends Float s p t where
  reg : RegularOn (freeze k t) (s.g.W ×ˢ univ)
  onboard : Onboard s k t

/-- Momentum, in physical components but still in label variables. -/
abbrev density (p : Placement) (k : PacketField) (z : Pt) :=
  (p.F z)⁻¹ᵀ *ᵥ k z

/-- A single section's physical momentum. -/
abbrev slice (s : Scene) (p : Placement) (k : PacketField) (t : 𝓡) (β : Relay.Ang) :=
  freeze (mass s p k β) t

omit [Params] in
lemma slice_def {β} :
    slice s p k t β = put s.g.W (cutAt s t β p.Y) (cutAt s t β (density p k)) := rfl

lemma Float.at_slice (f : Float s p t) (k) (β) {x} (hx : x ∈ s.g.W) :
    slice s p k t β (cutAt s t β p.Y x) = cutAt s t β (density p k) x :=
  (f.chart β).put_apply hx

lemma Float.reg_inv (f : Float s p t) :
    RegularOn (fun z => (p.F (t, z))⁻¹) (s.g.W ×ˢ univ) :=
  f.F.matInv (fun _ hz => (f.unit hz.1 _).ne_zero)

section
omit [Params]

lemma Onboard.density_zero (h : Onboard s k t) (p) {x}
    (hx : x ∈ s.g.W \ s.active) (θ) : density p k (t, x, θ) = 0 := by
  rw [density, h _ hx, Matrix.mulVec_zero]

lemma Onboard.inside (h : Onboard s k t) (p) (β) :
    Inside s.g.W s.active (cutAt s t β (density p k)) := by
  intro x hx ne
  by_contra hm
  exact ne (h.density_zero p ⟨hx, hm⟩ _)

lemma cutAt_selfVel {β} (x) :
    cutAt s t β (selfVel s p k) x =
      NearlyInternal.cLeray (slice s p k t β) (cutAt s t β p.Y x) := by
  unfold cutAt selfVel address
  dsimp only
  rw [add_sub_cancel_left]
  rfl

end

namespace Still

lemma density_reg (f : Still s p k t) :
    RegularOn (freeze (density p k) t) (s.g.W ×ˢ univ) :=
  f.reg_inv.transpose.mulVec f.reg

lemma slice_regular (f : Still s p k t) (β) : Regular (slice s p k t β) :=
  (f.chart β).regular_put f.inset (f.cut_reg f.density_reg β) (f.onboard.inside p β)

lemma support (f : Still s p k t) {β y} (hy : slice s p k t β y ≠ 0) :
    y ∈ cutAt s t β p.Y '' s.active :=
  (f.chart β).inside_put (f.onboard.inside p β) trivial hy

lemma bounded (f : Still s p k t) (β) : BoundedSupport (slice s p k t β) :=
  (f.chart β).supp_put f.inset (f.onboard.inside p β)

lemma slice_le (f : Still s p k t) {C} (hc : 0 ≤ C)
    (h : ∀ x ∈ s.active, ∀ θ, ‖density p k (t, x, θ)‖ ≤ C) (β y) :
    ‖slice s p k t β y‖ ≤ C := by
  by_cases hy : slice s p k t β y = 0
  · rwa [hy, norm_zero]
  obtain ⟨x, hx, rfl⟩ := f.support hy
  rw [f.at_slice _ _ (f.inner hx)]
  exact h x hx _

variable [NearlyInternal.ColKernelTheory]

lemma emit_le (f : Still s p k t) {C} (hc : 0 ≤ C)
    (h : ∀ x ∈ s.active, ∀ θ, ‖density p k (t, x, θ)‖ ≤ C) (β y) :
    ‖emit (mass s p k β) (t, y)‖ ≤ C :=
  NearlyInternal.cLeray_op.contraction (f.slice_regular β) (f.bounded β) (f.slice_le hc h β) y

lemma projected (f : Still s p k t) (β) : Regular (NearlyInternal.cLeray (slice s p k t β)) :=
  NearlyInternal.cLeray_op.reg (f.slice_regular β) (f.bounded β)

end Still

/-! ## Matching and superposition of momentum -/

section

variable {q : Placement} {l : PacketField} {β γ : Relay.Ang}

lemma Float.frame_congr (f : Float s p t) (g : Float s q t)
    {x} (hx : x ∈ s.g.W) (h : cutAt s t β p.Y =ᶠ[nhds x] cutAt s t γ q.Y) :
    cutAt s t β p.F x = cutAt s t γ q.F x := by
  rw [← f.jac _ _ hx, ← g.jac _ _ hx]
  exact jacobianWithin_congr h

lemma Still.matching (f : Still s p k t) (g : Still s q l t)
    (hy : EqOn (cutAt s t β p.Y) (cutAt s t γ q.Y) s.active)
    (hk : EqOn (cutAt s t β k) (cutAt s t γ l) s.active) :
    slice s p k t β = slice s q l t γ := by
  have hi := hy.image_eq
  funext y
  by_cases h : y ∈ cutAt s t β p.Y '' s.active
  · obtain ⟨x, hx, rfl⟩ := h
    have hw := f.inner hx
    rw [f.at_slice _ _ hw, hy hx, g.at_slice _ _ hw]
    change (cutAt s t β p.F x)⁻¹ᵀ *ᵥ cutAt s t β k x = _
    rw [f.frame_congr g.toFloat hw (mem_of_superset (f.active.1.mem_nhds hx) hy), hk hx]
  · rw [not_ne_iff.mp (mt f.support h)]
    rw [hi] at h
    exact (not_ne_iff.mp (mt g.support h)).symm

omit [Params] in
lemma vel_at {x θ} : selfVel s p k (t, x, θ) =
    NearlyInternal.cLeray (slice s p k t (θ - s.g.phase x)) (p.Y (t, x, θ)) := rfl

lemma Float.slice_congr (f : Float s p t)
    (h : ∀ x ∈ s.g.W, ∀ θ, k (t, x, θ) = l (t, x, θ)) (β) :
    slice s p k t β = slice s p l t β := by
  rw [slice_def, slice_def]
  refine (f.chart β).put_congr (fun _ _ => rfl) (fun x hx => ?_)
  change (cutAt s t β p.F x)⁻¹ᵀ *ᵥ k (t, x, _) = _
  rw [h x hx]

lemma Float.vel_congr (f : Float s p t)
    (h : ∀ x ∈ s.g.W, ∀ θ, k (t, x, θ) = l (t, x, θ)) (x θ) :
    selfVel s p k (t, x, θ) = selfVel s p l (t, x, θ) := by
  rw [vel_at, vel_at, f.slice_congr h]

section
omit [Params]

lemma slice_zero : slice s p 0 t β = 0 := by
  rw [slice_def]
  unfold cutAt density; simp

lemma slice_add : slice s p (k + l) t β = slice s p k t β + slice s p l t β := by
  simp only [slice_def]
  unfold cutAt density
  simp only [Pi.add_apply, Matrix.mulVec_add, put_add]; rfl

lemma slice_sub : slice s p (k - l) t β = slice s p k t β - slice s p l t β := by
  simp only [slice_def]
  unfold cutAt density
  simp only [Pi.sub_apply, Matrix.mulVec_sub, put_sub]; rfl

lemma slice_smul (a : 𝓡) : slice s p (a • k) t β = a • slice s p k t β := by
  simp only [slice_def]
  unfold cutAt density
  simp only [Pi.smul_apply, Matrix.mulVec_smul, put_smul]; rfl

lemma Onboard.sub (h : Onboard s k t) (g : Onboard s l t) : Onboard s (k - l) t := by
  intro x hx θ
  rw [Pi.sub_apply, h x hx, g x hx, sub_zero]

end

lemma Still.difference (f : Still s p k t) (g : Still s p l t) : Still s p (k - l) t :=
  ⟨f.toFloat, f.reg.sub g.reg, f.onboard.sub g.onboard⟩

lemma Still.smul (f : Still s p k t) (a : 𝓡) : Still s p (a • k) t :=
  ⟨f.toFloat, (RegularOn.const _).smul f.reg,
    fun x hx θ => by rw [Pi.smul_apply, f.onboard x hx, smul_zero]⟩

variable [NearlyInternal.ColKernelTheory]

omit [Params] in
lemma vel_zero (s p) : selfVel s p 0 = 0 := by
  funext ⟨t, x, θ⟩
  rw [vel_at, slice_zero, NearlyInternal.cLeray_op.zero]
  rfl

lemma Still.vel_smul (f : Still s p k t) (a : 𝓡) (x θ) :
    selfVel s p (a • k) (t, x, θ) = a • selfVel s p k (t, x, θ) := by
  rw [vel_at, vel_at, slice_smul, NearlyInternal.cLeray_op.smul _ (f.slice_regular _) (f.bounded _)]
  rfl

lemma Still.vel_add (f : Still s p k t) (g : Still s p l t) (x θ) :
    selfVel s p (k + l) (t, x, θ) = selfVel s p k (t, x, θ) + selfVel s p l (t, x, θ) := by
  rw [vel_at, vel_at, vel_at, slice_add,
    NearlyInternal.cLeray_op.add (f.slice_regular _) (g.slice_regular _) (f.bounded _) (g.bounded _)]
  rfl

lemma Still.vel_sub (f : Still s p k t) (g : Still s p l t) (x θ) :
    selfVel s p (k - l) (t, x, θ) = selfVel s p k (t, x, θ) - selfVel s p l (t, x, θ) := by
  rw [vel_at, vel_at, vel_at, slice_sub,
    NearlyInternal.cLeray_op.sub (f.slice_regular _) (g.slice_regular _) (f.bounded _) (g.bounded _)]
  rfl

end

/-! ## Joint regularity through all sections -/

abbrev Scene.on (s : Scene) (w : Watch) : Deck := { s.g with toWatch := w }

lemma Stagecraft.read_mild (stage : Stagecraft s)
    {Y : Pt → AsymptoticVector3} (hy : Mild Y (floorplan s T))
    {v : (𝓡 × Relay.Ang) × AsymptoticVector3 → AsymptoticVector3} (hv : Mild v (radii T ×ˢ univ)) :
    Mild (fun z => v ((z.1, z.2.2 - s.g.phase z.2.1), Y z)) (floorplan s T) :=
  let i := Modest.id (U := floorplan s T)
  hv.comp (.prod (.prod i.fst (i.snd.snd.sub
    (stage.phase_mild.modest.comp i.snd.fst (fun _ hz => hz.2.1)))) hy.modest)
    (fun _ hz => ⟨⟨hz.1, trivial⟩, trivial⟩)

omit [Params] in
lemma Mild.emit [NearlyInternal.ColKernelTheory]
    {L : (𝓡 × Relay.Ang) × AsymptoticVector3 → AsymptoticVector3}
    (h : Mild L (radii T ×ˢ univ)) (o : IsOpen (radii T))
    (supp : UniformSupportOn L (radii T)) :
    Mild (NearlyInternal.cSpatial NearlyInternal.cLeray L) (radii T ×ˢ univ) := by
  obtain ⟨_, _, r, H⟩ := h.size
  exact ⟨NearlyInternal.cLeray_op.regularOn_open o h.reg supp, _, _, r, fun _ hz =>
    NearlyInternal.cLeray_op.cjet_param o h.reg supp hz.1 (fun _ => H _ ⟨hz.1, trivial⟩) _⟩

namespace Play

variable {w : Watch} {b a : ℝ}
variable (h : Play (s.on w) s.active p b a)
include h

lemma inverse : Mild (fun z => (p.F z)⁻¹) (floorplan s (w.sea b)) :=
  (symbol_mild h.F).inverse fun _ hz => um_eq_one (h.det _ hz)

variable (stage : Stagecraft s)
include stage

lemma float (ht : t ∈ w.sea b) : Float s p t :=
  ⟨stage, h.Y.reg.holdLeft ht, h.F.reg.holdLeft ht, fun x hx θ =>
    um_eq_one (h.det (t, x, θ) ⟨ht, hx, trivial⟩),
    fun β => h.inj β t ht, fun β => h.jac β t ht⟩

/-- Change of variables into a section, jointly with its parameters. -/
lemma raft :
    Raft (strip s (w.sea b)) (fun z => p.Y (address s z)) := by
  have y := (symbol_mild h.Y).comp stage.address_modest address_map
  have j (z) (hz : z ∈ strip s (w.sea b)) :
      frame (fun z => p.Y (address s z)) z = p.F (address s z) :=
    (h.float stage hz.1.1).jac z.1.2 z.2 hz.2
  refine ⟨⟨((sea_openRep w b).prod .univ).prod stage.space, y.reg, ?_, ?_⟩,
    y.modest, ?_⟩
  · exact fun t _ hx _ hy => (h.float stage hx.1.1).inj t.2 hx.2 hy.2
  · intro z hz
    rw [j z hz]
    exact ((h.float stage hz.1.1).unit hz.2 _).ne_zero
  obtain ⟨C, H⟩ := h.inverse.bound
  exact ⟨C, fun z hz => by rw [j z hz]; exact H _ (address_map hz)⟩

/-- Push, project, and pull the projection back, preserving mild regularity
(jointly in the parameters time and offset). -/
lemma projection [NearlyInternal.ColKernelTheory] (mk : Mild k (floorplan s (w.sea b)))
    (still : ∀ t ∈ w.sea b, Still s p k t) :
    (∀ β, RegularOn (mass s p k β) (w.sea b ×ˢ univ)) ∧
    Mild (selfVel s p k) (floorplan s (w.sea b)) := by
  let L (z : (𝓡 × Relay.Ang) × AsymptoticVector3) := slice s p k z.1.1 z.1.2 z.2
  have o : OpenRep (radii (w.sea b)) := (sea_openRep w b).prod .univ
  have joint : Mild L (radii (w.sea b) ×ˢ univ) := by
    have d : Mild (density p k) (floorplan s (w.sea b)) :=
      h.inverse.transpose.mulVec mk
    have i : Inside (strip s (w.sea b)) (radii (w.sea b) ×ˢ s.active)
        (fun z => density p k (address s z)) :=
      fun z hz n => ⟨hz.1, (still _ hz.1.1).onboard.inside p z.1.2 hz.2 n⟩
    refine ((d.comp stage.address_modest address_map).put (h.raft stage)
      (.prod o stage.space stage.inset) i).congr (o.isOpen.prod isOpen_univ) ?_
    rintro ⟨z, y⟩ hz
    have e : fibre (strip s (w.sea b)) z = s.g.W :=
      Set.ext fun _ => ⟨fun a => a.2, fun a => ⟨hz.1, a⟩⟩
    simp only [put2, e]
    rfl
  constructor
  · exact fun β => joint.reg.comp (.prod (.prod RegularOn.id.fst (.const β)) RegularOn.id.snd)
      (fun _ hz => ⟨⟨hz.1, trivial⟩, trivial⟩)
  · refine stage.read_mild
      (symbol_mild (g := s.on w) h.Y) (joint.emit o.isOpen ?_)
    obtain ⟨C, H⟩ := h.Y.bound
    refine ⟨C, fun z hz y hy => ?_⟩
    by_contra ne
    obtain ⟨x, hx, rfl⟩ := (still _ hz.1).support (β := z.2) ne
    exact hy.not_ge (H _ ⟨hz.1, stage.inner hx, trivial⟩)

end Play

end PressureFeedback.ChamberPackets.Cargo

end

end OAI.MathematicalPhysics.NavierStokes
