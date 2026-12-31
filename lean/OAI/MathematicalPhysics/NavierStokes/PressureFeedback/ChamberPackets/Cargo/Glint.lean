module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.WeightedWarmPrefixEstimate
import OAI.Analysis.AsymptoticField.IncidentVelocity
import OAI.Analysis.AsymptoticField.ChangeOfChart

/-!
# A div-curl split and probe oscillation estimate

Once we restrict to one section (angle offset), velocity is obtained
by projection of physical momentum density. In particular we can
split this density as solenoidal + curl-free. The split can be pulled
back and sent forward again via a different placement.

Here is why this helps. `Still.osc` gains on **probe increments** of
velocity. We can't directly project the increment of density, as
placement also changes. But take two sections, and subtract their
splits **on labels**. Under an angle-independence condition off the
active set, the difference split has compact support (! in the bounded
support sense of this calculus). When sent forward with one placement
it is suitable for projection. This yields the desired estimate, with
the cost of the change of placement absorbed as an error.

At the end (`Flare`), this estimate is used to run the prefix
contraction again at a lower cost for the probe increments of the
momentum and velocity.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SpatialIntegral Tropical
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Cargo

open Analysis.AsymptoticField Set Filter
open Relay hiding Ang probe
open scoped FastCol Matrix Matrix.Norms.Elementwise
open MovingDomain
open scoped DiffRules MatRules

variable [Scale]
variable {s : Scene} {p : Placement} {T : Set 𝓡} {t : 𝓡} {k : PacketField}

/-! ## Dividing the field in one section -/

section

variable {W K : Set AsymptoticVector3} {Y a b u d : AsymptoticVector3 → AsymptoticVector3}

/-- An abstract solenoidal and curl-free pair. -/
structure Cleave (W : Set AsymptoticVector3)
    (a b : AsymptoticVector3 → AsymptoticVector3) : Prop where
  left : RegularOn a W
  right : RegularOn b W
  div : ∀ x ∈ W, cdiv univ a x = 0
  curl : ∀ x ∈ W, ccurl univ b x = 0

namespace Cleave

lemma sub {a' b'} (f : Cleave W a b) (g : Cleave W a' b') (o : IsOpen W) :
    Cleave W (fun x => a x - a' x) (fun x => b x - b' x) where
  left := f.left.sub g.left
  right := f.right.sub g.right
  div x hx := by
    have n := o.mem_nhds hx
    rw [(f.left.regAt n).cdiv_sub (g.left.regAt n), f.div x hx, g.div x hx, sub_zero]
  curl x hx := by
    have n := o.mem_nhds hx
    rw [(f.right.regAt n).ccurl_sub (g.right.regAt n), f.curl x hx, g.curl x hx, sub_zero]

lemma congr {a' b'} (f : Cleave W a b) (o : IsOpen W)
    (ha : EqOn a' a W) (hb : EqOn b' b W) : Cleave W a' b' :=
  ⟨f.left.congr ha, f.right.congr hb,
    fun x hx => (cdiv_congr (mem_of_superset (o.mem_nhds hx) ha)).trans (f.div x hx),
    fun x hx => (ccurl_congr (mem_of_superset (o.mem_nhds hx) hb)).trans (f.curl x hx)⟩

/-- Pull back both parts (respectively as flux and covector). -/
lemma pull (h : IsChange W Y) (f : Cleave (Y '' W) u d) :
    Cleave W (fun x => (jacobianWithin univ Y x).adjugate *ᵥ u (Y x))
      (fun x => (jacobianWithin univ Y x)ᵀ *ᵥ d (Y x)) := by
  have r := h.reg.jacobianWithin_univ h.isOpen
  have o := h.opImage.isOpen
  refine ⟨r.adjugate.mulVec (f.left.comp h.reg (mapsTo_image ..)),
    r.transpose.mulVec (f.right.comp h.reg (mapsTo_image ..)), ?_, ?_⟩
  · intro x hx
    have i : Y x ∈ Y '' W := mem_image_of_mem _ hx
    rw [cdiv_pull (h.regAt hx) (f.left.regAt (o.mem_nhds i)), f.div _ i, mul_zero]
  · intro x hx
    have i : Y x ∈ Y '' W := mem_image_of_mem _ hx
    rw [ccurl_pull (h.regAt hx) (f.right.regAt (o.mem_nhds i)), f.curl _ i, Matrix.mulVec_zero]

variable [NearlyInternal.ColKernelTheory]

lemma bound (f : Cleave univ a b)
    (ha : BoundedSupport a) (hb : BoundedSupport b)
    {C} (h : ∀ x, ‖a x + b x‖ ≤ C) (x) : ‖a x‖ ≤ C := by
  have e : NearlyInternal.cLeray (a + b) = a := by
    rw [NearlyInternal.cLeray_op.add f.left f.right ha hb,
      NearlyInternal.cLeray_of_cdiv_zero f.left ha (funext fun y => f.div y trivial),
      ← NearlyInternal.cBs_ccurl f.right hb, show ccurl univ b =
        0 from funext fun y => f.curl y trivial,
      NearlyInternal.cBs_op.zero, add_zero]
  rw [← e]
  exact NearlyInternal.cLeray_op.contraction (f.left.add f.right) (ha.add hb) h x

private lemma put_bound (h : MovingDomain.Place W Y)
    (f : Cleave W (fun x => (jacobianWithin univ Y x)⁻¹ *ᵥ u x)
      (fun x => (jacobianWithin univ Y x)ᵀ *ᵥ d x))
    (hk : MovingDomain.Inset W K) (ru : RegularOn u W) (rd : RegularOn d W)
    (iu : MovingDomain.Inside W K u) (id : MovingDomain.Inside W K d)
    {C} (hc : 0 ≤ C) (hb : ∀ x ∈ W, ‖u x + d x‖ ≤ C)
    {x} (hx : x ∈ W) : ‖u x‖ ≤ C := by
  rw [← h.put_apply (f := u) hx]
  have g : Cleave univ (MovingDomain.put W Y u) (MovingDomain.put W Y d) := by
    refine ⟨h.regular_put hk ru iu, h.regular_put hk rd id, fun y _ => ?_, fun y _ => ?_⟩
    · rw [h.cdiv_put hk ru iu]
      refine congrFun (h.put_unique (g := fun _ => 0) (fun x hx => ?_) (by intros; rfl)) y
      rw [← h.div_pull (ru.regAt (h.nhds hx)) hx, f.div x hx]
    · rw [h.ccurl_put hk rd id]
      refine congrFun (h.put_unique (g := fun _ => 0) (fun x hx => ?_) (by intros; rfl)) y
      rw [← h.curl_unpull (rd.regAt (h.nhds hx)) hx, f.curl x hx, Matrix.mulVec_zero]
  refine g.bound (h.supp_put hk iu) (h.supp_put hk id) ?_ _
  intro y
  have a := MovingDomain.put_norm_le (Y := Y) (f := fun x => u x + d x) hc hb y
  rwa [MovingDomain.put_add] at a

end Cleave

end

/-- Piola pullback of velocity (argument already at label positions). -/
def helm (p : Placement) (v : PacketField) (z : Pt) :=
  (p.F z).adjugate *ᵥ v z

/-- Remainder label covector. -/
def boom (p : Placement) (k v : PacketField) (z : Pt) :=
  k z - (p.F z)ᵀ *ᵥ v z

/-- Ambient harmonic through the image of any section. -/
def Clear (s : Scene) (p : Placement) (w : Stream) (t : 𝓡) : Prop :=
  ∀ β, let U := cutAt s t β p.Y '' s.g.W
    RegularOn (MovingDomain.freeze w t) U ∧
    ∀ y ∈ U, cdiv univ (MovingDomain.freeze w t) y = 0 ∧ ccurl univ (MovingDomain.freeze w t) y = 0

lemma clear_zero : Clear s p 0 t :=
  fun _ => ⟨.const 0, fun _ _ => ⟨cdiv_const .., ccurl_const ..⟩⟩

lemma Float.exact [Params] (f : Float s p t) (v : PacketField) (k : PacketField)
    {x} (hx : x ∈ s.g.W) (θ) :
    boom p k v (t, x, θ) =
      (p.F (t, x, θ))ᵀ *ᵥ (density p k (t, x, θ) - v (t, x, θ)) := by
  rw [Matrix.mulVec_sub, ← f.redress k hx θ]
  rfl

section

variable [NearlyInternal.ColKernelTheory]

/-- Velocity (plus ambient harmonic velocity) yields a split on labels. -/
lemma Still.split [Params] (f : Still s p k t) {w} (hw : Clear s p w t) (β) :
    let v := selfVel s p k + pull p w
    Cleave s.g.W (cutAt s t β (helm p v)) (cutAt s t β (boom p k v)) := by
  intro v
  let m := slice s p k t β
  let u y := NearlyInternal.cLeray m y + MovingDomain.freeze w t y
  have h := f.chart β
  have c : Cleave (cutAt s t β p.Y '' s.g.W) u (fun y => m y - u y) := by
    have ru := f.projected β
    obtain ⟨r, b⟩ := hw β
    have rm := f.slice_regular β
    have left := (ru.mono (subset_univ _)).add r
    refine ⟨left, (rm.mono (subset_univ _)).sub left, fun y hy => ?_, fun y hy => ?_⟩
    · exact ((ru.regAt univ_mem).cdiv_add
        (r.regAt (h.opImage.isOpen.mem_nhds hy))).trans (by
          rw [NearlyInternal.cdiv_cLeray rm (f.bounded _), (b y hy).1, add_zero]; rfl)
    · have a := h.opImage.isOpen.mem_nhds hy
      refine ((rm.regAt univ_mem).ccurl_sub (left.regAt a)).trans ?_
      rw [(ru.regAt univ_mem).ccurl_add (r.regAt a),
        NearlyInternal.ccurl_cLeray rm (f.bounded _), (b y hy).2, add_zero, sub_self]
  have e x : cutAt s t β v x = u (cutAt s t β p.Y x) :=
    congrArg (· + _) (cutAt_selfVel _)
  refine (c.pull h).congr f.isOpen (fun x hx => ?_) (fun x hx => ?_)
  · dsimp only
    rw [← e, f.jac β x hx]
    rfl
  · dsimp only [m]
    rw [← e, f.jac β x hx, f.at_slice _ _ hx]
    exact f.exact _ _ hx _

lemma Still.split_self [Params] (f : Still s p k t) (β) :
    Cleave s.g.W (cutAt s t β (helm p (selfVel s p k)))
      (cutAt s t β (boom p k (selfVel s p k))) := by
  simpa only [show pull p 0 = 0 from rfl, add_zero] using f.split clear_zero β

end

/-! ## Probe oscillations in a prefix -/

variable {x : AsymptoticVector3} {θ : Relay.Ang}

lemma Full.cancel (f : Full s p t) (hx : x ∈ s.g.W) (θ v) :
    p.F (t, x, θ) *ᵥ helm p v (t, x, θ) = v (t, x, θ) :=
  mulVec_adj_cancel (f _ hx θ) _

/-- A compactly supported split at one offset. -/
lemma slice_bound [Params] [NearlyInternal.ColKernelTheory] (f : Float s p t) (full : Full s p t)
    (β) {a b : AsymptoticVector3 → AsymptoticVector3} (c : Cleave s.g.W a b)
    (off : ∀ x ∈ s.g.W \ s.active, a x = 0 ∧ b x = 0)
    {C} (hc : 0 ≤ C)
    (h : ∀ x ∈ s.active, let F := cutAt s t β p.F x
      ‖F *ᵥ a x + F⁻¹ᵀ *ᵥ b x‖ ≤ C)
    (hx : x ∈ s.g.W) :
    ‖(cutAt s t β p.F x) *ᵥ a x‖ ≤ C := by
  let F := cutAt s t β p.F
  let u x := F x *ᵥ a x
  let d x := (F x)⁻¹ᵀ *ᵥ b x
  have z x (hx : x ∈ s.g.W \ s.active) : u x = 0 ∧ d x = 0 := by
    obtain ⟨i, j⟩ := off x hx
    simp [u, d, i, j]
  have place : MovingDomain.Place s.g.W (cutAt s t β p.Y) :=
    ⟨f.chart β, fun x hx => by rw [f.jac β x hx]; exact full x hx _⟩
  refine Cleave.put_bound (u := u) (d := d) place ?_ f.inset
    ((f.cut_reg f.F β).mulVec c.left)
    ((f.cut_reg (f := fun z => (p.F z)⁻¹) f.reg_inv β).transpose.mulVec c.right)
    ?_ ?_ hc ?_ hx
  · refine c.congr f.isOpen ?_ ?_
    · intro x hx
      dsimp only [u, F]
      rw [f.jac _ _ hx, inv_mulVec (cutAt s t β p.F x) (f.unit hx _)]
    · intro x hx
      dsimp only [d, F]
      rw [f.jac _ _ hx, mulVec_invT (cutAt s t β p.F x) (f.unit hx _)]
  · exact fun x hx n => Classical.byContradiction fun j => n (z x ⟨hx, j⟩).1
  · exact fun x hx n => Classical.byContradiction fun j => n (z x ⟨hx, j⟩).2
  · intro x hx
    by_cases i : x ∈ s.active
    · exact h x i
    · obtain ⟨e, l⟩ := z x ⟨hx, i⟩
      rwa [e, l, add_zero, norm_zero]

/-- Probe increment. -/
def blink (v : PacketField) (ξ : 𝓡) (z : Pt) : AsymptoticVector3 :=
  Deck.cycle v z ξ - v z

lemma blink_add (u v : PacketField) (ξ : 𝓡) : blink (u + v) ξ = blink u ξ + blink v ξ :=
  funext fun _ => add_sub_add_comm _ _ _ _

lemma cut_blink {β : Relay.Ang} (v : PacketField) (ξ : 𝓡) :
    cutAt s t β (blink v ξ) = fun x => cutAt s t (β + ping ξ) v x - cutAt s t β v x := by
  funext x
  simp [blink, cutAt, address, Deck.cycle, ping, add_assoc]

lemma Line.blink {v : PacketField} (f : Line s v T) (ξ : 𝓡) : Line s (blink v ξ) T :=
  fun x hx θ => (f x hx (θ + ping ξ)).sub (f x hx θ)

variable [param : Params]

section

variable [Separated param]

/-- Target error for comparing placements. -/
abbrev spark := fee 880.5 / pool

lemma blink_helm (h : House s) (ht : t ∈ s.rough.span) (hx : x ∈ s.g.W) (θ) (ξ)
    (v : PacketField) (hv : ‖v (t, x, θ + ping ξ)‖ ≤ fee 880.4) :
    ‖s.actual.F (t, x, θ) *ᵥ blink (helm s.actual v) ξ (t, x, θ) -
      blink v ξ (t, x, θ)‖ ≤ spark := by
  let z := (t, x, θ + ping ξ)
  rw [blink, blink, Matrix.mulVec_sub,
    (h.full ht).cancel hx, sub_sub_sub_cancel_right]
  change ‖_ *ᵥ helm s.actual v z - v z‖ ≤ _

  rw [norm_sub_rev,
    ← show s.actual.F z *ᵥ helm s.actual v z = v z from (h.full ht).cancel hx _ v,
    ← Matrix.sub_mulVec, helm]
  trop [(h.wiggle t ht x hx θ ξ).2.1, h.rig.fcost ht hx (θ + ping ξ), hv]

lemma blink_boom (h : House s) (ht : t ∈ s.rough.span) (hx : x ∈ s.g.W) (θ) (ξ)
    (k v : PacketField) (hv : ‖v (t, x, θ + ping ξ)‖ ≤ fee 880.4) :
    ‖density s.actual (blink k ξ) (t, x, θ) -
      blink v ξ (t, x, θ) -
      (s.actual.F (t, x, θ))⁻¹ᵀ *ᵥ blink (boom s.actual k v) ξ (t, x, θ)‖ ≤ spark := by
  let z := (t, x, θ)
  let y := (t, x, θ + ping ξ)
  let F := s.actual.F z
  have e := invT_mulVec F ((h.rig.float ht).unit hx θ)
  change ‖F⁻¹ᵀ *ᵥ (k y - k z) - (v y - v z) -
    F⁻¹ᵀ *ᵥ ((k y - (s.actual.F y)ᵀ *ᵥ v y) - (k z - Fᵀ *ᵥ v z))‖ ≤ _
  rw [← e (v y - v z), ← Matrix.mulVec_sub, ← Matrix.mulVec_sub,
    Matrix.mulVec_sub Fᵀ]

  rw [sub_sub_sub_comm (k y), sub_sub_sub_cancel_right, sub_sub_sub_cancel_left,
    ← Matrix.sub_mulVec]
  trop [hv, h.rig.icost ht hx θ, (h.wiggle t ht x hx θ ξ).2.1]

/-- Off active labels the velocity has no angle dependence. -/
def BlankAt (s : Scene) (v : PacketField) (t : 𝓡) : Prop :=
  ∀ x ∈ s.g.W \ s.active, ∀ θ θ', v (t, x, θ) = v (t, x, θ')

/-- Control probe increment of self-velocity from the increment of
momentum, in density units. -/
lemma Still.osc [NearlyInternal.ColKernelTheory]
    (h : House s) (ht : t ∈ s.rough.span) (f : Still s s.actual k t)
    (off : BlankAt s (selfVel s s.actual k) t)
    (cheap : Holds s t (fee 880.4) (selfVel s s.actual k)) {ξ C}
    (hc : spark ≤ C)
    (g : Holds s t C (density s.actual (blink k ξ))) :
    Holds s t C (blink (selfVel s s.actual k) ξ) := by
  let v := selfVel s s.actual k
  let a := blink (helm s.actual v) ξ
  let b := blink (boom s.actual k v) ξ
  have c (β) : Cleave s.g.W (cutAt s t β a) (cutAt s t β b) := by
    unfold a b
    rw [cut_blink, cut_blink]
    exact (f.split_self _).sub (f.split_self _) f.isOpen

  -- Using 'off' to give the difference split support in active.
  have o x (hx : x ∈ s.g.W \ s.active) θ :
      a (t, x, θ) = 0 ∧ b (t, x, θ) = 0 := by
    simp [a, b, v, blink, Deck.cycle, helm, boom, f.onboard x hx,
      (h.blank t ht x hx _ θ).2, off x hx _ θ]
  have fwd x (hx : x ∈ s.active) θ :=
    blink_helm h ht (f.inner hx) θ ξ v (cheap _ hx _)
  -- Bound the sum of the two pieces after sending forward.
  have both x (hx : x ∈ s.active) θ :
      let F := s.actual.F (t, x, θ)
      ‖F *ᵥ a (t, x, θ) + F⁻¹ᵀ *ᵥ b (t, x, θ)‖ ≤ C := by
    have add (u v d e : AsymptoticVector3)
        (h : ‖u - v‖ ≤ C) (i : ‖d - v - e‖ ≤ C) (k : ‖d‖ ≤ C) :
        ‖u + e‖ ≤ C := by
      rw [show u + e = (u - v) + (d - (d - v - e)) by abel]
      trop [h, i, k]
    exact add _ _ _ _ ((fwd _ hx θ).trans hc)
      ((blink_boom h ht (f.inner hx) θ ξ k v (cheap _ hx _)).trans hc) (g _ hx θ)
  intro x hx θ
  -- Extract the bound on the solenoidal piece.
  have j := slice_bound f.toFloat (h.full ht) (θ - s.g.phase x) (c _)
    (fun y hy => o y hy _) (by trop [hc]) (fun y hy => both y hy _) (f.inner hx)
  simp only [cutAt, address, add_sub_cancel] at j
  trop [hc, j, fwd _ hx θ]

end

/-! ## Two prices on a label: absolute and probe -/

section

/-- Value and probe oscillation. -/
structure Duo (f : Relay.Ang → AsymptoticVector3) (C : ℝ) : Prop where
  cost θ : ‖f θ‖ ≤ C
  osc θ ξ : ‖f (θ + ping ξ) - f θ‖ ≤ C / pool

namespace Duo

variable {f g : Relay.Ang → AsymptoticVector3} {C D : ℝ}

lemma nonneg (a : Duo f C) : 0 ≤ C := (norm_nonneg _).trans (a.cost 0)

lemma mono (a : Duo f C) (le : C ≤ D) : Duo f D where
  cost θ := (a.cost θ).trans le
  osc θ ξ := (a.osc θ ξ).trans (by trop [le, a.nonneg])

lemma congr (a : Duo f C) (h : ∀ θ, g θ = f θ) : Duo g C :=
  (funext h).symm ▸ a

lemma small (hf : ∀ θ, ‖f θ‖ ≤ C / pool) : Duo f C := by
  have i : 1 ≤ pool := Real.one_le_sqrt.mpr (Real.one_le_exp (param.B_pos _).le)
  have z := (le_div_iff₀ (one_pos.trans_le i)).mp (hf 0)
  have c : 0 ≤ C := (mul_nonneg (norm_nonneg _) (by trop)).trans z
  exact ⟨fun θ => by trop [hf θ, i, c], fun θ ξ => by trop [hf (θ + ping ξ), hf θ, c]⟩

lemma zero (c : 0 ≤ C) : Duo (fun _ => 0) C :=
  small (fun _ => by trop [c])

lemma add (a : Duo f C) (b : Duo g C) : Duo (fun θ => f θ + g θ) C where
  cost θ := um_add (a.cost θ) (b.cost θ)
  osc θ ξ := by trop [a.osc θ ξ, b.osc θ ξ]

lemma sub (a : Duo f C) (b : Duo g C) : Duo (fun θ => f θ - g θ) C where
  cost θ := um_sub (a.cost θ) (b.cost θ)
  osc θ ξ := by trop [a.osc θ ξ, b.osc θ ξ]

lemma smul (a : Duo f C) {r : 𝓡} (hr : ‖r‖ ≤ 1) : Duo (fun θ => r • f θ) C where
  cost θ := um_smul_left hr (a.cost θ)
  osc θ ξ := by
    rw [← smul_sub]
    exact um_smul_left hr (a.osc θ ξ)

lemma integral {a b : 𝓡} {f : Relay.Ang → 𝓡 → AsymptoticVector3}
    (l : ‖b - a‖ ≤ 1) (n : ∀ θ, NearlyInternalOn (f θ) (uIcc a b))
    (h : ∀ t ∈ uIcc a b, Duo (fun θ => f θ t) C) :
    Duo (fun θ => intervalIntegral a b (f θ)) C := by
  constructor
  · exact fun θ => norm_intervalIntegral_le_short (n θ) l (fun t ht => (h t ht).cost θ)
  · exact fun θ ξ => ((n _).hasCI.sub (n _).hasCI).bound_short l (fun t ht => (h t ht).osc θ ξ)

lemma turned (a : Duo f C) (h : House s) (ht : t ∈ s.rough.span)
    (hx : x ∈ s.active) :
    Duo (fun θ => turn s.actual (t, x, θ) (f θ)) (fee 878 ^ 8 * C) := by
  have i : 1 ≤ fee 878 := Real.one_le_exp (param.B_pos _).le
  constructor
  · intro θ
    trop [h.rig.turn_le ht hx θ (f θ), a.cost θ, i, a.nonneg]
  · intro θ ξ
    have e := h.turn_diff ht hx θ ξ (f (θ + ping ξ))
    have g := h.rig.turn_le ht hx θ (f (θ + ping ξ) - f θ)
    rw [turn_sub] at g
    rw [← sub_add_sub_cancel _ (turn s.actual (t, x, θ) (f (θ + ping ξ)))]
    trop [e, g, a.cost (θ + ping ξ), a.osc θ ξ, i, a.nonneg]

lemma tail (a : Duo f C) (h : House s) (ht : t ∈ s.tail.span)
    (hx : x ∈ s.active) :
    Duo (fun θ => turn s.virtual (t, x, θ) (f θ)) (fee 878 ^ 8 * C) :=
  (a.turned h (h.tail_rough ht) hx).congr fun _ => h.turn_tail ht hx _ _

lemma avg (a : Duo f C) (n : NearlyInternalOn f univ) (θ) :
    let avg := intervalIntegral 0 1 (fun ξ => f (θ + ping ξ))
    ‖avg‖ ≤ C ∧ ‖f θ - avg‖ ≤ C / pool := by
  have m : NearlyInternalOn (fun ξ => f (θ + ping ξ)) (uIcc 0 1) :=
    n.after ((NearlyInternalOn.const θ).add (ping_regular.ni.mono (subset_univ _)))

  exact ⟨norm_intervalIntegral_le_unit m (fun _ _ => a.cost _),
    um_symm ((m.hasCI.sub (.const_unit (f θ))).bound_unit (fun ξ _ => a.osc θ ξ))⟩

end Duo

variable {C D : ℝ}

/-- Duo pricing with slack suffices for a deck price. -/
lemma costs_make (h : House s)
    (n : ∀ t ∈ s.g.span, ∀ x ∈ s.g.W, NearlyInternalOn (fun θ => k (t, x, θ)) univ)
    (a : ∀ t ∈ s.g.span, ∀ x ∈ s.g.W, Duo (fun θ => k (t, x, θ)) C)
    (d : fee 878 * C ≤ D) :
    s.g.Costs k D := by
  intro t ht x hx θ
  have i : 1 ≤ fee 878 := Real.one_le_exp (param.B_pos _).le
  have c := (a t ht x hx).nonneg
  obtain ⟨p, q⟩ := (a t ht x hx).avg (n t ht x hx) θ
  exact ⟨p.trans (by trop [c, d, i]), q.trans (by trop [c, d, (h.delta (t, x) ⟨ht, hx⟩).1])⟩

lemma costs_use (h : House s) (d : 0 ≤ D) (a : s.g.Costs k D)
    (ht : t ∈ s.g.span) (hx : x ∈ s.g.W) (θ) :
    ‖k (t, x, θ)‖ ≤ fee 901 * D := by
  obtain ⟨p, q⟩ := a t ht x hx θ
  have i : 1 ≤ fee 901 := Real.one_le_exp (param.B_pos _).le
  trop [p, q, i, d, (h.delta (t, x) ⟨ht, hx⟩).2]

end

/-! ## Probe price for rough launches -/

variable [Separated param]

lemma rest_blink {v : PacketField} (h : House s) (ht : t ∈ s.warm.span) (hx : x ∈ s.active)
    (f : Line s v s.warm.span)
    (bound : ∀ u ∈ s.warm.span, ∀ θ, ‖v (u, x, θ)‖ ≤ fee 880.4) (ξ)
    (err : ‖rest s s.actual 1 k v t x (θ + ping ξ) - rest s s.actual 1 k v t x θ‖ ≤ spark) :
    ‖rest s s.actual 1 (blink k ξ) (blink v ξ) t x θ‖ ≤ spark := by
  rw [rest_one, rest_one, sub_sub_sub_comm] at err
  rw [rest_one]
  change ‖(k (t, x, θ + ping ξ) - k (t, x, θ)) - _‖ ≤ _
  refine um_trans err ?_
  unfold reach
  have r := h.rig.mono h.warm_rough
  have a : s.enter ∈ s.warm.span := ⟨le_rfl, h.warm.long.le⟩
  have n := f.shaft_ni r a ht hx
  have l := (f.blink ξ).shaft_ni r a ht hx θ
  refine (((n _).hasCI.sub (n θ).hasCI).sub l.hasCI).bound_short
    (h.rough_short (h.warm_rough ht)) ?_
  intro u hu
  dsimp only [shaft, blink, Deck.cycle]
  rw [turn_sub, sub_sub_sub_cancel_right]
  have wu := uIcc_subset_Icc a ht hu
  refine (h.turn_diff (h.warm_rough wu) hx θ ξ _).trans ?_
  trop [bound u wu (θ + ping ξ)]

/-- Inputs for pricing increments on the prefix: standard stove
budget plus savings on the probe increments of wind and rest;
also angle-independence of self-velocity off the active labels. -/
structure Flare (s : Scene) (k w : PacketField) (z : ℝ) : Prop
    extends Stove s s.actual 1 k w z where
  range : z ≤ fee 880.4
  off : ∀ t ∈ s.warm.span, BlankAt s (selfVel s s.actual k) t
  gust : ∀ t ∈ s.warm.span, ∀ ξ, Holds s t spark (blink w ξ)
  jump : ∀ t ∈ s.warm.span, ∀ x ∈ s.active, ∀ θ ξ,
    let q := rest s s.actual 1 k (selfVel s s.actual k + w) t x
    ‖q (θ + ping ξ) - q θ‖ ≤ spark

namespace Flare

variable [NearlyInternal.ColKernelTheory] {w : PacketField} {z : ℝ}
variable (g : Flare s k w z) (h : House s)
include g h

/-- Run the prefix estimate again on a probe increment. -/
lemma oscillate (ξ) : Fever s s.actual 1 (blink k ξ)
    (blink (selfVel s s.actual k + w) ξ) (fee 880.6 / pool) where
  cozy := g.cozy
  cost := by trop []
  bounded := by
    obtain ⟨C, b⟩ := g.boat.bounds
    refine ⟨C, fun t ht x hx θ => ?_⟩
    rw [blink, Deck.cycle]
    trop [b t ht x hx (θ + ping ξ), b t ht x hx θ]
  discount := g.damping.bound
  ni _ ht _ hx := ((g.boat.line.add g.line).blink ξ).pour_ni g.boat.toRig soft ht hx
  error t ht x hx θ := (rest_blink h ht hx (g.boat.line.add g.line)
    (fun _ hu η => (g.total_bound h hu x hx η).trans g.range)
    ξ (g.jump t ht x hx θ ξ)).trans (by trop [])
  relay t ht C hc m := by
    have small : spark ≤ C := by trop [hc, h.rod_one ht, (h.depth t ht).1, (h.depth t ht).2]
    have l := (g.boat.still ht).osc h (h.warm_rough ht) (g.off t ht)
      (fun x _ θ => (g.self_bound h ht x θ).trans g.range) small m
    intro x hx θ
    rw [blink_add, Pi.add_apply]
    trop [small, l x hx θ, g.gust t ht ξ x hx θ]

lemma label_blink (ht : t ∈ s.warm.span) (ξ) :
    Holds s t (fee 880.7 / pool) (blink k ξ) :=
  fun x hx θ => ((g.oscillate h ξ).label h ht x hx θ).trans (by trop [])

lemma vel_blink (ht : t ∈ s.warm.span) (ξ) :
    Holds s t (fee 880.7 / pool) (blink (selfVel s s.actual k) ξ) := by
  intro x hx θ
  have j := (g.oscillate h ξ).vel h ht x hx θ
  rw [blink_add, Pi.add_apply] at j
  trop [j, g.gust t ht ξ x hx θ, h.rod_one ht]

end Flare

end PressureFeedback.ChamberPackets.Cargo

end

end OAI.MathematicalPhysics.NavierStokes
