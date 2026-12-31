module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Boat
public import OAI.Analysis.AsymptoticField.Tropical.Matrix
public import OAI.Analysis.AsymptoticField.CIWidth
public import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.NormEstimates.Absorption
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.InducedField

/-!
# The weighted warm-prefix estimate

Projecting a momentum produces a velocity; the velocity drives the
label-covector equation; sending forward gives momentum. On the early
interval (before prices blow up), this feedback loop **contracts**
in a weighted sup bound for sizes in the asymptotic field. Roughly:
the kernel of the response at time t to velocity at time u costs
`[810.9]² depth(u) / depth(t)²`, so weight the velocity by depth
to the power 1.3 (anything from 1 to 2 would give contraction).
See `Cozy.travel`. No iteration required; finite sup bound comes
from our inputs.

`Fever` and `Stove` are the abstract and concrete versions of the
estimate. The abstract one only needs a velocity satisfying a size
condition (`relay`); we'll also use it to get a better price on
increments (Glint.lean).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.AsymptoticField.MovingDomain

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Cargo

open Analysis.AsymptoticField Set Filter
open Relay hiding Ang probe
open scoped FastCol Matrix Matrix.Norms.Elementwise
open MovingDomain
open scoped DiffRules MatRules

variable [Scale]

/-! ## Probe average -/

section

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable [ModelVectorSpace E E₀]

/-- Average in the probe angle. -/
def mean (f : Pt → E) (z : Pt) : E :=
  intervalIntegral 0 1 (Deck.cycle f z)

variable {g : Deck} {b h : ℝ} {f : Pt → E} {z : Pt}

lemma mean_still {y} (hy : ∀ ξ, Deck.cycle f z ξ = y) : mean f z = y := by
  rw [mean, funext hy, intervalIntegral_const, sub_zero, one_smul]

omit [ModelVectorSpace E E₀] in
lemma cycle_ni (hf : RegularOn f (g.labels b)) (hz : z ∈ g.labels b) (T) :
    NearlyInternalOn (Deck.cycle f z) T :=
  ((cycle_regularOn hf T).holdLeft hz).ni

lemma mean_le (hf : RegularOn f (g.labels b)) (hz : z ∈ g.labels b) {A}
    (hy : ∀ ξ, ‖Deck.cycle f z ξ‖ ≤ A) : ‖mean f z‖ ≤ A :=
  norm_intervalIntegral_le_unit (cycle_ni hf hz (uIcc 0 1)) (fun _ _ => hy _)

lemma cycle_eq {X : Type} (f : Pt → X) z ξ : Deck.cycle f z ξ = f (z + (0, 0, ping ξ)) := by
  change f (_, _, _) = f (_ + 0, _ + 0, _)
  rw [add_zero, add_zero]

variable [Params]

lemma mean_symbol (hf : g.Symbol b h f) (o : IsOpen g.W) : g.Symbol b h (mean f) where
  reg := (cycle_regularOn hf.reg _).intervalIntegral_const_open
    (f := Deck.cycle f) (g.isOpen_labels o _)
  jet := by
    obtain ⟨C, j⟩ := hf.jet
    refine ⟨_, fun z hz => JetBound.ci (A := C) (f := Deck.cycle f) (cycle_regularOn hf.reg _)
      (g.isOpen_labels o _) hz (fun ξ _ => ?_)⟩
    simp only [cycle_eq]
    exact (j _ (g.add_angle_mem_labels hz _)).comp (f := fun u => u + (0, 0, ping ξ))
      ((PositiveOrderJetBound.refl _ Deck.zero_mem_cap).add_const _)
  periodic i z hz := by
    refine intervalIntegral_congr (fun ξ _ => ?_)
    rw [cycle_eq, cycle_eq, add_right_comm]
    exact hf.periodic i _ (g.add_angle_mem_labels hz _)
  quiet t ht x hx _ _ := intervalIntegral_congr fun _ _ => hf.quiet t ht x hx _ _

lemma mean_flat (hf : g.Symbol b h f) (hz : z ∈ g.labels b) (ξ) :
    Deck.cycle (mean f) z ξ = mean f z := by
  refine (intervalIntegral_congr ?_).trans
    (intervalIntegral_shift_period (cycle_ni hf.reg hz _) (cycle_per hf hz) ξ)
  intro t _
  change f (_, _, _) = f (_, _, _ + ping _)
  rw [ping_add, ← add_assoc]

end

/-! ## The muted rig -/

variable {s : Scene} {p : Placement} {T : Set 𝓡} {t : 𝓡} {k : PacketField}
variable {x : AsymptoticVector3} {θ : Relay.Ang}

section

variable [param : Params]

namespace House

lemma muted_flat (h : House s) (ht : t ∈ s.rough.span) (hx : x ∈ s.g.W) (θ ξ) :
    s.muted.Y (t, x, θ + ping ξ) = s.muted.Y (t, x, θ) ∧
    s.muted.F (t, x, θ + ping ξ) = s.muted.F (t, x, θ) ∧
    s.muted.η (x, θ + ping ξ) = s.muted.η (x, θ) := by
  obtain ⟨b, P⟩ := h.rig.play.exists
  have hz : (t, x, θ) ∈ s.showtime.labels b := ⟨s.rough.span_subset_sea b ht, hx, trivial⟩
  exact ⟨mean_flat P.Y hz ξ, mean_flat P.F hz ξ, mean_flat P.η hz ξ⟩

lemma wiggle (h : House s) (t) (ht : t ∈ s.rough.span) (x) (hx : x ∈ s.g.W) (θ ξ) :
    ‖s.actual.Y (t, x, θ + ping ξ) - s.actual.Y (t, x, θ)‖ ≤ ripple ∧
    ‖s.actual.F (t, x, θ + ping ξ) - s.actual.F (t, x, θ)‖ ≤ ripple ∧
    ‖s.actual.η (x, θ + ping ξ) - s.actual.η (x, θ)‖ ≤ ripple := by
  obtain ⟨a, b, c⟩ := h.muted_close ht hx θ
  have f := h.muted_close ht hx (θ + ping ξ)
  obtain ⟨l, m, n⟩ := h.muted_flat ht hx θ ξ
  rw [l, m, n] at f
  exact ⟨um_trans (um_symm f.1) a, um_trans (um_symm f.2.1) b, um_trans (um_symm f.2.2) c⟩

lemma muted_cost (h : House s) (ht : t ∈ s.rough.span) (hx : x ∈ s.g.W) (θ) :
    ‖s.muted.F (t, x, θ)‖ ≤ fee 878 ∧ ‖s.muted.η (x, θ)‖ ≤ fee 878 := by
  obtain ⟨b, P⟩ := h.rig.play.exists
  have hz : (t, x, θ) ∈ s.showtime.labels b := ⟨s.rough.span_subset_sea b ht, hx, trivial⟩
  exact ⟨mean_le P.F.reg hz (fun _ => h.rig.fcost ht hx _),
    mean_le P.η.reg hz (fun _ => h.rig.ecost ht hx _)⟩

lemma muted_det (h : House s) (ht : t ∈ s.rough.span) (hx : x ∈ s.g.W) (θ) :
    ‖(s.muted.F (t, x, θ)).det - 1‖ ≤ fee 878 ^ 2 * ripple := by
  rw [← h.full ht x hx θ]
  trop [(h.muted_cost ht hx θ).1, h.rig.fcost ht hx θ, (h.muted_close ht hx θ).2.1]

variable [Separated param]

private lemma muted_det_sea (h : House s) :
    ∀ᶠ b in atTop, ∀ z ∈ s.showtime.labels b, ‖(s.muted.F z).det - 1‖ < 1 := by
  obtain ⟨b, P⟩ := h.rig.play.exists
  have mild : Mild s.muted.F (s.showtime.labels b) :=
    symbol_mild (mean_symbol P.F h.isOpen)
  filter_upwards [Shaded.eventually_of_mild h.rough.long h.rough.space
    (mild.det.sub (.const 1))] with d H
  rintro ⟨t, x, θ⟩ ⟨ht, hx⟩
  exact (H.bound hx (fun u hu => h.muted_det hu hx.1 θ) t ht).trans_lt (by trop [])

/-- The averaged settings on the actual rough season work as a
placement. This one has no probe oscillation; of course it need
not be unimodular, but we have *near*-unimodularity. -/
theorem rigMute (h : House s) : Rig s s.muted s.rough := by
  refine ⟨h.toStagecraft, ?_⟩
  filter_upwards [h.rig.play, h.rig.Y.shaded h.rough, h.muted_det_sea, h.muted_jac]
    with b P S D eq
  have o := h.isOpen
  have m : (s.on s.rough).Symbol b b s.muted.Y := mean_symbol P.Y o
  refine ⟨m, mean_symbol P.F o, mean_symbol P.η o, ?_, eq, D, ?_,
    fun _ ht _ hx => h.muted_cost ht hx⟩
  · exact fun x hx θ => mean_still (f := fun z => s.actual.η z.2)
      (z := (0, x, θ)) (fun _ => P.supported x hx _)

  intro β t ht
  -- The map for the averaged placement is injective: it agrees
  -- with the original outside, and has determinant near one.
  have c := (Play.float (w := s.rough) P h.toStagecraft ht).chart β
  refine (c.modify h.inset
    (h.cut_reg (m.reg.holdLeft ht) β) ?_ ?_).1.inj
  · intro x hx
    let θ := s.g.phase x + β
    refine mean_still (f := s.actual.Y) (z := (t, x, θ)) (fun ξ => ?_)
    exact S.eq (x := (x, θ + ping ξ)) (x' := (x, θ)) ⟨hx.1, trivial⟩ ⟨hx.1, trivial⟩
      (fun u hu => (h.blank u hu x hx _ θ).1) t ht
  · intro x hx
    rw [show jacobianWithin univ (cutAt s t β s.muted.Y) x = _ from eq β t ht x hx]
    have close := D (t, x, s.g.phase x + β) ⟨ht, hx, trivial⟩
    exact norm_pos_iff.mp (one_pos.trans_eq (um_eq_one close).symm)

end House

/-! ## Weighted prefix estimate -/

/-- Possible damping inside the covector equation: D(x,t,u) for u≤t. -/
abbrev Damping := AsymptoticVector3 → 𝓡 → 𝓡 → 𝓡

/-- The instantaneous drive by a velocity. Here and throughout,
the input is already pulled back. -/
def turn (p : Placement) (z : Pt) (v : AsymptoticVector3) : AsymptoticVector3 :=
  crossProduct ((p.F z)⁻¹ *ᵥ v) (p.η z.2)

/-- Kernel integrand on the right of the covector equation. -/
def pour (p : Placement) (D : Damping) (v : PacketField)
    (t : 𝓡) (x : AsymptoticVector3) (θ : Relay.Ang)
    (u : 𝓡) : AsymptoticVector3 :=
  D x t u • turn p (u, x, θ) (v (u, x, θ))

/-- Prefix residual in the label covector equation. -/
def rest (s : Scene) (p : Placement) (D : Damping) (k v : PacketField) (t : 𝓡) (x : AsymptoticVector3)
    (θ : Relay.Ang) : AsymptoticVector3 :=
  k (t, x, θ) - intervalIntegral s.enter t (pour p D v t x θ)

/-- A budget on the active labels. -/
def Holds (s : Scene) (t : 𝓡) (C : ℝ) (f : PacketField) : Prop :=
  ∀ x ∈ s.active, ∀ θ, ‖f (t, x, θ)‖ ≤ C

/-- Weight on the prefix. -/
abbrev rod (s : Scene) (t : 𝓡) := s.depth t ^ (1.3 : ℝ)

/-- Covector errors will cost at most this factor in the weighted norm. -/
abbrev wax := fee 879

/-- Ordinary thermal cost of the placement. -/
def Cozy (s : Scene) (p : Placement) : Prop := p = s.actual ∨ p = s.muted

namespace Cozy

variable [Separated param]

lemma rig (c : Cozy s p) (h : House s) : Rig s p s.rough := by
  rcases c with rfl | rfl
  · exact h.rig
  exact h.rigMute

lemma omega (c : Cozy s p) (h : House s) (ht : t ∈ s.warm.span) (hx : x ∈ s.active) (θ) :
    ‖p.F (t, x, θ) *ᵥ p.η (x, θ)‖ ≤ fee 810.9 / s.depth t := by
  have a := h.vorticity _ ht _ hx θ
  rcases c with rfl | rfl
  · exact a
  have tx := h.warm_rough ht
  have i := h.inner hx
  have d := MatRules.mulVec_sub (s.muted.F (t, x, θ)) (s.actual.F (t, x, θ))
    (s.muted.η (x, θ)) (s.actual.η (x, θ))
  obtain ⟨l, u⟩ := h.depth t ht
  obtain ⟨_, f, e⟩ := h.muted_close tx i θ
  trop [a, d, f, e, l, u, h.rig.ecost tx i θ, h.rigMute.fcost tx i θ]

end Cozy

lemma Rig.icost {w} (r : Rig s p w) (ht : t ∈ w.span) (hx : x ∈ s.g.W) (θ) :
    ‖(p.F (t, x, θ))⁻¹‖ ≤ fee 878 ^ 2 := by
  trop [r.fcost ht hx θ, (r.float ht).det _ hx θ]

lemma Rig.idiff {w q} (r : Rig s p w) (j : Rig s q w) (ht : t ∈ w.span)
    (hx : x ∈ s.g.W) (θ θ') :
    ‖(p.F (t, x, θ))⁻¹ - (q.F (t, x, θ'))⁻¹‖ ≤
      fee 878 ^ 4 * ‖p.F (t, x, θ) - q.F (t, x, θ')‖ := by
  refine (MatRules.inv_sub _ _ ((r.float ht).unit hx θ) ((j.float ht).unit hx θ')).trans ?_
  trop [r.icost ht hx θ, j.icost ht hx θ']

omit param in
lemma warm_sub {u} (ht : t ∈ s.warm.span) (hu : u ∈ Icc s.enter t) :
    u ∈ s.warm.span :=
  ⟨hu.1, hu.2.trans ht.2⟩

variable [Separated param]

lemma Cozy.ratio (c : Cozy s p) (h : House s)
    (ht : t ∈ s.warm.span) {u} (hu : u ∈ Icc s.enter t) (hx : x ∈ s.active) (θ) :
    ‖p.F (u, x, θ) * (p.F (t, x, θ))⁻¹‖ ≤ fee 810.9 * (s.depth u / s.depth t) ^ 2 := by
  have a := h.ratio _ ht _ hu _ hx θ
  rcases c with rfl | rfl
  · exact a
  have tx := h.warm_rough ht
  have uw := warm_sub ht hu
  have ux := h.warm_rough uw
  have i := h.inner hx

  have d := MatRules.mul_sub (s.muted.F (u, x, θ)) (s.actual.F (u, x, θ))
    (s.muted.F (t, x, θ))⁻¹ (s.actual.F (t, x, θ))⁻¹
  obtain ⟨lt, ut⟩ := h.depth t ht
  obtain ⟨lu, _⟩ := h.depth u uw
  trop [a, d, lt, ut, lu, (h.muted_close ux i θ).2.1, (h.muted_close tx i θ).2.1,
    h.rigMute.idiff h.rig tx i θ θ, h.rigMute.fcost ux i θ, h.rig.icost tx i θ]

abbrev cooling := fee 810.9 ^ 2 / fee 811

/-- The gain: response of density at time t to velocity at time u,
small between weighted norms. Use the modification of the placement
bounds from `Comfort` (above) and the scalar triple product identity. -/
lemma Cozy.travel (c : Cozy s p) (h : House s)
    (ht : t ∈ s.warm.span) {u} (hu : u ∈ Icc s.enter t) (hx : x ∈ s.active) (θ v) :
    ‖(p.F (t, x, θ))⁻¹ᵀ *ᵥ turn p (u, x, θ) v‖ ≤ cooling * rod s u * ‖v‖ / rod s t := by
  have w := warm_sub ht hu
  have f := (c.rig h).float (h.warm_rough w)
  have i := h.inner hx
  have eq := transpose_cross_pair (p.F (u, x, θ)) ((p.F (u, x, θ))⁻¹ *ᵥ v) (p.η (x, θ))
  rw [mulVec_inv _ (f.unit i θ)] at eq
  rw [turn, ← one_mul ‖_‖, ← f.det x i θ, ← norm_smul,
    ← Matrix.mulVec_smul, ← eq, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
  trop [c.ratio h ht hu hx θ, c.omega h w hx θ, (h.depth t ht).1, (h.depth u w).1]

/-- Input conditions for prefix control. `z` covers depth-weighted
emission. Residuals (including initial) are in covector units.
The velocity `v` may include a front wind; `relay` says it can
be bounded in terms of the density. -/
structure Fever (s : Scene) (p : Placement) (D : Damping) (k v : PacketField) (z : ℝ) : Prop where
  cozy : Cozy s p
  cost : 0 ≤ z
  bounded : ∃ C, ∀ t ∈ s.warm.span, Holds s t C k
  discount : ∀ t ∈ s.warm.span, ∀ x ∈ s.active, ∀ u ∈ Icc s.enter t, ‖D x t u‖ ≤ 1
  ni : ∀ t ∈ s.warm.span, ∀ x ∈ s.active, ∀ θ,
    NearlyInternalOn (pour p D v t x θ) (Icc s.enter t)
  error : ∀ t ∈ s.warm.span, ∀ x ∈ s.active, ∀ θ, ‖rest s p D k v t x θ‖ ≤ z / wax
  relay : ∀ t ∈ s.warm.span, ∀ C, z / rod s t ≤ C →
    Holds s t C (density p k) → Holds s t C v

omit [Separated param] in
lemma House.rod_one (h : House s) (ht : t ∈ s.warm.span) : 1 ≤ rod s t :=
  Real.one_le_rpow ((Real.one_le_exp (param.B_pos _).le).trans (h.depth _ ht).1) (by norm_num)

omit [Separated param] in
lemma House.rough_short (h : House s) (ht : t ∈ s.rough.span) : ‖t - s.enter‖ ≤ 1 :=
  (col_step (Icc_subset_uIcc ht)).trans h.short

variable {D : Damping} {v : PacketField} {z : ℝ}

namespace Fever

variable (f : Fever s p D k v z) (h : House s)

include f h

/-- Bound the integral response in the weighted norm. We can just take
supremum and pay length (≤1); any damping only helps. -/
lemma flow {C} (hc : 0 ≤ C)
    (hv : ∀ t ∈ s.warm.span, Holds s t (C / rod s t) v)
    (ht : t ∈ s.warm.span) (hx : x ∈ s.active) (θ) :
    ‖(p.F (t, x, θ))⁻¹ᵀ *ᵥ intervalIntegral s.enter t
      (pour p D v t x θ)‖ ≤ cooling * C / rod s t := by
  have e := uIcc_of_le ht.1
  have n : NearlyInternalOn (pour p D v t x θ) (uIcc s.enter t) := e.symm ▸ f.ni t ht x hx θ
  refine (n.hasCI.const_mulVec _).bound_short (h.rough_short (h.warm_rough ht)) ?_
  rw [e]
  intro u hu
  rw [pour, Matrix.mulVec_smul]
  have w := warm_sub ht hu
  trop [hc, hv u w x hx θ, f.cozy.travel h ht hu hx θ (v (u, x, θ)),
    f.discount t ht x hx u hu, h.rod_one ht, h.rod_one w]

/-- Density costs ≤ z in weighted sup: close the estimate for the
supremum using the gain. -/
lemma density_hold : ∀ t ∈ s.warm.span, Holds s t (z / rod s t) (density p k) := by
  have test : AbsorptionTest fun q =>
      ∀ t ∈ s.warm.span, Holds s t (q / rod s t) (density p k) := by
    simp only [div_eq_mul_inv]
    exact .all fun _ => .all fun ht =>
      .all fun _ => .all fun _ => .all fun _ =>
        (AbsorptionTest.bound _).scaleRight (inv_nonneg.mpr (zero_le_one.trans (h.rod_one ht)))
  have r := f.cozy.rig h
  refine test.absorb_max f.cost (show cooling < 1 by trop) ?_ ?_
  · obtain ⟨K, H⟩ := f.bounded
    refine ⟨wax * K, fun t ht x hx θ => ?_⟩
    rw [density]
    obtain ⟨l, u⟩ := h.depth _ ht
    trop [l, u, H t ht x hx θ, r.icost (h.warm_rough ht) (r.inner hx) θ]
  · intro q zq bound t ht x hx θ
    have q0 := f.cost.trans zq.le
    have bv t ht := f.relay t ht _ (div_le_div_of_nonneg_right zq.le
      (zero_le_one.trans (h.rod_one ht))) (bound t ht)
    rw [density, show k (t, x, θ) = rest s p D k v t x θ +
      intervalIntegral s.enter t (pour p D v t x θ) from (sub_add_cancel ..).symm, Matrix.mulVec_add]
    obtain ⟨l, u⟩ := h.depth _ ht
    trop [f.cost, q0, l, u, r.icost (h.warm_rough ht) (r.inner hx) θ,
      f.flow h q0 bv ht hx θ, f.error t ht x hx θ]

lemma vel (ht : t ∈ s.warm.span) : Holds s t (z / rod s t) v :=
  f.relay _ ht _ le_rfl (f.density_hold h t ht)

end Fever

omit [Separated param] in
lemma Float.redress (f : Float s p t) (k) (hx : x ∈ s.g.W) (θ) :
    k (t, x, θ) = (p.F (t, x, θ))ᵀ *ᵥ density p k (t, x, θ) := by
  rw [density, mulVec_invT _ (f.unit hx θ)]

lemma Fever.label (f : Fever s p D k v z) (h : House s)
    (ht : t ∈ s.warm.span) : Holds s t (fee 878 * z) k := by
  intro x hx θ
  have r := f.cozy.rig h
  have w := h.warm_rough ht
  have i := h.inner hx
  rw [(r.float w).redress k i θ]
  trop [f.cost, f.density_hold h t ht x hx θ, r.fcost w i θ, h.rod_one ht]

end

/-! ## The prefix estimate with projected velocity -/

variable {w : Watch} {u v : PacketField}

section

/-- Time-regular on active labels. -/
def Line (s : Scene) (v : PacketField) (T : Set 𝓡) : Prop :=
  ∀ x ∈ s.active, ∀ θ, NearlyInternalOn (fun t => v (t, x, θ)) T

lemma Line.mono {T'} (j : Line s v T) (i : T' ⊆ T) : Line s v T' :=
  fun _ hx _ => (j _ hx _).mono i

lemma Line.add (j : Line s v T) (l : Line s u T) : Line s (v + u) T :=
  fun _ hx _ => (j _ hx _).add (l _ hx _)

lemma Line.zero : Line s 0 T := fun _ _ _ => .const _

/-- Damping bound across a time triangle. -/
structure Mellow (s : Scene) (D : Damping) (w : Watch) : Prop where
  ni : ∀ t ∈ w.span, ∀ x ∈ s.active, NearlyInternalOn (D x t) (Icc w.start t)
  bound : ∀ t ∈ w.span, ∀ x ∈ s.active, ∀ u ∈ Icc w.start t, ‖D x t u‖ ≤ 1

lemma soft : Mellow s 1 w :=
  ⟨fun _ _ _ _ => .const 1, fun _ _ _ _ _ _ => norm_one.le⟩

variable [param : Params] {D : Damping}

lemma Line.turn_ni (l : Line s v w.span) (r : Rig s p w) (hx : x ∈ s.active) (θ) :
    NearlyInternalOn (fun u => turn p (u, x, θ) (v (u, x, θ))) w.span :=
  let ⟨_, g⟩ := r.play.exists
  (((g.inverse.reg.holdRight (y := (x, θ)) ⟨r.inner hx, trivial⟩).ni.mono
    (w.span_subset_sea _)).mulVec (l x hx θ)).cross (.const (p.η (x, θ)))

lemma Line.pour_ni (l : Line s v w.span) (r : Rig s p w) (d : Mellow s D w)
    (ht : t ∈ w.span) (hx : x ∈ s.active) (θ) :
    NearlyInternalOn (pour p D v t x θ) (Icc w.start t) :=
  (d.ni t ht x hx).smul ((l.turn_ni r hx θ).mono (Icc_subset_Icc le_rfl ht.2))

lemma Boat.bounds (g : Boat s p w k) : ∃ C, ∀ t ∈ w.span, Holds s t C k :=
  let ⟨_, h⟩ := g.wallet.bound
  ⟨_, fun _ ht _ hx _ => h _ ⟨ht, g.inner hx, trivial⟩⟩

lemma Boat.line [NearlyInternal.ColKernelTheory] (g : Boat s p w k) :
    Line s (selfVel s p k) w.span :=
  fun _ hx _ => (g.vel_reg.holdRight ⟨g.inner hx, trivial⟩).ni

/-- Data paying for a prefix estimate. The incident `w` is
already on the outside of the packet (the pullback). -/
structure Stove (s : Scene) (p : Placement) (D : Damping) (k w : PacketField) (z : ℝ) : Prop where
  cozy : Cozy s p
  boat : Boat s p s.warm k
  cost : 0 ≤ z
  damping : Mellow s D s.warm
  line : Line s w s.warm.span
  wind : ∀ t ∈ s.warm.span, Holds s t (z / rod s t) w
  error : ∀ t ∈ s.warm.span, ∀ x ∈ s.active, ∀ θ,
    ‖rest s p D k (selfVel s p k + w) t x θ‖ ≤ z / wax

namespace Stove

variable [NearlyInternal.ColKernelTheory] {z : ℝ}
variable (g : Stove s p D k v z)
include g

lemma fever (h : House s) : Fever s p D k (selfVel s p k + v) z where
  cozy := g.cozy
  cost := g.cost
  bounded := g.boat.bounds
  discount := g.damping.bound
  ni _ ht _ hx := (g.boat.line.add g.line).pour_ni g.boat.toRig g.damping ht hx
  error := g.error
  relay t ht C hc f x hx θ := by
    rw [Pi.add_apply]
    refine um_add ?_ ((g.wind t ht x hx θ).trans hc)
    exact (g.boat.still ht).emit_le (by trop [hc, g.cost, h.rod_one ht]) f _ _

variable [Separated param] (h : House s)
include h

lemma label (ht : t ∈ s.warm.span) : Holds s t (fee 878 * z) k :=
  (g.fever h).label h ht

lemma emit_bound (ht : t ∈ s.warm.span) (β y) :
    ‖emit (mass s p k β) (t, y)‖ ≤ z / rod s t :=
  (g.boat.still ht).emit_le (by trop [g.cost, h.rod_one ht]) ((g.fever h).density_hold h t ht) β y

lemma self_bound (ht : t ∈ s.warm.span) (x θ) :
    ‖selfVel s p k (t, x, θ)‖ ≤ z :=
  (g.emit_bound h ht _ _).trans (div_le_self g.cost (h.rod_one ht))

lemma total_bound (ht : t ∈ s.warm.span) : Holds s t z (selfVel s p k + v) :=
  fun x hx θ => ((g.fever h).vel h ht x hx θ).trans (div_le_self g.cost (h.rod_one ht))

end Stove

end

/-! ## The undiscounted primitive on a label -/

abbrev shaft (p : Placement) (v : PacketField) (x : AsymptoticVector3) (θ : Relay.Ang) (u : 𝓡) :=
  turn p (u, x, θ) (v (u, x, θ))

/-- Undamped momentum-covector increment as dictated by velocity. -/
def reach (p : Placement) (v : PacketField) (a b : 𝓡) (x : AsymptoticVector3) (θ : Relay.Ang) :=
  intervalIntegral a b (shaft p v x θ)

lemma rest_one : rest s p 1 k v t x θ = k (t, x, θ) - reach p v s.enter t x θ := by
  unfold rest reach
  have e : pour p 1 v t x θ = shaft p v x θ :=
    funext fun _ => one_smul _ _
  rw [e]

lemma turn_sub (p : Placement) z (u v) : turn p z (u - v) = turn p z u - turn p z v := by
  unfold turn
  rw [Matrix.mulVec_sub, map_sub, LinearMap.sub_apply]

lemma turn_zero (p : Placement) z : turn p z 0 = 0 := by
  simp [turn]

variable [param : Params] {a b : 𝓡}

lemma Line.shaft_ni (f : Line s v w.span) (r : Rig s p w)
    (ha : a ∈ w.span) (hb : b ∈ w.span) (hx : x ∈ s.active) (θ) :
    NearlyInternalOn (shaft p v x θ) (uIcc a b) :=
  (f.turn_ni r hx θ).mono (uIcc_subset_Icc ha hb)

lemma Line.join (f : Line s v w.span) (r : Rig s p w)
    (ha : a ∈ w.span) (ht : t ∈ w.span) (hb : b ∈ w.span) (hx : x ∈ s.active) (θ) :
    reach p v a b x θ = reach p v a t x θ + reach p v t b x θ :=
  (intervalIntegral_add_adjacent (f.shaft_ni r ha ht hx θ) (f.shaft_ni r ht hb hx θ)).symm

lemma reach_sub (f : Line s u w.span) (g : Line s v w.span) (r : Rig s p w)
    (ha : a ∈ w.span) (hb : b ∈ w.span) (hx : x ∈ s.active)
    (e : ∀ t ∈ uIcc a b, k (t, x, θ) = u (t, x, θ) - v (t, x, θ)) :
    reach p k a b x θ = reach p u a b x θ - reach p v a b x θ := by
  refine (intervalIntegral_congr ?_).trans
    (intervalIntegral_sub (f.shaft_ni r ha hb hx θ) (g.shaft_ni r ha hb hx θ))
  intro t ht
  rw [shaft, e t ht, turn_sub]

lemma Rig.turn_le (r : Rig s p w) (ht : t ∈ w.span) (hx : x ∈ s.active) (θ v) :
    ‖turn p (t, x, θ) v‖ ≤ fee 878 ^ 3 * ‖v‖ := by
  rw [turn]
  trop [r.icost ht (r.inner hx) θ, r.ecost ht (r.inner hx) θ]

lemma House.turn_diff (h : House s) (ht : t ∈ s.rough.span)
    (hx : x ∈ s.active) (θ ξ v) :
    ‖turn s.actual (t, x, θ + ping ξ) v - turn s.actual (t, x, θ) v‖ ≤
      fee 878 ^ 8 / pool * ‖v‖ := by
  have i := h.inner hx
  obtain ⟨_, f, e⟩ := h.wiggle t ht x i θ ξ
  unfold turn
  have b : 1 ≤ fee 878 := Real.one_le_exp (param.B_pos _).le
  trop [b, f, e, h.rig.idiff h.rig ht i (θ + ping ξ) θ,
    h.rig.icost ht i (θ + ping ξ), h.rig.ecost ht i θ]

lemma House.turn_tail (h : House s) (ht : t ∈ s.tail.span)
    (hx : x ∈ s.active) (θ v) :
    turn s.virtual (t, x, θ) v = turn s.actual (t, x, θ) v := by
  unfold turn; rw [h.agreeF ht hx]; rfl

end PressureFeedback.ChamberPackets.Cargo

end

end OAI.MathematicalPhysics.NavierStokes
