module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Loom.MeridiansInConstruction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FreeFlightSignal.FourierResponseAndAssembly

/-!
# Completing the neck program

1. Pass from neck geometry to a needle at every time,
   allowing for a shift of labels.
2. Edit the terminal needle to guarantee a ripple for the
   moment tests in the quiet interval, in **physical** coordinates
   of radius and height. We do this in arclength, then pull the edit
   back to label space and push to area coordinates. The editable
   arc from the neck geometry is crucial to the estimates.
3. Realize this edited final state at the end of the same neck program,
   applying also the label shift to make the neck center label zero.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.MovingLoop.Loom

open Analysis.AsymptoticField Set Filter Meridian
open scoped FastCol Topology

variable [Scale]

local notation "Jet" => StandardScale.VJet VScale.poly

attribute [local instance 100000] instModelProd

open Neck
open Long (run)

lemma belt_lip {x y : Plane} (hx : Limited x) (hy : Limited y) :
    cmag (Chord.belt x - Chord.belt y) ≼ₐ cmag (x - y) := by
  rw [cmag_prod (x - y), Prod.fst_sub, Prod.snd_sub]
  simp [Chord.belt, ← sub_div, sq_sub_sq]
  ptrop [hx, hy]

lemma belt_deriv {F : Slice} (hf : Regular F) (x) :
    deriv (Chord.belt ∘ F) x = ((F x).1 * (deriv F x).1, (deriv F x).2) := by
  simp only [deriv_as_dirDerivWithin]
  exact ((Chord.cd_belt _ _).comp ((hf.atPoint (x := x)).cdat 1)).eqn

/-! ## Neck geometry to needle -/

namespace Tube

variable {b} {p : Avg.Program b} {r} {y : Loop} (h : Geometry p r y) {t : 𝓡} (ht : t ∈ run) (s : 𝓡)
include h

local notation "F" => wrap y s t
local notation "w(" x ")" => y (t, (x) + s)
local notation "a(" x ")" => (w(x)).1

lemma reel (s) : Reel p (wrap y s) := by
  apply Loom.reel (h.reg.mono (fun _ k => ⟨k.1.1, trivial⟩)) (fun _ ht => h.pos ht)
  intro t ht x
  exact cd_run h.reg ht (h.motion ht x)

include ht

lemma reg : Regular F := (reel h s).slice ht

lemma belt (x) : Chord.belt (F x) = w(x) := belt_half (h.pos ht _)
lemma radius (x) : 0 < (F x).1 := half_pos (h.pos ht _)
lemma area (x) : (F x).1 ^ 2 = 2 * a(x) := sq_half (h.pos ht _)

lemma small (x) : (F x).1 ≼ₚ 1 := by ptrop [area h ht s x, h.limited ht (x + s)]

lemma ds (x) : Ds y t (x + s) = ((F x).1 * (deriv F x).1, (deriv F x).2) := by
  have d := belt_deriv (reg h ht s) x
  simp only [Function.comp_def, belt h ht] at d
  exact (deriv_comp_add_const (fun x => y (t, x)) s x).symm.trans d

lemma lower (x) : 1 ≼ₚ a(x) * speed F x := by
  have e := h.stretch ht (x + s)
  rw [ds h ht] at e
  unfold speed
  ptrop [e, small h ht s x]

omit h ht in
lemma map_shift (x A) : PositiveOrderJetBound (width A) (fun x => x + s) x (width A) :=
  (PositiveOrderJetBound.id (show 0 ≼ₚ A by ctrop) (Subset.refl _)).add_const _

lemma jet_r (x) : Jet (width a(x)) (fun z => (F z).1) x (F x).1 := by
  have a := (h.jet_a ht (x + s)).comp (f := fun x => x + s) (x := x) (map_shift s x _)
  exact ((VJet.const (A := 2) (y := (2 : 𝓡))
    (v := .poly) (by rw [cmag_real]; ctrop)).mul a).csqrt
    (mul_pos (by norm_num) (h.pos ht _)) (by ctrop)

lemma jet (x) : Jet (width a(x)) F x 1 :=
  ((jet_r h ht s x).mono (small h ht s x)).prod
    ((h.jet_z ht (x + s)).comp (f := fun x => x + s) (x := x) (map_shift s x _))

lemma upper (x) : a(x) * speed F x ≼ₚ 1 := by
  have d := ((jet h ht s x).cd (show a(x) ∈ width a(x) from VScale.poly.refl _)).eval
  rw [dirDerivWithin_as_smul_deriv] at d
  unfold speed
  ptrop [d]

lemma subset (x) : band F x ⊆ width a(x) := fun d (hd : d * speed F x ≼ₚ 1) =>
  show d ≼ₚ _ by ctrop [hd, lower h ht s x]

lemma still : Static F where
  reg := reg h ht s
  period := fun x => by
    unfold wrap
    rw [add_right_comm]
    exact congrArg half (h.period ht.1 _)
  ball x := ball_half (h.bound ht _)
  radius := radius h ht s
  wide x := by ptrop [lower h ht s x, h.limited ht (x + s)]
  jet x := (jet h ht s x).mono_set (subset h ht s x)
  jet_r x := (jet_r h ht s x).mono_set (subset h ht s x)

lemma up (x) (l : (F x).1 ≺ₚ 1) : 0 < (unit F x).2 := by
  have e := h.upward ht (s := x + s) (by ctrop [l, area h ht s x])
  rw [ds h ht] at e
  exact mul_pos (inv_pos.mpr ((still h ht s).pos x)) e

lemma iso {x z} (d : ‖F x - F z‖ < 1) :
    ∃ k ∈ cInt, ‖x - z - k‖ < ‖speed F x‖⁻¹ := by
  have hf := still h ht s
  have b := belt_lip (hf.limited x) (hf.limited z)
  simp only [belt h ht] at b
  have n := norm_cmag (F x - F z)
  obtain ⟨k, hk, g⟩ := h.gap ht (s := x + s) (u := z + s) (by ctrop (mode := fine) [d, n, b])
  rw [add_sub_add_right_eq_sub] at g
  exact ⟨k, hk, by ctrop (mode := fine) [d, n, b, g, upper h ht s x, hf.pos x]⟩

lemma needle : Needle t F where
  toStatic := still h ht s
  lower x := by ctrop [area h ht s x, h.lower ht (x + s)]
  area_hi x := by ctrop [area h ht s x, upper h ht s x]
  area_lo x := by ctrop [area h ht s x, lower h ht s x]
  upward := up h ht s _
  isolated := iso h ht s

omit ht in
lemma spread : Spreads (wrap y s) := fun _ _ ht hu l x => by
  ctrop [h.later ht hu l (x + s), upper h ht s x, lower h hu s x]

end Tube

/-! ## Pulling back through the original needle's metric -/

namespace Static

variable {f : Slice} (h : Static f)

lemma meter_zero (f : Slice) : meter f 0 = 0 := intervalIntegral_same ..

include h

lemma stretch : ScalarLine.Road (meter f) (speed f) :=
  ScalarLine.road_prim h.regular_s h.pos (fun x => by ctrop (mode := fine) [h.wide x])

lemma meter_add (x) : meter f (x + 1) = meter f x + total f := prim_add h.regular_s.ni h.period_s x

lemma regular_back : Regular (back f) := h.stretch.regular_inv

lemma meter_back (x) : meter f (back f x) = x := h.stretch.right x

lemma back_meter (x) : back f (meter f x) = x := h.stretch.left x

lemma rewind_meter (x) : rewind f (meter f x) = f x := congrArg f (h.back_meter x)

lemma deriv_back (x) : deriv (back f) x = (speed f (back f x))⁻¹ :=
  (h.stretch.inverse.hd x).deriv

lemma regular_rewind : Regular (rewind f) := h.reg.after h.regular_back

lemma deriv_rewind (x) : deriv (rewind f) x = unit f (back f x) := by
  rw [rewind, deriv.scomp x h.reg.atPoint.diff h.regular_back.atPoint.diff, h.deriv_back]; rfl

lemma length_rewind (x) : rsq (deriv (rewind f) x) = 1 := by
  rw [h.deriv_rewind, ← sq_rad, h.unit_rad, one_pow]

lemma period_rewind : Function.Periodic (rewind f) (total f) := fun x => by
  simp only [rewind, back, Function.comp_apply]
  rw [h.stretch.inv_add h.meter_add, h.period]

local notation "U" => VScale.poly.ball (X := 𝓡) 1

lemma jet_meter (x) : PositiveOrderJetBound (band f x) (meter f) x U := by
  have j : VJetOffset .poly (band f x) (meter f) x 1 := by
    refine .of_dirDerivWithin h.stretch.reg.atPoint fun d hd => ?_
    rw [h.stretch.dirDerivWithin_eq]
    exact ((VJet.const (A := d) (by rw [cmag_real]; ctrop)).mul (h.jet_s x)).mono hd
  exact j.map

lemma jet_back (x) : PositiveOrderJetBound U (back f) x (band f (back f x)) := by
  refine vjet_map_of_comp h.regular_back.atPoint (h.jet_meter _) ?_ ?_
  · simp only [h.meter_back]
    exact PositiveOrderJetBound.id (VScale.poly.czero _) (Subset.refl _)
  · intro d hd
    rw [← dirDerivWithin_univ, h.stretch.dirDerivWithin_eq] at hd
    change cmag _ ≼ₚ _ at hd
    rw [cmag_real] at hd
    show _ ≼ₚ _
    ctrop [hd]

lemma jet_rewind (x) : Jet {1} (rewind f) x 1 :=
  ((h.jet _).comp (h.jet_back x)).mono_set
    (singleton_subset_iff.mpr (show cmag (1 : 𝓡) ≼ₚ 1 by rw [cmag_real]; ctrop))

lemma pull_jet {Z : Slice} {x} (j : Jet {1} Z (meter f x) 1) :
    Jet (band f x) (Z ∘ meter f) x 1 :=
  (j.extend_span (P' := U) (fun d (hd : cmag d ≼ₚ 1) =>
    scalar_span one_ne_zero rfl (by rw [cmag_real] at hd; ctrop [hd]))).comp (h.jet_meter x)

/-- The moment test survives the change of variables: compose any
final arclength reparametrization with the old metric's inverse. -/
lemma pull {Z : Slice} {m} (r : FreeFlightSignal.Ripple m (total f) Z) :
    FreeFlightSignal.Ripple m 1 (Z ∘ meter f) := by
  intro l W a lpos rw' pw sw ra' pos e eq
  apply r l W (a ∘ back f) lpos rw' pw sw (ra'.after h.regular_back)
  · intro s
    rw [deriv.scomp _ ra'.atPoint.diff h.regular_back.atPoint.diff,
      smul_eq_mul, h.deriv_back]
    exact mul_pos (inv_pos.mpr (h.pos _)) (pos _)
  · have w : meter f 1 = total f := rfl
    rw [Function.comp_apply, Function.comp_apply, ← w, h.back_meter, ← meter_zero f, h.back_meter]
    exact e
  · funext s
    exact (congrArg Z (h.meter_back s)).symm.trans (congrFun eq (back f s))

lemma meter_sub {k} (hk : k ∈ cInt) (x) : meter f (x - k) = meter f x - k * total f := by
  simpa [sub_eq_add_neg] using shift_cInt h.stretch.reg.ni h.meter_add (neg_mem hk) x

/-- Choose the ripple tolerance ε at polylog resolution:
short arclength in [0,ε] localizes to the patch [0,δ] mod periods,
and the cost of pulling back derivatives there fits our budget. -/
lemma tolerance {δ} (pos : 0 < δ) (wide : 1 ≼ₚ δ)
    (patch : ∀ x, OnArc δ x → speed f x ≼ₚ 1) :
    ∃ ε, 0 < ε ∧ 1 ≼ₚ ε ∧ ε ≺ₐ δ ∧
      ∀ x, ∀ k ∈ cInt, meter f x - k * total f ∈ Icc 0 ε →
        OnArc δ x ∧ ε * speed f x ≺ₐ δ := by
  obtain ⟨z, hz, mx⟩ := kSet_Icc.exists_isMaxOn (nonempty_Icc.mpr pos.le) h.regular_s.ni.onSet
  have vz := patch z ⟨0, zero_mem _, by rw [sub_zero, abs_of_nonneg hz.1]; exact hz.2⟩
  obtain ⟨y, -, m⟩ := h.stretch.mvt' 0 δ
  rw [meter_zero f, sub_zero, sub_zero] at m
  have b : 1 ≤ 1 + speed f z := le_add_of_nonneg_right (h.pos z).le
  have p1 : 0 < meter f δ := by rw [m]; exact mul_pos (h.pos _) pos
  have p2 : 0 < δ / clogN / (1 + speed f z) :=
    div_pos (div_pos pos clogN_pos) (zero_lt_one.trans_le b)
  refine ⟨min (meter f δ) (δ / clogN / (1 + speed f z)), lt_min p1 p2, ?_, ?_, ?_⟩
  · ctrop [m, h.wide y, wide, vz, p1, p2]
  · ctrop [b, pos, p1, p2]
  · intro x k hk
    rw [← h.meter_sub hk]
    rintro ⟨p, q⟩
    have n : 0 ≤ x - k := h.stretch.strict.le_iff_le.mp (by rwa [meter_zero f])
    have l := h.stretch.strict.le_iff_le.mp (le_of_le_min_left q)
    refine ⟨⟨k, hk, by rwa [abs_of_nonneg n]⟩, ?_⟩
    have v : speed f (x - k) ≤ speed f z := mx (show x - k ∈ Icc 0 δ from ⟨n, l⟩)
    rw [(periodic_cInt_one h.regular_s.ni h.period_s hk).sub_eq] at v
    have z' := le_add_of_nonneg_left (a := speed f z) zero_le_one
    ctrop [z', v, pos, p1, p2, h.pos x]

lemma pull_close {Z : Slice} (r : Regular Z) (x) {ε : 𝓡}
    (near : cmag (deriv Z (meter f x) - deriv (rewind f) (meter f x)) ≤ ε) :
    cmag (deriv (Z ∘ meter f) x - deriv f x) ≤ ε * speed f x := by
  conv_lhs => rhs; rhs; rw [show f = rewind f ∘ meter f from (funext h.rewind_meter).symm]
  rw [deriv.scomp x r.atPoint.diff h.stretch.reg.atPoint.diff,
      deriv.scomp x h.regular_rewind.atPoint.diff h.stretch.reg.atPoint.diff,
      (h.stretch.hd x).deriv, ← smul_sub, cmag_smul, abs_of_pos (h.pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right near (h.pos _).le

lemma rank {m s} (r : FreeFlightSignal.Ripple m 1 (fun x => f (x - s))) :
    FreeFlightSignal.FullRank m (total f) (rewind f) := by
  refine r _ _ (fun x => meter f (x - s)) h.total_pos h.regular_rewind h.period_rewind
    h.length_rewind (h.stretch.reg.after (RegularOn.id.sub (.const _))) ?_ ?_ ?_
  · intro x
    rw [deriv_comp_sub_const, (h.stretch.hd _).deriv]
    exact h.pos _
  · rw [← h.meter_add]; congr 1; ring
  · exact funext fun x => (h.rewind_meter _).symm

end Static

/-! ## Edits in the thick region -/

/-- Local conditions on the region of change, so going back to area
coordinates gives an authorized edit. -/
structure Patch (δ : 𝓡) (f g : Slice) (x : 𝓡) : Prop where
  arc : OnArc δ x
  thick : 1 ≼ₐ (f x).1
  jet : Jet (width 1) g x 1
  val : cmag (g x - f x) ≺ₐ δ
  weighted : cmag (g x - f x) * speed f x ≺ₐ δ
  close : cmag (deriv g x - deriv f x) ≺ₐ δ

variable {f g : Slice} {δ : 𝓡}

lemma Needle.ripple {t} (h : Needle t f) (m : ℕ) (pos : 0 < δ) (wide : 1 ≼ₚ δ)
    (thick : ∀ x, OnArc δ x → 1 ≼ₐ (f x).1) :
    ∃ g, Regular g ∧ Function.Periodic g 1 ∧ FreeFlightSignal.Ripple m 1 g ∧
      ∀ x, g =ᶠ[𝓝 x] f ∨ Patch δ f g x := by
  have v x (hx : OnArc δ x) : speed f x ≼ₚ 1 := by ctrop [thick x hx, h.area_hi x]
  obtain ⟨ε, ep, res, tiny, support⟩ := h.tolerance pos wide v
  obtain ⟨Z, r, p, jet, val, close, supp, ripple⟩ :=
    FreeFlightSignal.exists_ripple m _ h.total_pos h.short h.wide_total _ h.regular_rewind
      h.period_rewind h.jet_rewind h.length_rewind ε ep res
  have period : Function.Periodic (Z ∘ meter f) 1 := fun x => by simp [h.meter_add, p _]
  refine ⟨Z ∘ meter f, r.after h.stretch.reg, period, h.pull ripple, fun x => ?_⟩
  rcases supp (meter f x) with eq | ⟨k, hk, b⟩
  · left
    filter_upwards [h.stretch.reg.atPoint.diff.continuousAt.eventually eq] with y e
    exact e.trans (h.rewind_meter y)
  · obtain ⟨arc, cost⟩ := support x k hk b
    specialize val (meter f x)
    rw [h.rewind_meter] at val
    change cmag ((Z ∘ meter f) x - f x) ≤ ε at val
    right
    refine ⟨arc, thick _ arc, (h.pull_jet (jet _)).mono_set ?_, ?_, ?_, ?_⟩
    · exact fun _ (d : _ ≼ₚ _) => show _ ≼ₚ _ by ctrop [d, v x arc]
    · actrop [val, tiny]
    · actrop [val, cost]
    · actrop [h.pull_close r x (close _), cost]

lemma Patch.radius {x} (p : Patch δ f g x) (small : δ ∈ Ioo 0 1) (r : 0 < (f x).1) :
    0 < (g x).1 := by
  have d : |(g x).1 - (f x).1| < (f x).1 := by
    have n := p.val
    rw [cmag_prod, Prod.fst_sub] at n
    ptrop [n, p.thick, r, small.1, small.2]
  linarith [(abs_lt.mp d).1]

lemma Patch.slope {x} (p : Patch δ f g x) (rf : Regular f) (rg : Regular g) (pos : 0 < δ)
    (l : Limited (g x)) :
    cmag (deriv (Chord.belt ∘ g) x - deriv (Chord.belt ∘ f) x) ≤ δ := by
  rw [belt_deriv rg, belt_deriv rf, Prod.mk_sub_mk,
    show (g x).1 * (deriv g x).1 - (f x).1 * (deriv f x).1 =
      ((g x).1 - (f x).1) * (deriv f x).1 + (g x).1 * ((deriv g x).1 - (deriv f x).1) by ring]
  have a := p.weighted
  have b := p.close
  rw [cmag_prod, Prod.fst_sub, speed] at a
  rw [cmag_prod, Prod.fst_sub, Prod.snd_sub] at b
  ptrop [a, b, l, pos]

lemma Static.edit (hf : Static f) (small : δ ∈ Ioo 0 1) (rg : Regular g)
    (periodic : Function.Periodic g 1)
    (close : ∀ x, g =ᶠ[𝓝 x] f ∨ Patch δ f g x) :
    Edit δ (Chord.belt ∘ f) (Chord.belt ∘ g) where
  reg := Chord.kbelt.reg.after rg
  period x := congrArg Chord.belt (periodic x)
  patch x := by
    rcases close x with eq | p
    · exact .inl (eq.mono fun _ e => congrArg Chord.belt e)
    · right
      have l : Limited (g x) := by actrop [p.val, hf.limited x, small.1, small.2]
      refine ⟨p.arc, ?_, p.slope hf.reg rg small.1 l, (Chord.kbelt.vjet p.jet.eval).comp p.jet.map⟩
      simp only [Function.comp_apply]
      ctrop [belt_lip l (hf.limited x), p.val, small.1]

/-! ## Neck tape -/

variable [Params] [Capacity] [Score] [Session] [FarApart]

/-- Starting with an armed neck loop, edit and shift. The new initial
loop remains suitable for launching the long program. -/
public theorem narrow {r T s y} (h : Armed Session.np r centerA T s y) :
    ∃ f short, Narrow f T ∧ Long.Admissible r short ∧
      ∀ x, f 0 x = half (short (x + s)) := by
  obtain ⟨δ, small, wide, thick, edit⟩ := h.editable
  have n := Tube.needle h.loop h.time 0
  obtain ⟨g, rg, pg, ripple, patch⟩ := n.ripple degree small.1 wide (fun x hx => by
    have a := Tube.area h.loop h.time 0 x
    rw [add_zero] at a
    ctrop [a, thick x hx])
  have e : Chord.belt ∘ wrap y 0 T = fun x => y (T, x) := funext fun x => by
    rw [Function.comp_apply, Tube.belt h.loop h.time, add_zero]
  rw [← e] at edit
  obtain ⟨z, hz, endpt⟩ := edit _ (n.toStatic.edit small rg pg patch)
  have w x : wrap z s T (x - s) = g x := by
    rw [wrap, sub_add_cancel, endpt]
    apply half_belt
    rcases patch x with eq | p
    · rw [eq.self_of_nhds]; exact n.radius _
    · exact p.radius small (n.radius _)

  refine ⟨wrap z s, _, ?_, hz.short, fun _ => rfl⟩
  refine ⟨Tube.reel hz s, fun ht => Tube.needle hz ht s, Tube.spread hz s, ?_, ?_, ?_⟩
  · have k := h.loop.lower h.time s
    rw [h.center] at k
    exact ⟨h.time.1, by ctrop (mode := fine) [k, h.scale]⟩
  · rcases patch s with eq | p
    · simpa [eq.self_of_nhds, wrap, h.center,
        show half (centerA, 0) = _ from half_belt (P := (Slot.rStar, 0)) Slot.rStar_pos] using w s
    · have b := thick _ p.arc
      rw [h.center] at b
      exfalso; ctrop [b, centerA_small]
  · apply (Tube.still hz h.time s).rank (s := s)
    rw [funext w]
    exact ripple

end HarmonicTransfer.MovingLoop.Loom

end

end OAI.MathematicalPhysics.NavierStokes
