module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.StencilSeat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Audience
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.HeightTheory

/-!
# Grades in an orchard

Audiences over a closed state and replaying grades in physical rings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk

open CategoryTheory Global Via Measured Sites Filter Topology

variable {k : Type} [Field k] [Points k] {X : Desk k} [X.Geared]
  [Points.HeightAPI k]

variable (X) in
abbrev stage (A : X.B.State) : X.total ⟶ (X.see A).total := (X.put_roll A).extn.map

namespace Orchard
variable {A : X.B.State} (O : X.Orchard A)

abbrev fee (g : O.H) : Trop.Price k (X.see A).total :=
  (Reading.fixed (O.ρ g)).price X.meter

abbrev q (g : O.H) := X.meter.q (O.ρ g)

lemma q_fee (g : O.H) : O.q g = (O.fee g).q :=
  have : X.meter.Regular := Valid.regular (X := X)
  have : X.meter.Carries X.meter.height := Valid.carries (X := X)
  (O.rat g).ok.q_eq_price ((X.see A).manyUnits (X.gear.rational_see A))

lemma lcq (g : O.H) : (O.q g).IsLCQ := by
  rw [O.q_fee]
  exact Trop.Price.q_isLCQ _ ((X.see A).manyUnits (X.gear.rational_see A))

def Lift (g : O.H) (L : X.P →L[ℂ] (O.q g).H) : Prop :=
  ∀ p, L (X.q.of p) = (O.q g).of (Phi.map (X.stage A) p)

abbrev up : X.P →L[ℂ] (O.q O.root).H := X.q.send _ (X.stage A)

lemma root_q (p) : O.q O.root (Phi.map (X.stage A) p) = X.q p := by
  rw [q,O.base]
  exact (X.put_roll A).iso p

lemma lift_up : O.Lift O.root O.up :=
  RatPSD.Sends.of ⟨1, fun p => by rw [one_mul]; exact (O.root_q p).le⟩

lemma up_norm (x) : ‖O.up x‖ = ‖x‖ := RatPSD.norm_send O.root_q _

section
variable [RatPSD.StepAction]

abbrev Hall := Audience (X.decoration A) (X.see A).inc O.grove O.q O.root

lemma hall [HaveAudience k] [HaveComponent k] [ClockRead k]
    (hc : FppfClosed (X.state A)) : Nonempty O.Hall := by
  refine HaveAudience.exists_audience _ _ _ _ _ _ hc ?_ ?_
    ((X.see A).manyUnits (X.gear.rational_see A)) O.heat O.q_fee
  · rintro x ⟨y,hy,h⟩
    have u := ((X.see A).unit_inc (X.put A y)).mpr (X.gear.marked.denom _ hy)
    exact isUnit_of_dvd_unit (map_dvd (X.see A).inc.hom h) u
  · have eq : (fun x => O.grove.size O.root ((X.see A).inc x)) =
        fun x => X.s.rank (X.observe A x) := by
      funext x; rw [O.size,O.base,Probe.eval_inc]; rfl
    rw [eq]
    exact fun x _ hm _ he => X.gear.state_continuous hc x hm he

variable {O}

/-- Lift along any reachable grade. -/
abbrev down (H : O.Hall) {g} (r : O.grove.Reach O.root g) : X.P →L[ℂ] (O.q g).H :=
  (H.descend r).comp O.up

lemma lift_down (H : O.Hall) {g} (r : O.grove.Reach O.root g) :
    O.Lift g (down H r) := by
  intro x
  rw [down, ContinuousLinearMap.comp_apply, O.lift_up x, H.descend_of]
end

/-- Realizing a grade, keeping a spectator column fixed. -/
structure Replay (g : O.H) where
  B : X.B.State
  f : X.state A ⟶ X.state B
  acts (x) : X.observe B (f x) = O.ρ g ((X.see A).inc x)
  p : X.B.Rows
  sq : X.row p ≫ X.put A ≫ f = X.row p ≫ X.put B

omit [Points k] [X.Geared] [Points.HeightAPI k] in
lemma replay (g) : Nonempty (O.Replay g) := by
  obtain ⟨B,f,h,p,e⟩ := O.realize g
  exact ⟨B,f,h,p,e⟩

variable {O}

namespace Replay

open RingTheory.Langlands

variable {g : O.H} (r : O.Replay g)

omit [Points k] [X.Geared] [Points.HeightAPI k] in
lemma spectator : X.Matched (X.put A ≫ r.f) (X.put r.B) := ⟨_,_,r.sq⟩

omit [Points k] [Points.HeightAPI k] in
lemma ok : (X.decoration A).Hom (X.decoration r.B) r.f := place_ok r.spectator

omit [Points k] [X.Geared] [Points.HeightAPI k] in
lemma extends_total : (X.see A).Extends (X.see r.B) r.f := by
  intro x hx
  change IsUnit (X.observe _ _)
  rw [r.acts]
  exact (((X.see A).unit_inc _).mpr hx).map _

abbrev map := r.extends_total.map

omit [Points k] [X.Geared] [Points.HeightAPI k] in
lemma intertwine : (X.see r.B).eval.comp r.map.hom = O.ρ g := by
  apply (LocalizationNC.ext_iff (X.see A).reading.denom (S := (X.see A).reading.Local)).mpr
  intro x
  change (X.see r.B).eval (r.extends_total.map ((X.see A).inc x)) = _
  rw [Probe.Extends.map_inc,Probe.eval_inc]
  exact r.acts x

lemma iso (p) : (X.see r.B).q (Phi.map r.map p) = O.q g p := by
  rw [Probe.q, ← ((X.see _).rational_eval (X.gear.rational_see _)).q_comp, r.intertwine]
  rfl

lemma cube : (X.row_maps r.p).total ≫ X.stage A ≫ r.map =
    (X.row_maps r.p).total ≫ X.stage r.B := by
  have aux {R : CommAlgCat.{0} k} (B : Probe R) : Epi B.inc := inferInstance
  have := aux X.probe
  apply (cancel_epi X.probe.inc).mp
  unfold stage map Maps.total
  rw [Probe.Extends.comm_assoc,Probe.Extends.comm_assoc,
    Probe.Extends.comm_assoc,Probe.Extends.comm, Probe.Extends.comm]
  simp only [← Category.assoc, r.sq]

end Replay

lemma Lift.fresh {g L} (hL : O.Lift g L) :
    ∃ p, ∀ x, ‖L ((X.row_maps p).travel x)‖ = ‖x‖ := by
  obtain ⟨r⟩ := O.replay g
  refine ⟨r.p, fun x => ?_⟩
  induction x using X.q.denseRange_of.induction_on with
  | hp => refine isClosed_eq ?_ ?_ <;> fun_prop
  | ih x =>
    rw [Maps.travel_of,hL _]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [RatPSD.norm_of_sq,RatPSD.norm_of_sq, ← r.iso,
      ← Phi.map_comp, ← Phi.map_comp, r.cube, Phi.map_comp]
    erw [(X.put_roll _).iso, (X.row_maps r.p).q, one_mul]

end Orchard
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk
