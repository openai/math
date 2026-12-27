module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Coordinate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Control.ControlEtale

/-!
# Orders on smooth relative curves

Ramification and pullback.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.Common

open PowerSeries

variable {K F : Type} [Field K] [Field F]
variable {X Y Z : Sch K}

namespace Sch

local notation "A¹" k:max => GS.space (GS.Ga k)

lemma NatHom.app_bcArc (f : X ⟶ Y) (i : K →+* F) (x : X.Arc) :
    (f.bc i).onPts _ (X.bcArc i x) = Y.bcArc i (f.onPts _ x) :=
  f.naturality _ (power_triangle i) x


lemma powerSeries_order_map (i : K →+* F) (x : K⟦X⟧) :
    (PowerSeries.map i x).order = x.order := by
  refine le_antisymm ?_ (le_order_map ..)
  apply ENat.forall_natCast_le_iff_le.mp
  intro n hn
  apply nat_le_order
  intro k hk
  simpa [coeff_map] using coeff_of_lt_order k ((Nat.cast_lt.mpr hk).trans_le hn)


variable [SmoothOfRelativeDimension 1 X.scheme.hom]

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

lemma smoothCurve_bc (X : Sch K) [SmoothOfRelativeDimension 1 X.scheme.hom]
    (i : K →+* F) :
    SmoothOfRelativeDimension 1 (X.bc i).scheme.hom :=
  MorphismProperty.of_isPullback (X.isPullback_bc i) inferInstance

attribute [local instance] smoothCurve_bc

lemma arcOrder_bcArc (i : K →+* F) (x : X.Arc) :
    (X.bc i).arcOrder (X.bcArc i x) = X.arcOrder x := by
  obtain ⟨c, q, hc, hq⟩ := X.exists_ga_chart x
  obtain ⟨a,rfl⟩ := (c.contains_iff_range _).mp hc
  have := prop_bc (@Etale) c.hom inferInstance i
  have := prop_bc (@Etale) q hq i
  rw [← c.hom.app_bcArc, (c.hom.bc i).arcOrder_app, c.hom.arcOrder_app,
    ← (q.bc i).arcOrder_app, ← q.arcOrder_app, q.app_bcArc]
  change (A¹ F).arcOrder (PowerSeries.map i _) = _
  rw [arcOrder_ga, arcOrder_ga, ← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, ← map_C, ← map_sub,
    powerSeries_order_map]

/-- Parameter under field extension. -/
def Param.baseChange {x : X.pts K} (p : X.Param x) (i : K →+* F) :
    (X.bc i).Param (X.bcPoint i x) :=
  RegularArc.param (c := X.bcArc i p.arc)
    ((arcOrder_eq_one _).mp (by rw [arcOrder_bcArc, p.arcOrder]))
    (by rw [center_bcArc, p.center])

variable [SmoothOfRelativeDimension 1 Y.scheme.hom] [SmoothOfRelativeDimension 1 Z.scheme.hom]

namespace NatHom

lemma ramification_eq (f : X ⟶ Y) {x : X.pts K} (p : X.Param x) :
    f.ramification x = Y.arcOrder (f.onPts _ p.arc) := by
  apply le_antisymm
  · exact iInf₂_le p.arc p.center
  · apply le_iInf₂
    intro c hc
    obtain ⟨a,ha,rfl⟩ := (p.solve c hc).exists
    rw [app_substArc, arcOrder_substArc]
    exact le_mul_of_one_le_right bot_le (order_pos_substVar ha)

lemma one_le_ramification (f : X ⟶ Y) (x : X.pts K) : 1 ≤ f.ramification x := by
  obtain ⟨p⟩ := X.nonempty_param x
  rw [f.ramification_eq p]
  exact arcOrder_pos _


lemma arcOrder_app_eq (f : X ⟶ Y) {x : X.pts K}
    (c : X.Arc) (hc : X.center c = x) :
    Y.arcOrder (f.onPts _ c) = f.ramification x * X.arcOrder c := by
  obtain ⟨p⟩ := X.nonempty_param x
  obtain ⟨a,ha,rfl⟩ := (p.solve c hc).exists
  rw [f.ramification_eq p, app_substArc, arcOrder_substArc,
    arcOrder_substArc, p.arcOrder, one_mul]

lemma ramification_comp_smooth (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.pts K) :
    (f ≫ g).ramification x = f.ramification x * g.ramification (f.onPts _ x) := by
  obtain ⟨p⟩ := X.nonempty_param x
  rw [ramification_eq _ p, ramification_eq f p, mul_comm]
  exact g.arcOrder_app_eq (f.onPts _ p.arc) (by rw [center_app, p.center])

lemma ramification_bc_smooth (f : X ⟶ Y) (i : K →+* F) (x : X.pts K) :
    (f.bc i).ramification (X.bcPoint i x) = f.ramification x := by
  obtain ⟨p⟩ := X.nonempty_param x
  rw [ramification_eq _ (p.baseChange i), ramification_eq _ p]
  change (Y.bc i).arcOrder ((f.bc i).onPts _ (X.bcArc i _)) = _
  rw [app_bcArc, arcOrder_bcArc]

lemma ramification_of_etale (f : X ⟶ Y) [Etale f.scheme.left] (x : X.pts K) :
    f.ramification x = 1 := by
  obtain ⟨p⟩ := X.nonempty_param x
  rw [ramification_eq _ p, arcOrder_app, p.arcOrder]

end NatHom
end Sch

namespace LineBundle

open Sch

variable {L : LineBundle X} {x : X.pts K}

lemma change_triangle {a : K⟦X⟧} (ha : HasSubst a) :
    (changeVar ha).toRingHom.comp (algebraMap K K⟦X⟧) = algebraMap K K⟦X⟧ :=
  RingHom.ext (changeVar ha).commutes

def substFrame {a : K⟦X⟧} (ha : HasSubst a) {c : X.Arc} (e : (L.fiber c).Frame) :
    (L.fiber (X.substArc ha c)).Frame :=
  (L.map _ (change_triangle ha) rfl).frame e

lemma taylor_subst {a : K⟦X⟧} (ha : HasSubst a) (c : X.Arc) (e : (L.fiber c).Frame)
    (s : L.Section) :
    L.taylor (X.substArc ha c) (substFrame ha e) s = changeVar ha (L.taylor c e s) :=
  L.mapTotal_coord ⟨c,e⟩ _ (change_triangle ha) _


variable [SmoothOfRelativeDimension 1 X.scheme.hom]
  [SmoothOfRelativeDimension 1 Y.scheme.hom]

lemma Section.order_param_smooth (s : L.Section) (p : X.Param x)
    (e : (L.fiber p.arc).Frame) :
    s.order x = (L.taylor p.arc e s).order := by
  refine le_antisymm (s.order_le p.arc p.center e) ?_
  apply le_order
  intro c hc d
  obtain ⟨a,ha,rfl⟩ := (p.solve c hc).exists
  rw [order_taylor_eq _ d (substFrame ha e), taylor_subst, order_changeVar]
  exact le_mul_of_one_le_right bot_le (order_pos_substVar ha)

lemma Section.order_arc (s : L.Section) (c : X.Arc) (hc : X.center c = x)
    (e : (L.fiber c).Frame) :
    (L.taylor c e s).order = s.order x * X.arcOrder c := by
  obtain ⟨p⟩ := X.nonempty_param x
  obtain ⟨a,ha,rfl⟩ := (p.solve c hc).exists
  let d : (L.fiber p.arc).Frame := Classical.ofNonempty
  rw [order_taylor_eq _ e (substFrame ha d), taylor_subst, order_changeVar,
    arcOrder_substArc, p.arcOrder, one_mul, s.order_param_smooth p d]

lemma Section.order_pull_smooth (s : L.Section) (f : Y ⟶ X) (y : Y.pts K) :
    (s.pull f).order y = s.order (f.onPts _ y) * f.ramification y := by
  obtain ⟨p⟩ := Y.nonempty_param y
  let e : ((L.pull f).fiber p.arc).Frame := Classical.ofNonempty
  rw [Section.order_param_smooth _ p e, f.ramification_eq p]
  exact s.order_arc _ (by rw [f.center_app, p.center]) e

attribute [local instance] Sch.smoothCurve_bc

lemma Section.order_bc_smooth (s : L.Section) (i : K →+* F) (x : X.pts K) :
    (s.bc i).order (X.bcPoint i x) = s.order x := by
  obtain ⟨p⟩ := X.nonempty_param x
  let e : (L.fiber p.arc).Frame := Classical.ofNonempty
  rw [Section.order_param_smooth _ (p.baseChange i) (bcFrame i e), s.order_param_smooth p e]
  change ((L.bc i).taylor (X.bcArc i p.arc) _ _).order = _
  rw [taylor_bc, powerSeries_order_map]

end LineBundle



namespace Sch

variable {A : Type} [CommRing A] [IsLocalRing A] {f : K →+* A}
local notation "A¹" k:max => GS.space (GS.Ga k)

/-!
## A generator of the maximal ideal

Given any local point with monomorphic probe, factoring a regular arc by
a local hom (e.g., at the stalk), we can find a generator of
its maximal ideal sent to order one by the arc.

The proof uses a local étale coordinate. Its value (minus its residue)
generates the maximal ideal: in the quotient by it, the local point
becomes constant by unramifiedness.
-/

private theorem etale_generator (q : X ⟶ A¹ K) [Etale q.scheme.left]
    (z : X.pt f) [Mono (X.probe z)] (r : A →+* K) [IsLocalHom r]
    (e : r.comp f = RingHom.id K) :
    Ideal.span {(q.app f z : A) - f (r (q.app f z))} = IsLocalRing.maximalIdeal A := by
  let ρ := f.comp r
  have ef : ρ.comp f = f := by rw [RingHom.comp_assoc, e, RingHom.comp_id]
  let t : A := q.app f z - ρ (q.app f z)
  have et : r t = 0 := by
    rw [map_sub, show r (ρ _) = _ from DFunLike.congr_fun e _, RingHom.id_apply, sub_self]

  have rk (x : A) : x ∈ IsLocalRing.maximalIdeal A ↔ r x = 0 := by
    change (¬ IsUnit x) ↔ _
    rw [← isUnit_map_iff r, isUnit_iff_ne_zero, not_ne_iff]
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (rk _).mpr et
  let I := Ideal.span {t}
  let π := Ideal.Quotient.mk I
  let z' := X.map ρ ef z
  obtain ⟨U,hU⟩ := P4.Slicing.Control.exists_eq_open q (prodFst X X) (prodSnd X X)
  have huz : U.contains (a := f) (z, z') := by
    apply (U.contains_map_local_iff _ r e).mp
    have er : r.comp ρ = r := by
      rw [← RingHom.comp_assoc, e, RingHom.id_comp]
    have he : X.map r e z = X.map r e z' := by
      unfold z'
      rw [X.map_map]
      exact X.map_congr er.symm _
    exact (hU _ (congrArg _ he)).mpr he
  have hp : q.app _ (X.map π rfl z) = q.app _ (X.map π rfl z') := by
    unfold z'
    rw [q.naturality, q.naturality, q.naturality]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
  have hz : X.map π rfl z = X.map π rfl z' :=
    (hU _ hp).mp (U.contains_map huz π rfl)
  unfold z' at hz
  rw [X.map_map] at hz
  have hz' := congrArg (X.probe ·) hz
  rw [probe_map, probe_map, cancel_mono] at hz'
  have hπ := spMap_injective hz'
  intro x hx
  change x ∈ I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π x = _
  rw [hπ, RingHom.comp_apply, RingHom.comp_apply, (rk x).mp hx, map_zero, map_zero]

theorem exists_arc_generator [SmoothOfRelativeDimension 1 X.scheme.hom]
    (z : X.pt f) [hz : Mono (X.probe z)] (α : A →+* K⟦X⟧) [IsLocalHom α]
    (e : α.comp f = algebraMap K K⟦X⟧) (hr : X.RegularArc (X.map α e z)) :
    ∃ t : A, Ideal.span {t} = IsLocalRing.maximalIdeal A ∧ (α t).order = 1 := by
  obtain ⟨c,q,hc,hq⟩ := X.exists_ga_chart z
  obtain ⟨x,rfl⟩ := (c.contains_iff_range _).mp hc
  rw [probe_app] at hz
  have : Mono ((spec c.a).probe x) := mono_of_mono _ c.hom.scheme.left
  let r := constantCoeff.comp α
  have er : r.comp f = RingHom.id K := by
    rw [RingHom.comp_assoc, e]
    exact RingHom.ext constantCoeff_C
  have : IsLocalHom (constantCoeff (R := K)) :=
    ⟨fun _ => isUnit_iff_constantCoeff.mpr⟩
  refine ⟨_, etale_generator q x r er, ?_⟩
  rw [map_sub]
  have eq : ∀ y, α (f y) = C y := fun y => DFunLike.congr_fun e y
  rw [eq]
  change (α (q.app f x) - C (constantCoeff (α (q.app f x)))).order = _
  rw [← arcOrder_ga, arcOrder_ga_eq_one]
  change (A¹ K).RegularArc ((A¹ K).map α e (q.app f x))
  rw [← q.naturality, q.regularArc_iff, ← c.hom.regularArc_iff]
  rw [← c.hom.naturality] at hr
  exact hr

end Sch
end BSD.Common


namespace BSD.Common

namespace Sch

variable {K : Type} [Field K]
variable {X Y : Sch K}

lemma smooth_dim_etale {n : ℕ} (f : X ⟶ Y) [Etale f.scheme.left]
    [SmoothOfRelativeDimension n Y.scheme.hom] :
    SmoothOfRelativeDimension n X.scheme.hom := by
  rw [← Over.w f.scheme]
  rw [← zero_add n]
  infer_instance

lemma smooth_dim_prod (m n : ℕ) [SmoothOfRelativeDimension m X.scheme.hom]
    [SmoothOfRelativeDimension n Y.scheme.hom] :
    SmoothOfRelativeDimension (m+n) (X.prod Y).scheme.hom := by
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{0} m
  have : SmoothOfRelativeDimension m (X.prodSnd Y).scheme.left :=
    MorphismProperty.of_isPullback (X.isPullback_prod Y) inferInstance
  rw [← Over.w (X.prodSnd Y).scheme]
  infer_instance

lemma smooth_ga (K : Type) [Field K] :
    SmoothOfRelativeDimension 1 (GS.Ga K).space.scheme.hom := by
  let f := (affineSpaceOneIso K).inv
  have : IsIso f.scheme :=
    inferInstanceAs (IsIso ((toOver K).map (affineSpaceOneIso K).inv))
  have : IsIso f.scheme.left := inferInstanceAs (IsIso ((Over.forget _).map f.scheme))
  exact smooth_dim_etale f


lemma smooth_dim_curve (X : Sch K) [h : X.IsCurve] :
    SmoothOfRelativeDimension 1 X.scheme.hom := by
  obtain ⟨m,hm,_⟩ := h.exists_model
  exact (prop_model_iff (@SmoothOfRelativeDimension 1) m X.model).mp hm

end Sch
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
