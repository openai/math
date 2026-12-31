module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Compare
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Solve

/-! # Lifting lens input -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open GroupTheory.Langlands

open Function

namespace Kit
open GC (GMod Row)
open scoped Classical

variable {S : Finset VPlace}
    (A : GMod (GS S)) [Finite A] [DiscreteTopology A] {T : Coef}
    (v : ↥S) (l : Lens T (coat A).M) (h : l.Good (coat A).dye v)

def lensFiber : T →+ (fiber A v).X 1 :=
  AddMonoidHom.mk' (fun t ↦ ⟨fun x ↦ l x.1⁻¹ x.2.1⁻¹ t, by
    let p : Row (AbsGal ℚ) 2 → AbsGal ℚ × AbsGal ℚ := fun x ↦ (x.1⁻¹,x.2.1⁻¹)
    have c : Continuous p :=
      continuous_fst.inv.prodMk (continuous_fst.comp continuous_snd).inv
    exact ((h.locallyConstant.comp (· t)).comp_continuous c).continuous,
    fun σ x ↦ by
      let j := v.val.loc.galMap
      change l (j σ * x.1)⁻¹ (j σ * x.2.1)⁻¹ t = (coat A).dye (j σ) _
      rw [mul_inv_rev, mul_inv_rev, ← map_inv]
      simpa only [map_inv, inv_inv] using h.equiv x.1⁻¹ x.2.1⁻¹ σ⁻¹ t⟩)
    (fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add ..))

def lensWing : T →+ (wings A).X 1 :=
  (AddMonoidHom.single (fun w ↦ (fiber A w).X 1) v).comp (lensFiber A v l h)

lemma wing_self (t) : lensWing A v l h t v = lensFiber A v l h t :=
  Pi.single_eq_same ..

lemma wing_other (t) {w : ↥S} (ne : w ≠ v) : lensWing A v l h t w = 0 :=
  Pi.single_eq_of_ne ne ..

lemma wing_cycle (t) : (wings A).d 1 (lensWing A v l h t) = 0 := by
  funext w
  change (fiber A w).d 1 (lensWing A v l h t w) = 0
  by_cases e : w = v
  · subst w
    rw [wing_self]
    apply Subtype.ext
    funext ⟨x,y,z,_⟩
    change l y⁻¹ z⁻¹ t - (l x⁻¹ z⁻¹ t - l x⁻¹ y⁻¹ t) = 0
    rw [sub_eq_zero, eq_sub_iff_add_eq', ← h.cocycle]
  · rw [wing_other A v l h t e, map_zero]

def lensLocal : T →+ ((GS.locs S).localCx A).X 1 :=
  (((roomy S).pull A).f 1).comp (lensWing A v l h)

lemma lensLocal_cycle (t) : ((GS.locs S).localCx A).d 1 (lensLocal A v l h t) = 0 :=
  ((roomy S).pull A).cycle (wing_cycle A v l h t)

lemma eval_local (δ : LocalMaps S T (coat A).M) (d : l.Describes v δ)
    (w : ↥S) (σ) (t) : (smallFiber A w).eval1 (lensLocal A v l h t w) σ = δ w σ t := by
  change (lensWing A v l h t w).val (w.val.loc.galMap 1, w.val.loc.galMap σ, ()) = _

  by_cases e : w = v
  · subst w
    rw [wing_self, map_one, d.at_v, map_inv]
    change l 1⁻¹ _ t = _
    rw [inv_one]
  · rw [wing_other A v l h t e, d.away w e]
    rfl

def lensObs : T →+ (GS.locs S).Hc A 2 :=
  let m := ((GS.locs S).loc A).relIn 1
  ((GS.locs S).compact A).π 2 |>.comp
    ((m.comp (lensLocal A v l h)).codRestrict _
      (fun t ↦ ((GS.locs S).loc A).cycle_relIn (lensLocal_cycle A v l h t)))

lemma lensObs_eq (t) :
    ((GS.locs S).compact A).cls (0, lensLocal A v l h t) = lensObs A v l h t :=
  ((GS.locs S).compact A).cls_of_cycle
    (((GS.locs S).loc A).cycle_relIn (lensLocal_cycle A v l h t))

lemma lens_count [Nonempty (↥S)] (δ : LocalMaps S T (coat A).M) (d : l.Describes v δ) :
    Nat.card (Solutions S (coat A).dye δ) =
      Nat.card A * Nat.card ((GS.locs S).Hc A 1) * Nat.card (lensObs A v l h).ker :=
  solutions_count A δ _ _ (lensLocal_cycle A v l h) (lensObs_eq A v l h)
    (eval_local A v l h δ d)

end Kit

namespace Kit
open GC (GMod Cx)

variable {E : Point} {W : Nominal E.R}
    {S : Finset VPlace} (K : Kit W) (r : Reel W S)
variable (A : GMod (GS S)) [Finite A] [DiscreteTopology A] {T : Coef}
    (v : ↥S) (l : Lens T (coat A).M) (h : l.Good (coat A).dye v)

lemma pack_wing (t) :
    K.pack A 1 (K.F.map (lensWing A v l h) t) =
      Packets.single (coat A) v (packet.lens K.exact l h (K.see T t)) := by
  funext w
  apply Subtype.ext
  funext x
  rw [K.pack_val, ← K.F.comp]
  by_cases e : w = v
  · subst w
    have u : (spot A v x).comp (lensWing A v l h) = l x.1⁻¹ x.2.1⁻¹ := by
      ext y
      change (lensWing A v l h y v).val x = _
      rw [wing_self]
      rfl
    rw [Packets.single_self, packet.lens_apply, u]
    exact K.nat (M := T) (N := (coat A).M) _ _
  · have u : (spot A w x).comp (lensWing A v l h) = 0 := by
      ext y
      change (lensWing A v l h y w).val x = _
      rw [wing_other A v l h y e]
      rfl
    rw [Packets.single_other e, u, K.F.zero, LinearMap.zero_apply, map_zero]
    rfl

lemma alpha_lens (t) :
    K.alpha r A 2 (K.F.map (lensObs A v l h) t) =
      -r.obs K.exact (coat A) v l h (K.see T t) := by
  refine ((K.ray r A).alpha_local (K.fold r A) rfl 1
    _ _ (wing_cycle A v l h) ?_ t).trans ?_
  · intro y
    exact lensObs_eq A v l h y
  · change (space r A).cls 2 (-r.shoot (coat A) 1 (K.pack A 1 _)) = _
    rw [K.pack_wing, DC.cls_neg, r.obs_apply]

end Kit
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
