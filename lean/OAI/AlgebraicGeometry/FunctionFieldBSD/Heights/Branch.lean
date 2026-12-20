module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Units
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Order
public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Frame

/-!
# Branch valuations

The paths through the two ends of the Laurent line have ramification
index one.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open Line La Depth

namespace Branch

variable {R S : Type} [Field R] [Field S]

/-- The additive order functional on frame coordinates. -/
def ord : Ink (K R) →+ ℤ :=
  .mk' (fun a => a.val.order) (fun a b =>
    HahnSeries.order_mul (Ink.un a).ne_zero (Ink.un b).ne_zero)

lemma ord_map (g : R →+* S) (a : Ink (K R)) :
    ord (Ink.map (Lmap g) a) = ord a :=
  Sel.order_Lmap g _


lemma ord_invU (a : Ink (O R)) : ord (Ink.map (invU R) a) = 0 := by
  have h : ((HahnSeries.ofPowerSeries ℤ R) a.val).coeff 0 ≠ 0 := by
    rw [PowerSeries.coeff_coe,ite_eq_right (lt_irrefl _), Int.natAbs_zero,
      PowerSeries.coeff_zero_eq_constantCoeff]
    exact (PowerSeries.isUnit_iff_constantCoeff.mp (Ink.un a).isUnit).ne_zero
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h)
  by_contra! e
  have hz : HahnSeries.ofPowerSeries ℤ R a.val = 0 :=
    HahnSeries.coeff_order_eq_zero.mp (by rw [PowerSeries.coeff_coe,ite_eq_left e])
  exact h (by rw [hz]; simp)

variable (p : ℕ) [Fact p.Prime] (v : Bool)
local notation "w" => endpt p v

/-- Maps into the arithmetic series fields. -/
def ints : (w).O →+* PS p :=
  (completeEquiv p v).toRingHom.comp (w).completion

instance : IsLocalHom (ints p v) := by
  have : IsLocalHom (completeEquiv p v).toRingHom :=
    ⟨fun _ => (isUnit_map_iff (completeEquiv p v) _).mp⟩
  unfold ints
  infer_instance

def frac : (B p).K →+* L p :=
  (localEquiv p v).toRingHom.comp (w).loc

lemma square :
    (frac p v).comp (w).incl = (invU _).comp (ints p v) := by
  rw [frac, RingHom.comp_assoc, (w).loc_incl, ← RingHom.comp_assoc, localEquiv_cincl,
    RingHom.comp_assoc]
  rfl

lemma ints_pt : (w).localPt.map (ints p v) = (ar p v).s :=
  completeEquiv_pt ..

lemma frac_generic : (frac p v).comp (generic p) = ι v := by
  rw [frac,RingHom.comp_assoc,localEquiv_generic]

lemma deg_endpt : (w).deg = 1 := by
  let f : (w).k →+* ZMod p :=
    IsLocalRing.ResidueField.lift (PowerSeries.constantCoeff.comp (ints p v))
  have h : Nat.card (w).k = Nat.card (ZMod p) :=
    le_antisymm (Nat.card_le_card_of_injective f f.injective)
      (Nat.card_le_card_of_injective (w).const (w).const.injective)
  rw [Base.V.deg,h,Nat.card_eq_fintype_card,ZMod.card]
  simpa using (Nat.log_pow (Fact.out : p.Prime).one_lt 1)

open ProjectiveLine in
private lemma uniformizer : ∃ t, ints p v t = PowerSeries.X := by
  obtain ⟨t,ht⟩ := (support_mem_chart_iff (w).localPt (idx v)).mp
    ((w).support_localPt ▸ endpt_mem ..)
  have e := ints_pt p v
  rw [ht,mkPt_map] at e
  exact ⟨t,((mkPt_inj ..).mp e).2⟩

end Branch

namespace Base.V

variable {B : Base} (v : B.V)

/-- Order as an additive functional. -/
def orderInk : Ink B.K →+ ℤ :=
  .mk' (fun a => B.X.ord a.val v.x)
    (fun a b => Scheme.ord_mul (Ink.un a).ne_zero (Ink.un b).ne_zero)

lemma orderInk_incl (a : Ink v.O) :
    v.orderInk (Ink.map v.incl a) = 0 :=
  Scheme.ord_toFrac_of_unit (Ink.un a).isUnit

lemma orderInk_gen (t : v.O) (ht : Irreducible t) :
    ∃ z, z.val = v.incl t ∧ v.orderInk z = 1 ∧
      ∀ a : Ink B.K, ∃ b, ∃ n : ℤ, a = Ink.map v.incl b + n • z := by
  have hn : v.incl t ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective v.O B.K)).mpr ht.ne_zero
  refine ⟨Ink.fromU (Units.mk0 _ hn), rfl, ?_, ?_⟩
  · have h : Ring.ord _ t = 1 := Ring.ord_of_irreducible ht
    exact (Scheme.ord_toFrac v.coheight ht.ne_zero).trans
      (show ((Ring.ord _ t).toNat : ℤ) = 1 by rw [h]; rfl)
  · intro a
    obtain ⟨n,u,e⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
      ht (Ink.un a).ne_zero
    rw [Units.smul_def,Algebra.smul_def] at e
    refine ⟨Ink.fromU u,n,Ink.un.injective (Units.ext ?_)⟩
    rw [Ink.un_add,Ink.un_zsmul,Units.val_mul, Units.val_zpow_eq_zpow_val]
    exact e

end Base.V

namespace Branch

variable (p : ℕ) [Fact p.Prime] (v : Bool)
local notation "w" => endpt p v

lemma ord_frac (a : Ink (B p).K) :
    ord (Ink.map (frac p v) a) = (w).orderInk a := by
  obtain ⟨t,h⟩ := uniformizer p v
  obtain ⟨z,e,hz,g⟩ := (w).orderInk_gen t
    (Irreducible.of_map (f := ints p v) (by rw [h]; exact PowerSeries.X_irreducible))
  have ho : ord (Ink.map (frac p v) z) = 1 := by
    change HahnSeries.order (frac p v z.val) = 1
    rw [e, ← RingHom.comp_apply,square,RingHom.comp_apply,h]
    change ((HahnSeries.ofPowerSeries ℤ (ZMod p)) _).order = 1
    rw [PowerSeries.coe_X,HahnSeries.order_single one_ne_zero]
  obtain ⟨b,n,rfl⟩ := g a
  rw [map_add,map_add,map_add,map_zsmul,map_zsmul,map_zsmul,ho,hz,
    Ink.map_map,square, ← Ink.map_map,ord_invU,Base.V.orderInk_incl]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Branch
