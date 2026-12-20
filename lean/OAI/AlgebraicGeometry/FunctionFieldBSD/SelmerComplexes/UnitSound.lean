module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Units
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Fixed
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Periodic
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.UnitLang

/-!
# The unit condition satisfies descent
-/

public noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
open La

variable (p : ℕ) [Fact p.Prime]

private def ordFull : Additive (LaurentSeries (k p))ˣ →+ ℤ :=
  AddMonoidHom.mk' (fun z => z.toMul.val.order)
    fun _ _ => HahnSeries.order_mul (Units.ne_zero _) (Units.ne_zero _)

private abbrev M := (ordFull p).ker

private def val (z : M p) := z.val.toMul.val

private lemma val_inj : Injective (val p) := fun _ _ h => Subtype.ext (Units.ext h)

private def mk (z : LaurentSeries (k p)) (hz : z ≠ 0) (ho : z.order = 0) : M p :=
  ⟨Additive.ofMul (Units.mk0 z hz), ho⟩

private abbrev φ := Lmap (φk p).toRingHom

private def F : M p →+ M p :=
  AddMonoidHom.mk' (fun z => mk p (φ p (val p z)) ((map_ne_zero _).mpr (Units.ne_zero _))
    ((order_Lmap _ _).trans z.property)) fun _ _ => val_inj p (map_mul (φ p) _ _)

private theorem action : Semiconj (val p) (F p) (φ p) := fun _ => rfl

private theorem lang (n : ℕ) (hn : 0 < n) :
    Surjective fun z => z - (F p)^[n] z := by
  intro x
  obtain ⟨y,hy,ho,e⟩ := unit_lang p n hn (val p x) (Units.ne_zero _) x.property
  refine ⟨mk p y hy ho, sub_eq_iff_eq_add'.mpr (val_inj p ?_)⟩
  change y = val p (_^[n] _) * val p x
  rw [(action p).iterate_right]
  exact e

private lemma per (z : M p) : Returns (F p) z ↔ val p z ∈ lg p := by
  change _ ↔ Returns (Lequiv (ak p)) _
  simp only [Returns]
  refine exists_congr fun n => and_congr_right fun _ => ?_
  rw [← (val_inj p).eq_iff, (action p).iterate_right]
  have e := LeftInverse.iterate (show LeftInverse (φ p) (Lequiv (ak p)) from lφ_a p) n (val p z)
  rw [← ((φ p).injective.iterate n).eq_iff (a := (Lequiv (ak p))^[n] _), e, eq_comm]

variable (v : Bool)

private def i : (units p).geo v →+ M p :=
  AddMonoidHom.mk' (fun z => mk p (AGp.gmPt _ z.val).toMul.val.val
    (fun h => Units.ne_zero _ (Subtype.ext h)) z.property)
    (fun x y => val_inj p (congrArg (fun z : Additive (Lg p)ˣ => z.toMul.val.val)
      (map_add (AGp.gmPt _) x.val y.val)))

private lemma i_inj : Injective (i p v) := fun _ _ h =>
  Subtype.ext ((AGp.gmPt _).injective
    (Units.ext (Subtype.ext (congrArg (val p) h))))

private lemma range (z : M p) : Returns (F p) z ↔ ∃ x, i p v x = z := by
  rw [per]
  constructor
  · intro h
    let y : Lg p := ⟨val p z, h⟩
    have hy : y ≠ 0 := fun h => Units.ne_zero _ (congrArg Subtype.val h)
    obtain ⟨x,hx⟩ := (AGp.gmPt (tipg p v)).surjective (Additive.ofMul (Units.mk0 y hy))
    have ho : ordG p v x = 0 := by rw [ordG_apply, hx]; exact z.property
    refine ⟨⟨x,ho⟩, val_inj p ?_⟩
    exact congrArg (fun a : Additive (Lg p)ˣ => a.toMul.val.val) hx
  · rintro ⟨x,rfl⟩
    exact (AGp.gmPt _ x.val).toMul.val.property

private lemma i_he : Semiconj (i p v) ((units p).frob v) (F p) := by
  intro x
  apply val_inj p
  change (AGp.gmPt _ ((units p).frob v x).val).toMul.val.val = _
  rw [Condition.val_frob, AGp.gmPt_map]
  rfl

private def g (x : (units p).geo v) : Lg p := (AGp.gmPt _ x.val).toMul.val

private lemma g_inj : Injective (g p v) :=
  fun _ _ h => Subtype.ext ((AGp.gmPt _).injective (Units.ext h))

private lemma g_base (x : (units p).ar v) :
    g p v ((units p).base v x) = cL p (AGp.gmPt _ x.val).toMul.val := by
  rw [g, Condition.val_base, AGp.gmPt_map]; rfl

lemma units_sound : (units p).Sound where
  inj v _ _ h := by
    have := congrArg (g p v) h
    rw [g_base, g_base] at this
    exact Subtype.ext ((AGp.gmPt _).injective (Units.ext ((cL p).injective this)))
  co v := coinv _ _ _ (i_inj p v) (range p v) (i_he p v) (lang p)
  exact v x := by
    change x - (units p).frob v x = 0 ↔ _
    rw [sub_eq_zero]
    constructor
    · intro h
      have hf : φL p (g p v x) = g p v x :=
        Subtype.ext (congrArg (val p) ((i_he p v x).symm.trans (congrArg _ h.symm)))
      obtain ⟨y,hy⟩ := (fixed_φL p _).mp hf
      have hne : y ≠ 0 := fun h => Units.ne_zero (AGp.gmPt _ x.val).toMul
        (show g p v x = 0 by rw [← hy, h, map_zero])
      obtain ⟨z,hz⟩ := (AGp.gmPt (tip p v)).surjective (Additive.ofMul (Units.mk0 y hne))
      have ho : ord p v z = 0 := by
        rw [ord_apply, hz]
        change y.order = _
        rw [← order_Lmap (ck p), ← val_cL, hy]
        exact x.property
      refine ⟨⟨z,ho⟩, g_inj p v ?_⟩
      rw [g_base]
      change cL p (AGp.gmPt _ z).toMul.val = _
      rw [hz]
      exact hy
    · rintro ⟨y,rfl⟩
      exact ((units p).frob_base v y).symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
