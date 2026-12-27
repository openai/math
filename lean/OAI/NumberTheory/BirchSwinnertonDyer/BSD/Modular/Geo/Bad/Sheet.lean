module

public import Mathlib.RingTheory.PowerSeries.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Unram
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.PowerAdic
public import Mathlib.Algebra.DualNumber

/-!
# Formal local base at a residue parameter

See [Results](../Results.lean) for how these calculations apply to
Kummer classes at spherical, Iwahori and full level.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

open IsLocalRing PowerSeries

structure SheetData (q : Nat.Primes) where
  S : Type
  [ring : CommRing S]
  [domain : IsDomain S]
  [charZero : CharZero S]
  [isLocal : IsLocalRing S]
  complete : IsAdicComplete (maximalIdeal S) S
  series : S ≃+* PowerSeries (UO q)

variable (q : Nat.Primes)

opaque sheetData : SheetData q :=
  { S := PowerSeries (UO q)
    charZero := ⟨fun m n h => by simpa using congrArg constantCoeff h⟩
    complete := adic_ps _
    series := RingEquiv.refl _ }

/-- An opaque copy of the formal power series ring in one variable
over the completed unramified integers. -/
@[expose] def Sheet : Type := (sheetData q).S

namespace Sheet

instance : CommRing (Sheet q) := (sheetData q).ring
instance : IsDomain (Sheet q) := (sheetData q).domain
instance : CharZero (Sheet q) := (sheetData q).charZero
instance : IsLocalRing (Sheet q) := (sheetData q).isLocal
instance : IsAdicComplete (maximalIdeal (Sheet q)) (Sheet q) := (sheetData q).complete

def series : Sheet q ≃+* PowerSeries (UO q) := (sheetData q).series

instance : HenselianLocalRing (Sheet q) where
  is_henselian f hm x hx hd := HenselianRing.is_henselian f hm x hx (hd.map _)

/-- Variable. -/
def w : Sheet q := (series q).symm X

def ground : UO q →+* Sheet q :=
  (series q).symm.toRingHom.comp C

/-- Specialize to residue center. -/
def center : Sheet q →+* kq q :=
  (unred.comp constantCoeff).comp (series q).toRingHom

lemma series_w : series q (w q) = X := (series q).apply_symm_apply _

lemma series_ground (a : UO q) : series q (ground q a) = C a :=
  (series q).apply_symm_apply _

lemma center_series (s : Sheet q) :
    center q s = unred (constantCoeff (series q s)) := by rfl

lemma center_ground (a : UO q) : center q (ground q a) = unred a := by
  rw [center_series,series_ground,constantCoeff_C]

lemma center_w : center q (w q) = 0 := by
  rw [center_series,series_w,constantCoeff_X,map_zero]

lemma center_q : center q q.val = 0 := by
  rw [map_natCast,CharP.cast_eq_zero]

/-- Teichmüller lift. -/
def lift : kq q →*₀ Sheet q :=
  (ground q).toMonoidWithZeroHom.comp unteich

lemma lift_def (x : kq q) : lift q x = ground q (unteich x) := by rfl

lemma center_lift (x : kq q) : center q (lift q x) = x := by
  rw [lift_def,center_ground,unred_unteich]

lemma center_surj : Function.Surjective (center q) := fun x => ⟨_,center_lift q x⟩

lemma unit_iff (s : Sheet q) : IsUnit s ↔ center q s ≠ 0 :=
  unit_iff_of_local (center q) (center_surj q) s

lemma base_step (s : Sheet q) :
    ∃ (a : UO q) (s' : Sheet q), s = w q * s' + ground q a := by
  let f := series q s
  refine ⟨constantCoeff f,(series q).symm (mk (fun n => coeff (n+1) f)), ?_⟩
  apply (series q).injective
  rw [map_add,map_mul,series_w,series_ground,RingEquiv.apply_symm_apply,mul_comm]
  exact eq_shift_mul_X_add_const f

lemma params (s : Sheet q) (h : center q s = 0) :
    ∃ b c : Sheet q, s = w q * b + q.val * c := by
  obtain ⟨a,b,rfl⟩ := base_step q s
  rw [map_add,map_mul,center_w,center_ground,zero_mul,zero_add] at h
  obtain ⟨c,rfl⟩ := unred_zero.mp h
  rw [map_mul,map_natCast]
  exact ⟨_,_,rfl⟩

variable {q}

/-- Parameter near a residue value. -/
@[expose] def spot (x : kq q) : Sheet q := lift q x + w q

lemma center_spot (x : kq q) : center q (spot x) = x := by
  rw [spot,map_add,center_lift,center_w,add_zero]

def first (q : Nat.Primes) : Sheet q →+* DualNumber (kq q) where
  toFun s := ⟨center q s,unred (coeff 1 (series q s))⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp [coeff_one_mul,center_series]
      ring

lemma first_fst (s : Sheet q) : (first q s).fst = center q s := by rfl

lemma first_w : first q (w q) = ⟨0,1⟩ := by
  ext
  · exact center_w q
  · change unred (coeff 1 _) = 1
    rw [series_w,coeff_one_X,map_one]

lemma first_spot (x : kq q) : first q (spot x) = ⟨x,1⟩ := by
  ext
  · exact center_spot x
  · change unred (coeff 1 _) = 1
    simp [spot,lift_def,series_w,series_ground]

def gal (σ : Gq q) : Sheet q →+* Sheet q :=
  (series q).symm.toRingHom.comp <|
    (PowerSeries.map (MulSemiringAction.toRingHom _ (UO q) σ)).comp (series q).toRingHom

lemma series_gal (σ : Gq q) (s : Sheet q) :
    series q (gal σ s) =
      PowerSeries.map (MulSemiringAction.toRingHom _ (UO q) σ) (series q s) :=
  (series q).apply_symm_apply _

lemma gal_w (σ : Gq q) : gal σ (w q) = w q :=
  (series q).injective (by rw [series_gal,series_w,map_X])

lemma gal_ground (σ : Gq q) (a : UO q) : gal σ (ground q a) = ground q (σ • a) :=
  (series q).injective (by rw [series_gal,series_ground,map_C,series_ground];rfl)

lemma gal_lift (σ : Gq q) (x : kq q) : gal σ (lift q x) = lift q (σ • x) := by
  rw [lift_def,lift_def,gal_ground,unteich_gq]

lemma gal_spot (σ : Gq q) (x : kq q) : gal σ (spot x) = spot (σ • x) := by
  rw [spot,spot,map_add,gal_lift,gal_w]

lemma center_gal (σ : Gq q) (s : Sheet q) : center q (gal σ s) = σ • center q s := by
  obtain ⟨a,s,rfl⟩ := base_step q s
  simp [gal_w,gal_ground,center_w,center_ground,unred_gq]

section Eval

variable {K : Type} [NormedField K] [IsUltrametricDist K]

lemma eval_ext {α β : Sheet q →+* K}
    (hα : ∀ s, ‖α s‖ ≤ 1) (hβ : ∀ s, ‖β s‖ ≤ 1)
    (ht : ‖α (w q)‖ < 1) (hw : α (w q) = β (w q))
    (hc : ∀ a, α (ground q a) = β (ground q a)) :
    α = β := by
  have aux (n : ℕ) (s : Sheet q) : ‖α s - β s‖ ≤ ‖α (w q)‖ ^ n := by
    induction n generalizing s with
    | zero =>
      rw [pow_zero,sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max ..).trans
        (max_le (hα s) (by rw [norm_neg]; exact hβ s))
    | succ n ih =>
      obtain ⟨a,s,rfl⟩ := base_step q s
      rw [map_add,map_add,hc,add_sub_add_right_eq_sub,map_mul,map_mul,
          ← hw,← mul_sub,norm_mul,pow_succ']
      exact mul_le_mul_of_nonneg_left (ih s) (norm_nonneg _)
  ext s
  by_contra he
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr he)) ht
  exact hn.not_ge (aux n s)

end Eval
end Sheet

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
