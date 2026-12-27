module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.LS

/-!
# Regular functions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open LaurentSeries
open scoped PowerSeries

section

variable {A R F L : Type} [CommRing A] [CommRing R] [Field F] [Field L]
  [Algebra A F] [Algebra R L]

open Polynomial in
lemma integral_of_eval (j : F →+* L) {p : L[X]} (hp : p.Monic)
    (hl : ∀ n, p.coeff n ∈ Set.range (j.comp (algebraMap A F)))
    {x : F} (hx : p.eval (j x) = 0) : IsIntegral A x := by
  obtain ⟨r,e,-,hr⟩ := lifts_and_degree_eq_and_monic ((lifts_iff_coeff_lifts p).mpr hl) hp
  rw [← e,← map_map,eval_map,eval₂_at_apply,map_eq_zero,eval_map] at hx
  exact ⟨r,hr,hx⟩

open Polynomial in
lemma integral_pull (j : F →+* L)
    (hA : ∀ r : R, algebraMap _ L r ∈ Set.range (j.comp (algebraMap A F)))
    {x : F} (hx : IsIntegral R (j x)) : IsIntegral A x := by
  obtain ⟨p,hp,e⟩ := hx
  refine integral_of_eval j (hp.map (algebraMap R L)) (fun n => ?_) (by rwa [eval_map])
  rw [coeff_map]; apply hA

end

variable {q : Nat.Primes}

namespace ProbeField

def board : Disk q →ₐ[Cp q] ProbeField q :=
  boundary.comp (IsScalarTower.toAlgHom _ _ _)

lemma board_norm (x : Disk q) : ‖board x‖ = ‖x‖ :=
  (norm_boundary _).trans (DiskFrac.norm_disk x)

lemma board_iso : Isometry (board (q := q)) :=
  AddMonoidHomClass.isometry_of_norm board board_norm

lemma board_X : board Disk.X = z q := rfl

def D (q : Nat.Primes) : Subring (ProbeField q) := board.toRingHom.range

lemma closedD (q) : IsClosed (D q : Set (ProbeField q)) :=
  board_iso.isClosedEmbedding.isClosed_range

lemma board_mem (x : Disk q) : board x ∈ D q := ⟨_,rfl⟩

lemma zD : z q ∈ D q := board_mem _

lemma DE {x} (hx : x ∈ D q) : x ∈ E q :=
  let ⟨_,e⟩ := hx; ⟨_,e⟩

lemma cpD (x : Cp q) : algebraMap _ _ x ∈ D q := ⟨_,board.commutes x⟩

lemma as_board {x} (hx : x ∈ D q) : ∃ a, board a = x := hx

lemma as_boundary {x} (hx : x ∈ E q) : ∃ a, boundary a = x := hx

lemma integral_D {x} (hx : x ∈ D q) : IsIntegral (D q) x :=
  isIntegral_algebraMap (R := D q) (A := ProbeField q) (x := ⟨x,hx⟩)

lemma D_of_integral {x} (hx : x ∈ E q) (ha : IsIntegral (D q) x) : x ∈ D q := by
  obtain ⟨x,rfl⟩ := as_boundary hx
  have : IsIntegral (Disk q) x :=
    integral_pull boundary.toRingHom (fun a : D q => a.property) ha
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  exact board_mem y

end ProbeField

open ProbeField

namespace Spot

open PowerSeries

private lemma place (y : (Cp q)⸨X⸩) :
    ∃ i : Spot q, ∃ x, i.global (toLaurent _ x) = y ∧ ‖constantCoeff x‖ < 1 := by
  rcases LS.dichotomy y with ⟨x,rfl⟩|⟨x,e,v⟩
  swap
  · exact ⟨none,x,by rw [global_none,e,inv_inv],by simp [v]⟩
  let a := constantCoeff x
  rcases le_or_gt ‖a‖ 1 with h|h
  · refine ⟨some (red a),x - C (teich (red a)),?_,?_⟩
    · rw [global_some,map_sub,LS.map_C,add_sub_cancel]
    rw [map_sub,constantCoeff_C]
    exact ((red_self h).close (teich_red _)).mpr rfl
  have hu : IsUnit x := isUnit_iff_constantCoeff.mpr
    (norm_pos_iff.mp (one_pos.trans h)).isUnit
  refine ⟨none,hu.unit⁻¹.val,?_,?_⟩
  · rw [global_none]
    exact (eq_inv_of_mul_eq_one_left (by rw [← map_mul,hu.mul_val_inv,map_one])).symm
  · have : constantCoeff hu.unit⁻¹.val = a⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [show a = constantCoeff x from rfl,← map_mul,hu.val_inv_mul,map_one])
    rw [this,norm_inv]; exact inv_lt_one_of_one_lt₀ h

lemma laur_place {t : (Cp q)⸨X⸩} (ht : Transcendental (Cp q) t) :
    ∃ i : Spot q, ∃ j : (Cp q)⸨X⸩ →ₐ[Cp q] ProbeField q,
      j t = i.edgeBase ∧ E q ≤ j.toRingHom.fieldRange ∧
      ∀ x, IsIntegral (D q) (j x) → 0 ≤ x.order := by
  obtain ⟨i,x,rfl,hx⟩ := place t
  obtain ⟨u,eu⟩ := Disk.to_ps x hx
  let f := (toLaurent _).comp u
  have ef : f Disk.X = toLaurent _ x := congrArg (toLaurent _) eu
  have inj : Function.Injective f := Disk.injective f.toRingHom (fun a _ e => by
    change f _ = f _ at e
    rw [ef,f.commutes] at e
    exact trans_iff.mp ht (i.global a)
      (e.symm ▸ (i.map_global (Algebra.ofId _ _) a).symm))
  let g : DiskFrac q →+* (Cp q)⸨X⸩ := IsFractionRing.lift (g := f.toRingHom) inj
  have eg (a) : g (algebraMap _ _ a) = f a :=
    IsFractionRing.lift_algebraMap (g := f.toRingHom) inj a
  obtain ⟨v,ev⟩ := Ambient.extend (modest_df q) (modest_cp q).laur g boundary.toRingHom
  have ed (a) : v (f a) = board a := (eg a) ▸ ev _
  let j : (Cp q)⸨X⸩ →ₐ[Cp q] ProbeField q :=
    { v with commutes' a := (f.commutes a) ▸ (ed _).trans (board.commutes a) }
  refine ⟨i,j,?_,?_,?_⟩
  · have : j (f Disk.X) = z q := ed _
    rw [i.map_global,← ef,this,edgeBase]
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,ev a⟩
  · intro y hy
    have : IsIntegral ((Cp q)⟦X⟧) y := by
      refine integral_pull j.toRingHom ?_ hy
      intro a
      obtain ⟨b,eb⟩ := as_board a.property
      exact ⟨u b,(ed b).trans eb⟩
    obtain ⟨a,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
    exact ps_order_nonneg a

end Spot

namespace ProbeField

lemma D_unit {a : Disk q} (hu : IsUnit a) : (board a)⁻¹ ∈ D q :=
  ⟨hu.unit⁻¹.val,eq_inv_of_mul_eq_one_left (by change board _ * _ = _; rw [← map_mul,hu.val_inv_mul,map_one])⟩

lemma D_one_sub {x : ProbeField q} (hx : x ∈ D q) (h : ‖x‖ < 1) :
    (1-x)⁻¹ ∈ D q := by
  obtain ⟨a,rfl⟩ := as_board hx
  rw [board_norm] at h
  simpa using D_unit (isUnit_one_sub_of_norm_lt_one h)

lemma D_sub {x : ProbeField q} (hx : x ∈ D q) (c : Cp q) (h : ‖x‖ < ‖c‖) :
    (algebraMap _ _ c - x)⁻¹ ∈ D q := by
  have hp := (norm_nonneg _).trans_lt h
  have n := (map_ne_zero (algebraMap _ (ProbeField q))).mpr (norm_pos_iff.mp hp)
  have h' : ‖algebraMap _ _ (c⁻¹) * x‖ < 1 := by
    rwa [norm_mul,norm_algebraMap',norm_inv,inv_mul_lt_iff₀ hp,mul_one]
  have : algebraMap _ _ c - x = algebraMap _ _ c * (1 - algebraMap _ _ (c⁻¹) * x) := by
    rw [mul_sub,mul_one,map_inv₀,mul_inv_cancel_left₀ n]
  rw [this,mul_inv,← map_inv₀]
  exact mul_mem (cpD _) (D_one_sub (mul_mem (cpD _) hx) h')

def constants (q : Nat.Primes) : Subfield (ProbeField q) :=
  (algebraMap (Cp q) _).fieldRange

lemma closed_const (q) : IsClosed (constants q : Set (ProbeField q)) :=
  (AddMonoidHomClass.isometry_of_norm (algebraMap (Cp q) (ProbeField q))
    (fun _ => norm_algebraMap' ..)).isClosedEmbedding.isClosed_range

lemma constants_F : constants q ≤ F q := by rintro _ ⟨x,rfl⟩; exact cpF x

lemma regular_F_inv {x} (hx : x ∈ F q)
    (h : ∀ i : Spot q, i.shift x ∈ D q)
    (g : ∀ i : Spot q, (i.shift x)⁻¹ ∈ D q) :
    x ∈ constants q := by
  let u := RF.eval (fresh_z q).trans
  obtain ⟨r,e⟩ := RF.of_mem (fresh_z q).trans (by rw [← line_place]; exact hx)
  change u r = x at e
  subst x
  obtain ⟨c,rfl⟩ := RF.const_order r (fun f => by
    obtain ⟨i,j,ej,-,hj⟩ := Spot.laur_place (RF.trans_map f RatFunc.transcendental_X)
    have e : j (f r) = i.shift (u r) := by
      refine RF.ext (j.comp f).toRingHom (i.shift.toRingHom.comp u.toRingHom) ?_ ?_ r
      · intro c
        exact ((j.comp f).commutes c).trans
          ((congrArg i.shift (u.commutes c)).trans (i.shift_cp c)).symm
      · exact ej.trans ((congrArg i.shift (RF.X _)).trans i.shift_z).symm
    refine le_antisymm ?_ (hj _ (integral_D (e.symm ▸ h i)))
    rw [← neg_nonneg,← laur_order_inv]
    exact hj _ (integral_D (by rw [map_inv₀,e]; exact g i)))
  exact ⟨_,(u.commutes c).symm⟩

lemma regular_F {x} (hx : x ∈ F q) (h : ∀ i : Spot q, i.shift x ∈ D q) :
    x ∈ constants q := by
  obtain ⟨c,hc⟩ := NormedField.exists_lt_norm (Cp q) ‖x‖
  have : algebraMap _ _ c - x ∈ constants q := by
    refine regular_F_inv (sub_mem (cpF _) hx) ?_ ?_
    · intro i; rw [map_sub,i.shift_cp]; exact sub_mem (cpD _) (h i)
    · intro i; rw [map_sub,i.shift_cp]
      exact D_sub (h i) c ((i.shiftF.steady _ hx).trans_lt hc)
  exact sub_sub_cancel (algebraMap _ _ c) x ▸ sub_mem ⟨c,rfl⟩ this

end ProbeField
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
