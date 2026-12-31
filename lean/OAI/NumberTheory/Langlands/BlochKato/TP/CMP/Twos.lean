module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Boot
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Venue.Back
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Stacks

/-!
# The dyadic lower bound

For Tate of order two, write T for the nominal wire. Use arc recovery
at the cubic level. We bound H¹ by T^S modulo diagonal and H² below
by T^S, through the local evaluations.

The elementary arithmetic is factored out into `Signs`: choose at
each place a quadratic global character nontrivial locally. They must
be quiet at the chosen place (for infinite and dyadic, factored through
the cubic level; for the rest they may be locally unramified).
At a special place (think 3) there must be enough local elements killed
by the character but generating the cubic quotient.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open DC Function Finset

open Album Album.Library
open scoped ENNReal Classical

/-- Sign data for dyadic calculation. -/
structure Signs where
  N : Level
  cubic : Cubic N
  χ : VPlace → AbsGal ℚ → Bool
  lc (v) : IsLocallyConstant (χ v)
  mul (v g k) : χ v (g*k) = Bool.xor (χ v g) (χ v k)
  active (v : VPlace) : ∃ σ, χ v (v.loc.galMap σ) = true
  quiet (v : VPlace) :
    (∀ g ∈ N, χ v g = false) ∨
    ∃ q : FinPlace ℚ, q.toPlace = v ∧ 3 ≤ q.p.val ∧
      ∀ τ ∈ AbsGal.inertia q.Comp, χ v (q.loc.galMap τ) = false
  place : VPlace
  reach (g) : ∃ σ, let l := place.loc.galMap σ
                   χ place l = false ∧ l⁻¹*g ∈ N

namespace Venue

variable {E : Point} {W : Nominal E.R} {B : Album W}
variable {S : Finset VPlace} {h : ℝ}
variable (V : Venue B) (c : Scene S h)
variable (A : Coat S) (t : A.dye.Tate 2 1)
section
include t

private lemma trivial_two (g x) : A.dye g x = x := by
  by_cases z : x = 0
  · rw [z,map_zero]
  have e : ({x,0} : Set A.M) = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simp [z,t.card])
  rcases show A.dye g x = x ∨ A.dye g x = 0 from
      show A.dye g x ∈ ({x,0} : Set A.M) from e.symm ▸ Set.mem_univ _ with h | h
  · exact h
  · have m := A.good.mul g⁻¹ g x
    rw [h,map_zero,inv_mul_cancel,A.good.one] at m
    exact (z m).elim

include V

private lemma flat_two (g x) : W.map (A.dye g) x = x := by
  rw [show A.dye g = AddMonoidHom.id _ from AddMonoidHom.ext (trivial_two A t g)]
  exact V.exact.id _ _

private lemma twice (x : W.val A.M) : x+x = 0 := by
  let := Fintype.ofFinite A.M.carrier
  have card : Fintype.card A.M = 2 := by rw [← Nat.card_eq_fintype_card, t.card,pow_one]
  have e : AddMonoidHom.id A.M + AddMonoidHom.id A.M = 0 := by
    ext y
    have z : Fintype.card A.M • y = 0 := card_nsmul_eq_zero
    rw [card,two_nsmul] at z
    exact z
  rw [← V.exact.id A.M x, ← V.exact.add, e, V.exact.zero]

end

local notation "Tape" => (S → W.val A.M)

private lemma cycleShot {n} (p : Packets W A n) (hp : Packets.d p = 0) :
    (V.geo c A).d (V.shoot c A n p) = 0 := by
  rw [shoot_d, hp, map_zero]

private def listen {n} (f : Tape →ₗ[E.R] Packets W A n) (d : ∀ x, Packets.d (f x) = 0) :
    Tape →ₗ[E.R] (V.geo c A).H (n+1) where
  toFun x := (V.geo c A).cls _ (V.shoot c A n (f x))
  map_add' x y := by
    rw [map_add,map_add]
    exact cls_add _ _ (V.cycleShot c A _ (d x)) (V.cycleShot c A _ (d y))
  map_smul' r x := by
    rw [map_smul,map_smul]
    exact cls_smul _ _ _ (V.cycleShot c A _ (d x))

variable (D : Signs) (there : D.place ∈ S)
variable (arcs : B.RecoversArcs) (le : Real.log 3 ≤ h)

private lemma log3 : 0 < Real.log 3 := Real.log_pos (by norm_num)

private lemma echo_zero {r : Echo W A} (hr : Crossed A.dye r)
    (kill : ∀ g ∈ D.N, r g = 0)
    (loc : ∀ σ, let l := D.place.loc.galMap σ
                D.χ D.place l = false → r l = 0)
    (g) : r g = 0 := by
  obtain ⟨σ,e,m⟩ := D.reach g
  rw [← mul_inv_cancel_left (D.place.loc.galMap σ) g, hr.mul,
    loc σ e, kill _ m, map_zero, add_zero]

private def static : Tape →ₗ[E.R] Packets W A 0 where
  toFun z v := ⟨fun _ => z v, IsLocallyConstant.const _, fun _ _ => (V.flat_two A t _ _).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma static_d (z) : Packets.d (V.static A t z) = 0 := by
  funext v
  ext ⟨_,_,_⟩
  exact sub_self (z v)

private abbrev lows : Tape →ₗ[E.R] (V.geo c A).H 1 :=
  V.listen c A _ (V.static_d A t)

include there arcs le in
private lemma lows_surj : Surjective (V.lows c A t) := by
  intro x
  obtain ⟨r,z,f,hr,k,loc,e,hx⟩ := V.back_one c A log3 le (arcs.cubic D.N D.cubic)
    (fun g _ => trivial_two A t g) x
  have zero := echo_zero A D hr k (fun σ _ => by
    have m := loc ⟨D.place,there⟩ σ
    dsimp only at m
    rw [V.flat_two A t, sub_self] at m
    exact m)
  have ez : f = V.static A t z := by
    funext v
    ext ⟨g,_⟩
    rw [e, zero, zero_add]
    rfl
  rw [ez] at hx
  exact ⟨z,hx⟩

private lemma lows_ker :
    E.length (W.val A.M) ≤ E.length (V.lows c A t).ker := by
  let diag : W.val A.M →ₗ[E.R] Tape := LinearMap.pi fun _ => LinearMap.id
  have ok (x) : diag x ∈ (V.lows c A t).ker := by
    change (V.geo c A).cls 1 (V.shoot c A 0 (V.static A t (diag x))) = 0
    rw [kills, cls_zero]
    exact ⟨fun _ => x, IsLocallyConstant.const _, fun _ _ => (V.flat_two A t _ _).symm,
      fun _ _ _ => rfl, fun _ => rfl⟩
  apply E.length_le_of_injective (diag.codRestrict _ ok)
  obtain ⟨v,m⟩ := c.hasPlace
  exact fun _ _ e => congrFun (congrArg Subtype.val e) ⟨v,m⟩

private def wav (x : Tape) (v : ↥S) : Echo W A :=
  fun g => if D.χ v g then x v else 0

include t V in
private lemma crossed (x v) : Crossed A.dye (wav (W := W) A D x v) where
  lc := (D.lc _).comp (fun b => if b then x v else 0)
  mul g k := by
    rw [V.flat_two A t]
    simp only [wav,D.mul]
    cases D.χ v g <;> cases D.χ v k <;> simp [V.twice A t]

include t in
private lemma quiet (x : Tape) (v : ↥S) :
    Quiet A.dye D.N (Real.log 3) v (wav A D x v) := by
  rcases D.quiet v with h | ⟨q,e,p,i⟩
  · exact .inl fun g m => by simp [wav,h g m]
  · exact .inr ⟨trivial_two A t, q,e, Real.log_le_log (by norm_num) (by exact_mod_cast p),
      fun τ m => by simp [wav,i τ m]⟩

private def sweep : Tape →ₗ[E.R] Packets W A 1 where
  toFun x := track (V.crossed A t D x)
  map_add' x y := by
    ext v ⟨g,k,_⟩
    change wav A D (x+y) v k - wav A D (x+y) v g =
      wav A D x v k - wav A D x v g + (wav A D y v k - wav A D y v g)
    have s (g) : wav A D (x+y) v g = wav A D x v g + wav A D y v g := by
      simp only [wav,Pi.add_apply]; split <;> simp
    rw [s,s,add_sub_add_comm]
  map_smul' r x := by
    ext v ⟨g,k,_⟩
    change wav A D (r • x) v k - wav A D (r • x) v g =
      r • (wav A D x v k - wav A D x v g)
    simp [wav, smul_sub, apply_ite (r • ·)]

private lemma sweep_d (x) : Packets.d (V.sweep A t D x) = 0 :=
  funext fun v => d_diff (V.crossed A t D x v) v

private abbrev highs : Tape →ₗ[E.R] (V.geo c A).H 2 :=
  V.listen c A _ (V.sweep_d A t D)

include there arcs le in
private lemma highs_inj : Injective (V.highs c A t D) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let p := V.sweep A t D x
  obtain ⟨y,dy⟩ := (DC.cls_eq_zero _ (V.shoot_p c A p)
    (V.cycleShot c A p (V.sweep_d A t D x))).mp hx
  obtain ⟨r,z,f,hr,k,loc,-⟩ :=
    V.back c (V.crossed A t D x) log3 le (arcs.cubic D.N D.cubic)
      (fun g _ => trivial_two A t g) (quiet A t D x) (-y)
      (by rw [map_neg,dy]; rfl)
  simp only [V.flat_two A t, add_sub_cancel_right, wav] at loc
  have zero := echo_zero A D hr k (fun σ h => by
    simpa [h] using loc ⟨D.place,there⟩ σ)
  funext v
  obtain ⟨σ,h⟩ := D.active v
  change x v = 0
  simpa only [zero,h,↓reduceIte] using (loc v σ).symm

include t there arcs le

private lemma dyadic_le :
    E.length ((V.geo c A).H 1) + E.length (W.val A.M) ≤ E.length ((V.geo c A).H 2) := by
  apply le_trans _ (E.length_le_of_injective _ (V.highs_inj c A t D there arcs le))
  have sum := E.length_surjective _ (V.lows_surj c A t D there arcs le)
  exact (add_le_add le_rfl (V.lows_ker c A t)).trans sum.le

lemma dyadic_lower [SysAPI] [JoinAPI] : Real.log 2 ≤ delta12 (V.geo c A) := by
  have sum := V.dyadic_le c A t D there arcs le
  rw [V.scale.length, logCard, t.card, pow_one, Nat.cast_ofNat] at sum
  have z := ENNReal.toReal_mono (show E.length ((V.geo c A).H 2) ≠ ⊤ from V.finite c A 2) sum
  have n : E.length ((V.geo c A).H 1) ≠ ⊤ := V.finite c A 1
  rw [ENNReal.toReal_add n ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))] at z
  rw [delta12, le_sub_iff_add_le, add_comm]
  exact z

end Venue

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
