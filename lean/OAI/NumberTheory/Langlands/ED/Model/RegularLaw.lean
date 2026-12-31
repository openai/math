module

public import OAI.NumberTheory.Langlands.ED.Model.ClassicalPoints

/-!
# Regularity of addition

A family of classical points admits coordinates if it's uniformly given
by a triple of scalars in the parameter ring. We'll show this property
is Zariski-locally stable by addition. We translate inputs by 2-torsion
to move into the chord chart.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Model

open _root_.CategoryTheory WeierstrassCurve.Affine
open scoped Classical

variable {A B : CommAlgCat.{0} K0}

def HasCoords (f : (A ⟶ BaseAlg) → G) : Prop :=
  ∃ x t y : A, ∀ φ, Rep (realize (f φ)) (φ x) (φ t) (φ y)

lemma HasCoords.turn {f : (A ⟶ BaseAlg) → G} (h : HasCoords f) :
    HasCoords fun φ => turn (f φ) := by
  obtain ⟨x, t, y, h⟩ := h
  refine ⟨-x, t, algebraMap K0 A I * y, fun φ => ?_⟩
  rw [map_neg, map_mul, show φ _ = I from φ.hom.commutes I]
  exact (h φ).turn

namespace Regular

def r : G := .some 1 0 (good.mpr (by norm_num))

lemma rep_r : Rep (realize r) 1 1 0 := rep_some _

lemma add_r : r + r = 0 := Point.add_self_of_Y_eq (by rw [negY, neg_zero])

lemma shift_special {p : G} {x y} (h : Rep (realize p) x 1 y) :
    Rep (realize (p+r)) (x+1) (x-1) (-2*y) := by
  have e := good.mp h.good
  by_cases he : x = 1
  · subst x
    obtain rfl : y = 0 := by simpa using e
    obtain rfl : p = r := realize_inj (h.eq rep_r)
    rw [add_r, sub_self, mul_zero]
    simpa using rep_zero.scale (Units.mk0 (1+1) (by norm_num))
  have hx : x-1 ≠ 0 := sub_ne_zero.mpr he
  have hm : (0-y)/(1-x) = y/(x-1) := by rw [← neg_sub x, zero_sub, neg_div_neg_eq]
  have hz : (y/(x-1))^2 - 1 - x = (x+1)/(x-1) := by
    field_simp
    linear_combination e
  have g := (rep_r.chord h (Ne.symm he) hm hz).scale (Units.mk0 _ hx)
  rw [add_comm p r]
  convert g using 1
  · change _ = (x-1) * _
    field_simp
  · exact (mul_one _).symm
  · change _ = (x-1)^2 * _
    field_simp; ring

lemma shift {p : G} {x t y} (h : Rep (realize p) x t y) :
    Rep (realize (p+r)) (x+t) (x-t) (-2*y) := by
  cases p with
  | zero =>
    obtain ⟨a, rfl, rfl, rfl⟩ := rep_zero.ratio h
    rw [← Point.zero_def, zero_add]
    simpa using rep_r.scale a
  | some x' y' g =>
    obtain ⟨a, rfl, rfl, rfl⟩ := (rep_some g).ratio h
    rw [← mul_add, ← mul_sub, mul_left_comm (-2)]
    exact (shift_special (rep_some g)).scale a

def Good (a : G) : Prop :=
  a+a = 0 ∧ ∀ {A} {f : (A ⟶ BaseAlg) → G}, HasCoords f → HasCoords fun φ => f φ + a

lemma good_r : Good r := by
  refine ⟨add_r, fun {A f} h => ?_⟩
  obtain ⟨x, t, y, h⟩ := h
  refine ⟨x+t, x-t, -2*y, fun φ => ?_⟩
  rw [map_add, map_sub, map_mul, map_neg, map_ofNat]
  exact shift (h φ)

lemma Good.add {a b} (ha : Good a) (hb : Good b) : Good (a+b) := by
  refine ⟨by rw [add_add_add_comm, ha.1, hb.1, zero_add], fun h => ?_⟩
  simpa only [add_assoc] using hb.2 (ha.2 h)

lemma Good.turn {a} (ha : Good a) : Good (turn a) := by
  refine ⟨by rw [← turn_add, ha.1]; rfl, fun {A f} h => ?_⟩
  have ht := (ha.2 h.turn.turn.turn).turn
  rw [show (fun φ => Model.turn (Model.turn (Model.turn (Model.turn (f φ))) + a)) =
    (fun φ => f φ + Model.turn a) from funext fun φ => by
      rw [turn_add, turn_twice, turn_twice, neg_neg]] at ht
  exact ht

lemma avoid (p q : G) : ∃ a, Good a ∧ p+a ≠ 0 ∧ p+a ≠ q ∧ p+a ≠ -q := by
  let s := turn r
  let S : Finset G := {r+s, r, s, 0}
  have r0 : r ≠ 0 := Point.some_ne_zero _
  have s0 : s ≠ 0 := Point.some_ne_zero _
  have rs : r ≠ s := by
    unfold s r
    rw [turn]
    intro h
    have := (Point.some.inj h).1
    norm_num at this
  have rs0 : r+s ≠ 0 := fun e => rs (add_left_cancel (add_r.trans e.symm))
  have hc : S.card = 4 := by simp [S, rs, rs0, r0, s0]
  have hgood : ∀ a ∈ S, Good a := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl|e|e|e)
    · exact good_r.add good_r.turn
    · exact e.symm ▸ good_r
    · rw [e]; exact good_r.turn
    · rw [e]
      exact ⟨zero_add _, fun h => by simpa⟩
  let T := S.image (p + ·)
  have ht : T.card = 4 := (Finset.card_image_of_injective _ (add_right_injective p)).trans hc
  have hl : ({0, q, -q} : Finset G).card < T.card := by
    rw [ht]
    exact Nat.lt_succ_of_le ((Finset.card_insert_le ..).trans
      (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp))))
  obtain ⟨x, hx, n⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨a, hgood a ha, by simpa using n⟩

lemma chord {f g : (A ⟶ BaseAlg) → G} {x x' y y' : A}
    (h : ∀ φ, Rep (realize (f φ)) (φ x) 1 (φ y))
    (k : ∀ φ, Rep (realize (g φ)) (φ x') 1 (φ y'))
    (hd : IsUnit (x-x')) :
    HasCoords (fun φ => f φ + g φ) := by
  obtain ⟨m, hm⟩ := (hd.dvd : x-x' ∣ y-y')
  let z := m^2-x-x'
  refine ⟨z, 1, m*(x-z)-y, fun φ => ?_⟩
  simp only [z, map_one, map_sub, map_mul, map_pow]
  have ne : φ x - φ x' ≠ 0 := by rw [← map_sub]; exact (hd.map φ.hom).ne_zero
  apply (h φ).chord (k φ) (sub_ne_zero.mp ne) _ rfl
  · rw [div_eq_iff ne, ← map_sub, hm, map_mul, map_sub, mul_comm]

lemma scale {f : (A ⟶ BaseAlg) → G} {x t y : A}
    (h : ∀ φ, Rep (realize (f φ)) (φ x) (φ t) (φ y)) (ht : IsUnit t) :
    ∃ a b : A, a*t=x ∧ ∀ φ, Rep (realize (f φ)) (φ a) 1 (φ b) := by
  obtain ⟨u, rfl⟩ := ht
  refine ⟨↑u⁻¹*x, (↑u⁻¹ : A)^2*y, by rw [mul_comm, ← mul_assoc, Units.mul_inv, one_mul],
    fun φ => ?_⟩
  have g := (h φ).scale (Units.map φ.hom.toMonoidHom u⁻¹)
  change Rep _ (φ _ * _) (φ _ * _) (φ _ ^ _ * _) at g
  simpa only [← map_pow, ← map_mul, Units.inv_mul, map_one] using g

lemma chord' {f g : (A ⟶ BaseAlg) → G} {x x' t t' y y' : A}
    (h : ∀ φ, Rep (realize (f φ)) (φ x) (φ t) (φ y))
    (k : ∀ φ, Rep (realize (g φ)) (φ x') (φ t') (φ y'))
    (hd : IsUnit (t*t'*(x*t'-x'*t))) :
    HasCoords (fun φ => f φ + g φ) := by
  rw [IsUnit.mul_iff, IsUnit.mul_iff] at hd
  obtain ⟨a, b, rfl, ha⟩ := scale h hd.1.1
  obtain ⟨a', b', rfl, ka⟩ := scale k hd.1.2
  rw [show a*t*t'-a'*t'*t = (a-a')*(t*t') by ring, IsUnit.mul_iff] at hd
  exact chord ha ka hd.2.1

lemma det {p q : G} {x x' t t' y y'}
    (h : Rep (realize p) x t y) (k : Rep (realize q) x' t' y')
    (hp : p ≠ 0) (hq : q ≠ 0) (ne : p ≠ q) (ne' : p ≠ -q) :
    t*t'*(x*t'-x'*t) ≠ 0 := by
  have ht : t ≠ 0 := by rintro rfl; exact hp (realize_inj h.origin)
  have ht' : t' ≠ 0 := by rintro rfl; exact hq (realize_inj k.origin)
  rw [(h.normalize ht).some, (k.normalize ht').some] at ne ne'
  exact mul_ne_zero (mul_ne_zero ht ht') (sub_ne_zero.mpr fun e =>
    (Point.X_eq_iff.mp ((div_eq_div_iff ht ht').mpr e)).elim ne ne')

end Regular

/-- Locally, adding two families again admits coordinates. -/
lemma HasCoords.add {f g : (A ⟶ BaseAlg) → G} (hf : HasCoords f) (hg : HasCoords g)
    (φ : A ⟶ BaseAlg) :
    ∃ s : A, φ s ≠ 0 ∧ ∀ {B} (u : A ⟶ B), IsUnit (u s) →
      HasCoords fun ψ => f (u ≫ ψ) + g (u ≫ ψ) := by
  obtain ⟨b, hb, hb0, _⟩ := Regular.avoid (g φ) 0
  obtain ⟨a, ha, ha0, ne, ne'⟩ := Regular.avoid (f φ) (g φ+b)
  obtain ⟨x, t, y, h⟩ := ha.2 hf
  obtain ⟨x', t', y', k⟩ := hb.2 hg
  refine ⟨t*t'*(x*t'-x'*t), ?_, fun u hu => ?_⟩
  · simpa only [map_mul, map_sub] using Regular.det (h φ) (k φ) ha0 hb0 ne ne'
  have hc : HasCoords (fun ψ => (f (u ≫ ψ) + a) + (g (u ≫ ψ) + b)) :=
    Regular.chord' (x := u x) (t := u t) (y := u y) (x' := u x') (t' := u t') (y' := u y')
      (fun _ => h _) (fun _ => k _) (by simpa only [map_mul, map_sub] using hu)
  have hc' := (ha.add hb).2 hc
  convert hc' using 1
  funext ψ
  rw [add_add_add_comm _ a, add_assoc, (ha.add hb).1, add_zero]

end OAI.NumberTheory.Langlands.ED.Model
