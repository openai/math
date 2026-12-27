module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Field.Basic

/-!
# Square classes (additive notation)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two

variable (K : Type) [Field K]

/-- Square classes. -/
def Sq := Additive Kˣ ⧸ (nsmulAddMonoidHom (α := Additive Kˣ) 2).range

namespace Sq

instance : AddCommGroup (Sq K) := by unfold Sq; infer_instance

def mk : Additive Kˣ →+ Sq K :=
  QuotientAddGroup.mk' _

lemma mk_surjective : Function.Surjective (mk K) :=
  QuotientAddGroup.mk'_surjective _

variable {K}

lemma mk_eq_zero (x : Additive Kˣ) : mk K x = 0 ↔ ∃ y, 2 • y = x :=
  QuotientAddGroup.eq_zero_iff _

@[simp] lemma two_nsmul (x : Sq K) : (2 : ℕ) • x = 0 := by
  obtain ⟨a, rfl⟩ := mk_surjective K x
  rw [← map_nsmul, mk_eq_zero]
  exact ⟨_, rfl⟩

@[simp] lemma add_self (x : Sq K) : x + x = 0 :=
  (_root_.two_nsmul x).symm.trans x.two_nsmul

@[simp] lemma neg_eq (x : Sq K) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr x.add_self

lemma add_eq_zero (x y : Sq K) : x + y = 0 ↔ x = y := by
  rw [add_eq_zero_iff_neg_eq, neg_eq]

variable {B : Type} [AddCommGroup B]

/-- Induce a character on square classes from one on units whose
values are killed by 2. -/
def lift (f : Additive Kˣ →+ B) (h : ∀ x, (2 : ℕ) • f x = 0) : Sq K →+ B :=
  QuotientAddGroup.lift _ f (by
    rintro _ ⟨x, rfl⟩
    change f ((2 : ℕ) • x) = 0
    rw [map_nsmul, h])

lemma lift_mk (f : Additive Kˣ →+ B) (h) (x) :
    lift f h (mk K x) = f x :=
  rfl

end Sq

variable {K}

open scoped Classical in
/-- Square class, sending 0 to the trivial class. -/
def sc (x : K) : Sq K :=
  if h : x = 0 then 0 else Sq.mk K (.ofMul (.mk0 x h))

@[simp] lemma sc_zero : sc (0 : K) = 0 :=
  _root_.dite_eq_left rfl

lemma sc_of_ne {x : K} (h : x ≠ 0) :
    sc x = Sq.mk K (.ofMul (.mk0 x h)) :=
  _root_.dite_eq_right h

lemma sc_unit (x : Kˣ) : sc (x : K) = Sq.mk K (.ofMul x) := by
  rw [sc_of_ne x.ne_zero]
  have hx : Units.mk0 _ x.ne_zero = x := Units.ext rfl
  rw [hx]

lemma Sq.exists_rep (x : Sq K) : ∃ a, a ≠ 0 ∧ sc a = x := by
  obtain ⟨u, rfl⟩ := mk_surjective K x
  exact ⟨_, u.toMul.ne_zero, sc_unit _⟩

lemma sc_eq_zero (x : K) : sc x = 0 ↔ IsSquare x := by
  by_cases hx : x = 0
  · rw [hx, sc_zero]
    exact ⟨fun _ => ⟨0, (mul_zero _).symm⟩, fun _ => rfl⟩
  rw [sc_of_ne hx, Sq.mk_eq_zero]
  change (∃ y : Kˣ, y^2 = Units.mk0 x hx) ↔ _
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, by rw [← pow_two, ← Units.val_pow_eq_pow_val, hy]; rfl⟩
  · rintro ⟨y, hy⟩
    refine ⟨.mk0 y (left_ne_zero_of_mul (hy ▸ hx)), Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, pow_two]
    exact hy.symm

@[simp] lemma sc_sq (x : K) : sc (x^2) = 0 :=
  (sc_eq_zero _).2 (.sq x)

@[simp] lemma sc_one : sc (1 : K) = 0 := by simpa using sc_sq (1 : K)

variable {a b : K}

lemma sc_mul (ha : a ≠ 0) (hb : b ≠ 0) :
    sc (a * b) = sc a + sc b := by
  rw [sc_of_ne (mul_ne_zero ha hb), sc_of_ne ha, sc_of_ne hb, Units.mk0_mul, ← map_add]
  rfl

@[simp] lemma sc_inv (x : K) : sc x⁻¹ = sc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [inv_zero]
  rw [← Sq.add_eq_zero, ← sc_mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, sc_one]

lemma sc_div (ha : a ≠ 0) (hb : b ≠ 0) :
    sc (a / b) = sc a + sc b := by
  rw [div_eq_mul_inv, sc_mul ha (inv_ne_zero hb), sc_inv]

lemma sc_mul_of_isSquare (x : K) (hb : b ≠ 0) (hs : IsSquare b) :
    sc (x * b) = sc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_mul]
  rw [sc_mul hx hb, (sc_eq_zero _).mpr hs, add_zero]

lemma sc_eq_iff (ha : a ≠ 0) (hb : b ≠ 0) :
    sc a = sc b ↔ ∃ x, a = b * x ^ 2 := by
  rw [← Sq.add_eq_zero, ← sc_div ha hb, sc_eq_zero]
  simp [isSquare_iff_exists_sq, div_eq_iff hb, mul_comm]

namespace Sq

variable {B : Type} [AddCommGroup B]

lemma ext_sc {f g : Sq K →+ B} (h : ∀ x, x ≠ 0 → f (sc x) = g (sc x)) : f = g := by
  ext c
  obtain ⟨x, hx, rfl⟩ := c.exists_rep
  exact h _ hx

lemma lift_sc (f : Additive Kˣ →+ B) (h) {x} (hx : x ≠ 0) :
    lift f h (sc x) = f (.ofMul (.mk0 x hx)) := by
  rw [sc_of_ne hx, lift_mk]

variable {L M : Type} [Field L] [Field M]

def map (i : K →+* L) : Sq K →+ Sq L :=
  lift ((mk L).comp (MonoidHom.toAdditive (Units.map i.toMonoidHom))) (fun _ => two_nsmul _)

lemma map_mk (i : K →+* L) (x : Kˣ) :
    map i (mk K (.ofMul x)) = mk L (.ofMul (Units.map i.toMonoidHom x)) :=
  rfl

@[simp] lemma map_sc (i : K →+* L) (x : K) :
    map i (sc x) = sc (i x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [sc_of_ne hx, map_mk, ← sc_unit]; rfl

lemma map_map (i : K →+* L) (j : L →+* M) (x : Sq K) :
    map j (map i x) = map (j.comp i) x := by
  obtain ⟨_, _, rfl⟩ := x.exists_rep
  simp

@[simp] lemma map_id (x : Sq K) : map (RingHom.id K) x = x := by
  obtain ⟨_, _, rfl⟩ := x.exists_rep
  simp

def pairMap (i : K →+* L) : Sq K × Sq K →+ Sq L × Sq L :=
  AddMonoidHom.prodMap (map i) (map i)

lemma pairMap_apply (i : K →+* L) (p : Sq K × Sq K) :
    pairMap i p = (map i p.1, map i p.2) :=
  rfl

lemma pairMap_pairMap (i : K →+* L) (j : L →+* M) (p) :
    pairMap j (pairMap i p) = pairMap (j.comp i) p := by
  simp [pairMap_apply, map_map]

end Sq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two
