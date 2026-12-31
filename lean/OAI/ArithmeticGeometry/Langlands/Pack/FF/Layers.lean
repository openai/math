module

public import OAI.ArithmeticGeometry.Langlands.Pack.FF.Atlas

/-!
# Pole layers

Sweeping: layer tests from poles. Either a single pole or a packet
of finite letters used as a single composite radix.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.FF
open Polynomial

variable {k : Type} [Field k]

/-- Pole labels, `none` for infinity. -/
abbrev Place (k : Type) [Field k] := Option (Letter k)

def level (q : Place k) (x : RatFunc k) :=
  match q with
  | none => pole x
  | some r => den x r

def degree (q : Place k) : ℕ :=
  match q with
  | none => 1
  | some r => (root r).natDegree

theorem degree_pos (q : Place k) : 0 < degree q := by
  cases q with
  | none => exact Nat.zero_lt_succ _
  | some r => exact root_deg r

theorem level_mul_degree (q : Place k) (x : RatFunc k) : level q x * degree q ≤ ht x := by
  cases q with
  | none => rw [degree,mul_one]; exact le_max_right ..
  | some r =>
    have h := (tariff k).cost_part (den x) r
    rw [cost_den] at h
    change (level (some r) x : ℝ) * degree (some r) ≤ _ at h
    exact le_trans (by exact_mod_cast h) (le_max_left ..)

theorem level_le (q : Place k) (x : RatFunc k) : level q x ≤ ht x :=
  le_trans (Nat.le_mul_of_pos_right _ (degree_pos q)) (level_mul_degree ..)

/-- Layer tests. At a station, the current layer coefficients can
be read through multiplication, modulo a layer subspace containing
all later effects at upper points and also current effects at weak
points. -/
def Layers (station upper weak : RatFunc k → Prop) (d : ℕ) : Prop :=
  0 < d ∧ (∀ x, station x → upper x) ∧ (∀ x, weak x → upper x) ∧
    ∀ L : ℕ, ∃ P : Fin L × Fin d → k[X],
      LinearIndependent k P ∧ (∀ i, (P i).natDegree ≤ L*d) ∧
      ∀ m : Fin L, ∃ D : Submodule k (RatFunc k),
        (∀ x, station x → ∀ c,
          x * poly (blend (fun i ↦ P (m,i)) c) ∈ D → ∀ i, c i = 0) ∧
        (∀ x, upper x → ∀ n > m, ∀ i, x * poly (P (n,i)) ∈ D) ∧
        ∀ x, weak x → ∀ i, x * poly (P (m,i)) ∈ D

private theorem infinity {t : ℕ} (tp : 0 < t) :
    Layers (k := k) (fun x ↦ pole x = t) (fun x ↦ pole x ≤ t) (fun x ↦ pole x < t) 1 := by
  refine ⟨Nat.zero_lt_succ _, fun _ e ↦ e.le, fun _ h ↦ h.le, fun L ↦ ?_⟩
  let P : Fin L × Fin 1 → k[X] := fun i ↦ X ^ (L - i.1.val)
  have deg m i : (P (m,i)).natDegree = L - m.val := natDegree_X_pow _
  refine ⟨P,?_,?_,?_⟩
  · apply independent_distinct_degrees (fun i ↦ pow_ne_zero _ X_ne_zero)
    rintro ⟨m,i⟩ ⟨n,j⟩ e
    have : L - m.val = L - n.val := (deg m i).symm.trans (e.trans (deg n j))
    exact Prod.ext (show m = n from by omega) (Subsingleton.elim ..)
  · rintro ⟨m,i⟩
    rw [deg,mul_one]
    omega
  intro m
  let h := t + (L - m.val) - 1
  refine ⟨flats k h, ?_, ?_, ?_⟩
  · intro x hx c low i
    change pole _ ≤ h at low
    by_contra nz
    have eq : blend (fun i ↦ P (m,i)) c = C (c i) * P (m,i) := by
      rw [blend,Finset.sum_eq_single i,smul_eq_C_mul]
      · exact fun j _ ne ↦ (ne (Subsingleton.elim ..)).elim
      · exact fun ni ↦ (ni (Finset.mem_univ _)).elim
    have n₁ : C (c i) ≠ 0 := C_ne_zero.mpr nz
    have n₂ : P (m,i) ≠ 0 := pow_ne_zero _ X_ne_zero
    rw [eq,pole_mul_poly (by omega) (mul_ne_zero n₁ n₂),hx,
      natDegree_mul n₁ n₂,natDegree_C,deg] at low
    omega
  · intro x hx n lt i
    exact (pole_mul ..).trans (by rw [pole_poly,deg]; omega)
  · intro x hx i
    exact (pole_mul ..).trans (by rw [pole_poly,deg]; omega)

/-- A layer radix from tokens d, targeted at denominator exponents a+d. -/
private theorem finite {a d : Tokens (Letter k)} {s u w : RatFunc k → Prop}
    {r : ℕ} (degr : (form d).natDegree = r) (pos : 0 < r)
    (su : ∀ x, s x → u x) (wu : ∀ x, w x → u x)
    (st : ∀ x, s x → a+d ≤ den x)
    (up : ∀ x, u x → ∀ i ∈ d.support, den x i ≤ (a+d) i)
    (wk : ∀ x, w x → ∀ i ∈ d.support, den x i ≤ a i) : Layers s u w r := by
  let Q := form d
  have qne : Q ≠ 0 := form_ne d
  refine ⟨pos,su,wu,fun L ↦ ?_⟩
  let P : Fin L × Fin r → k[X] := fun mi ↦ Q ^ mi.1.val * X ^ mi.2.val
  have deg (m : Fin L) (i : Fin r) : (P (m,i)).natDegree = m.val * r + i.val := by
    change (form d ^ m.val * X ^ i.val).natDegree = _
    rw [natDegree_mul (pow_ne_zero _ qne) (pow_ne_zero _ X_ne_zero),
      natDegree_pow,natDegree_X_pow,degr]
  refine ⟨P,?_,?_,?_⟩
  · apply independent_distinct_degrees (fun _ ↦
      mul_ne_zero (pow_ne_zero _ qne) (pow_ne_zero _ X_ne_zero))
    rintro ⟨m,i⟩ ⟨n,j⟩ h
    have e : m.val * r + i.val = n.val * r + j.val := (deg m i).symm.trans (h.trans (deg n j))
    have ij := congrArg (· % r) e
    rw [Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt i.isLt,
      Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt j.isLt] at ij
    rw [ij] at e
    exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right pos (Nat.add_right_cancel e))) (Fin.ext ij)
  · rintro ⟨m,i⟩
    have := Nat.mul_le_mul_right r m.isLt
    rw [Nat.succ_mul] at this
    rw [deg]
    omega
  intro m
  let α := poly (form a) / poly (Q ^ m.val)
  let D := (localRing Q).comap (LinearMap.mulLeft k α)
  have mem (x : RatFunc k) (R : k[X]) :
      x * poly (Q ^ m.val * R) ∈ D ↔ x * poly (form a * R) ∈ localRing Q := by
    have eq : α * (x * poly (Q ^ m.val * R)) = x * poly (form a * R) := by
      rw [map_mul,map_mul]
      rw [mul_left_comm α x,← mul_assoc α]
      rw [show α * poly (Q ^ m.val) = poly (form a) from
        div_mul_cancel₀ _ (poly_ne (pow_ne_zero _ qne))]
    change α * (x * poly (Q ^ m.val * R)) ∈ localRing Q ↔ _
    rw [eq]
  refine ⟨D,?_,?_,?_⟩
  · intro x hx c clean
    change x * poly (blend (fun i ↦ Q ^ m.val * monomials k r i) c) ∈ D at clean
    rw [blend_mul,mem] at clean
    have dvd := reveal (st x hx) clean
    apply blend_faithful (monomials_ind r)
    by_contra nz
    exact (blend_deg pos monomials_deg c).not_ge (degr.ge.trans (natDegree_le_of_dvd dvd nz))
  · intro x hx n lt i
    obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le (show m.val + 1 ≤ n.val from lt)
    change x * poly (Q ^ n.val * _) ∈ D
    rw [eq,pow_add,pow_succ,mul_assoc,mul_assoc,mem]
    refine regular (up x hx) ?_
    rw [form,coin_add]
    exact mul_dvd_mul_left _ (dvd_mul_right ..)
  · intro x hx i
    exact (mem ..).mpr (regular (wk x hx) (dvd_mul_right ..))

theorem layers_single (q : Place k) {t : ℕ} (tp : 0 < t) :
    Layers (fun x ↦ level q x = t) (fun x ↦ level q x ≤ t)
      (fun x ↦ level q x < t) (degree q) := by
  rcases q with _ | r
  · exact infinity tp
  let d := Finsupp.single r 1
  let a := Finsupp.single r (t-1)
  have eq : a+d = Finsupp.single r t :=
    (Finsupp.single_add ..).symm.trans (congrArg _ (by omega))
  refine finite (a := a) (d := d) ?_ (degree_pos _) (fun x h ↦ h.le) (fun x h ↦ h.le)
    ?_ ?_ ?_
  · simp [form,d,degree]
  · intro x h
    rw [eq,Finsupp.single_le_iff]
    exact h.ge
  · intro x h i hi
    rw [← support_single hi,eq,Finsupp.single_eq_same]
    exact h
  · intro x h i hi
    change den x r < t at h
    rw [← support_single hi]
    dsimp only [a]
    rw [Finsupp.single_eq_same]
    omega

def quiet (d : Tokens (Letter k)) (x : RatFunc k) :=
  Disjoint d.support (den x).support

theorem layers_packet (d : Tokens (Letter k)) (pos : 0 < (form d).natDegree) :
    Layers (fun x ↦ Packet d (den x)) (fun x ↦ Packet d (den x) ∨ quiet d x)
      (quiet d) (form d).natDegree := by
  have z {x} (h : quiet d x) {i} (hi : i ∈ d.support) : den x i = 0 :=
    Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hi)
  refine finite (a := 0) rfl pos (fun _ ↦ Or.inl) (fun _ ↦ Or.inr) ?_ ?_ ?_
  · intro x h
    rw [zero_add]
    exact h.le
  · rintro x (st|wk) i hi
    · rw [zero_add,st i hi]
    · simp [z wk hi]
  · exact fun _ h _ hi ↦ (z h hi).le

end OAI.ArithmeticGeometry.Langlands.Pack.FF
