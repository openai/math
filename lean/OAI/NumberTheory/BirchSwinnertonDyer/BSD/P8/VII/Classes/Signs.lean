module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Classes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Classes

open BSDSpec.P8.VII BSD.Common Polynomial Coord Classical

variable {K L : Type} [Field K] [Field L]

attribute [-simp] Multiset.singleton_add

section

variable (θ : Branch K)

/-- Regularized evaluation of x - θ. -/
def value (D : Multiset (Cpt K)) : K :=
  (D.map fun p => symbol θ p.x).prod

@[simp] theorem value_zero : value θ 0 = 1 := rfl

@[simp] theorem value_add (D E : Multiset (Cpt K)) :
    value θ (D + E) = value θ D * value θ E := by simp [value]

@[simp] theorem value_singleton (p : Cpt K) : value θ {p} = symbol θ p.x := by simp [value]

theorem value_ne [Healthy K] (D : Multiset (Cpt K)) : value θ D ≠ 0 := by
  apply Multiset.prod_ne_zero; simp [symbol_ne]

theorem value_map (D : Multiset (Cpt K)) (i : K →+* L) :
    value (θ.map i) (D.map (Cpt.map i)) = i (value θ D) := by
  simp [value, map_multiset_prod, symbol_map]

theorem value_packet {u v : K[X]} (h : u ∣ quintic K - v ^ 2) :
    value θ (packet u v) = delta θ u := by
  rw [delta, ← packet_x h, Multiset.map_map]
  rfl

end

section

variable (θ : Branch K) {g h : Coord K}

/-- Ratio of leading coefficients, at the branch and at infinity. -/
def ratio (g : Coord K) : K :=
  initial θ.point g / g.lead

variable [Healthy K]

theorem ratio_mul (hg : g ≠ 0) (hh : h ≠ 0) :
    ratio θ (g * h) = ratio θ g * ratio θ h := by
  rw [ratio, initial_mul _ hg hh, (pole_lead_mul hg hh).2, ← div_mul_div_comm]
  rfl

theorem ratio_base [Healthy L] (i : K →+* L) (hg : g ≠ 0) :
    ratio (θ.map i) (base i g) = i (ratio θ g) := by
  have e : (θ.map i).point = θ.point.map i := by ext <;> simp
  rw [ratio, e, initial_base i _ hg, lead_base i.injective, ratio, map_div₀]

theorem ratio_const {c : K} (hc : c ≠ 0) :
    ratio θ (emb (C c)) = 1 := by
  simp [ratio, initial_const _ hc, hc]

theorem ratio_vert (x : K) :
    ratio θ (vert x) = if x = θ.x then symbol θ x else -symbol θ x := by
  rw [ratio, initial_vert, vert, lead_emb, leadingCoeff_X_sub_C, div_one]

theorem ratio_star (hg : g ≠ 0) :
    (-1) ^ g.pole * ratio θ (star g) =
    (-1) ^ ord θ.point g * ratio θ g := by
  rw [ratio, ratio, initial_star θ hg, lead_star]
  field_simp

theorem ratio_fiber (D : Multiset (Cpt K)) :
    (-1) ^ D.card * ratio θ (emb (fiberPoly D)) =
      (-1) ^ D.count θ.point * value θ D := by
  induction D using div_induction with
  | zero =>
    simpa using ratio_const θ one_ne_zero
  | add p D ih =>
    have hp : (-1) * ratio θ (vert p.x) =
        (-1) ^ Multiset.count θ.point {p} * symbol θ p.x := by
      rw [ratio_vert, Multiset.count_singleton]
      by_cases h : p.x = θ.x
      · have e := Cpt.eq_or_flip (q := θ.point) h
        rw [branch_flip, or_self] at e
        simp [e]
      · have e : θ.point ≠ p := by rintro rfl; exact h rfl
        simp [h, e]
    rw [Multiset.card_add, Multiset.count_add, fiberPoly_add, map_mul,
      fiberPoly_singleton, ← vert, ratio_mul θ (vert_ne _) (emb_fiber_ne _),
      pow_add, pow_add, mul_mul_mul_comm, Multiset.card_singleton, pow_one,
      hp, ih, value_add, value_singleton, mul_mul_mul_comm]

variable [IsAlgClosed K]

theorem ratio_congr (hg : g ≠ 0) (hh : h ≠ 0) (e : g.zeros = h.zeros) :
    ratio θ g = ratio θ h := by
  obtain ⟨c, hc, rfl⟩ := of_zeros_eq hg hh e
  rw [ratio_mul θ hg (by simp [hc]), ratio_const θ hc, mul_one]

/-- Reciprocity for a principal divisor against x - θ.
Indeed g times its conjugate equals the vertical product for its zero divisor,
up to a constant. -/
theorem ratio_sq (hg : g ≠ 0) : ratio θ g ^ 2 = value θ g.zeros := by
  have e : ratio θ (emb (fiberPoly g.zeros)) = ratio θ (star g) * ratio θ g := by
    have hs : star g ≠ 0 := by simpa
    rw [← ratio_mul θ hs hg]
    apply ratio_congr θ (emb_fiber_ne _) (mul_ne_zero hs hg)
    rw [zeros_fiber, zeros_mul hs hg, zeros_star hg, add_comm]
  have s := ratio_fiber θ g.zeros
  rw [e, card_zeros hg, count_zeros hg, ← mul_assoc, ratio_star θ hg,
    mul_assoc, ← pow_two] at s
  exact mul_left_cancel₀ (by simp) s

end

variable [IsAlgClosed K] [Healthy K]
variable [IsAlgClosed L] [Healthy L]
variable {D E : Multiset (Cpt K)}

section

variable (θ : Branch K)

/-- Ratio, as a function of principal divisors. -/
def root (D : Multiset (Cpt K)) : K :=
  ratio θ (Classical.epsilon fun g : Coord K => g ≠ 0 ∧ D = g.zeros)

theorem root_zeros {g : Coord K} (hg : g ≠ 0) : root θ g.zeros = ratio θ g := by
  obtain ⟨h, e⟩ := Classical.epsilon_spec (of_cl_zero (cl_zeros hg))
  exact ratio_congr θ h hg e.symm

theorem root_sq (h : cl D = 0) : root θ D ^ 2 = value θ D := by
  obtain ⟨g, hg, rfl⟩ := of_cl_zero h
  rw [root_zeros θ hg, ratio_sq θ hg]

theorem root_add (h : cl D = 0) (h' : cl E = 0) :
    root θ (D + E) = root θ D * root θ E := by
  obtain ⟨f, hf, rfl⟩ := of_cl_zero h
  obtain ⟨g, hg, rfl⟩ := of_cl_zero h'
  rw [← zeros_mul hf hg, root_zeros θ (mul_ne_zero hf hg),
    ratio_mul θ hf hg, root_zeros θ hf, root_zeros θ hg]

theorem root_map (i : K →+* L) (h : cl D = 0) :
    root (θ.map i) (D.map (Cpt.map i)) = i (root θ D) := by
  obtain ⟨g, hg, rfl⟩ := of_cl_zero h
  rw [← zeros_base i hg, root_zeros _ (base_ne i hg), root_zeros θ hg, ratio_base θ i hg]

variable {x y : Classes K}

/-- Root of the value on D selected by a half x of its class. -/
def chosen (D : Multiset (Cpt K)) (x : Classes K) : K :=
  root θ (D + (2 : ℕ) • (-x).rep) / value θ (-x).rep

private theorem stable {Z : Multiset (Cpt K)}
    (h : cl (D + (2 : ℕ) • E) = 0) (hZ : cl Z = 0) :
    root θ (D + (2 : ℕ) • E) / value θ E =
      root θ (D + (2 : ℕ) • (E + Z)) / value θ (E + Z) := by
  rw [smul_add, ← add_assoc, root_add θ h (by simp [hZ]), two_smul _ Z,
    root_add θ hZ hZ, ← pow_two, root_sq θ hZ, value_add]
  exact (mul_div_mul_right _ _ (value_ne θ Z)).symm

private theorem van (h : (2 : ℕ) • x = cl D) :
    cl (D + (2 : ℕ) • (-x).rep) = 0 := by simp [h]

theorem chosen_eq (h : (2 : ℕ) • x = cl D) (e : cl E = -x) :
    chosen θ D x = root θ (D + (2 : ℕ) • E) / value θ E := by
  obtain ⟨g, f, hg, hf, he⟩ := cl_eq.mp ((cl_rep _).trans e.symm)
  have h' : cl (D + (2 : ℕ) • E) = 0 := by simp [e, h]
  rw [chosen, stable θ (van h) (cl_zeros hg), he, ← stable θ h' (cl_zeros hf)]

theorem chosen_sq (h : (2 : ℕ) • x = cl D) :
    chosen θ D x ^ 2 = value θ D := by
  rw [chosen, div_pow, root_sq θ (van h), two_smul, value_add, value_add,
    ← pow_two, mul_div_cancel_right₀ _ (pow_ne_zero _ (value_ne θ _))]

theorem chosen_add (h : (2 : ℕ) • x = cl D) (h' : (2 : ℕ) • y = cl E) :
    chosen θ (D + E) (x + y) = chosen θ D x * chosen θ E y := by
  rw [chosen_eq (E := (-x).rep + (-y).rep) θ (by rw [smul_add, h, h', map_add])
      (by simp [add_comm]),
    smul_add, add_add_add_comm, root_add θ (van h) (van h'), value_add, ← div_mul_div_comm]
  rfl

theorem chosen_map (i : K →+* L) (h : (2 : ℕ) • x = cl D) :
    chosen (θ.map i) (D.map (Cpt.map i)) (change i x) = i (chosen θ D x) := by
  rw [chosen, chosen, ← map_neg, rep_change, value_map, map_div₀,
    ← root_map θ i (van h), Multiset.map_add]
  simp [two_smul]

end

abbrev Two (K : Type) [Field K] [IsAlgClosed K] [Healthy K] :=
  ntors (Classes K) 2

section

variable (θ : Branch K)

theorem two_half (t : Two K) : (2 : ℕ) • (t : Classes K) = cl 0 :=
  (ntors.smul_val t).trans (map_zero cl).symm

def bit (t : Two K) : ZMod 2 :=
  if chosen θ 0 t = 1 then 0 else 1

theorem chosen_cases (t : Two K) :
    chosen θ 0 t = 1 ∨ chosen θ 0 t = -1 := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [chosen_sq θ (two_half t), value_zero, one_pow]

theorem chosen_two_add (t s : Two K) :
    chosen θ 0 ((t : Classes K) + s) = chosen θ 0 t * chosen θ 0 s := by
  simpa using chosen_add θ (two_half t) (two_half s)

omit [IsAlgClosed K] in
theorem sign_diff : (-1 : K) ≠ 1 := fun h =>
  Healthy.two_ne K (by linear_combination -h)

theorem bit_add (t s : Two K) : bit θ (t + s) = bit θ t + bit θ s := by
  have : (1 : ZMod 2) + 1 = 0 := by decide
  rcases chosen_cases θ t with e | e <;> rcases chosen_cases θ s with f | f <;>
    simp [bit, chosen_two_add, e, f, sign_diff, this]

end

/-- Even-parity sign vectors identifying two-torsion. -/
def sign : Two K →+ (Branch K → ZMod 2) where
  toFun t θ := bit θ t
  map_add' t s := funext fun θ => bit_add θ t s
  map_zero' := by
    ext θ
    simpa using bit_add θ 0 0

theorem sign_map (i : K →+* L) (t : Two K) (θ : Branch K) :
    sign (ntors.map 2 (change i) t) (θ.map i) = sign t θ := by
  have e := chosen_map θ i (two_half t)
  rw [Multiset.map_zero] at e
  change bit _ _ = bit _ _
  simp [bit, e]
  rw [← map_one i, i.injective.eq_iff]

/-- Kummer evaluation and transformation law. -/
theorem evaluate (θ : Branch K)
    (u v : K[X]) (h : u ∣ quintic K - v ^ 2) (x : Classes K)
    (hx : (2 : ℕ) • x = cl (packet u v)) :
    ∃ z : K, z ^ 2 = delta θ u ∧
      ∀ (σ : K →+* K), σ θ.x = θ.x → u.map σ = u → v.map σ = v →
        ∀ (t : Two K), (t : Classes K) = change σ x - x →
          (σ z = z ↔ sign t θ = 0) := by
  have hsq := (chosen_sq θ hx).trans (value_packet θ h)
  refine ⟨_, hsq, ?_⟩
  intro σ hθ hu hv t ht
  have he : θ.map σ = θ := Branch.ext hθ
  have hz : chosen θ (packet u v) x ≠ 0 := by
    intro e
    exact delta_ne θ u (by rw [← hsq, e]; simp)
  rw [← chosen_map θ σ hx, ← packet_map h, he, hu, hv,
    ← sub_add_cancel (change σ x) x, ← ht]
  have ha := chosen_add θ (two_half t) hx
  rw [zero_add] at ha
  rw [ha]
  change _ ↔ bit θ t = 0
  simp [bit, hz]

def ram (β : Branch K) : Two K :=
  ⟨pt β.point, by
    rw [ntors.mem_iff, two_smul]
    have e := pt_flip β.point
    rw [branch_flip] at e
    exact eq_neg_iff_add_eq_zero.mp e⟩

theorem two_neg (t : Two K) : (t : Classes K) = -(t : Classes K) :=
  eq_neg_iff_add_eq_zero.mpr (by simpa only [two_smul] using ntors.smul_val t)

theorem sign_ram (θ β : Branch K) :
    sign (ram β) θ = if β = θ then 0 else 1 := by
  have e : cl {β.point} = -(ram β : Classes K) := two_neg (ram β)
  have hz := zeros_vert β.point
  rw [branch_flip] at hz
  have hn := symbol_ne θ β.x
  change bit θ (ram β) = _
  rw [bit, chosen_eq θ (two_half _) e, zero_add, two_smul, ← hz,
    root_zeros θ (vert_ne _), ratio_vert, value_singleton, Branch.point_x]
  by_cases h : β = θ
  · simp [h, symbol_ne]
  · have h' : β.x ≠ θ.x := mt Branch.ext h
    simp [h', h, hn, sign_diff]

theorem two_cases (t : Two K) :
    t = 0 ∨ (∃ β, t = ram β) ∨ ∃ β γ, β ≠ γ ∧ t = ram β + ram γ := by
  generalize hd : (t : Classes K).rep = D
  have h : Canonical D := hd ▸ (t : Classes K).canonical
  have ht : (t : Classes K) = cl D := by rw [← hd, cl_rep]
  have he : D = opp D := by
    rw [← hd, ← rep_neg, ← two_neg t]
  have hall (p) (hp : p ∈ D) : ∃ β : Branch K, β.point = p := by
    apply branch_of
    by_contra hn
    have := h.thin.count_flip hp
    rw [_root_.ite_eq_right (flip_ne hn), ← count_opp, ← he] at this
    exact Multiset.count_eq_zero.mp this hp
  have hs := h.size
  interval_cases hsize : D.card
  · left
    rw [Multiset.card_eq_zero.mp hsize, map_zero] at ht
    exact Subtype.ext ht
  · obtain ⟨p, rfl⟩ := Multiset.card_eq_one.mp hsize
    obtain ⟨β, rfl⟩ := hall p (by simp)
    exact .inr (.inl ⟨β, Subtype.ext ht⟩)
  · obtain ⟨p, q, hd'⟩ := Multiset.card_eq_two.mp hsize
    replace hd' : D = {p} + {q} := hd'
    clear hd
    subst D
    obtain ⟨β, rfl⟩ := hall p (by simp)
    obtain ⟨γ, rfl⟩ := hall q (by simp)
    rw [map_add] at ht
    refine .inr (.inr ⟨β, γ, ?_, Subtype.ext ht⟩)
    rintro rfl
    exact h.thin β.point (by simp)

theorem sign_injective : Function.Injective (sign (K := K)) := by
  apply (injective_iff_map_eq_zero sign).mpr
  intro t ht
  rcases two_cases t with e | ⟨β, rfl⟩ | ⟨β, γ, h, rfl⟩
  · exact e
  · have : Nontrivial (Branch K) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Branch.card]; decide)
    obtain ⟨γ, h⟩ := exists_ne β
    simpa [sign_ram, h.symm] using congrFun ht γ
  · simpa [sign_ram, h] using congrFun ht γ

theorem sign_combine (s : Branch K → ZMod 2) (θ : Branch K) :
    sign (∑ β, (s β).val • ram β) θ = (∑ β, s β) + s θ := by
  have he (β) : sign ((s β).val • ram β) θ = s β + if β = θ then s β else 0 := by
    have : s β + s β = 0 := by generalize s β = a; fin_cases a <;> decide
    simp only [map_nsmul, Pi.smul_apply, sign_ram]
    split
    · rw [this, smul_zero]
    · simp
  rw [map_sum, Finset.sum_apply]
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', _root_.ite_eq_left (Finset.mem_univ _)]

theorem sum_five (a : ZMod 2) : (∑ _ : Branch K, a) = a := by
  rw [Finset.sum_const, Finset.card_univ, Branch.card]
  fin_cases a <;> decide

theorem sign_sum (t : Two K) : ∑ θ, sign t θ = 0 := by
  have ha (β : Branch K) : ∑ θ, sign (ram β) θ = 0 := by
    have he (θ) : sign (ram β) θ = 1 - if β = θ then 1 else 0 := by
      rw [sign_ram]
      split <;> simp
    simp_rw [he]
    rw [Finset.sum_sub_distrib, sum_five, Finset.sum_ite_eq,
      _root_.ite_eq_left (Finset.mem_univ _), sub_self]
  rcases two_cases t with rfl | ⟨β, rfl⟩ | ⟨β, γ, _, rfl⟩
  · simp
  · exact ha β
  · simp [Finset.sum_add_distrib, ha]

theorem sign_image (s : Branch K → ZMod 2) :
    (∃ t, sign t = s) ↔ ∑ θ, s θ = 0 := by
  constructor
  · rintro ⟨t, rfl⟩; exact sign_sum t
  · intro h
    exact ⟨_, funext fun θ => (sign_combine s θ).trans (by rw [h, zero_add])⟩

theorem two_card : Nat.card (Two K) = 16 := by
  have h : Function.Bijective (fun p : Two K × ZMod 2 => fun θ => sign p.1 θ - p.2) := by
    constructor
    · rintro ⟨t, a⟩ ⟨u, b⟩ e
      have he (θ) : sign t θ - a = sign u θ - b := congrFun e θ
      have := Finset.sum_congr (s₁ := Finset.univ) rfl (fun θ _ => he θ)
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sign_sum, sign_sum,
        sum_five, sum_five, sub_right_inj] at this
      subst b
      exact Prod.ext (sign_injective (funext fun θ => by simpa using he θ)) rfl
    · intro s
      exact ⟨(_, _), funext fun θ => sub_eq_iff_eq_add'.mpr (sign_combine s θ)⟩
  have := Nat.card_congr (Equiv.ofBijective _ h)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod 2),
    Nat.card_eq_fintype_card (α := _ → _), Fintype.card_fun, ZMod.card, Branch.card] at this
  omega

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Classes
