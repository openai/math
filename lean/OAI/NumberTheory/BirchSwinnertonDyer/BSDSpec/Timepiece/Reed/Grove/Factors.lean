module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Geometry

/-!
# Linear factors and tensoring test rows

-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Timepiece.Reed

open BSD BSD.Common.Hodge BSD.P3

namespace Grove

variable {p : Nat.Primes}

local notation "P" => Center (Cp p)
local notation "K" => Cp p

abbrev Poly (p : Nat.Primes) (n : ℕ) := Fin (n+1) → Cp p

variable {n : ℕ}

/-- Evaluation row, basis in increasing degree. -/
def row (n : ℕ) (a : P) : Poly p n :=
  fun j => a.vector.1 ^ j.val * a.vector.2 ^ (n-j.val)

def atPoint (a : P) : Poly p n →ₗ[K] K where
  toFun f := ∑ j, f j * row n a j
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_assoc, Finset.mul_sum]

theorem at_eq (f : Poly p n) (a : P) : atPoint a f = ∑ j, f j * row n a j := rfl

theorem at_zero (f : Poly p 0) (a : P) : atPoint a f = f 0 := by
  simp [at_eq, row]

def up : Poly p n →ₗ[K] Poly p (n+1) where
  toFun f := Fin.cons 0 f
  map_add' _ _ := by ext j; cases j using Fin.cases <;> simp
  map_smul' _ _ := by ext j; cases j using Fin.cases <;> simp

def dn : Poly p n →ₗ[K] Poly p (n+1) where
  toFun f := Fin.snoc f 0
  map_add' _ _ := by ext j; cases j using Fin.lastCases <;> simp
  map_smul' _ _ := by ext j; cases j using Fin.lastCases <;> simp

/-- Multiplication by the linear form pairing against `c`. -/
def raise (c : P) : Poly p n →ₗ[K] Poly p (n+1) :=
  c.vector.2 • up - c.vector.1 • dn

theorem raise_apply (c : P) (f : Poly p n) j :
    raise c f j = c.vector.2 * Fin.cons (α := fun _ => K) 0 f j -
      c.vector.1 * Fin.snoc (α := fun _ => K) f 0 j := rfl

theorem at_up (f : Poly p n) (a : P) :
    atPoint a (up f) = a.vector.1 * atPoint a f := by
  rw [at_eq, Fin.sum_univ_succ]
  simp only [up, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero,
    Fin.cons_succ, zero_mul, zero_add]
  rw [at_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [row, Fin.val_succ, Nat.add_sub_add_right, pow_succ]
  ring

theorem at_dn (f : Poly p n) (a : P) :
    atPoint a (dn f) = a.vector.2 * atPoint a f := by
  rw [at_eq, Fin.sum_univ_castSucc]
  simp only [dn, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last,
    Fin.snoc_castSucc, zero_mul, add_zero]
  rw [at_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [row, Fin.val_castSucc, show n + 1 - j.val = (n - j.val) + 1 by omega, pow_succ]
  ring

theorem at_raise (c : P) (f : Poly p n) (a : P) :
    atPoint a (raise c f) = atPoint a f * bracket a c := by
  change atPoint a (c.vector.2 • up f - c.vector.1 • dn f) = _
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, at_up, at_dn, bracket]
  ring

theorem raise_iff (c : P) (f : Poly p n) (U : Submodule (LocalInt K) K) :
    (∀ j, raise c f j ∈ U) ↔ ∀ j, f j ∈ U := by
  have x {z} (h : z ∈ U) : c.vector.1 * z ∈ U :=
    U.smul_mem (⟨_, (valp_nonneg p).mp (primitive c).1⟩ : LocalInt K) h
  have y {z} (h : z ∈ U) : c.vector.2 * z ∈ U :=
    U.smul_mem (⟨_, (valp_nonneg p).mp (primitive c).2.1⟩ : LocalInt K) h
  simp only [raise_apply]
  refine ⟨?_, fun h j => U.sub_mem (y ?_) (x ?_)⟩
  · intro h j
    have step (i : Fin n) : c.vector.2 * f i.castSucc - c.vector.1 * f i.succ ∈ U := by
      have s := h i.castSucc.succ
      rwa [Fin.cons_succ, Fin.succ_castSucc, Fin.snoc_castSucc] at s
    rcases (primitive c).2.2 with hc|hc
    · induction j using Fin.induction with
      | zero =>
        have s := h 0
        rwa [Fin.cons_zero, ← Fin.castSucc_zero, Fin.snoc_castSucc,
          hc, one_mul, mul_zero, zero_sub, Submodule.neg_mem_iff] at s
      | succ i ih =>
        have s := U.sub_mem (y ih) (step i)
        rwa [sub_sub_cancel, hc, one_mul] at s
    · induction j using Fin.reverseInduction with
      | last =>
        have s := h (Fin.last _)
        rwa [Fin.snoc_last, ← Fin.succ_last, Fin.cons_succ,
          hc, one_mul, mul_zero, sub_zero] at s
      | cast i ih =>
        have s := U.add_mem (step i) (x ih)
        rwa [sub_add_cancel, hc, one_mul] at s
  · cases j using Fin.cases <;> simp [h]
  · cases j using Fin.lastCases <;> simp [h]

theorem raise_injective (c : P) :
    Function.Injective (raise (n := n) c) := by
  refine (injective_iff_map_eq_zero _).mpr fun f h => ?_
  simpa [funext_iff] using (raise_iff c f ⊥).mp (by simp [h])

theorem single_at (n : ℕ) (c : P) :
    ∃ j : Fin (n+1), ∀ x, atPoint c (Pi.single j x) = x := by
  suffices ∃ j, row n c j = 1 by
    obtain ⟨j, e⟩ := this
    refine ⟨j, fun x => ?_⟩
    rw [at_eq, Finset.sum_eq_single j]
    · simp [e]
    · intro i _ h; simp [h]
    · simp
  rcases (primitive c).2.2 with h|h
  · exact ⟨Fin.last n, by simp [row, h]⟩
  · exact ⟨0, by simp [row, h]⟩

theorem range_raise (c : P) :
    LinearMap.range (raise (n := n) c) = LinearMap.ker (atPoint c) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker, at_raise]
    simp [bracket, mul_comm]
  rw [LinearMap.finrank_range_of_inj (raise_injective c)]
  have h := (atPoint (n := n+1) c).finrank_range_add_finrank_ker
  obtain ⟨j, hj⟩ := single_at (n+1) c
  rw [LinearMap.range_eq_top.mpr (fun x => ⟨_, hj x⟩)] at h
  have rk (m : ℕ) : Module.finrank K (Poly p m) = m+1 := by simp [Poly]
  rw [finrank_top, Module.finrank_self, rk] at h
  rw [rk]; omega

open Polynomial in
theorem root (hn : 0 < n) (f : Poly p n) : ∃ c, atPoint c f = 0 := by
  by_cases h : f (Fin.last n) = 0
  · refine ⟨.zero true, ?_⟩
    rw [at_eq, Fin.sum_univ_castSucc]
    rw [h, zero_mul, add_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [row, Center.vector, Center.zero, vec, zero_pow (Nat.sub_ne_zero_of_lt j.isLt)]
  let g := ∑ j, monomial j.val (f j)
  have hc : g.coeff n = f (Fin.last n) := by
    rw [finsetSum_coeff, Fin.sum_univ_castSucc]
    simp [coeff_monomial, show ∀ j : Fin n, j.val ≠ n from fun j => j.isLt.ne]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g
    ((show 0 < (n : WithBot ℕ) by exact_mod_cast hn).trans_le
      (le_degree_of_ne_zero (hc.symm ▸ h))).ne'
  obtain ⟨c, u, hx, hy⟩ : ∃ (c : P) (u : K), c.vector.1 = z * u ∧ c.vector.2 = u := by
    rcases le_or_gt ‖z‖ 1 with e|e
    · exact ⟨⟨false, z, e⟩, 1, (mul_one z).symm, rfl⟩
    · exact ⟨⟨true, z⁻¹, by simpa using inv_le_one_of_one_le₀ e.le⟩, _,
        (mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans e))).symm, rfl⟩
  refine ⟨c, ?_⟩
  rw [at_eq, show (0 : K) = g.eval z * u ^ n by rw [hz, zero_mul],
    eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [row, hx, hy, mul_pow, mul_assoc (_ ^ j.val), ← pow_add,
    Nat.add_sub_of_le (by omega : j.val ≤ n), eval_monomial, mul_assoc]

def deep (p : Nat.Primes) (n : ℕ) (b : ℝ) :
    Submodule (LocalInt (Cp p)) (Poly p n) :=
  Submodule.pi Set.univ fun _ => Jump.valModule p _ b

theorem mem_deep {f : Poly p n} {b : ℝ} :
    f ∈ deep p n b ↔ ∀ j, ↑b ≤ valp p (f j) :=
  ⟨fun h j => h j trivial, fun h j _ => h j⟩

theorem deep_raise (c : P) (f : Poly p n) (b : ℝ) :
    raise c f ∈ deep p (n+1) b ↔ f ∈ deep p n b := by
  rw [mem_deep, mem_deep]
  exact raise_iff c f (Jump.valModule p K b)

/-- Homogeneous root factorization; in addition we track the
coefficient valuation through the successive primitive factors. -/
structure Roots (f : Poly p n) (r : Fin n → P) (z : K) : Prop where
  value (a) : atPoint a f = z * ∏ i, bracket a (r i)
  coeff (b) : f ∈ deep p n b ↔ ↑b ≤ valp p z

private theorem roots_zero (f : Poly p 0) (r : Fin 0 → P) : Roots f r (f 0) where
  value _ := by simp [at_zero]
  coeff _ := by simp [mem_deep]

theorem Roots.cons {f : Poly p n} {r z} (h : Roots f r z) (c : P) :
    Roots (raise c f) (Fin.cons c r) z where
  value _ := by
    rw [at_raise, h.value, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  coeff _ := (deep_raise ..).trans (h.coeff _)

theorem exists_roots (f : Poly p n) : ∃ r z, Roots f r z := by
  induction n with
  | zero => exact ⟨_, _, roots_zero f Fin.elim0⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := root (by omega) f
    obtain ⟨g, rfl⟩ : f ∈ LinearMap.range (raise c) := by rwa [range_raise, LinearMap.mem_ker]
    obtain ⟨_, _, h⟩ := ih g
    exact ⟨_, _, h.cons c⟩

theorem exists_poly (r : Fin n → P) (z : K) : ∃ f, Roots f r z := by
  induction n with
  | zero => exact ⟨_, roots_zero (fun _ => z) r⟩
  | succ n ih =>
    obtain ⟨_, h⟩ := ih (Fin.tail r)
    exact ⟨_, by simpa using h.cons (r 0)⟩

local notation "B" => Ball (Cp p)

/-- Points in the chosen chart. (It suffices to test these.) -/
def patch (b : B) : Set P :=
  {a | a.rev = b.center.rev ∧ ↑b.depth ≤ chord p a b.center}

theorem patch_bound {b : B} {a : P} (ha : a ∈ patch b) (c : P) :
    (gain c b : WithTop ℝ) ≤ chord p a c := by
  rw [coe_gain, chord_comm c]
  exact (min_le_min ha.2 le_rfl).trans (chord_min ..)

theorem disc_bound {b : B} {z : K} (hz : z ∈ b.disc p) : ‖z‖ ≤ 1 := by
  change (b.depth : WithTop ℝ) ≤ valp p (z - b.center.z) at hz
  rw [← valp_nonneg p]
  rw [← sub_add_cancel z b.center.z]
  exact (le_min ((WithTop.coe_le_coe.mpr b.nonneg).trans hz)
    ((valp_nonneg p).mpr b.center.integral)).trans (AddValuation.map_add ..)

theorem disc_patch {b : B} {z : K} (hz : z ∈ b.disc p) :
    (⟨b.center.rev, z, disc_bound hz⟩ : P) ∈ patch b := by
  refine ⟨rfl, ?_⟩
  rw [chord_same]; exact hz; rfl

theorem patch_disc {b : B} {a : P} (ha : a ∈ patch b) :
    a.z ∈ b.disc p := by
  have h := ha.2
  rw [chord_same ha.1] at h
  exact h

private theorem space {d t : ℝ} (h : d < t) (s : Finset (WithTop ℝ)) :
    ∃ y : ℝ, d < y ∧ y ≤ t ∧ ∀ x ∈ s, ↑d < x → ↑y ≤ x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨t, h, le_rfl, by simp⟩
  | insert x s _ ih =>
    obtain ⟨y, hy, ht, g⟩ := ih
    by_cases hx : ↑d < x ∧ x < ↑y
    · lift x to ℝ using (hx.2.trans (WithTop.coe_lt_top _)).ne
      refine ⟨x, WithTop.coe_lt_coe.mp hx.1, (WithTop.coe_lt_coe.mp hx.2).le.trans ht, ?_⟩
      intro z hz hz'
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact le_rfl
      · exact hx.2.le.trans (g z hz hz')
    · refine ⟨y, hy, ht, fun z hz hz' => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact le_of_not_gt (fun hh => hx ⟨hz', hh⟩)
      · exact g z hz hz'

theorem patch_witness (b : B) {I : Type} [Fintype I] (r : I → P) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ patch b, ∀ i, chord p a (r i) ≤ ↑(gain (r i) b + ε) := by
  obtain ⟨y, hy, ht, g⟩ := space (lt_add_of_pos_right b.depth hε)
    (Finset.univ.image (fun i => chord p (r i) b.center))
  obtain ⟨z, t, hz, ht₁, ht₂⟩ := Jump.valp_between p hy
  let w := z + b.center.z
  have e : valp p (w - b.center.z) = ↑t := by simpa [w]
  have hw : w ∈ b.disc p := (WithTop.coe_le_coe.mpr ht₁.le).trans e.ge
  let a : P := ⟨b.center.rev, w, disc_bound hw⟩
  have eq : chord p a b.center = ↑t := (chord_same (by rfl)).trans e
  refine ⟨a, disc_patch hw, fun i => ?_⟩
  rcases lt_or_ge (b.depth : WithTop ℝ) (chord p (r i) b.center) with hl|hl
  · have h : (t : WithTop ℝ) < chord p (r i) b.center :=
      (WithTop.coe_lt_coe.mpr ht₂).trans_le (g _ (Finset.mem_image_of_mem _
        (Finset.mem_univ i)) hl)
    have m := chord_min a (r i) b.center
    rw [eq, min_le_iff] at m
    have e' := (gain_le (r i) b).antisymm (le_gain.mpr ⟨le_rfl, hl.le⟩)
    rw [e']
    exact (m.resolve_right h.not_ge).trans (WithTop.coe_le_coe.mpr (ht₂.le.trans ht))
  · have m := chord_min (r i) a b.center
    rw [eq, chord_comm (r i) a, min_le_iff] at m
    apply le_trans _ (WithTop.coe_le_coe.mpr (le_add_of_nonneg_right hε.le))
    rw [coe_gain, min_eq_right hl]
    exact m.resolve_right (hl.trans_lt (WithTop.coe_lt_coe.mpr ht₁)).not_ge

/-- Evaluation test for one variable. -/
def pass (n : ℕ) (b : B) (t : ℝ) : Submodule (LocalInt K) (Poly p n) :=
  ⨅ a ∈ patch b, (Jump.valModule p K t).comap ((atPoint a).restrictScalars _)

theorem mem_pass {f : Poly p n} {b : B} {t : ℝ} :
    f ∈ pass n b t ↔ ∀ a ∈ patch b, ↑t ≤ valp p (atPoint a f) := by
  simp only [pass, Submodule.mem_iInf]
  exact Iff.rfl

theorem Roots.val {f : Poly p n} {r z} (h : Roots f r z) (a : P) :
    valp p (atPoint a f) = valp p z + ∑ i, chord p a (r i) := by
  rw [h.value, AddValuation.map_mul, valp_prod]; rfl

theorem Roots.pass_iff {f : Poly p n} {r z} (h : Roots f r z) (b : B) (t : ℝ) :
    f ∈ pass n b t ↔ ↑(t - ∑ i, gain (r i) b) ≤ valp p z := by
  rw [mem_pass]
  simp only [h.val]
  constructor
  · intro g
    cases eq : valp p z with
    | top => exact le_top
    | coe x =>
      rw [WithTop.coe_le_coe, sub_le_iff_le_add]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let δ := ε / (n+1)
      obtain ⟨a, ha, v⟩ := patch_witness b r (by unfold δ; positivity : 0 < δ)
      have he := (g a ha).trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => v i))
      rw [eq, ← WithTop.coe_sum, ← WithTop.coe_add, WithTop.coe_le_coe,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← add_assoc] at he
      refine he.trans (add_le_add le_rfl ?_)
      unfold δ
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
  · intro g a ha
    have h' := add_le_add g (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => patch_bound ha (r i)))
    rwa [← WithTop.coe_sum, ← WithTop.coe_add, sub_add_cancel] at h'

theorem pass_unit (t : ℝ) : pass n .unit t = deep p n t := by
  ext f
  obtain ⟨_, _, h⟩ := exists_roots f
  rw [h.pass_iff, h.coeff]
  simp [gain_unit]

theorem pass_raise (c : P) (f : Poly p n) (b : B) (t : ℝ) :
    raise c f ∈ pass (n+1) b (t + gain c b) ↔ f ∈ pass n b t := by
  obtain ⟨_, _, h⟩ := exists_roots f
  rw [(h.cons c).pass_iff, h.pass_iff, Fin.sum_univ_succ]
  simp [← sub_sub]

theorem pass_grow {m} (hn : n ≤ m) (c : P) :
    ∃ u : Poly p n →ₗ[K] Poly p m, ∀ b t f,
      u f ∈ pass m b (t + ((m : ℝ) - n) * gain c b) ↔ f ∈ pass n b t := by
  induction m, hn using Nat.le_induction with
  | base => exact ⟨LinearMap.id, by simp⟩
  | succ m _ ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨(raise c).comp u, fun b t f => ?_⟩
    rw [LinearMap.comp_apply, ← hu, ← pass_raise c (u f) b (t + _)]
    push_cast
    ring_nf

private theorem gain_fee (c : P) (a b : B) :
    gain c a ≤ gain c b + (a.depth - contact p a b) := by
  have e : min (gain c a) (contact p a b) ≤ gain c b := by
    refine le_gain.mpr ⟨(min_le_right _ _).trans (contact_right ..), ?_⟩
    rw [WithTop.coe_min]
    exact (min_le_min (le_gain.mp le_rfl).2
      (le_contact.mp le_rfl).2).trans (chord_min ..)
  rcases min_le_iff.mp e with e|e <;> linarith [contact_left a b, gain_le c a]

theorem pass_fee (a b : B) (t : ℝ) :
    pass n a t ≤ pass n b (t - n * (a.depth - contact p a b)) := by
  intro f
  obtain ⟨r, z, h⟩ := exists_roots f
  rw [h.pass_iff, h.pass_iff]
  refine le_trans (WithTop.coe_le_coe.mpr ?_)
  have e := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => gain_fee (r i) a b)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at e
  linarith

theorem points_subset (a b : B) :
    b.points p ⊆ a.points p ↔ contact p a b = a.depth := by
  constructor
  · intro h
    have hc : ↑a.depth ≤ chord p a.center b.center :=
      h (show b.center ∈ b.points p by simp [Ball.points, chord_self])
    suffices a.depth ≤ b.depth from
      (contact_left ..).antisymm (le_contact.mpr ⟨⟨le_rfl, this⟩, hc⟩)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨z, hz, v⟩ := patch_witness b (fun _ : Unit => a.center) hε
    have h' : ↑a.depth ≤ chord p a.center z :=
      h (show z ∈ b.points p by simpa [Ball.points, chord_comm b.center] using hz.2)
    rw [chord_comm] at h'
    exact (WithTop.coe_le_coe.mp (h'.trans (v ()))).trans
      (add_le_add (gain_le ..) le_rfl)
  · intro h z hz
    obtain ⟨⟨_, hd⟩, hc⟩ := le_contact.mp h.ge
    change ↑b.depth ≤ chord p b.center z at hz
    exact (le_min hc ((WithTop.coe_le_coe.mpr hd).trans hz)).trans (chord_min ..)

end Grove

end BSDSpec.Timepiece.Reed

namespace BSDSpec.Timepiece.Reed

open BSD BSD.Common.Hodge BSD.P3

namespace Grove

variable {p : Nat.Primes}

local notation "P" => Center (Cp p)
local notation "K" => Cp p

variable {I : Type} [Fintype I] {n : I → ℕ}

open Classical

/-- A family of test rows in each variable probes all the product rows. -/
def Tested (S : ∀ i, Set (Poly p (n i))) (b : ℝ) (x : ArrayPoly p n) :=
  ∀ r : ∀ i, Poly p (n i), (∀ i, r i ∈ S i) →
    ↑b ≤ valp p (∑ j, x j * ∏ i, r i (j i))

private theorem slice (r : ∀ i, Poly p (n i)) (x : ArrayPoly p n) (i : I) :
    ∃ y : Poly p (n i), ∀ z, (∑ j, x j * ∏ l, Function.update r i z l (j l)) =
      ∑ k, y k * z k := by
  let m j := x j * ∏ l ∈ Finset.univ.erase i, r l (j l)
  refine ⟨fun k => ∑ j, if k = j i then m j else 0, fun z => ?_⟩
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun k j => (if k = j i then m j else 0) * z k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← mul_assoc]
  exact congrArg (fun t => x j * t * z (j i)) (Finset.prod_congr rfl
    (fun l hl => by rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]))

def Probe {m : ℕ} (S : Set (Poly p m)) (b : ℝ) (x : Poly p m) :=
  ∀ r ∈ S, ↑b ≤ valp p (∑ j, x j * r j)

theorem transfer {S T : ∀ i, Set (Poly p (n i))} (d : I → ℝ)
    (h : ∀ i b x, Probe (S i) b x → Probe (T i) (b + d i) x)
    {b : ℝ} {x : ArrayPoly p n} (hs : Tested S b x) :
    Tested T (b + ∑ i, d i) x := by
  suffices ∀ s : Finset I, Tested (fun i => if i ∈ s then T i else S i)
      (b + ∑ i ∈ s, d i) x by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hs
  | insert i s hi ih =>
    intro r hr
    obtain ⟨y, hy⟩ := slice r x i
    have ha : Probe (S i) (b + ∑ j ∈ s, d j) y := by
      intro z hz
      rw [← hy]
      refine ih _ fun j => ?_
      by_cases e : j = i
      · subst j; simpa [hi] using hz
      · simpa [e] using hr j
    have hh := h _ _ _ ha (r i) (by simpa using hr i)
    rw [← hy, Function.update_eq_self] at hh
    rwa [Finset.sum_insert hi, add_comm (d i), ← add_assoc]

theorem shared {S T : ∀ i, Set (Poly p (n i))} (d : I → ℝ)
    (h : ∀ i b x, Probe (S i) b x ↔ Probe (T i) (b + d i) x)
    {b : ℝ} {x : ArrayPoly p n} :
    Tested S b x ↔ Tested T (b + ∑ i, d i) x := by
  refine ⟨transfer d (fun i t y => (h i t y).mp), fun ht => ?_⟩
  have := transfer (T := S) (fun i => -d i)
    (fun i t y => by rw [h]; simp) ht
  simpa using this

def rows (m : ℕ) (b : Ball K) : Set (Poly p m) :=
  row m '' patch b

theorem probe_rows {m : ℕ} (b : Ball K) (t : ℝ) (x : Poly p m) :
    Probe (rows m b) t x ↔ x ∈ pass m b t := by
  simp [Probe, rows, mem_pass, at_eq]

theorem tested_rows (B : I → Ball K) (b : ℝ) (x : ArrayPoly p n) :
    Tested (fun i => rows (n i) (B i)) b x ↔ x ∈ testLat n B b := by
  constructor
  · intro h z hz
    exact h _ (fun i => ⟨_, disc_patch (hz i), rfl⟩)
  · intro h r hr
    choose a ha e using hr
    have he : (fun i => vec (B i).center.rev (a i).z) = fun i => (a i).vector :=
      funext fun i => by rw [← (ha i).1]; rfl
    have hh := h _ (fun i => patch_disc (ha i))
    rw [he] at hh
    simp only [← e]
    exact hh

theorem fee_box {B C : I → Ball K} {b d : ℝ}
    (h : d + ∑ i, (n i : ℝ) * ((B i).depth - contact p (B i) (C i)) ≤ b) :
    testLat n B b ≤ testLat n C d := by
  intro x hx
  have h' : Tested (fun i => rows (n i) (C i))
      (b + ∑ i, -((n i : ℝ) * ((B i).depth - contact p (B i) (C i)))) x := by
    refine transfer _ ?_ ((tested_rows ..).mpr hx)
    intro i t y
    rw [probe_rows, probe_rows, ← sub_eq_add_neg]
    exact fun hy => pass_fee (B i) (C i) _ hy
  rw [tested_rows, Finset.sum_neg_distrib, ← sub_eq_add_neg] at h'
  exact testLat_anti (le_sub_iff_add_le.mpr h) h'

def flags (p : Nat.Primes) (m : ℕ) : Set (Poly p m) :=
  Set.range (fun j => Pi.single j 1)

theorem probe_unit {m : ℕ} (t : ℝ) (x : Poly p m) :
    Probe (rows m .unit) t x ↔ Probe (flags p m) t x := by
  rw [probe_rows, pass_unit, mem_deep]
  simp [Probe, flags, Pi.single_apply]

private theorem prod_single (j k : Box n) :
    (∏ i, (Pi.single (j i) 1 : Poly p (n i)) (k i)) = (if k = j then 1 else 0 : K) := by
  split
  · rename_i h; simp [h]
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem unit_box {b : ℝ} : testLat n (fun _ => Ball.unit) b = ballLat p n b := by
  ext x
  rw [← tested_rows, shared (T := fun i => flags p (n i)) (fun _ => 0)
    (fun i t y => by rw [probe_unit, add_zero]), Finset.sum_const_zero, add_zero, mem_ballLat]
  constructor
  · intro h j
    simpa [prod_single] using h _ (fun i => ⟨j i, rfl⟩)
  · intro h r hr
    choose j hj using hr
    rw [← funext hj]
    simpa [prod_single] using h j

/-! ## Tensoring the multiplication maps -/

def back {m l} (u : Poly p m →ₗ[K] Poly p l) (r : Poly p l) : Poly p m :=
  fun j => ∑ k, u (Pi.single j 1) k * r k

private theorem probe_back {m l} (u : Poly p m →ₗ[K] Poly p l) (S : Set (Poly p l))
    (b : ℝ) (x : Poly p m) :
    Probe (back u '' S) b x ↔ Probe S b (u x) := by
  have h (k) : u x k = ∑ j, x j * u (Pi.single j 1) k := by
    have e : (∑ j, x j • (Pi.single j 1 : Poly p m)) = x := by
      ext; simp [Pi.single_apply]
    simpa using congrArg (fun y => u y k) e.symm
  have e r : ∑ j, x j * back u r j = ∑ k, u x k * r k := by
    simp only [h, back, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  simp [Probe, e]

variable {m : I → ℕ}

def lift (u : ∀ i, Poly p (n i) →ₗ[K] Poly p (m i)) :
    ArrayPoly p n →ₗ[K] ArrayPoly p m where
  toFun x k := ∑ j, x j * ∏ i, u i (Pi.single (j i) 1) (k i)
  map_add' _ _ := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_assoc, Finset.mul_sum]

private theorem tested_lift (u : ∀ i, Poly p (n i) →ₗ[K] Poly p (m i))
    (T : ∀ i, Set (Poly p (m i))) (b : ℝ) (x : ArrayPoly p n) :
    Tested T b (lift u x) ↔ Tested (fun i => back (u i) '' T i) b x := by
  have e (r : ∀ i, Poly p (m i)) :
      ∑ k, lift u x k * ∏ i, r i (k i) =
      ∑ j, x j * ∏ i, back (u i) (r i) (j i) := by
    simp only [lift, LinearMap.coe_mk, AddHom.coe_mk, back, Finset.sum_mul,
      Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib, mul_assoc]
    rw [Finset.sum_comm]
  constructor
  · intro h r hr
    choose y hy ey using hr
    rw [← funext ey, ← e]
    exact h _ hy
  · intro h r hr
    rw [e]
    exact h _ (fun i => ⟨_, hr i, rfl⟩)

theorem raise_box (h : n ≤ m) (c : I → P) :
    ∃ f : ArrayPoly p n →ₗ[K] ArrayPoly p m, ∀ B b x,
      f x ∈ testLat m B (b + ∑ i, ((m i : ℝ) - ↑(n i)) * gain (c i) (B i)) ↔
      x ∈ testLat n B b := by
  choose u hu using fun i => pass_grow (h i) (c i)
  refine ⟨lift u, fun B b x => ?_⟩
  rw [← tested_rows, tested_lift, ← tested_rows]
  refine (shared _ ?_).symm
  intro i t y
  rw [probe_rows, probe_back, probe_rows, hu]

/-! ## Untesting exterior variables -/

def flatten {A C D : Type} (p : Nat.Primes) (e : A ≃ C × D) :
    (A → Cp p) ≃ₗ[Cp p] (D → C → Cp p) where
  toFun x k j := x (e.symm (j, k))
  invFun y i := y (e i).2 (e i).1
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section

variable {J : Type} (a : J → I) (ha : Function.Injective a)

def divide (ha : Function.Injective a) : J ⊕ ↑(Set.range a)ᶜ ≃ I :=
  (Equiv.sumCongr (Equiv.ofInjective a ha) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range a))

def splitPi (ha : Function.Injective a) (M : I → Type) :
    (∀ i, M i) ≃ (∀ j, M (a j)) × (∀ k : ↑(Set.range a)ᶜ, M k) :=
  (Equiv.piCongrLeft' M (divide a ha).symm).trans (Equiv.sumPiEquivProdPi _)

include ha in
theorem split_prod [Fintype J] (f : I → K) :
    ∏ i, f i = (∏ j, f (a j)) * ∏ k : ↑(Set.range a)ᶜ, f k := by
  rw [← (divide a ha).prod_comp, Fintype.prod_sum_type]
  rfl

end

def halves {J : Type} (n : I → ℕ) (a : J → I) (ha : Function.Injective a) :
    Box n ≃ Box (n ∘ a) × Box (fun t : ↑(Set.range a)ᶜ => n t) :=
  splitPi a ha _

private theorem contraction {J : Type} [Fintype J] (a : J → I) (ha : Function.Injective a)
    (r : ∀ i, Poly p (n i)) (x : ArrayPoly p n)
    (k : Box (fun t : ↑(Set.range a)ᶜ => n t))
    (h : ∀ t : ↑(Set.range a)ᶜ, r t = Pi.single (k t) 1) :
    (∑ l, x l * ∏ i, r i (l i)) =
      ∑ l, flatten p (halves n a ha) x k l * ∏ j, r (a j) (l j) := by
  let e := halves n a ha
  have step (l : Box n) :
      x l * ∏ i, r i (l i) =
      x l * ((∏ j, r (a j) ((e l).1 j)) * if (e l).2 = k then 1 else 0) := by
    rw [split_prod a ha, ← prod_single]
    simp only [h]
    rfl
  simp only [step]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single k]
  · simp; rfl
  · intro k' _ h'
    simp [h']
  · simp

variable (p)

theorem pad_box (n : I → ℕ) {J : Type} [Fintype J] (a : J → I)
    (ha : Function.Injective a) :
    ∃ (σ : Type) (_ : Fintype σ)
      (f : ArrayPoly p n ≃ₗ[K] (σ → ArrayPoly p (n ∘ a))),
      Nat.card (Box n) = Nat.card σ * Nat.card (Box (n ∘ a)) ∧
      ∀ B : I → Ball K, {i | B i ≠ .unit} ⊆ Set.range a →
        ∀ b x, x ∈ testLat n B b ↔ ∀ k, f x k ∈ testLat (n ∘ a) (B ∘ a) b := by
  refine ⟨_, inferInstance, flatten p (halves n a ha), ?_, ?_⟩
  · rw [Nat.card_congr (halves n a ha), Nat.card_prod, mul_comm]
  intro B hB b x
  let T i := if i ∈ Set.range a then rows (n i) (B i) else flags p (n i)
  have swap (i : I) (t) (y : Poly p (n i)) :
      Probe (rows (n i) (B i)) t y ↔ Probe (T i) (t + 0) y := by
    rw [add_zero]
    unfold T
    split
    · exact Iff.rfl
    · rename_i hi
      rw [show B i = .unit by by_contra h; exact hi (hB h)]
      exact probe_unit ..
  simp only [← tested_rows]
  rw [shared (fun _ => 0) swap, Finset.sum_const_zero, add_zero]
  have inside (j : J) : T (a j) = rows (n (a j)) (B (a j)) :=
    _root_.ite_eq_left ⟨_, rfl⟩
  have outside (t : ↑(Set.range a)ᶜ) : T t = flags p (n t) := _root_.ite_eq_right t.2
  constructor
  · intro hx k y hy
    obtain ⟨r, e⟩ := (splitPi a ha (fun i => Poly p (n i))).surjective
      (y, fun t => Pi.single (k t) 1)
    have e₁ : (fun j => r (a j)) = y := congrArg Prod.fst e
    have e₂ (t : ↑(Set.range a)ᶜ) : r t = Pi.single (k t) 1 :=
      congrFun (congrArg Prod.snd e) t
    subst y
    rw [← contraction a ha r x k e₂]
    refine hx _ fun i => ?_
    by_cases h : i ∈ Set.range a
    · obtain ⟨j, rfl⟩ := h; rw [inside]; exact hy j
    · let t : ↑(Set.range a)ᶜ := ⟨i, h⟩
      change r t ∈ T t
      rw [outside]
      exact ⟨_, (e₂ t).symm⟩
  · intro hx r hr
    have ex (t : ↑(Set.range a)ᶜ) : r t ∈ flags p (n t) := by rw [← outside]; exact hr t
    choose k e using ex
    rw [contraction a ha r x k (fun t => (e t).symm)]
    exact hx k (fun j => r (a j)) (fun j => by
      have hj := hr (a j)
      rw [inside] at hj
      exact hj)

end Grove

end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
