module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Cert
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Zone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Region.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Localize.Estimate.Estimate

/-!
# Localization: cost estimate

`Localize.adjust_cost` bounds the pole of the controlled motion after
undoing the desired gate. At each archimedean place, split the spectator
matrix into rectangles indexed by a source cell and a target cell. The
certificate already bounds the cost on far rectangles. On a near rectangle,
recenter both controls at a label in the source cell. Only shifts by
differences of nearby labels remain. The bound on how many cells can be
near each cell controls the sum of these shift costs.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo

open _root_.CategoryTheory CategoryTheory MonoidalCategory
open SharedCat P2 P2.H
open scoped RHom

variable {A : Arith} {X X' M M' V N : A.C}
variable {ι : Type} [Fintype ι]
variable {k : Knob} {s : Stage k} {K : Level}
variable {α Y : Type} [AddCommGroup Y]

section
variable [Shifts A] {b : BinGame s K Y}

@[expose] public def Mask.adjust (m : Mask V N α b)
    (β : α → Fin s.r) (y : ι → Y) (B : Blocks ι (End M)) (R : RIso M M) (e : Y) :
    RIso ((V ⊗ N) ⊗ M) ((V ⊗ N) ⊗ M) :=
  let S := RIso.map (B.console fun i ↦ m.gate (fun a ↦ (β a).val • y i))
  let T := (RIso.map (m.gate (fun a ↦ (β a).val • e))).right M
  T⁻¹ * (S⁻¹ * R.left _ * S)
end

namespace Localize

section Price

def price (m : Meter A) (i : RIso X X') (x : RHom X X) : ℝ :=
  (i.conj x).pole m

variable (m : Meter A) (i : RIso X X') (j : RIso M M')

lemma cost [Bundle X'] : Estimate.Cost (price m i) where
  nonneg _ := RHom.pole_nonneg ..
  zero := by simp [price]
  add _ _ := by rw [price, map_add]; exact RHom.pole_add_le ..
  mul _ _ := by rw [price, map_mul]; exact RHom.pole_mul_le ..

lemma price_left [Bundle X'] [Bundle M'] (hx : mass X = 1) (r : RHom M M) :
    price m (i.tensor j) (r.left X) = price m j r := by
  rw [price, RIso.tensor_conj_left, RHom.pole_left, ← i.mass_eq, hx, one_mul, price]

structure Between (d : Depth A) : Prop where
  low : i.hom.debt m d 0 = 0
  high : i.inv.debt m 0 0 = 0

lemma price_le [Bundle X] [Bundle X'] (d : Depth A) (hi : Between m i d)
    (f : RHom X X) : price m i f ≤ f.debt m 0 d := by
  rw [price, RIso.conj_apply, ← RHom.debt_self m 0]
  refine (RHom.debt_comp_le m _ 0 _ _ _).trans ?_
  rw [hi.high, zero_add]
  exact (RHom.debt_comp_le m _ d _ _ _).trans (by rw [hi.low, add_zero])

lemma between_lattice (d : Depth A) (Z : Subobject X) (h : liftCut Z = ⊤)
    (l : d.down X ≤ Z) : Between m (RIso.lattice Z h).symm d where
  low := RHom.debt_of_carries _ _ (Carries.to_zero_iff.mpr ⟨Z.factorThru _ (Subobject.image_le_iff.mp l), by
    apply (RIso.lattice Z h).gen.eq_comp_inv.mpr
    change _ ≫ A.η.map Z.arrow = _
    rw [← A.η.map_comp, Z.factorThru_arrow]⟩)
  high := RHom.debt_of_carries _ _ (.map Z.arrow)

variable [Bundle X] [Bundle X'] [Bundle M']

lemma middle_le (d : Depth A) (hi : Between m i d) (f : RHom (X ⊗ M) (X ⊗ M)) :
    price m (i.tensor j) f ≤ (((RIso.refl X).tensor j).conj f).debt m 0 d := by
  have k : Between m (i.tensor (RIso.refl M')) d :=
    ⟨by change (i.hom.right _).debt .. = 0; rw [RHom.debt_right, hi.low, zero_mul],
     by change (i.inv.right _).debt .. = 0; rw [RHom.debt_right, hi.high, zero_mul]⟩
  have z := price_le m _ d k (((RIso.refl X).tensor j).conj f)
  rw [price, ← RIso.trans_conj, RIso.tensor_trans, RIso.refl_trans, RIso.trans_refl] at z
  exact z

variable (B : Blocks ι (End M)) (B' : Blocks ι (End M'))
variable (g : Y → (X ≅ X)) (a b : ι → Y)

def gate (y : Y) : RHom X X := RHom.map (g y).hom
def panel : RHom (X ⊗ M) (X ⊗ M) :=
  (B.whisker X).rat.control (fun i ↦ (gate g (a i)).right M)

def swing (r : RHom M M) : RHom (X ⊗ M) (X ⊗ M) :=
  panel B g (-b) * r.left X * panel B g a

omit [Bundle X] [AddCommGroup Y] in
lemma panel_eq : panel B g a = (RIso.map (B.console (g ∘ a))).hom :=
  (B.map_console_control _).symm

variable (hj : ∀ k, j.conj (B.rat.p k) = B'.rat.p k)

include hj

lemma buffer_le {d : Depth A} (hi : Between m i d) (hx : mass X = 1) (r : RHom M M) :
    price m (i.tensor j) (swing B g a b r) ≤ (j.conj r).debt m 0 d := by
  apply (middle_le m i j _ hi _).trans
  have zero (v : ι → Y) (s) :
      (((RIso.refl X).tensor j).conj (panel B g v)).debt m s s = 0 := by
    rw [panel_eq, B.conj_map_console hj (fun k ↦ RIso.refl_conj _), RHom.debt_self]
    exact RHom.pole_map ..
  rw [swing, map_mul, map_mul, RIso.tensor_conj_left]
  apply (RHom.debt_mul_le m _ 0 _ _ _).trans
  rw [zero, add_zero]
  apply (RHom.debt_mul_le m _ d _ _ _).trans
  rw [zero, zero_add, RHom.debt_left, hx, one_mul]

omit [Bundle X] [AddCommGroup Y] in
lemma near_piece (y : Y) (k) :
    price m (i.tensor j) ((gate g y).right M * (B.whisker X).rat.p k) ≤
      price m i (gate g y) * (B'.rat.p k).rank := by
  rw [price, B.whisker_rat_p, RHom.mul_def, RHom.left_comp_right, RIso.tensor_conj, hj]
  apply (RHom.pole_tensor_le ..).trans
  rw [show (B'.rat.p k).pole m = 0 from RHom.pole_map .., mul_zero, add_zero, price]

/-- Local criterion: size on the first tensor factor is charged by price i;
the second tensor factor already supplies rectangles with debt estimates. -/
lemma local_cost {d : Depth A} (hi : Between m i d) (hx : mass X = 1) (hm : mass M = 1)
    (g₀ : g 0 = Iso.refl X) (g₁ : ∀ x y, g (x+y) = g y ≪≫ g x)
    (r : RHom M M)
    {S T : Type} [Finite S] [Finite T] (s : ι → S) (t : ι → T) (p : S → T → Prop)
    {val : ℝ} (vs : ∀ x, (Nat.card {y // p x y} : ℝ) ≤ val)
    (vt : ∀ y, (Nat.card {x // p x y} : ℝ) ≤ val)
    {ε : ℝ} (he : 0 ≤ ε)
    (cheap : ∀ u v, p (s u) (t v) →
      price m i (gate g (a u - b v)) ≤ ε ∧ price m i (gate g (b v - a u)) ≤ ε)
    {δ : ℝ} (hd : 0 ≤ δ)
    (far : ∀ x y, ¬ p x y →
      (j.conj (B.rat.sel (t ⁻¹' {y}) * r * B.rat.sel (s ⁻¹' {x}))).debt m 0 d ≤ δ) :
    price m (i.tensor j) (swing B g a b r) ≤
      (Nat.card S : ℝ) * Nat.card T * (price m j r + δ) + 3 * val * ε := by
  have hu : Estimate.Shifts (B.whisker X).rat (r.left X) (fun y ↦ (gate g y).right M) :=
    { zero := by rw [gate, g₀]; simp
      add := fun x y ↦ by rw [← RHom.right_mul, gate, g₁, Iso.trans_hom, RHom.map_comp]; rfl
      proj := fun _ _ ↦ by rw [B.whisker_rat_p]; exact RHom.commute_right_left ..
      mid := fun _ ↦ RHom.commute_right_left .. }
  have goal := Estimate.bound (a := a) (b := b) (cost m (i.tensor j)) hu
    (w := fun k ↦ ε * (B'.rat.p k).rank) (fun _ ↦ mul_nonneg he (RHom.rank_nonneg _)) s t p vs vt
  rw [price_left _ _ _ hx, ← Finset.mul_sum, B'.sum_rank_rat_p, ← j.mass_eq, hm, mul_one] at goal
  refine goal (fun u v h k ↦ ?_) hd fun x y h ↦ ?_
  · have piece (z : Y) (hz : price m i (gate g z) ≤ ε) :=
      (near_piece m i j B B' g hj z k).trans
        (mul_le_mul_of_nonneg_right hz (RHom.rank_nonneg _))
    exact ⟨piece _ (cheap _ _ h).1, piece _ (cheap _ _ h).2⟩
  · rw [B.whisker_rat_sel, B.whisker_rat_sel, ← RHom.left_mul, ← RHom.left_mul]
    exact (buffer_le m i j B B' g a b hj hi hx _).trans (far _ _ h)

end Price

lemma quiet_neg {b : BinGame s K Y} {d} {v} {y}
    (h : b.Quiet d v y) : b.Quiet d v (-y) := by
  unfold BinGame.Quiet
  have eq : {z // b.bin v z ≠ b.bin v (z + -y)} ≃ {z // b.bin v z ≠ b.bin v (z + y)} :=
    Equiv.subtypeEquiv (Equiv.addRight (-y)) (fun z ↦ by
      change _ ↔ b.bin v (z + -y) ≠ b.bin v ((z + -y) + y)
      rw [neg_add_cancel_right, ne_comm])
  rw [Nat.card_congr eq]
  exact h

variable [Shifts A] {b : BinGame s K Y}
variable (m : Mask V N α b) (β : α → Fin s.r)

def keyed (e : Y) := m.gate (fun a ↦ (β a).val • e)

lemma keyed_zero : keyed m β 0 = Iso.refl _ := by
  simp [keyed, ← m.gate_zero]; rfl

lemma keyed_add (x y) : keyed m β (x+y) = keyed m β y ≪≫ keyed m β x := by
  rw [add_comm, keyed, keyed, keyed, ← m.gate_add]
  congr 1; funext; exact smul_add ..

lemma adjust_eq (y : ι → Y) (B : Blocks ι (End M)) (R : RIso M M) (e : Y) :
    (m.adjust β y B R e).hom = swing B (keyed m β) y (fun i ↦ y i + e) R.hom := by
  let S := RIso.map (B.console (keyed m β ∘ y))
  let T := (RIso.map (keyed m β e)).right M
  have h : T⁻¹ * S⁻¹ = RIso.map (B.console (fun i ↦ keyed m β (-(y i + e)))) := by
    rw [← mul_inv_rev]
    apply inv_eq_of_mul_eq_one_right
    rw [show T = RIso.map (B.console (fun _ ↦ keyed m β e)) by
      rw [B.console_const, RIso.map_whiskerRightIso]]
    unfold S
    simp only [RIso.mul_def, ← RIso.map_trans, B.console_trans, Function.comp_apply, ← keyed_add]
    simp [keyed_zero]; rfl
  change (T⁻¹ * (S⁻¹ * _ * S)).hom = _
  rw [← mul_assoc, ← mul_assoc, h, RIso.mul_hom, RIso.mul_hom, RIso.left_hom, swing, panel_eq, panel_eq]
  rfl

@[expose] public def tab (s : Stage k) (d : Grain) : ℝ :=
  let w := strength s
  let z := s.P ^ (-3 * d.c k)
  (s.P ^ d.c k)^2 * (10*w*z + 100*w*z) +
    3 * s.P ^ d.x k * (w * s.P ^ (-10 * d.x k))

lemma collect {d : Grain} (f : RHom X X) (r : RHom M M) (δ : IPlace K → ℝ)
    (hr : r.pole ⊤ ≤ 10 * strength s * s.P ^ (-3 * d.c k))
    (budget : ∑' v, δ v ≤ 100 * strength s * s.P ^ (-3 * d.c k))
    (res : ∀ m : Meter A, m.cost (buffer A s) = 0 → f.pole m ≤ r.pole m)
    (arch : ∀ v : IPlace K,
      let m := (A.shiftAt K (.infinite v)).zone
      f.pole m ≤ (s.P ^ d.c k)^2 * (r.pole m + δ v) +
        3 * s.P ^ d.x k * (K.mass (.infinite v) * strength s * s.P ^ (-10 * d.x k))) :
    f.pole ⊤ ≤ tab s d := by
  let := Fintype.ofFinite (IPlace K)
  let H := Region.arch A K
  have pair : ((Finset.univ : Finset (IPlace K)) : Set _).Pairwise (fun i j ↦
      (H.shift i).Coprm (H.shift j)) :=
    fun _ _ _ _ ↦ H.coprm
  let m := Shift.residual Finset.univ H.shift
  have zero : m.cost (buffer A s) = 0 := by
    rw [buffer, ← Region.sum_arch A K]
    exact Shift.residual_cost_sum ..
  have factor : 1 ≤ (s.P ^ d.c k)^2 := by
    apply one_le_pow₀ (Real.one_le_rpow s.one_lt_P.le _)
    cases d <;> simp only [Grain.c, Grain.x] <;> positivity
  have wt : ∑ v : IPlace K, K.mass (.infinite v) = 1 := by
    simpa using Region.sum_weight_arch A K
  change ∀ v, f.pole (H.shift v).zone ≤
    (s.P ^ d.c k)^2 * (r.pole (H.shift v).zone + δ v) +
      3 * s.P ^ d.x k * (K.mass (.infinite v) * strength s * s.P ^ (-10 * d.x k)) at arch
  rw [f.pole_split pair]
  refine (add_le_add ((res m zero).trans (le_mul_of_one_le_left (RHom.pole_nonneg ..) factor))
    (Finset.sum_le_sum fun v _ ↦ arch v)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
    wt, one_mul, Finset.sum_add_distrib, ← add_assoc, ← mul_add, ← add_assoc (r.pole m),
    ← r.pole_split pair]
  rw [tsum_fintype] at budget
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hr budget) (sq_nonneg _)) le_rfl

variable {d : Grain} {y : ι → Y} {B : Blocks ι (End M)} {R : RIso M M} {e : Y}
    {off : SimpleScore (Cut M)}
    [Bundle (V ⊗ N)] [Bundle M]
    {Z : Subobject (V ⊗ N)} {P : Subobject M} {δ : IPlace K → ℝ}

public lemma adjust_cost (hw : MaskWitness b m.gate m.W Z)
    (h : CertWitness b d y B off R e P δ)
    (hx : mass (V ⊗ N) = 1) (hm : mass M = 1) :
    (((RIso.lattice Z hw.full).symm.tensor (RIso.lattice P h.full).symm).conj
      (m.adjust β y B R e).hom).pole ⊤ ≤ tab s d := by
  let i := (RIso.lattice Z hw.full).symm
  let j := (RIso.lattice P h.full).symm
  let B' := h.split.cut
  have hj k : j.conj (B.rat.p k) = B'.rat.p k := h.split.lattice_conj_p _ k
  have hi n : Between n i (buffer A s) := between_lattice _ _ _ _ hw.lower
  let t k := y k + e
  rw [adjust_eq]
  refine collect _ (j.conj R.hom) δ h.global h.budget (fun n hn ↦ ?_) (fun v ↦ ?_)
  · apply (buffer_le n i j B B' _ y t hj (hi n) hx R.hom).trans
    exact (RHom.debt_eq_pole _ _ _ (by simp) hn _).le
  · obtain ⟨c, hc⟩ := h.far v
    let n := (A.shiftAt K (.infinite v)).zone
    let ε := K.mass (.infinite v) * strength s * s.P ^ (-10 * d.x k)
    have mv : 0 ≤ K.mass (.infinite v) := by rw [← A.weight_shiftAt]; exact (Shift.weight_pos _).le
    have he : 0 ≤ ε := by unfold ε strength; positivity
    have cheap u w (p : c.near (c.source u) (c.target w)) :
        price n i (gate (keyed m β) (y u - t w)) ≤ ε ∧
        price n i (gate (keyed m β) (t w - y u)) ≤ ε := by
      have bd z (hz : ∀ a, b.Quiet d v ((β a).val • z)) :
          price n i (gate (keyed m β) z) ≤ ε :=
        hw.cheap d v _ hz
      have hz a : b.Quiet d v ((β a).val • (y u - t w)) := by
        rw [show y u - t w = y u - y w - e from (sub_sub ..).symm]
        exact c.agrees u w p _ (β a).isLt
      refine ⟨bd _ hz, bd _ (fun a ↦ ?_)⟩
      rw [← neg_sub (y u), smul_neg]
      exact quiet_neg (hz a)
    refine (local_cost n i j B B' (keyed m β) y t hj (hi n) hx hm (keyed_zero ..)
      (keyed_add m β) R.hom c.source c.target c.near c.valenceI c.valenceJ he cheap (h.nonneg v) hc).trans ?_
    rw [sq]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul c.smallI c.smallJ (by positivity) (by positivity))
        (add_nonneg (RHom.pole_nonneg ..) (h.nonneg v)))
      le_rfl

/-- Paying for movement and both mask errors. The large parameters more
than suffice, at every stage. -/
public lemma absorb (s : Stage k) (d : Grain) :
    2 * tab s d + 2 * (strength s * s.P ^ (-((k.u : ℝ)^3))) ≤
      strength s * s.P ^ (-2 * d.x k) := by
  have hp := s.P_pos
  have hw : 0 < strength s := by unfold strength; positivity
  have huge : (1000 : ℝ) ≤ k.u := by exact_mod_cast (show 1000 ≤ k.u by have := k.umin; omega)
  have u : (1 : ℝ) ≤ k.u := by linarith
  have up : (0 : ℝ) < k.u := by positivity
  have ca : k.a^2 ≤ (1:ℝ) := pow_le_one₀ k.a_pos.le (by rw [Knob.a, div_le_one up]; exact u)
  have x₁ : k.a^2 ≤ d.x k := by cases d <;> simp only [Grain.x] <;> linarith
  have x₂ : d.x k ≤ 100 * k.u := by cases d <;> simp only [Grain.x] <;> linarith
  have x₀ : 0 ≤ d.x k := (sq_nonneg _).trans x₁
  have xc : -d.c k ≤ -9 * d.x k := by rw [Grain.c]; nlinarith only [x₀, huge, mul_nonneg x₀ (sub_nonneg.mpr huge)]
  have xu : -((k.u : ℝ)^3) ≤ -9 * d.x k := by
    have zz : (1000:ℝ) ≤ (k.u:ℝ)^2 := huge.trans (le_self_pow₀ u (by norm_num))
    nlinarith only [x₂, mul_le_mul_of_nonneg_left zz up.le, up]
  have gain : 228 ≤ s.P ^ (7 * d.x k) := by
    calc
      _ ≤ (2:ℝ)^8 := by norm_num
      _ ≤ (s.r:ℝ)^8 := by gcongr; exact_mod_cast (show 2 ≤ s.r from s.one_lt_r)
      _ ≤ _ := by
        rw [s.cast_r, ← Real.rpow_mul_natCast hp.le]
        apply Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le
        apply le_trans _ (mul_le_mul_of_nonneg_left x₁ (by norm_num : (0:ℝ) ≤ 7))
        rw [Knob.a]
        norm_num
        field_simp
        linarith
  have ta : tab s d = strength s *
      (110 * s.P ^ (-d.c k) + 3 * s.P ^ (-9 * d.x k)) := by
    rw [show -d.c k = d.c k + d.c k + (-3 * d.c k) by ring,
      show -9 * d.x k = d.x k + (-10 * d.x k) by ring,
      Real.rpow_add hp, Real.rpow_add hp, Real.rpow_add hp]
    unfold tab
    ring
  rw [ta]
  calc
    _ ≤ 2 * (strength s * (110 * s.P ^ (-9 * d.x k) + 3 * s.P ^ (-9 * d.x k))) +
        2 * (strength s * s.P ^ (-9 * d.x k)) := by gcongr <;> exact s.one_lt_P.le
    _ = strength s * (s.P ^ (-9 * d.x k) * 228) := by ring
    _ ≤ _ := by
      rw [show -2 * d.x k = -9 * d.x k + 7 * d.x k by ring, Real.rpow_add hp]
      gcongr

end Localize
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
