module

public import OAI.NumberTheory.BSD.C05.Sep.Inputs

import OAI.NumberTheory.BSD.C05.Flags.Width
import OAI.NumberTheory.BSD.C05.Sep.Query
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Stage.Obj Function
open OAI.NumberTheory.BSD.C02 (Slot)
open Fintype (card)
open scoped Classical BigOperators symmDiff

namespace OAI.NumberTheory.BSD.Sep

variable {C : Stage} [C.Full] [C.Rational] {D : Slot} {X : C.Obj}

namespace Walsh

section

def sign (x : ZMod 2) : ℚ := if x = 0 then 1 else -1

lemma sign_add : ∀ x y, sign (x+y) = sign x * sign y := by
  have h : ∀ x y : ZMod 2, x+y=0 ↔ (x=0 ↔ y=0) := by decide
  intro x y
  by_cases hx : x=0
  · simp [hx, sign]
  by_cases hy : y=0
  · simp [hy, sign]
  simp [sign, h, hx, hy]

variable {m : ℕ}

abbrev B (m : ℕ) := Bits (Fin m)

def char (b : B m) : Multiplicative (B m) →* ℚ where
  toFun a := sign (b ⬝ᵥ a.toAdd)
  map_one' := by simp [sign]
  map_mul' x y := by rw [toAdd_mul, dotProduct_add, sign_add]

lemma char_injective : Injective (char (m := m)) := by
  intro b c h
  have hi : ∀ x y, sign x = sign y → x = y := by decide
  funext i
  have := DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single i 1))
  change sign (b ⬝ᵥ Pi.single i 1) = sign (c ⬝ᵥ Pi.single i 1) at this
  simpa using hi _ _ this

lemma bij {I : Type} [Fintype I] (e : I ≃ B m) :
    Bijective (Matrix.of fun i j => sign (e j ⬝ᵥ e i)).mulVec := by
  have : IsUnit (Matrix.of fun i j => sign (e j ⬝ᵥ e i)) := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    let u := LinearEquiv.funCongrLeft ℚ ℚ e
    exact ((linearIndependent_monoidHom (Multiplicative (B m)) ℚ).comp
      (char ∘ e) (char_injective.comp e.injective)).map'
        u.toLinearMap u.ker
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr this, Matrix.mulVec_surjective_iff_isUnit.mpr this⟩

end

variable {m : ℕ} (e : D ≃ B m)

def gate : Gate D where
  k := .of Unit
  small := Fintype.card_unit.le.trans Fintype.card_pos
  mat := Matrix.of fun i j => sign (e j.2 ⬝ᵥ e i.2)
  bij := bij ((Equiv.punitProd D).trans e)

/-- Translations. -/
def rot (t : D) : D ≃ D :=
  (e.trans (Equiv.addRight (e t))).trans e.symm

lemma rot_comm (s t : D) : rot e t s = rot e s t :=
  congrArg e.symm (add_comm (e s) (e t))

omit [C.Full] in
lemma intertwine (t : D) :
    ((gate e).iso X).trans (Iso.pi (fun _ => copiesEquiv (rot e t).symm X)) =
      (Iso.pi (fun _ =>
        sectorSign (fun _ => X) {j | e j ⬝ᵥ e t ≠ 0})).trans ((gate e).iso X) := by
  ext v; funext i j
  change (gate e).iso X v i (rot e t j) = _
  rw [Iso.trans_apply, Gate.iso_apply, Gate.iso_apply, Gate.act_apply, Gate.act_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Iso.pi_apply, sectorSign_apply]
  change C.rat.map X (sign (e b ⬝ᵥ e (e.symm (e j + e t)))) _ =
    C.rat.map X (sign (e b ⬝ᵥ e j)) _
  rw [Equiv.apply_symm_apply, dotProduct_add, sign_add, map_mul, Hom.mul_apply]
  by_cases h : e b ⬝ᵥ e t = 0 <;> simp [Diag.tone, sign, h]

lemma rot_bound (t : D) (w : D → X.Flt) :
    ∑ i, dist (w i) (w (rot e t i)) ^ 2 ≤
      (2 * (gate e).δ (Flt.pi w)) ^ 2 * card D := by
  let z := Flt.copies (gate e).k (Flt.pi w)
  let y := ((gate e).iso X).mapF z
  let f := Iso.pi (fun _ : (gate e).k => copiesEquiv (rot e t).symm X)
  have hy : f.mapF y = y := by
    unfold y f z
    rw [← Iso.mapF_trans, intertwine, Iso.mapF_trans, Flt.copies, Iso.pi_mapF_pi]
    simp only [sectorSign_mapF_pi]
  have hd : dist z (f.mapF z) ≤ 2 * dist z y := by
    have h := f.dist_mapF y z
    rw [hy] at h
    apply (dist_triangle _ y _).trans
    rw [h, dist_comm y z, two_mul]
  have hc : card (gate e).k = 1 := Fintype.card_unit
  have hz : dist z (f.mapF z) ^ 2 = ∑ i, dist (w i) (w (rot e t i)) ^ 2 := by
    simp only [z, f, Flt.copies, Iso.pi_mapF_pi, copiesEquiv_mapF_pi, Flt.dist_sq_pi,
      Finset.sum_const, Finset.card_univ, hc, one_smul]
    rfl
  rw [← hz]
  refine (pow_le_pow_left₀ dist_nonneg hd 2).trans ?_
  rw [mul_pow, Gate.dist_sq_eq, hc, Nat.cast_one, mul_one, mul_pow, mul_assoc]

lemma split_bound (w : D → X.Flt) :
    (Gate.swap D).δ (Flt.pi w) ≤ 2 * (gate e).δ (Flt.pi w) := by
  have hs : (Gate.swap D).iso X = piSwap _ :=
    Iso.ext fun x => funext fun i => funext fun j => Gate.swap_iso_apply ..
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) ((gate e).δ_nonneg _))
  have hd : (0:ℝ) < card D := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_right _ hd
  apply le_of_mul_le_mul_right _ hd
  refine ((Gate.swap D).dist_sq_eq (Flt.pi w)).symm.le.trans ?_
  rw [hs]
  change dist (Flt.pi (fun _ : D => Flt.pi w)) ((piSwap _).mapF
    (Flt.pi (fun _ : D => Flt.pi w))) ^ 2 ≤ _
  simp only [piSwap_mapF_pi, Flt.dist_sq_pi]
  calc
    ∑ i, ∑ j, dist (w j) (w i) ^ 2
        = ∑ i, ∑ t, dist (w i) (w (rot e t i)) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          symm
          exact Fintype.sum_equiv (rot e i) _ _ (fun t => by rw [rot_comm, dist_comm])
    _ = _ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun t _ => rot_bound e t w
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

lemma delta_near (g : Gate D) (x y : (C.copies D X).Flt) :
    (g.δ x - g.δ y) * Real.sqrt (card D) ≤ 2 * dist x y := by
  have dk : dist (x.copies g.k) (y.copies g.k) =
      dist x y * Real.sqrt (card g.k) := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    simp [Flt.copies, Flt.dist_sq_pi, mul_pow, mul_comm]
  have hk : 0 < Real.sqrt (card g.k) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  apply le_of_mul_le_mul_right _ hk
  rw [mul_assoc, ← Real.sqrt_mul (by positivity), sub_mul, ← Gate.dist_eq, ← Gate.dist_eq,
    mul_assoc, ← dk]
  rw [sub_le_iff_le_add]
  refine (dist_triangle4 _ (y.copies g.k) ((g.iso X).mapF (y.copies g.k)) _).trans ?_
  rw [Iso.dist_mapF, dist_comm (y.copies g.k) (x.copies g.k)]
  exact (by ring : _ = _).le

lemma find_split (x : (C.copies D X).Flt) {K : ℝ} (hx : InCap (-K) K x) :
    ∃ (w : D → X.Flt) (a : Set D),
      dist x (Flt.pi w) ^ 2 ≤ 4 * K * (sectors _).width x (a.indicator 1) := by
  let σ := sectorSigns (fun _ : D => X)
  obtain ⟨y, hy, h⟩ := σ.exists_fits x id
    (fun a => ⟨⟨(a ∆ ·), (a ∆ ·), fun b => by simp, fun b => by simp⟩, fun _ => rfl⟩)
    id (fun i j h => (h {j}).mpr (Set.mem_singleton _))
  rw [Blocks.coarsen_id, sectors_fits_iff_pi] at hy
  rw [hy] at h
  let d (a) := dist x (pushF (σ.act a) x) ^ 2
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image _ d Finset.univ_nonempty
  refine ⟨_, a, h.trans ((Finset.expect_le Finset.univ_nonempty ha).trans ?_)⟩
  have h' : InCap (-K) K (pushF (σ.act a) x) := (sectorSign _ a).inCap_mapF hx
  apply (dist_sq_cap hx h').trans
  rw [Blocks.Signs.d1_pushF_act]
  exact le_of_eq (by ring)

lemma result {K η : ℝ} (hk : 0 < K) (hη : 0 ≤ η) (x : (C.copies D X).Flt)
    (hx : InCap (-K) K x)
    (hs : η ≤ (Gate.swap D).δ x)
    (hg : (gate e).δ x ≤ η / 4) :
    ∃ a : Set D, ((η / 12) ^ 2 / (4 * K)) * card D ≤
      (sectors _).width x (a.indicator 1) := by
  obtain ⟨w, a, ha⟩ := find_split x hx
  have hdist : η / 12 * Real.sqrt (card D) ≤ dist x (Flt.pi w) := by
    have hw := delta_near (gate e) (Flt.pi w) x
    rw [dist_comm] at hw
    have hD := Real.sqrt_nonneg (card D)
    linarith only [mul_le_mul_of_nonneg_right hs hD, delta_near (Gate.swap D) x (Flt.pi w),
      mul_le_mul_of_nonneg_right (split_bound e w) hD,
      mul_le_mul_of_nonneg_right hg hD, hw]
  have h := (pow_le_pow_left₀ (by positivity) hdist 2).trans ha
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm (4 * K)] at h
  refine ⟨a, ?_⟩
  rwa [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]

end Walsh

public theorem binaryGate : BinaryGate where
  exists_gate K hk := by
    have h : 0 < K := lt_of_lt_of_le zero_lt_one hk
    let η := 1 / (2*K)
    have hη : 0 < η := by unfold η; positivity
    refine ⟨η / 4, by positivity, (η / 12)^2 / (4*K), by positivity, ?_⟩
    rintro D _ ⟨m, hm⟩
    let e : D ≃ Walsh.B m := Fintype.equivOfCardEq (by simp [Walsh.B, Bits, hm])
    exact ⟨Walsh.gate e, Fintype.card_unit, fun _ _ x _ => Walsh.result e h hη.le x⟩

end OAI.NumberTheory.BSD.Sep
