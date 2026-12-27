module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Wing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Dials
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Flutter

/-!
# A cost estimate for the depth quotient

As cutoff grows, wing domains grow; this controls how much bigger
the lattice can be. Use the step relation of the local
slot here via the cutoff-annihilator power (independent of the
chosen complex differential).

-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category

namespace BSD.P4.Landing
open Local SharedCat Adic Subobject

section
variable {C : Type*} [Category* C] [Abelian C] {H : C}

private lemma scales (p n : ℕ) (U : Subobject H) :
    scale p n U = U.push (iter (-(p • 𝟙 H)) n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iter_succ,push_comp,push_neg,← ih,← scale_one,← Int.natCast_one,
      scale_nat_nat,add_comm ((1:ℕ):ℤ),Int.natCast_one,Nat.cast_succ]

variable [HasLimitsOfShape ℕᵒᵖ C] {p : Nat.Primes} (A : Slot p H)

private lemma gain (n : ℕ) (t : ℝ) :
    scale p A.height (A.U (grid p (n+1)) t) ≤
      A.U (grid p n) t ⊔ A.U (grid p (n+1)) (t+1) := by
  let f := A.x (p.val^(n+1)) - p.val • 𝟙 H
  let g := -(p.val • 𝟙 H)
  let r := grid p (n+1)
  have h : MapsTo (iter f A.height - iter g A.height) (A.U r t) (A.U r (t+1)) := by
    refine maps_iter_sub_iter ((A.maps_x ..).sub ((MapsTo.id _).nsmul _))
      ((MapsTo.id _).nsmul _).neg ?_ _
    rw [sub_neg_eq_add,sub_add_cancel]
    refine (A.push_x_le ..).trans (A.anti _ (add_le_add_right ?_ _))
    rw [one_le_div (by exact_mod_cast p.prop.pos)]
    exact_mod_cast Nat.le_self_pow (by omega) p.val
  rw [scales,show iter g A.height = iter f A.height - (iter f A.height - iter g A.height) by abel]
  exact ((A.step n t).mono_right le_sup_left).sub (h.mono_right le_sup_right)

lemma bulk (n d : ℕ) (t : ℝ) :
    scale p ((A.height * (n+d) : ℕ):ℤ) (A.U (grid p n) t) ≤
      A.U 0 t ⊔ A.U (grid p n) (t+d) := by
  induction n generalizing d t with
  | zero =>
    rw [grid_zero]
    exact (scale_nat_le ..).trans le_sup_left
  | succ n ih =>
    induction d generalizing t with
    | zero =>
      rw [Nat.cast_zero,add_zero t]
      exact (scale_nat_le ..).trans le_sup_right
    | succ d ih' =>
      rw [show n+1+(d+1) = (n+(d+1))+1 by omega, Nat.mul_add, Nat.mul_one,
        Nat.cast_add, ← scale_nat_nat]
      refine (scale_mono _ _ (gain A n t)).trans ?_
      rw [scale_nat,push_sup,← scale_nat,← scale_nat]
      refine sup_le ((ih _ _).trans (sup_le_sup_left ?_ _)) ?_
      · exact A.mono ((grid_strictMono p) (Nat.lt_succ_self n)).le _
      rw [show n+(d+1) = (n+1)+d by omega]
      refine (ih' (t+1)).trans ?_
      rw [Nat.cast_succ, add_comm (d:ℝ) 1, ← add_assoc]
      exact sup_le_sup (A.anti _ (by linarith)) le_rfl

end

private lemma less {C : Type*} [Category* C] [Abelian C] {X Y : C}
    (p n : ℕ) {U S T : Subobject X} (l : S ≤ U) (k : T ≤ U)
    {f : (U : C) ⟶ Y} (h : scale p n U ≤ S ⊔ T) (z : ofLE _ _ k ≫ f = 0) :
    scale p n (imageSubobject f) ≤ imageSubobject (ofLE _ _ l ≫ f) := by
  have a : scale p n (⊤ : Subobject (U : C)) ≤
      imageSubobject (ofLE _ _ l) ⊔ imageSubobject (ofLE _ _ k) := by
    rwa [← push_le_push_iff U.arrow, ← scale_nat_push, push_arrow_top, push_sup,
      ← image_comp, ← image_comp, ofLE_arrow,ofLE_arrow,
      imageSubobject_mono,imageSubobject_mono,mk_arrow,mk_arrow]
  rw [← push_top, scale_nat_push]
  apply (push_mono _ a).trans
  rw [push_sup,← image_comp,← image_comp,z]
  simp

open P2 Shore Soundings
variable {R : Realization} {X : Shore R} {p : Nat.Primes} (m : X.Mobile p) {d : ℝ}

abbrev cargoVat (X : Shore R) (p : Nat.Primes) (d : ℝ) : Subobject (spoolEnd p X d) :=
  vat R p ((X.band p).B 0 d)

abbrev gained (hd : 0 ≤ d) (r : ℝ) := imageSubobject (wing m r hd)

lemma gained_mono (hd : 0 ≤ d) : Monotone (gained m hd) := by
  intro r s h
  change imageSubobject (wing m r hd) ≤ imageSubobject (wing m s hd)
  rw [← wing_up m h,image_comp, ← push_top (wing m s hd)]
  exact push_mono _ le_top

def postage (p : Nat.Primes) (n h : ℕ) (d : ℝ) :=
  h * (n + ⌈d / Real.log p.val⌉₊)

lemma paid (hd : 0 ≤ d) {n : ℕ} {r : ℝ} (hr : r ≤ grid p n) :
    scale p (postage p n (m.slot 0).height d) (gained m hd r) ≤ cargoVat X p d := by
  let t := grid p n
  apply (scale_mono _ _ (gained_mono m hd hr)).trans
  have h := bulk (m.slot 0) n (⌈d / Real.log p.val⌉₊) 0
  have b := h.trans (sup_le_sup_left (show _ ≤ coastU m t d by
      rw [m.slot_U,coastU,m.slot_base,zero_add,Splice.depth,zero_add]
      exact X.beach_anti _ _ _ ((div_le_iff₀ (log_pos p)).mp (Nat.le_ceil _))) _)
  have v := less _ _ ((m.slot 0).mono (grid_nonneg p n) 0)
    (m.anti hd t 0) b (wing_exact m t hd).zero
  rw [wing_up m (grid_nonneg p n),wing_vat] at v
  exact v

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

lemma postage_poly {α : Type} {u d : α → ℝ} (p : Nat.Primes) (n h : ℕ)
    (hd : ∀ i, 0 ≤ d i) (k : Poly u d) :
    Poly u (fun i => postage p n h (d i)) := by
  let f i := d i / Real.log p.val
  have hf : Poly u f := by
    simp only [f,div_eq_mul_inv]
    exact k.mul (.const ..)
  simp only [postage,Nat.cast_mul,Nat.cast_add]
  refine (Poly.const ..).mul ((Poly.const ..).add ((hf.add (.const _ 1)).of_le (fun i => ?_)))
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (⌈f i⌉₊:ℝ))]
  exact le_trans (Nat.ceil_lt_add_one (div_nonneg (hd i) (log_pos p).le)).le (le_abs_self _)

lemma gained_lighter {α : Type} {X : α → Shore R} (m : ∀ i, (X i).Mobile p)
    {u d : α → ℝ} (hd : ∀ i, 0 ≤ d i) (k : Poly u d)
    {h : ℕ} (hh : ∀ i, ((m i).slot 0).height = h)
    (r : ℝ) :
    Lighter p u (fun i => gained (m i) (hd i) r) (fun i => cargoVat (X i) p (d i)) := by
  obtain ⟨n,hr⟩ := grid_cofinal p r
  apply Lighter.of_poly (postage_poly p n h hd k)
  intro i
  rw [← hh i]
  exact paid _ (hd i) hr

end BSD.P4.Landing

namespace BSD.P4.Landing
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol P2 Shore Depth RankCat Log Parity

private lemma tiny {k d : ℤ → ℝ} (hk : ExpLin (fun i : ℤ => ell i) k)
    (h : Poly (fun i : ℤ => (i : ℝ)) d)
    (nn : ∀ i, 0 ≤ d i) {δ : ℝ} (hδ : 0 < δ) :
    Stretched (fun _ => 0) (fun i : ℤ => |(i:ℝ)|) (fun i => ENNReal.ofReal (k i * Real.exp (-δ * |(i:ℝ)|) * d i)) := by
  have e : Stretched (fun _ => 0) (fun i : ℤ => |(i:ℝ)|) (fun i => ENNReal.ofReal (Real.exp (-δ * |(i:ℝ)|))) := by
    refine ⟨Growth.id * Growth.const δ⁻¹, fun i t ht _ g => ?_⟩
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    rw [neg_mul,neg_le_neg_iff]
    rw [mul_comm, ← div_le_iff₀ hδ]
    refine le_trans ?_ g
    simp [div_eq_mul_inv,abs_of_pos hδ,max_eq_right (show 0 ≤ t by linarith)]
  have ha : Moderate (fun i : ℤ => |(0:ℝ)| + ell |(i:ℝ)|) k := by
    simpa using hk.moderate
  have hb : Poly (fun i : ℤ => |(0:ℝ)| + abs |(i:ℝ)|) d :=
    h.mono ((Poly.refl _).of_le fun i => by simp)
  exact ((e.mul_moderate ha).mul_poly hb).of_le fun i => by
    rw [mul_comm (k i), ENNReal.ofReal_mul' (nn i), ENNReal.ofReal_mul (by positivity)]


open Splice Subobject

lemma depth_speed (B : Basin) (Y : Primary) (p : Nat.Primes)
    (m : ∀ i, (B.lane Y i).Mobile p) (d : ℤ → ℝ) (r : ℝ) :
    Speed p (fun i => cokernel (ofLE _ _ (((m i).slot (d i)).anti r zero_le_one))) := by
  let X := fun i => clove (B.lane Y i) p r (depth p (d i) 0) (depth p (d i) 1)
  have w : Flutter (fun i => B.R.evalLat.obj (X i)) := by
    obtain ⟨k,hk,δ,hδ,u⟩ := (B.lane_lithe Y (.const _ r)).unit
    have nn := (Local.log_pos p).le
    refine (tiny hk (.const _ _) (fun _ => nn) hδ).of_le (fun i => ENNReal.ofReal_le_ofReal ?_)
    have z := u i (.finite p) 0
    erw [B.hub_unit] at z
    erw [← Lat.rank_id, ← B.R.evalLat.map_id, ← Lat.rk_A, B.hub_rank]
    have width : depth p (d i) 1 - depth p (d i) 0 = Real.log p.val := by simp [depth]
    rw [width, max_eq_left nn]
    exact mul_le_mul_of_nonneg_right z nn
  exact speed_iso p (speed_unit p w) fun i =>
    starSolo B.R p _ ≪≫ (stage_splits (m i) (d i) r zero_le_one).2.some.symm

end BSD.P4.Landing

end OAI.NumberTheory.BirchSwinnertonDyer
