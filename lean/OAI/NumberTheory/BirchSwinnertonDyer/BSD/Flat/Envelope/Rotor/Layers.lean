module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Rotor.Rotor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.CapacityDefs

/-! Histogram layers of capacity tensors, and cyclic twist lower bound. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
open BSD.H
open Equiv

open Real
namespace Rotor


variable {P K U C J : Type} [Field K] [Fintype C] [Finite J]
variable {n : ℕ}

section Layers
variable [Fintype U] (o : P) (u : U → P)
variable (a : U → C → J → K)

/-- Box for n pairs of capacity tensors -/
@[instance_reducible] def grid (J C : Type) [Finite J] [Finite C] (n : ℕ) : Box P :=
  (Box.leg o (Word C n)).prod (Box.legs u (fun _ => Fin n → J × J))

def cell (y : (grid o u J C n).I) : K :=
  ∏ i, ∏ k, a i (y.1 k).1 (y.2 i k).1 * a i (y.1 k).2 (y.2 i k).2

lemma grid_le (F : TF P K) (n : ℕ) :
    let V := Capacity.tensor o u a
    F ((V*V)^n) ≤ F ((grid o u J C n).tensor (cell o u a)) := by
  intro V
  refine Plan.read_le F
    (fun x => (fun k => ((x k).1.1,(x k).2.1),
      fun i k => ((x k).1.2 i,(x k).2.2 i)))
    (fun _ _ _ h =>
      ⟨fun e => funext fun k => Prod.ext ((h k).1.1 e) ((h k).2.1 e),
       fun i e => funext fun k => Prod.ext ((h k).1.2 i e) ((h k).2.2 i e)⟩)
    (fun x => ?_)
  rw [Ten.pow_val]
  simp only [Ten.mul_val, V, Capacity.tensor, Box.tensor, cell,
    finprod_eq_prod_of_fintype, ← Finset.prod_mul_distrib]
  rw [Finset.prod_comm]

abbrev Hist (C : Type) (n : ℕ) := C × C → Fin (n+1)

open Classical in
def slice (j : Hist C n) (y : (grid o u J C n).I) : K :=
  if hist y.1 = j then cell o u a y else 0

@[instance_reducible] def layer (ref : Word C n) : Ten P K :=
  (grid o u J C n).tensor (slice o u a (hist ref))

lemma cell_sum (n : ℕ) :
    cell (n := n) o u a = ∑ᶠ j, slice o u a j := by
  classical
  funext y
  rw [finsum_eq_sum_of_fintype,Finset.sum_apply]
  simp [slice]

open Filter

lemma high_layer (F : TF P K) {v : ℝ}
    (hv : (v : WithBot ℝ) ≤ F (Capacity.tensor o u a)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ), 0 < n ∧ ∃ ref : Word C n,
      ((n * (2*v-δ) : ℝ) : WithBot ℝ) ≤ F (layer o u a ref) := by
  classical
  let S := insert o (Finset.univ.image u)
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and
    (Plan.large (F.width S * Nat.card (C × C)) hδ)).exists
  have he : F.width S * log (Nat.card (Hist C n)) ≤ δ*n := by
    rw [Hist, Plan.cardlog_arr, Nat.card_fin, Nat.cast_add, Nat.cast_one, ← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one)
      (mul_nonneg (F.width_nonneg S) (Nat.cast_nonneg _))) h
  let b := grid o u J C n
  have hb : b.On S := Box.On.prod
    (Format.leg_on (Finset.mem_insert_self ..) _)
    (Format.legs_on (fun i => Finset.mem_insert_of_mem (Finset.mem_image_of_mem u
      (Finset.mem_univ i))))
  obtain ⟨j,hj⟩ := F.exists_finsum_le hb (slice o u a)
  have hbase := grid_le o u a F n
  dsimp only at hbase
  rw [cell_sum,F.pow,F.mul] at hbase
  let z := b.tensor (slice o u a j)
  have hz : ((n * (2*v-δ) : ℝ) : WithBot ℝ) + ((δ*n : ℝ) : WithBot ℝ) ≤
      F z + ((δ*n : ℝ) : WithBot ℝ) := by
    refine le_trans ?_ (hbase.trans (hj.trans (add_le_add le_rfl
      (WithBot.coe_le_coe.mpr he))))
    rw [← WithBot.coe_add, show (n:ℝ)*(2*v-δ)+δ*n = n*(v+v) by ring,
      ← nsmul_eq_mul, WithBot.coe_nsmul, WithBot.coe_add]
    exact nsmul_le_nsmul_right (add_le_add hv hv) _
  have hz' := (WithBot.add_le_add_iff_right (WithBot.coe_ne_bot)).mp hz
  have nz := (F.ne_bot_iff _).mp ((WithBot.bot_lt_coe _).trans_le hz').ne'
  obtain ⟨y,hy⟩ := (Ten.nz_iff _).mp nz
  have e : hist y.1 = j := by
    change slice o u a j y ≠ 0 at hy
    unfold slice at hy
    split at hy
    · assumption
    · contradiction
  exact ⟨n,hn,y.1,by unfold layer; rw [e]; exact hz'⟩

variable [DecidableEq C]

open Classical in
lemma duplicate (F : TF P K) (ref : Word C n)
    (t : Letter C n × (U → Tape (Slot C n) J) → K)
    (ht : ∀ w, Good ref w → ∀ y, t (w,y) = ∏ i, value (a i) w (y i)) :
    F (Ten.pi (fun _ : R × Mask C => layer o u a ref)) ≤
      F (((Box.leg o (Letter C n)).prod (Box.legs u (fun _ => Tape (Slot C n) J))).tensor t) := by
  let p := Ten.pi (fun _ : R × Mask C => layer o u a ref)
  let w (x : p.I) : Letter C n := fun r m => (x (r,m)).1
  let y (x : p.I) (i : U) : Tape (Slot C n) J :=
    fun b r => (x (r,b.1)).2 i b.2
  have hw : p.fmt.Local o w :=
    fun _ _ h => funext fun r => funext fun m => (h (r,m)).1 rfl
  refine Plan.filter_read F (fun x => (w x, y x))
    (fun _ _ _ h => ⟨by rintro rfl; exact hw h, fun i e =>
      funext fun b => funext fun r => congrFun ((h (r,b.1)).2 i e) b.2⟩)
    (fun x => Good ref (w x)) (p := o)
    (fun _ _ h => congrArg _ (hw h)) (fun x => ?_)
  rw [Ten.pi_val, finprod_eq_prod_of_fintype]
  simp only [layer, Box.tensor,slice,Fintype.prod_ite_zero]
  have e : (∀ r, hist (x r).1 = hist ref) ↔ Good ref (w x) :=
    ⟨fun h _ _ => h _, fun h r => h r.1 r.2⟩
  simp only [e]
  split
  · rename_i h
    rw [ht _ h]
    unfold cell value
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.prod_comm]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun r _ => ?_
    conv_rhs => rw [Fintype.prod_prod_type]
    rfl
  · rfl

end Layers

variable {s : Scene P} {page : P → R}
variable [Nonempty C]

section
variable [DecidableEq C]
variable (s page) (ref : Word C n) (L : ℕ)

omit [Nonempty C] in
lemma mass_plan :
    (plan ref page s).mass (fun _ => L) = Nat.card s.U * (Nat.card (Mask C) * (n:ℝ)) * L := by
  simp [plan,Plan.mass,Slot,Nat.card_eq_fintype_card,mul_assoc]

lemma penalty_plan {ε : ℝ} (hL : 0 < L)
    (hcost : Nat.card s.U * log (1 + L) ≤ ε * L)
    (hC : log (Nat.card C) ≤ ε * Nat.card s.U * L) :
    (plan ref page s).penalty (fun _ => L) ≤
      9 * ε * (plan ref page s).mass (fun _ => L) := by
  let A := plan ref page s
  have hW : log (Fintype.card A.W) ≤ 6 * ε * A.mass (fun _ => L) := by
    rw [← Nat.card_eq_fintype_card]
    change log (Nat.card (Letter C n)) ≤ _
    rw [Letter, Word,Plan.cardlog_arr,Plan.cardlog_arr,Plan.cardlog_arr,
      Plan.cardlog_prod,Nat.card_fin, Nat.card_fin]
    refine le_trans ?_ (le_of_eq (show
        (3:ℝ) * (Nat.card (Mask C) * (n * (ε*Nat.card s.U*L + ε*Nat.card s.U*L))) = _ by
      unfold A; rw [mass_plan]; ring))
    norm_num only [Nat.cast_ofNat]; gcongr
  have hlog : 1 + log (L+1) ≤ 3 * log (1+L) := by
    have := (one_sub_inv_le_log_of_pos (x := 2) (by norm_num)).trans
      (log_le_log (by norm_num)
        (show (2:ℝ) ≤ 1 + L by exact_mod_cast (show 2 ≤ 1 + L by omega)))
    rw [add_comm (L:ℝ)]; linarith
  have hb : Fintype.card s.U * A.bits (fun _ => L) ≤ 3 * ε * A.mass (fun _ => L) := by
    unfold Plan.mass Plan.bits
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
    rw [← Nat.card_eq_fintype_card]
    linarith only [mul_le_mul_of_nonneg_left hlog
      (Nat.cast_nonneg (α := ℝ) (Nat.card s.U)), hcost]
  exact le_trans (add_le_add hW hb) (le_of_eq (by unfold A; ring))

end

/-- Mask lower bound tested on a trial with sufficiently good
cube-capacity data. Used with ε arbitrarily small after c is fixed. -/
theorem lower [Infinite K] (F : TF s.Q K) (hF : F.Triv)
    (x : R → P) (hx : ∀ p, page (x p) = p)
    (u : s.U → s.Q) (hu : ∀ i p, s.fold i (x p) = u i)
    (a : s.U → C → J → K) {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hL : 0 < L)
    (hcost : Nat.card s.U * log (1 + L) ≤ ε * L)
    (hC : log (Nat.card C) ≤ ε * Nat.card s.U * L)
    (hJ : 2 * Nat.card J ≤ 2 ^ L)
    (hv : (((1-ε) * Nat.card s.U * L * log 2 : ℝ) : WithBot ℝ) ≤
      F (Capacity.tensor s.o u a))
    {r c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (A : Plan page s) (N), F (A.twist N (ring K x Bool)) ≤
      ((A.mass N*r + c*A.penalty N : ℝ) : WithBot ℝ)) :
    6 * log 2 ≤ r + (12 * log 2 + c*9)*ε := by
  classical
  have hU : 0 < Nat.card s.U := Nat.card_pos
  let v := (1-ε) * Nat.card s.U * L * log 2
  let δ := 2 * ε * Nat.card s.U * L * log 2
  have hδ : 0 < δ := by have := log_two_pos; unfold δ; positivity
  obtain ⟨n,hn,ref,hl⟩ := high_layer _ _ _ F hv hδ
  let A := plan ref page s
  let N (_ : A.J) := L
  let m := A.mass N
  let e : R ↪ K := Function.Embedding.trans ⟨Fin.val, Fin.val_injective⟩
    (Infinite.natEmbedding K)
  obtain ⟨t,ht,ht'⟩ := display ref F hF x hx u hu a L hJ e
  have hb := (duplicate _ _ _ F ref t ht').trans (ht.trans (h A N))
  rw [F.pi,finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fin] at hb
  have h₁ := (nsmul_le_nsmul_right hl _).trans hb
  rw [← WithBot.coe_nsmul, WithBot.coe_le_coe, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat] at h₁
  have he :
      3 * Nat.card (Mask C) * (n * (2*v-δ)) =
        m * (6 * log 2 - 12 * log 2 * ε) := by
    unfold m v δ N A; rw [mass_plan]; ring
  rw [he] at h₁
  have h₂ : A.penalty N ≤ 9*ε*m :=
    penalty_plan s page ref L hL hcost hC
  have hm : 0 < m := by
    have : 0 < Nat.card (Mask C) := Nat.card_pos
    unfold m N A; rw [mass_plan]; positivity
  exact le_of_mul_le_mul_left (a := m) (by
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hc]) hm

end Rotor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
