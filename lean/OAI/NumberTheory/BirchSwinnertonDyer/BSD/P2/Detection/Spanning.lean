module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Detection.Probe.Pack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Detection.Bus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Finset
open scoped Classical

namespace BSD.P2.Detection
open SharedCat H

variable {I : Type*}

section Excess

variable {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]

def exc (s : Finset I) (Y : I → L) :=
  (∑ i ∈ s, dirDist ⊤ (Y i)) - dirDist ⊤ (s.inf Y)

lemma exc_cons {s : Finset I} (Y : I → L) {i} (hi : i ∉ s) :
    exc (insert i s) Y = exc s Y + dirDist ⊤ (Y i ⊔ s.inf Y) := by
  rw [exc,exc,sum_insert hi, inf_insert]
  simp only [dirDist_top_left]
  linarith only [size_inf_add_size_sup (Y i) (s.inf Y)]

lemma detect_family (s : Finset I) (Y : I → L) (u : L)
    (h : size (⊤ : L) ≤ ∑ i ∈ s, dirDist ⊤ (Y i)) :
    size u ≤ ∑ i ∈ s, dirDist u (Y i) + exc s Y := by
  rw [← dirDist_bot]
  refine (dirDist_triangle _ (s.inf Y) _).trans (add_le_add ?_ ?_)
  · refine le_trans ?_ (dirDist_finset_inf_le s (fun _ => u) Y)
    exact dirDist_mono (Finset.le_inf fun _ _ => le_rfl) le_rfl
  · rw [dirDist_bot,exc,dirDist_top_left]; exact le_sub_comm.mpr (sub_le_sub h le_rfl)

end Excess

namespace Probe

variable {A : Arith}
variable (r : Probe) {T : Tape A} {w b : ℝ}

/-- Quotient of slot by saturation of the contribution of a jet kernel.
This is $A_j$ in P2, primal version. -/
public abbrev screen (n : ℕ) (Y : Cut (T.obj w)) : A.C :=
  face (pushCut (r.e T w n) Y)

/-- Map to the quotient. -/
public abbrev readout (n) (Y : Cut (T.obj w)) :
    r.S T w n ⟶ r.screen n Y :=
  faceπ (pushCut (r.e T w n) Y)

public lemma read_bundle (n) {Y : Cut (T.obj w)} (hy : Rational Y) :
    Bundle (r.screen n Y) :=
  (hy.push _).bundle_face

public lemma read_kills (n) {Y : Cut (T.obj w)} (hy : Rational Y) :
    pushCut (r.e T w n ≫ r.readout n Y) Y ≤ ⊥ := by
  rw [pushCut_comp,pushCut_le_iff, (hy.push _).pull_faceπ_bot]

public lemma read_cost [T.Base] (n) {Y : Cut (T.obj w)} (hy : Clear Y) :
    deg (r.screen n Y) ≤ deg (r.S T w n) := by
  rw [screen,face,deg_quot]
  apply sub_le_self
  change 0 ≤ cutDeg _
  exact hy.cutDeg_zero.ge.trans (hy.rational.cutDeg_le_push _)

variable [Shifts A] [Good A] [T.Good] {n : ℕ}

lemma gap (hw : r.vol n ≤ w) (U : Cut (T.obj w)) :
    r.vol n - size (pushCut (r.e T w n) U) = dirDist ⊤ (r.K T w n ⊔ U) := by
  have hn := (r.vol_pos _).le.trans hw
  rw [size_pushCut,r.ker,inf_comm,dirDist_top_left,size_top]
  have top : size (⊤ : Cut (T.obj w)) = w := by simp [posPart_eq_self.mpr hn]
  have bot : size (r.K T w n) = w - r.vol n := T.size_cut_of_le (r.tag_nn n) hw
  rw [size_top] at top
  linarith only [top,bot,size_inf_add_size_sup (r.K T w n) U]

variable (d : Depth A)

/-- Charge the reduced colength against generic excess packed and one slot. -/
lemma packed_reduction (hb : r.vol n ≤ b) {U : Cut (T.obj b)} (hu : Clear U)
    (k : ℕ) (hk : k * r.vol n ≤ b) (pos : 0 < (k:ℝ)) :
    colen (d.thru (r.e T b n) U) ≤ dirDist ⊤ U * (d.cost / k) + r.fee T b n := by
  have := r.epi T hb
  have := hu.neutral
  have h := (red_bounds d ((sat U).arrow ≫ r.e T b n) (r.e T b n)).2
  rw [pushCut_comp,pushCut_arrow_top,hu.rational.liftCut_sat,
    ← d.thru_as_image, ← d.leak_eq] at h
  rw [d.colen_cost,r.mass_S]
  have h₁ := mul_le_mul_of_nonneg_right
    ((le_div_iff₀' pos).mpr (r.pack hu n k hk)) d.cost_nonneg
  rw [div_mul_eq_mul_div,mul_div_assoc, ← r.gap hb] at h₁
  linarith only [h,h₁,r.fee_le T b n]

variable {q : Nat.Primes} (hq : ∀ s, d.Coprm (A.shiftP q s))
variable (hb : r.vol n ≤ b) (hw : b ≤ w)
variable (Y : I → Cut (T.obj b)) (Z : I → Cut (T.obj w))
variable (hy : ∀ i, Clear (Y i)) (hz : ∀ i, Clear (Z i))
variable (compat : ∀ i, pushCut (T.radix q b w) (Y i) ≤ Z i)

def obs (n) (U : Cut (T.obj w)) := d.spec (pushCut (r.e T w n) U)

include hy in
omit [Good A] in
lemma clear_inf (s : Finset I) : Clear (s.inf Y) := by
  rw [Finset.inf_eq_iInf]
  exact clear_iInf fun _ => clear_iInf fun _ => hy _

include hq hw hy hz compat

/-- One contribution to the wide-width excess. Compare directly from
narrow width. -/
lemma pair (s : Finset I) (i : I) :
    colen (r.obs d n (Z i) ⊔ s.inf (fun j => r.obs d n (Z j))) ≤
      colen (d.thru (r.e T b n) (Y i ⊔ s.inf Y)) := by
  obtain ⟨f,eq,iso⟩ := r.stride T n hq hw
  have le (U : Cut (T.obj b)) (j : I) (h : U ≤ Y j) :
      (d.thru (r.e T b n) U).push (d.redMap f) ≤ r.obs d n (Z j) :=
    (d.thru_square _ eq (hz j).rational
      ((pushCut_mono _ h).trans (compat j))).trans (d.thru_le_spec _ (hz j).rational)
  rw [← colen_pull (d.redMap f)]
  apply colen_anti
  rw [← Subobject.push_le_iff_le_pull,d.thru_sup _ (hy i),Subobject.push_sup]
  · exact sup_le_sup (le _ _ le_rfl) (Finset.le_inf fun j hj => le _ _ (Finset.inf_le hj))
  · exact clear_inf _ hy s

include hb

lemma excess_reduced (k : ℕ) (hk : k * r.vol n ≤ b) (pos : 0 < (k:ℝ)) (s : Finset I) :
    exc s (fun i => r.obs d n (Z i)) ≤
      exc s Y * (d.cost / k) + s.card * r.fee T b n := by
  induction s using Finset.induction_on with
  | empty => simp [exc]
  | insert i s hi ih =>
    rw [exc_cons _ hi,exc_cons _ hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have h := (r.pair d hq hw Y Z hy hz compat s i).trans
      (r.packed_reduction d hb ((hy i).sup (clear_inf _ hy s)) k hk pos)
    exact (add_le_add ih h).trans_eq (by ring)

variable [Fintype I]
variable (joint : (⨅ i, Y i) = ⊥)
variable (upper : ∑ i, dirDist ⊤ (Y i) ≤ b + b^2)

include joint upper

lemma small_exc :
    exc univ (fun i => r.obs d n (Z i)) ≤
      2*b*r.vol n * d.cost + Fintype.card I * r.fee T b n := by
  let k := ⌊b / r.vol n⌋₊
  have h1 : 1 ≤ b / r.vol n := (one_le_div (r.vol_pos n)).mpr hb
  have hk : 1 ≤ k := Nat.le_floor (by simpa)
  have hb' := (r.vol_pos n).trans_le hb
  have budget : exc univ Y ≤ b^2 := by
    simp [exc,Finset.inf_eq_iInf,joint,posPart_eq_self.mpr hb'.le]
    exact upper.trans_eq (add_comm ..)
  have ht : b / r.vol n ≤ (k:ℝ) * 2 :=
    (Nat.lt_floor_add_one _).le.trans
      (by linarith only [show (1:ℝ) ≤ k by exact_mod_cast hk])
  have hd : exc univ Y / k ≤ 2*b*r.vol n := by
    rw [div_le_iff₀ (by positivity)]
    refine budget.trans ?_
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ (r.vol_pos n)).mp ht) hb'.le]
  refine (r.excess_reduced d hq hb hw Y Z hy hz compat k
    ((le_div_iff₀ (r.vol_pos n)).mp (Nat.floor_le (by linarith only [h1])))
    (by positivity) _).trans (add_le_add ?_ le_rfl)
  rw [← mul_div_assoc, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hd d.cost_nonneg

/-- Wide screen quotients nearly detect length on the slot. -/
public theorem spanning
    (lower : r.vol n ≤ ∑ i, dirDist ⊤ (r.K T w n ⊔ Z i))
    (U : Cut (T.obj w)) :
    d.leak (r.e T w n) U ≤
      (∑ i, d.leak (r.e T w n ≫ r.readout n (Z i)) U) +
      (2*b*r.vol n * d.cost + Fintype.card I * r.fee T b n) := by
  have hn := hb.trans hw
  rw [d.leak_eq]
  simp_rw [readout,d.thru_face]
  refine (detect_family univ (fun i => r.obs d n (Z i)) _ ?_).trans
    (add_le_add le_rfl (r.small_exc d hq hb hw Y Z hy hz compat joint upper))
  change _ ≤ ∑ i, colen (r.obs d n (Z i))
  simp_rw [obs,d.colen_spec ((hz _).rational.push _), d.size_top_red,
    r.mass_S,r.gap hn, ← sum_mul]
  exact mul_le_mul_of_nonneg_right lower d.cost_nonneg

end Probe
end BSD.P2.Detection

end OAI.NumberTheory.BirchSwinnertonDyer
