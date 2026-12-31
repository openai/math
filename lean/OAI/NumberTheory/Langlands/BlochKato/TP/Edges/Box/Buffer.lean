module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Intrinsic

/-!
# Room around a width
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
open ED ED.Torsion

private def notch (l : Bill) : D :=
  (l.total : ℚ) • ![2,2,-1/2]

private theorem notch_psd (l : Bill) :
    Width.Nonneg (Width.diag (notch l) - -charge l) := by
  have id : Width.diag ![2,2,-1/2] + Width.sq (1 : I → P) =
      (2 : ℚ) • Width.sq ![1,1,1/2] + Width.sq ![1,-1,0] := by
    refine Width.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> norm_num [Width.diag_val] <;>
      norm_num [Rat.smul_def]
  rw [notch,Width.diag_smul,sub_neg_eq_add,charge,Wall.sumWidth, ←smul_add,id]
  exact (((Width.nonneg_sq _).smul (by norm_num)).add
    (Width.nonneg_sq _)).smul (by positivity)

variable {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ] [Division] [TorsionData] [Lattice Γ]

variable {b : Box E R Γ}

namespace Valid

variable (h : b.Valid)
include h

open Filter

private theorem eventually_wide (S : Slot E R Γ) (d : D) :
    ∀ᶠ r : ℝ in atTop, ∀ C : I → Γ,
      (∀ i, r ≤ b.width (C i)) → b.Wide S (C+b.toll d) := by
  filter_upwards [
    eventually_gt_atTop (S.thresholdX - d 0 * b.height 0),
    eventually_gt_atTop (S.thresholdY - d 1 * b.height 1),
    eventually_gt_atTop (0 - d 2 * b.height 2)] with r rx ry rz C g
  rw [Wide,x,y,z,h.width_toll,h.width_toll,h.width_toll]
  exact ⟨sub_lt_iff_lt_add.mp (rx.trans_le (g _)), sub_lt_iff_lt_add.mp (ry.trans_le (g _)),
    sub_lt_iff_lt_add.mp (rz.trans_le (g _))⟩

theorem eventually_good (S : Slot E R Γ) (U : Wid) :
    ∀ᶠ r : ℝ in atTop, ∀ C : I → Γ,
      (∀ i, r ≤ b.width (C i)) → b.Wide S C ∧ b.good S C U := by
  obtain ⟨d,_,hd⟩ := high (-U)
  have hd' : Width.diag (-d) = - Width.diag d := map_neg Width.diagLinear _
  filter_upwards [h.eventually_wide S 0, h.eventually_wide S (-d)] with r k k' C g
  refine ⟨by simpa [toll_zero] using k C g,-d,k' C g,?_⟩
  rw [hd', sub_neg_eq_add, add_comm, ← sub_neg_eq_add]
  exact hd

variable [IsOrderedAddMonoid Γ]

private theorem axis_buffer (c : Γ) (r : ℝ) :
    ∃ a b' : Γ, a ⊓ b' = c ∧ r ≤ b.width a ∧ r ≤ b.width b' := by
  obtain ⟨e,e',g,w,w'⟩ := h.disjoint (max (r-b.width c) 0) (le_max_right ..)
  exact ⟨e+c,e'+c, by rw [← inf_add,g,zero_add],
    by rw [map_add,w]; exact sub_le_iff_le_add.mp (le_max_left ..),
    by rw [map_add,w']; exact sub_le_iff_le_add.mp (le_max_left ..)⟩

theorem buffer (S : Slot E R Γ) (C : I → Γ) (U : Wid) :
    ∃ A B, A ⊓ B = C ∧ (b.Wide S A ∧ b.good S A U) ∧ (b.Wide S B ∧ b.good S B U) := by
  obtain ⟨r,hg⟩ := (h.eventually_good S U).exists
  choose A B e a g using fun i => h.axis_buffer (C i) r
  exact ⟨A,B,funext e,hg A a,hg B g⟩

end Valid

omit [Division] [TorsionData] in
structure Fork (b : Box E R Γ) (A B : I → Γ) : Prop where
  left : A 0 = B 0
  right : A 1 = B 1
  meet : b.z (A ⊓ B) = 0

structure Safe (b : Box E R Γ) (S : Slot E R Γ) (C : I → Γ) (l : Bill)
    (d : D) (A : I → Γ) : Prop where
  le : C ≤ A
  wide : b.Wide S A
  negative : b.good S A (-charge l)
  at_d : b.Wide S (A + b.toll d)

variable [IsOrderedAddMonoid Γ] [PosSMulMono ℝ Γ]

private theorem notch_bound (h : b.Valid) (C : I → Γ) (l : Bill) :
    ∃ (m : Bill) (u : Γ), C 2 ≤ u ∧ b.width (u + b.toll (notch (l+m)) 2) = 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * b.width (C 2) / b.height 2)
  let m : Bill := Finsupp.single 0 n
  let q := b.toll (notch (l+m)) 2
  have e : b.width q = -((l.total : ℝ) + n) * b.height 2/2 := by
    simp [q,toll,notch,m,total_add,total_single,h.H_width]
    ring
  have gap : 0 ≤ -(b.width (C 2) + b.width q) := by
    rw [e]
    nlinarith [(div_lt_iff₀ h.height_z).mp hn,
      mul_nonneg (show (0:ℝ) ≤ l.total by positivity) h.height_z.le]
  refine ⟨m,_,le_add_of_nonneg_right (smul_nonneg gap h.H_nn), ?_⟩
  rw [map_add,map_add,map_smul,h.H_width,smul_eq_mul]
  change _ + b.width q = 0
  ring

theorem Valid.fork (h : b.Valid) (S : Slot E R Γ) (C : I → Γ) (l : Bill) :
    ∃ (m : Bill), ∃ d A B, Width.Nonneg (Width.diag d - -charge (l+m)) ∧
      b.Safe S C (l+m) d A ∧ b.Safe S C (l+m) d B ∧ b.Fork (A+b.toll d) (B+b.toll d) := by
  obtain ⟨m,u,cu,zu⟩ := notch_bound h C l
  let d := notch (l+m)
  obtain ⟨r,k,k'⟩ := ((h.eventually_good S (-charge (l+m))).and (h.eventually_wide S d)).exists
  obtain ⟨a,_,ea,ha,_⟩ := h.axis_buffer (C 0) r
  obtain ⟨c,_,ec,hc,_⟩ := h.axis_buffer (C 1) r
  obtain ⟨v,w,e,hv,hw⟩ := h.axis_buffer u r
  have ok (t : Γ) (ut : u ≤ t) (ht : r ≤ b.width t) :
      b.Safe S C (l+m) d ![a,c,t] := by
    have hr (i) : r ≤ b.width (![a,c,t] i) := by
      fin_cases i
      exact ha
      exact hc
      exact ht
    refine ⟨fun i => ?_, (k _ hr).1, (k _ hr).2, k' _ hr⟩
    fin_cases i
    · exact ea ▸ inf_le_left
    · exact ec ▸ inf_le_left
    · exact cu.trans ut
  refine ⟨m,d,_,_,notch_psd _,ok v (e ▸ inf_le_left) hv,
    ok w (e ▸ inf_le_right) hw,rfl,rfl, ?_⟩
  rw [← inf_add]
  change b.width (v ⊓ w + _) = 0
  rw [e]; exact zu
