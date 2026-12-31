module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Needle

/-! # One-sided intrinsic lower marker bounds -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable (D : Desk) (x : Q)

/-- Elements satisfying lower x charge ≤ L (i.e., frequency ≥ -L),
by some box. Lower marker cost has no tacit slope term.
No spectral restriction here. -/
def curb (L : ℝ) : AddSubgroup D.R where
  carrier := {v | ∃ c, D.lo x c ≤ L ∧ v ∈ D.B.box c}
  zero_mem' := ⟨L • D.bot x, by simp, AddSubgroup.zero_mem _⟩
  add_mem' := by
    rintro v w ⟨c,hc,h⟩ ⟨d,hd,g⟩
    exact ⟨c ⊔ d,max_le hc hd, AddSubgroup.add_mem _
      (D.B.box_mono le_sup_left h) (D.B.box_mono le_sup_right g)⟩
  neg_mem' := by
    rintro v ⟨c,hc,h⟩
    exact ⟨c,hc,AddSubgroup.neg_mem _ h⟩

variable {v w : D.R} {c a b : D.U} {L M : ℝ} {I : Band}

theorem mem_curb : v ∈ D.curb x L ↔ ∃ c, D.lo x c ≤ L ∧ v ∈ D.B.box c :=
  Iff.rfl

theorem curb_one : (1 : D.R) ∈ D.curb x 0 := ⟨0,(map_zero _).le,D.B.one_mem⟩

theorem curb_mono : Monotone (D.curb x) := by
  rintro L M h v ⟨c,hc,hv⟩
  exact ⟨c,hc.trans h,hv⟩

variable {D}

theorem Ok.curb (h : D.Ok v c) (hc : D.lo x c ≤ L) : v ∈ D.curb x L := ⟨c,hc,h.mem⟩

variable {x}

theorem curb_mul (h : v ∈ D.curb x L) (g : w ∈ D.curb x M) :
    v*w ∈ D.curb x (L+M) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,g⟩ := g
  exact ⟨c+d, (map_add ..).trans_le (add_le_add hc hd),D.B.mul_mem h g⟩

theorem curb_mul_left (h : v ∈ D.curb x 0) (g : w ∈ D.curb x L) : v*w ∈ D.curb x L := by
  simpa using curb_mul h g

theorem curb_slice (I : Band) (h : v ∈ D.curb x L) : D.B.slice I v ∈ D.curb x L := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,D.B.slice_mem _ h⟩

theorem curb_cut (r : ℝ) (h : v ∈ D.curb x L) : D.B.cut r v ∈ D.curb x L := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,D.B.cut_mem _ h⟩

theorem curb_pow (h : v ∈ D.curb x L) (n : ℕ) : v^n ∈ D.curb x (n*L) := by
  induction n with
  | zero => simpa using D.curb_one x
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ, add_mul,one_mul]
    exact curb_mul ih h

theorem curb_ribbon (ha : D.lo x a = 0) (h : v ∈ D.B.ribbon I a c) :
    v ∈ D.curb x (D.lo x c) := by
  let d := I.hi • (a ⊔ 0) + c
  have hm : v ∈ D.B.wire I d := by
    refine D.B.layer.family_le_level (fun r hr => add_le_add ?_ le_rfl) h
    exact (smul_le_smul_of_nonneg_left le_sup_left (I.lo_nonneg.trans hr.1)).trans
      (smul_le_smul_of_nonneg_right hr.2 le_sup_right)
  exact ⟨d, by simp [d, ha], hm.2⟩

theorem curb_to_ribbon (ha : D.lo x a = 0) (h : v ∈ D.curb x L) (hI : v ∈ D.B.part I) :
    ∃ d, D.lo x d ≤ L ∧ v ∈ D.B.ribbon I a d := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨I.hi • (-a ⊔ 0) + c, by simpa [ha], ?_⟩
  apply D.B.layer.level_le_family (d := c) _ (show v ∈ D.B.wire I c from ⟨hI,h⟩)
  intro r hr
  rw [← add_assoc]
  refine le_add_of_nonneg_left (neg_le_iff_add_nonneg'.mp ?_)
  rw [← smul_neg]
  exact (smul_le_smul_of_nonneg_left le_sup_left (I.lo_nonneg.trans hr.1)).trans
    (smul_le_smul_of_nonneg_right hr.2 le_sup_right)

variable (D)

theorem curb_T (x : Q) (i : ℕ) {f : Film} (hf : Integral f) {t : ℝ} (ht : 0 ≤ t) :
    D.T i f t ∈ D.curb x 0 :=
  (D.T_ok i hf ht).curb x (by simp)

theorem curb_mon (x : Q) (p : Needle) {t : ℝ} (ht : 0 ≤ t) :
    D.mon p t ∈ D.curb x 0 :=
  (D.mon_ok p ht).curb x (by simp)

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
