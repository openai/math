module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Descent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Lattice

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star Descent Two Common

lemma left17 : pair 34 ℚ (P + Q + Dplus 34 ℚ) = left p17 := by
  rw [map_add,map_add,pair_Dplus,pair_ne _ _ P (by rw [P,y_pt]; norm_num), pair_ne _ _ Q (by rw [Q,y_pt]; norm_num)]
  ext
  · norm_num [left,p17,P,Q]
    rw [← sc_mul (by norm_num) (by norm_num), ← sc_mul (by norm_num) (by norm_num),
      sc_eq_iff (by norm_num) (by norm_num)]
    exact ⟨8,by norm_num⟩
  · norm_num [left,P,Q]
    rw [← sc_mul (by norm_num) (by norm_num), ← sc_mul (by norm_num) (by norm_num), sc_eq_zero]
    exact ⟨60,by norm_num⟩

lemma right17 : pair 34 ℚ (Q + D 34 ℚ) = right p17 := by
  rw [map_add,pair_D,pair_ne _ _ Q (by rw [Q,y_pt]; norm_num)]
  ext
  · norm_num [right,Q]
    rw [← sc_mul (by norm_num) (by norm_num), sc_eq_zero]
    exact ⟨4,by norm_num⟩
  · norm_num [right,p17,Q]
    rw [← sc_mul (by norm_num) (by norm_num),sc_eq_iff (by norm_num) (by norm_num)]
    exact ⟨10,by norm_num⟩

private lemma spanned {x} (hx : x ∈ sel 34) :
    ∃ m n : ℤ, ∃ z ∈ Submodule.torsion ℤ GroupE, pair 34 ℚ (m • P + n • Q + z) = x := by
  have d : D 34 ℚ ∈ Submodule.torsion ℤ GroupE :=
    (tors_iff sf34 _).mpr ((dup_zero_E _).mpr (y_D ..))
  have u : Dplus 34 ℚ ∈ Submodule.torsion ℤ GroupE :=
    (tors_iff sf34 _).mpr ((dup_zero_E _).mpr (y_Dplus ..))
  obtain ⟨⟨m,b⟩,rfl⟩ := shape_e.exact_descent.2 x hx
  let p : (↑({p17} : Finset Nat.Primes)) := ⟨p17, by simp⟩
  have e : blocks m = block p17 (m p) := by
    rw [blocks, Fintype.sum_eq_single p (by intro q h; exact (h (Subsingleton.elim ..)).elim)]
  set i := (m p).1.val
  set j := (m p).2.val
  refine ⟨i, i+(j:ℤ), i • Dplus 34 ℚ + j • D 34 ℚ + tor 34 b, ?_,?_⟩
  · exact add_mem (add_mem (nsmul_mem u _) (nsmul_mem d _)) (add_mem (nsmul_mem d _) (nsmul_mem u _))
  rw [code,e,block,← left17, ← right17, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add]
  congr 1
  rw [add_smul, natCast_zsmul,natCast_zsmul,natCast_zsmul]
  simp only [smul_add]
  abel

lemma e_image : im 34 ℚ = sel 34 := le_antisymm (im_le_sel 34) (by
  intro x h
  obtain ⟨_,_,_,_,e⟩ := spanned h
  exact ⟨_,e⟩)

lemma e_rank : (E 34).rank = 2 := by
  have e := shape_e.exact_descent.1
  rw [← e_image, card_im, Finset.card_singleton, pow_one] at e
  exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective (by norm_num; omega)

lemma e_no2 (c : (E 34).Sha) : 2 • c = 0 → c = 0 := (im_eq_sel_iff 34).mp e_image c

lemma basis : IsMWBasis pq ∧ 4 < (gram pq).det := by
  apply lattice e_rank
  intro x
  obtain ⟨m,n,z,hz,e⟩ := spanned (pair_mem_sel 34 x)
  rw [eq_comm, ← sub_eq_zero, ← map_sub,pair_eq_zero] at e
  obtain ⟨y,ey⟩ := e
  refine ⟨m,n,y,?_⟩
  rw [← two_nsmul, ey]
  convert hz using 1
  abel

lemma t_killed (r : (E 4658).rank = 0) (n : Nat.card (E 4658).Sha = 16)
    (c : (E 4658).Sha) : 2 • c = 0 := by
  have := Nat.finite_of_card_ne_zero (n.trans_ne (by decide))
  have top : ntors (E 4658).Sha 2 = ⊤ := by
    apply AddSubgroup.eq_top_of_card_eq
    rw [n,← Nat.card_eq_of_bijective _ (shape_t.independent_sha r)]
    have h (S : Finset Nat.Primes) : Nat.card (Marks S) = 4^S.card := by simp [Marks,Bits]
    rw [h]; decide
  change c ∈ ntors _ 2
  rw [top]
  trivial

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23
