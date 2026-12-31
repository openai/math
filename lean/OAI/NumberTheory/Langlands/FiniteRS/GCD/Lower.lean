module
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.DualHit
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.ExtendTest
import OAI.NumberTheory.Langlands.BZ.SegmentBasic

/-!
# Lower bound

No common zero of normalized tests. On failure, delete a maximal
block from the first module. By induction the block removed has to
contribute a pole, since tests of the shorter module are also tests
here. Now apply the same in the other variable to the dual pair.
This gives contradictory locations for the point.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

open RepresentationTheory.Langlands

open _root_.MeasureTheory Filter BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [CrossingInput] [Theory]


private lemma no_pole (a : Seg K) (y : Irr K) (s : ℂ)
    (h : ∀ b ∈ y.blocks, 0 < s.re + a.exp + b.exp) :
    (pairL a.st y).val s ≠ 0 := by
  apply (MerUnits.ord_eq_zero_iff ..).mp
  apply MerUnits.ord_ofRoots_eq_zero (one_lt_resCard K)
  intro z hz
  rw [pairRoots,a.blocks_st,Multiset.singleton_bind] at hz
  obtain ⟨b,hb,hz⟩ := Multiset.mem_bind.mp hz
  obtain ⟨j,hj,hz⟩ := Multiset.mem_bind.mp hz
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hz
  have q : (1:ℝ) < resCard K := by exact_mod_cast one_lt_resCard K
  have : 0 < resCard K := (one_lt_resCard K).trans' Nat.zero_lt_one
  rw [norm_mul,Roots.norm_eq (show u ∈ uscRoots _ _ from hu),mul_one,
    Complex.norm_natCast_cpow_of_pos (by positivity)]
  apply Real.strictMono_rpow_of_base_gt_one q
  rw [Multiset.mem_range] at hj
  have ja : (j:ℝ) ≤ a.ht := by exact_mod_cast (show j ≤ a.ht by omega)
  have jb : (j:ℝ) ≤ b.ht := by exact_mod_cast (show j ≤ b.ht by omega)
  simp
  linarith [h b hb]


variable [MeasurableSpace K] [BorelSpace K]

private def Goal (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [MeasurableSpace K] [BorelSpace K] (r : ℕ) :=
  ∀ {n m}, n+m=r → 0<n → 0<m → ∀ {π : SmRep (MGL n K)} {τ : SmRep (MGL m K)} {x y},
    Standard π x → Standard τ y → ∀ {ψ} (_ : ψ ≠ 1) (s), Hit ψ π τ x y s


variable {n m : ℕ} {π : SmRep (MGL n K)} {τ : SmRep (MGL m K)}
  {x y : Irr K} {ψ : AddCharacter K} {s : ℂ}

private lemma remove (ih : ∀ r < n+m, Goal K r)
    (hn : 0 < n) (hm : 0 < m) (hx : Standard π x) (hy : Standard τ y)
    (hψ : ψ ≠ 1) (miss : ¬Hit ψ π τ x y s) :
    ∃ b ∈ y.blocks, ∀ a ∈ x.blocks, s.re + a.exp + b.exp ≤ 0 := by
  obtain ⟨l,e,d,i⟩ := id hx
  cases l with
  | nil => exact False.elim (hn.ne' i.rank)
  | cons a l =>
    obtain ⟨maxa,ds⟩ := List.pairwise_cons.mp d
    let z : Irr K := Irr.ofBlocks ↑l
    have ha : 0 < a.st.rank := by simpa using a.pos
    have port : ∃ I, Test ψ π τ I ∧ (I / (pairL z y).val) s ≠ 0 := by
      by_cases em : l = []
      · have L : pairL z y = 1 := by simp [pairL,pairRoots,z,Irr.blocks_ofBlocks,em]
        exact ⟨_,test_one hn hm hx hy hψ,by simp [L]⟩
      have hl : 0 < totalRank (l.map Seg.st) := by
        obtain ⟨b,l,rfl⟩ := List.exists_cons_of_ne_nil em
        exact Nat.add_pos_left (by simpa using b.pos : 0 < b.st.rank) _

      have lt : totalRank (l.map Seg.st)+m < n+m := by
        have : n = a.st.rank + totalRank (l.map Seg.st) := i.rank
        omega
      have st := list_standard l ds
      obtain ⟨I,t,h⟩ := ih _ lt rfl hl hm st hy hψ s
      have u := t.extend (Nat.add_comm ..) ha hψ (st.line hψ) (Line.of_generic a.generic_st hψ)
      exact ⟨I,u.hiso i.symm (.refl _),h⟩

    obtain ⟨I,t,h⟩ := port
    have bad : ¬ ∀ b ∈ y.blocks, 0 < s.re + a.exp + b.exp := by
      intro hh
      refine miss ⟨I,t,?_⟩
      have ne : (pairL a.st y).val⁻¹ s ≠ 0 := by
        rw [Mer.inv_apply]
        exact inv_ne_zero (no_pole a y s hh)
      have ex : x.blocks = a.st.blocks + z.blocks := by simp [e,a.blocks_st,z,Irr.blocks_ofBlocks]
      have eq : I / (pairL x y).val = I / (pairL z y).val * (pairL a.st y).val⁻¹ := by
        simp [L_add ex,div_eq_mul_inv,mul_assoc]
      rw [eq,Mer.mul_apply (Mer.mem_Reg_of_ne_zero h) (Mer.mem_Reg_of_ne_zero ne)]
      exact mul_ne_zero h ne

    push Not at bad
    obtain ⟨b,hb,h⟩ := bad
    refine ⟨b,hb,?_⟩
    rw [e]
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact h
    · linarith [maxa c hc]

variable [PairTheory]

private lemma goal (r : ℕ) : Goal K r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro n m e hn hm π τ x y hx hy ψ hψ s
    subst r
    by_contra miss
    obtain ⟨b,hb,h⟩ := remove ih hn hm hx hy hψ miss
    have rev : ¬Hit ψ (τ.pull GK.theta) (π.pull GK.theta) y.dual x.dual (1-s) :=
      fun g => miss ((hit_dual hn hm hx hy hψ).mpr g.swap)
    rw [Nat.add_comm] at ih
    obtain ⟨a,ha,k⟩ := remove ih hm hn hy.theta hx.theta hψ rev
    rw [Irr.blocks_dual] at ha k
    obtain ⟨a,ax,rfl⟩ := Multiset.mem_map.mp ha
    specialize k _ (Multiset.mem_map.mpr ⟨b,hb,rfl⟩)
    rw [Complex.sub_re,Complex.one_re,Seg.exp_dual,Seg.exp_dual] at k
    linarith [h a ax]


theorem lower {d} (hm : 0 < m) {σ : SmRep (MGL (m+d) K)} (hx : Standard σ x)
    (hy : Standard τ y) (hψ : ψ ≠ 1) {μ} (hμ : IsMeasure μ) (s : ℂ) :
    ∃ W V Φ, Tests ψ σ τ W V Φ ∧ (primalZ μ W V Φ / (pairL x y).val) s ≠ 0 := by
  obtain ⟨_,t,h⟩ := goal _ rfl (by omega) hm hx hy hψ s
  obtain ⟨_,_,_,p,rfl⟩ := saturate hx hy hψ t hμ
  exact ⟨_,_,_,p,h⟩

end OAI.NumberTheory.Langlands.FiniteRS.GCD
