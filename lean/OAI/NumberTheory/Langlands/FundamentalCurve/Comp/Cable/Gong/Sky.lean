module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Gong.Escalator
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Note

/-! Filling by high slots and burying all errors. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open Audit
variable [Venue B] {t} {U : t.Voice} {u v w ρ : ℝ}

namespace Gong
variable {H : t.Screen} {y s : ℝ} (g : Gong H y) (I : Box L)

omit [Venue B] in
lemma pack (t : Cable B L) (hw : 0 < w) {ℓ δ} (p : 0 < ℓ) (l : ℓ ≤ L) (q : 0 < δ)
    (R C : ℝ) {ε} (e : 0 < ε) :
    ∃ (s : Finset ℕ) (k : ℕ → Box L), Festival s k ∧ (∑ i ∈ s, t.mass (k i)) = w ∧
      ∀ i, let K := k i
           K.band.len = ℓ ∧ K.age ≤ δ ∧ t.mass K ≤ δ ∧ R ≤ K.band.hi ∧
           C ≤ K.band.lower*t.mass K*ε := by
  have g := t.law.g_pos
  obtain ⟨n,h⟩ := exists_nat_gt (max (w*t.g/ℓ/δ) (w/δ))
  obtain ⟨h,u⟩ := max_lt_iff.mp h
  have hn := (div_pos hw q).trans u
  let a := w*t.g/ℓ/n
  let m := w/n
  have pm : 0 < m := div_pos hw hn
  let x i := max R (C/(m*ε)) + (i : ℕ)*ℓ
  let k (i) : Box L := ⟨⟨x i,x i + ℓ,by linarith,by linarith⟩,a,by unfold a; positivity⟩
  have mass i : t.mass (k i) = m := by
    simp [Reed.mass,Box.mass,k,FBand.len,a,m]
    field_simp

  refine ⟨Finset.range n,k,⟨?_⟩,?_,fun i => ?_⟩
  · have dis {i j} (b : i < j) : Disjoint (k i).band.region (k j).band.region := by
      have bj : (i:ℝ)+1 ≤ j := by exact_mod_cast b
      have y : x i + ℓ ≤ x j := by unfold x; nlinarith
      exact Set.disjoint_left.mpr fun _ xi xj => not_lt.mpr (xi.2.trans y) xj.1
    intro i _ j _ ij
    exact (lt_or_gt_of_ne ij).elim dis fun b => (dis b).symm
  · simp [mass,m]
    field_simp
  · dsimp only
    rw [mass]
    rw [div_lt_iff₀ q] at h u
    have z : max R (C/(m*ε)) ≤ x i := le_add_of_nonneg_right (by positivity)
    refine ⟨add_sub_cancel_left .., (div_le_iff₀ hn).mpr (by linarith),
      (div_le_iff₀ hn).mpr (by linarith),((le_max_left ..).trans z).trans (k i).band.lt.le,?_⟩
    rw [mul_assoc,←div_le_iff₀ (mul_pos pm e)]
    apply ((le_max_right ..).trans z).trans
    exact (show x i ≤ x i+1 by linarith).trans (Real.add_one_le_exp _)

open Set _root_.Topology

private lemma tiny {f : ℝ → ℝ} {ε} (h : f 0 < ε) (c : Continuous f)
    {d : ℝ} (p : 0 < d) : ∃ a, 0 < a ∧ a < d ∧ ∀ x, 0 < x → x ≤ a → f x < ε := by
  obtain ⟨l,r,⟨hl,hr⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (c.continuousAt.preimage_mem_nhds
    (gt_mem_nhds h))
  obtain ⟨a,pa,j⟩ := exists_between (lt_min p hr)
  exact ⟨a,pa,(lt_min_iff.mp j).1,fun _ z u => s ⟨hl.trans z,u.trans_lt (lt_min_iff.mp j).2⟩⟩

lemma win (hw : 0 < w) {d ε} (hd : 0 < d) (C : ℝ) (e : 0 < ε) :
    ∃ (s : Finset ℕ) (k : ℕ → Box L) (α : ℝ), Festival s k ∧ (∑ i ∈ s, t.mass (k i)) = w ∧
      ∀ i, let K := k i
           Setup t I K α ∧ t.mass K ≤ d ∧
           g.pot I K α w 0 ⊤ + C ≤ K.band.lower*t.mass K*(ε-y) := by
  have p : 0 < ε/2 := by positivity
  obtain ⟨a,pa,l,r⟩ := tiny (f:=fun a => err t I (1-a) w 0 0 0)
    (ε:=ε/2) (by simpa [err]) (by unfold err; fun_prop) zero_lt_one
  let α := 1-a
  have ha : 0 < α := by unfold α; linarith
  have xa : α < 1 := by unfold α; linarith
  obtain ⟨η,hη,N,b⟩ := t.bridges I.band.len_pos ha xa
  obtain ⟨ℓ,pl,xl,v⟩ := tiny (f:=fun ℓ => err t I α w ℓ 0 0) (r a pa le_rfl)
    (by unfold err; fun_prop) (lt_min hη t.law.pos)

  obtain ⟨P,f⟩ := g.start I hw.le α ℓ
  obtain ⟨δ,pδ,xδ,q⟩ := tiny (f:=err t I α w ℓ P)
    (ε:=ε/2) (by simpa [err] using v ℓ pl le_rfl) (by unfold err; fun_prop)
    (lt_min hd (mul_pos hη I.pos))
  obtain ⟨x1,x2⟩ := lt_min_iff.mp xl
  obtain ⟨y1,y2⟩ := lt_min_iff.mp xδ
  obtain ⟨s,k,h,m,j⟩ := pack t hw pl x2.le pδ (N+I.band.hi) C p
  refine ⟨s,k,α,h,m,fun i => ?_⟩
  obtain ⟨l',a',m',hi,c⟩ := j i
  refine ⟨⟨ha,xa,b I (k i) rfl (l'.le.trans x1.le) (a'.trans y2.le) (by linarith)⟩,
    m'.trans y1.le,?_⟩
  linarith only [f _ l',c,mul_le_mul_of_nonneg_left (q _ (k i).pos a').le
    (mul_pos (k i).band.lower_pos (t.mass_pos (k i))).le]


lemma finite {N d : ℝ} (n : ℕ) (hp : 0 ≤ N) (hd : 0 ≤ d) (hn : N < n*d) (hw : n*d ≤ w)
    (e : Stops H N) (r : (t.T (n*d)).Rational (H (n*d))) {Z : ℕ → (t.T w).Cut}
    (h : ∀ i : ℕ, i < n → g.Leg I w (i*d) (Z i)) :
    w*y ≤ ∑ i ∈ Finset.range n, d*rk (Z i) := by
  obtain ⟨C,a⟩ := g.per_slot I n hp hd hn hw e r h
  have pw := (hp.trans_lt hn).trans_le hw
  apply le_of_forall_pos_le_add
  intro x hx
  obtain ⟨s,k,α,f,m,v⟩ := g.win I pw (sub_pos.mpr hn) C (div_pos hx pw)
  rw [←sub_le_iff_le_add,show w*y-x=w*(y-x/w) by field_simp]
  calc
    _ = ∑ i ∈ s, t.mass (k i)*(y-x/w) := by rw [←Finset.sum_mul,m]
    _ ≤ ∑ i ∈ s, run t (k i) n d w Z := Finset.sum_le_sum fun i _ => by
      obtain ⟨p,l,b⟩ := v i
      apply le_of_mul_le_mul_left _ (k i).band.lower_pos
      linarith only [b,a _ _ p l]
    _ ≤ _ := by
      unfold run
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [←Finset.mul_sum,←f.chorus m.le]
      exact mul_le_mul_of_nonneg_left (rk_mono (Finset.sup_le fun _ _ =>
        Mor.push_le_iff.mpr le_rfl)) hd

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Gong
