module
public import OAI.NumberTheory.BSD.RADCOM.C11.Cost.Statement
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.ProductSystem
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Routing
import OAI.NumberTheory.BSD.RADCOM.C05.EI.GradedProof

/-!
# Mixed charges over a graded product

A product inequality with zero Euler gives nonnegative total
cost. Indeed we can test by independent charges in the
different factors; use the single-factor cost lemma to
choose near-optimal charges in each.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Cost

open OAI.NumberTheory.HeckeWeil.AR Energy MeasureTheory OAI.NumberTheory.ShaFiniteness

noncomputable section

variable {B : Blocks} {v : Dims B}
variable {I : Type} [Fintype I]

section Product

variable {P : I → Type*} [∀ i, RankLat (P i)]
variable {d : ∀ i, Deg (P i) (Form v)}
variable {p q : Probe v}

section Pack

variable [DecidableEq I]
variable {J : I → Type} [∀ i, Fintype (J i)]
variable (f : ∀ i, J i → F (P i))

private def insertFlag (i : I) (x : Σ i, J i) : F (P i) :=
  Pi.single (M := fun i => F (P i)) x.1 (f x.1 x.2) i

omit [Fintype I] [∀ i, Fintype (J i)] in
private theorem insert_reg (hd : ∀ i, (d i).EBase) (hf : ∀ i j, (d i).FinReg (f i j))
    (i : I) (x) : (d i).FinReg (insertFlag f i x) := by
  rcases x with ⟨k,t⟩
  by_cases h : i = k
  · subst k; simpa [insertFlag] using hf i t
  · simpa [insertFlag,h] using (hd i).finReg_zero

private theorem insert_sum (a : ∀ i, J i → ℝ) (i : I) (g : F (P i) → ℝ) (hg : g 0 = 0) :
    ∑ x : Σ i, J i, a x.1 x.2 * g (insertFlag f i x) =
      ∑ j, a i j * g (f i j) := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single i]
  · simp [insertFlag]
  · intro k h
    simp [insertFlag,h.symm,hg]

private def catCoef (a : ∀ i, J i → ℝ) (x : Σ i, J i) : ℝ := a x.1 x.2

private theorem insert_rewrites (hd : ∀ i, (d i).EBase)
    (i : I) (X : Form v) (a : ∀ i, J i → ℝ) :
    (d i).Rewrites (insertFlag f i) (f i) (X,catCoef a) (X,a i) where
  fst := rfl
  fee Y := insert_sum f a i (fun t => Y.dot ((d i).fd t))
    (by rw [(hd i).fd_zero,map_zero])
  charges t := insert_sum f a i (fun s => pair s t) (by simp)

end Pack

private def Low {S : Type*} [RankLat S] (d : Deg S (Form v)) (p q : Probe v)
    (e : ℝ) {J : Type} [Fintype J] (f : J → F S) (a b z : J → ℝ) : Prop :=
  (d.side f ((p.sq,a)+(q.sq,b))).energy ≤
    ((e + d.adjust 0 f (p.sq,a) (q.sq,b) (p.xy q,z) (p.k q) : ℝ) : EReal)

private theorem low {S : Type*} [RankLat S] {d : Deg S (Form v)}
    {e : ℝ} (h : ¬ CrossBound d p q e) :
    ∃ (J : Type) (_ : Fintype J) (f : J → F S) (a b z : J → ℝ),
      Coeff a b z ∧ (∀ j, d.FinReg (f j)) ∧ Low d p q e f a b z := by
  unfold CrossBound at h
  push Not at h
  obtain ⟨j,_,f,hf,a,b,z,c,t⟩ := h
  exact ⟨j,inferInstance,f,a,b,z,c,hf,le_of_not_ge t⟩

private theorem common (hd : ∀ i, (d i).EBase)
    {e : I → ℝ} (h : ∀ i, ¬ CrossBound (d i) p q (e i)) :
    ∃ (J : Type) (_ : Fintype J) (f : ∀ i, J → F (P i)) (a b z : J → ℝ),
      Coeff a b z ∧ (∀ i j, (d i).FinReg (f i j)) ∧
        ∀ i, Low (d i) p q (e i) (f i) a b z := by
  classical
  choose J inst f a b z c reg lo using fun i => low (h i)
  refine ⟨_,inferInstance,insertFlag f, catCoef a,catCoef b,catCoef z,
    ⟨fun x => (c _).left _,fun x => (c _).right _,fun x => (c _).sq _⟩,
    insert_reg f hd reg,fun i => ?_⟩
  have r := insert_rewrites f hd i
  have sum : (p.sq,catCoef a) + (q.sq,catCoef b) = (p.sq+q.sq,catCoef (a+b)) := rfl
  rw [Low,(r p.sq a).adjust (r q.sq b) (r (p.xy q) z),sum,
    (r (p.sq+q.sq) (a+b)).side]
  exact lo i


private abbrev oneW (I : Type) : I → {r : ℝ // 0 < r} := fun _ => ⟨1,one_pos⟩

private theorem sum_bound (hd : ∀ i, (d i).EBase)
    (t : (Deg.wprod (oneW I) d).Ineq 0)
    {e : I → ℝ} (h : ∀ i, ¬ CrossBound (d i) p q (e i)) :
    0 ≤ ∑ i, e i := by
  obtain ⟨J,_,f,a,b,z,hc,hf,lo⟩ := common hd h
  let g (j : J) : F (RProd P) := WProd.join fun i => f i j
  let D := Deg.wprod (oneW I) d
  have hg (j : J) : D.FinReg (g j) := (Deg.finReg_wprod_join ..).mpr (hf · j)
  let A := (p.sq,a)
  let B := (q.sq,b)
  let Z := (p.xy q,z)
  let k := p.k q
  have he : Compatible A B Z k := .mixed p q hc
  have h0 : (D.adjust 0 g A B Z k : EReal) ≤ (D.side g (A+B)).energy :=
    le_trans (le_add_of_nonneg_left
      ((Deg.eBase_wprod _ hd).side g he.left).energy_nonneg)
      (t hg he)
  have adj := Deg.adjust_wprod (fun _ => 0) hd hg A B Z k
  simp only [smul_zero, Finset.sum_const_zero, one_mul] at adj
  rw [adj,Deg.wprod_side,Deg.energy_wprod _
    (fun i => (hd i).side _ (add_nonneg he.left he.right))] at h0
  simp only [g,WProd.get_join,EReal.coe_one,one_mul] at h0
  have tot : ∑ i, (d i).adjust 0 (f i) A B Z k ≤
      ∑ i, (e i + (d i).adjust 0 (f i) A B Z k) := by
    rw [← EReal.coe_le_coe_iff]
    apply h0.trans
    rw [Deg.ereal_coe_sum]
    exact Finset.sum_le_sum (fun i _ => lo i)
  rw [Finset.sum_add_distrib] at tot
  linarith

private theorem sum_limit (hd : ∀ i, (d i).EBase)
    (t : (Deg.wprod (oneW I) d).Ineq 0)
    (c : I → ℝ) (h : ∀ i e, CrossBound (d i) p q e → e ≤ c i) :
    0 ≤ ∑ i, c i := by
  apply ge_of_tendsto
    (f := fun x : ℝ => ∑ i, (c i + x)) (a := ∑ i, c i)
    (x := nhdsWithin (0 : ℝ) (Set.Ioi 0))
  · simpa [ContinuousWithinAt] using (show Continuous (fun x : ℝ => ∑ i, (c i + x)) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact sum_bound hd t (fun i bad => (h i _ bad).not_gt (lt_add_of_pos_right _ hx))

end Product

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete]
variable {X : I → C.Ob} {α : Type} [MeasurableSpace α]

public theorem total [CostBound] {L : ∀ i, Label (X i).End α}
    {d : I → Deg C.Cut (Form v)}
    {p q : Probe v} {l r b : I → α → ℝ}
    (s : ∀ i, CostCert (L i) (d i) p q (l i) (r i) (b i))
    (h : (Deg.wprod (fun _ => ⟨1,one_pos⟩)
      (fun i => (d i).comap (Subtype.val : Set.Iic (X i).full → C.Cut))).Ineq 0) :
    0 ≤ ∑ i, ∫ x, l i x * r i x - p.k q * b i x ^ 2 ∂(L i).law :=
  sum_limit (fun i => (s i).base) h _ (fun i _ => CostBound.bound (s i))

end
end OAI.NumberTheory.BSD.RADCOM.C11.Cost
