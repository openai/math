module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Long.Lines

/-! Algebra of column layer links. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row Filter Topology
open scoped Classical


open Mat
namespace Place

variable {p : Place} {A B C D : Slot}
variable {R : p.Sheet A} {S : p.Sheet B} {T : p.Sheet C} {U : p.Sheet D}
variable {f : Op A B}

namespace Sheet

theorem simple_iff :
    R.Simple S f ↔ ∃ r : ℕ → ℝ,
      (∀ i, (R.rack i).Pass (S.rack i) (f i) (r i)) ∧ p.Pays r 0 := by
  constructor
  · rintro ⟨k,h,g⟩
    refine ⟨_, fun i => ⟨(k i).transpose,h i,?_⟩,g⟩
    rw [Ker.transpose_matrix,Matrix.opNorm_transpose]
  · rintro ⟨r,h,g⟩
    choose k hk hb using h
    refine ⟨fun i => (k i).transpose,fun i => hk i,
      g.smaller (Eventually.of_forall fun i => ?_)⟩
    rw [Ker.transpose_matrix,Matrix.opNorm_transpose]
    exact hb i

namespace Simple

theorem contraction (h : ∀ i, (R.rack i).Pass (S.rack i) (f i) 1) :
    R.Simple S f :=
  simple_iff.mpr ⟨_,h,.const 1⟩

theorem one (R : p.Sheet A) : R.Simple R 1 :=
  contraction fun _ => .one _

theorem zero : R.Simple S 0 :=
  simple_iff.mpr ⟨_,fun _ => .zero _ _,.const 0⟩

theorem neg (h : R.Simple S f) : R.Simple S (-f) := by
  obtain ⟨r,h,g⟩ := simple_iff.mp h
  exact simple_iff.mpr ⟨_,fun i => (h i).neg,g⟩

theorem mm {g} (h : R.Simple S f) (k : S.Simple T g) :
    R.Simple T (f ◆ g) := by
  obtain ⟨r,h,hr⟩ := simple_iff.mp h
  obtain ⟨s,k,hs⟩ := simple_iff.mp k
  exact simple_iff.mpr ⟨_,fun i => (h i).mul (k i),
    by simpa using hr.mul hs (fun i => (k i).nonneg)⟩

theorem kron {g} (h : R.Simple S f) (k : T.Simple U g) :
    (R.prod T).Simple (S.prod U) (f ⍟ g) := by
  obtain ⟨r,h,hr⟩ := simple_iff.mp h
  obtain ⟨s,k,hs⟩ := simple_iff.mp k
  exact simple_iff.mpr ⟨_,fun i => (h i).kron (k i),
    by simpa using hr.mul hs (fun i => (k i).nonneg)⟩

theorem root (h : p.Cost f 0) :
    Simple (p.layers.root A) (p.layers.root B) f :=
  simple_iff.mpr ⟨_,fun _ => .at_point
    (Rack.leg_on _ (Finset.mem_singleton_self _)) (Rack.leg_on _ (by simp)) _,h⟩

variable (R S)

theorem fst : R.Simple (R.sum S) (Mat.fst A B ℂ) := by
  refine contraction fun i => .of_sub
    (f := Sum.inl) (fun p x y => Rack.same_sum_ll ..) (fun _ _ => rfl)

theorem snd : S.Simple (R.sum S) (Mat.snd A B ℂ) :=
  contraction fun _ => .of_sub
    (f := Sum.inr) (fun _ _ _ => Rack.same_sum_rr ..) (fun _ _ => rfl)

theorem inl : (R.sum S).Simple R (Mat.inl A B ℂ) := by
  refine contraction fun i => .of_sub_rev
    (f := Sum.inl) (fun _ _ _ => Rack.same_sum_ll ..) ?_ (fun _ _ => by
      simp [Mat.inl,BSD.H.Row.Mat.graph])
  rintro (x|x) hx
  · exact (hx ⟨_,rfl⟩).elim
  · exact ⟨0,fun y => by simp⟩

theorem inr : (R.sum S).Simple S (Mat.inr A B ℂ) := by
  refine contraction fun i => .of_sub_rev
    (f := Sum.inr) (fun _ _ _ => Rack.same_sum_rr ..) ?_ (fun _ _ => by
      simp [Mat.inr,BSD.H.Row.Mat.graph])
  rintro (x|x) hx
  · exact ⟨0,fun y => by simp⟩
  · exact (hx ⟨_,rfl⟩).elim

end Simple

theorem tie {e : Reindex A B} (h : ∀ i, (R.rack i).Sub (S.rack i) (e i)) :
    p.layers.Tie R S e := by
  refine ⟨Simple.link ?_, Simple.link ?_⟩
  · rw [← Reindex.tr_mat]
    exact .contraction fun i => .of_sub (h i) (fun _ _ => rfl)
  · exact .contraction fun i => .of_sub_rev (h i)
      (fun x hx => (hx ((e i).surjective x)).elim) (fun _ _ => rfl)

end Sheet

theorem link_induction {motive : Op A B → Prop}
    (base : ∀ f, R.Simple S f → motive f)
    (add : ∀ f g, motive f → motive g → motive (f+g))
    (h : p.layers.Link R S f) : motive f := by
  change f ∈ AddSubgroup.closure {f | R.Simple S f} at h
  suffices motive f ∧ motive (-f) from this.1
  induction h using AddSubgroup.closure_induction with
  | mem f h => exact ⟨base f h,base _ (Sheet.Simple.neg h)⟩
  | zero => simpa using base _ .zero
  | add f g _ _ a b =>
    rw [neg_add]
    exact ⟨add _ _ a.1 b.1,add _ _ a.2 b.2⟩
  | neg f _ a => rw [neg_neg]; exact a.symm

theorem link_sum (h : p.layers.Link R S f) :
    ∃ (I : Type) (_ : Fintype I) (s : I → Op A B),
      f = ∑ i, s i ∧ ∀ i, R.Simple S (s i) := by
  refine link_induction (motive:=fun f => ∃ (I : Type) (_ : Fintype I) (s : I → Op A B),
    f = ∑ i, s i ∧ ∀ i, R.Simple S (s i)) ?_ ?_ h
  · intro f hf
    exact ⟨Unit,inferInstance,fun _ => f,by simp,fun _ => hf⟩
  · rintro f g ⟨I,instI,s,rfl,hs⟩ ⟨J,instJ,t,rfl,ht⟩
    exact ⟨I⊕J,inferInstance,Sum.elim s t,
      by simp [Fintype.sum_sum_type],
      by rintro (i|j); exacts [hs i,ht j]⟩

theorem link_mm (h : p.layers.Link R S f) {g} (k : p.layers.Link S T g) :
    p.layers.Link R T (f ◆ g) :=
  link_induction (motive := fun f => p.layers.Link R T (f ◆ g))
    (fun f hf => link_induction (motive := fun g => p.layers.Link R T (f ◆ g))
      (fun _ hg => (hf.mm hg).link)
      (fun _ _ a b => by rw [mm_add]; exact a.add b) k)
    (fun _ _ a b => by rw [add_mm]; exact a.add b) h

theorem link_kron (h : p.layers.Link R S f) {g} (k : p.layers.Link T U g) :
    p.layers.Link (R.prod T) (S.prod U) (f ⍟ g) :=
  link_induction (motive := fun f => p.layers.Link _ _ (f ⍟ g))
    (fun f hf => link_induction (motive := fun g => p.layers.Link _ _ (f ⍟ g))
      (fun _ hg => (hf.kron hg).link)
      (fun _ _ a b => by rw [kron_add]; exact a.add b) k)
    (fun _ _ a b => by rw [add_kron]; exact a.add b) h

theorem lawful (p : Place) : p.layers.Lawful where
  one R := (Sheet.Simple.one R).link
  mm h k := link_mm h k
  inl R S := (Sheet.Simple.inl R S).link
  inr R S := (Sheet.Simple.inr R S).link
  fst R S := (Sheet.Simple.fst R S).link
  snd R S := (Sheet.Simple.snd R S).link
  kron h k := link_kron h k
  swap _ _ := Sheet.tie (fun _ _ _ _ => and_comm)
  assoc _ _ _ := Sheet.tie (fun _ _ _ _ => and_assoc.symm)
  unitL _ := Sheet.tie (fun _ _ _ _ => ⟨fun h => ⟨fun _ => rfl,h⟩,And.right⟩)
  root_prod _ _ := Sheet.tie (fun _ _ _ _ =>
    ⟨fun h => ⟨fun e => congrArg Prod.fst (h e),fun e => congrArg Prod.snd (h e)⟩,
      fun h e => Prod.ext (h.1 e) (h.2 e)⟩)

theorem fee_budget (p : Place) (c i) :
    fee (p.lam i) (p.budget c i) = ↑c := by
  rw [budget,fee_exp,mul_div_cancel₀ _ (p.pos i).ne']

theorem Pays.fee_le {r c t} (h : p.Pays r c) (hc : c < t) :
    ∀ᶠ i in p.u, fee (p.lam i) (r i) ≤ ↑t := by
  filter_upwards [h t hc] with i hi
  exact (fee_mono (p.pos i).le hi).trans_eq (p.fee_budget t i)

theorem Pays.sum_zero {I : Type} [Fintype I] {r : I → ℕ → ℝ}
    (h : ∀ j, p.Pays (r j) 0) :
    p.Pays (fun i => ∑ j, r j i) 0 := by
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction with
  | empty => simpa using Pays.const (p:=p) 0
  | @insert j t hj ih => simp only [Finset.sum_insert hj]; exact (h _).add ih

end Place

namespace Ambient

variable (a : Ambient) {A B : Slot}
variable (R : a.toPlace.Sheet A) (S : a.toPlace.Sheet B)

theorem width_tags :
    Tendsto (fun i => a.H.width ((R.rack i).tags (S.rack i))) a.u (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Long.thin_tags R S (by positivity : 0 < ε/3)] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (a.H.width_nonneg _)]
  exact lt_of_le_of_lt ((Long.width_tf a.realizes).vertical (by positivity) hi) (by linarith)

variable {R S}

/-- Links are free in arbitrary diagrams along the ensemble. -/
theorem link_pass {f} (h : a.layers.Link R S f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in a.u,
      ∀ (J : Type) (T : Rack J) (X : Matrix J (A i) ℂ),
        a.P i (T.scene (S.rack i) (X * f i)) ≤
          a.P i (T.scene (R.rack i) X) + ε := by
  obtain ⟨I,inst,x,rfl,hx⟩ := Place.link_sum h
  choose r hr hp using fun j => Place.Sheet.simple_iff.mp (hx j)
  have hw := (a.width_tags R S).mul_const (Real.log (Nat.card I))
  rw [zero_mul] at hw
  filter_upwards [(Place.Pays.sum_zero hp).fee_le (half_pos he),
    (tendsto_order.mp hw).2 _ (half_pos he)] with i hi hw
  intro J T X
  have e : (∑ j, x j) i = ∑ j, x j i := by
    generalize (Finset.univ : Finset I) = s
    induction s using Finset.induction with
    | empty => simp
    | @insert j t hj ih => simp [Finset.sum_insert hj,ih]
  rw [e]
  apply ((a.fits i).inherits.right_sum a.triv (denseRange_isAlgClosed _)
    T ((R.rack i).left_on _) ((R.rack i).right_on _) (fun j => hr j i) X).trans
  rw [add_assoc]
  refine add_le_add le_rfl ((add_le_add (WithBot.coe_le_coe.mpr hw.le) hi).trans_eq ?_)
  rw [← WithBot.coe_add, add_halves]

end Ambient
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
