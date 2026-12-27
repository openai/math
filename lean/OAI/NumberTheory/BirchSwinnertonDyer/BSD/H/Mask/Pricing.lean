module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose.Paths
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mask.Identities

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mask

open Flat MeasureTheory Filter
open scoped RealInnerProductSpace Topology Classical

variable {P Q K R S Λ Γ I J E : Type} [Field K]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-!
Pricing a mask. We account directly for additions of taps of a single
signal via the read bound. The lower bound on the baseline is by
*restoring* taps until the mask dominates independent one-row systems.
-/

open Bose

variable {f : E → P} {s s' : Bose P R K Λ}

lemma span_incr {q h h'} (he : h' ≤ h) (hs : s ⊆ s') :
    span s f q h ≤ span s' f q h' := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z ⟨a,ha,h⟩
  exact AddSubgroup.subset_closure ⟨a,hs ha,he.trans h⟩

def bank (f : E → P) (z : Signal R K Λ) (l : List (Pair E)) : Bose P R K Λ :=
  l.map (fun a => (z,a.mapX f))

lemma bank_read {z : Signal R K Λ} (c : Clause E) {q h}
    (he : h ≤ c.profile q) (hs : bank f z c.pairs ⊆ s) : z ∈ span s f q h := by
  obtain ⟨a,ha,ha'⟩ := (Clause.le_profile ..).mp he
  exact AddSubgroup.subset_closure ⟨a,hs (List.mem_map.mpr ⟨_,ha,rfl⟩),ha'⟩

variable [Fintype I]

section
variable (M : Mask E I) (f : E → P) (r : I → R)

def sides : Bose P R K Λ :=
  Finset.univ.toList.flatMap (fun i => bank f (Signal.X (r i)) (M.row i).pairs)

def allTaps (z : Signal R K Λ) : Bose P R K Λ :=
  bank f (tested r z) M.test.pairs ++ M.sides f r

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma side (i) :
    bank f (Signal.X (r i)) (M.row i).pairs ⊆ M.sides (K:=K) (Λ:=Λ) f r :=
  fun _ h => List.mem_flatMap.mpr ⟨i, by simp,h⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma all_mem (z : Signal R K Λ) (x) :
    x ∈ M.allTaps f r z ↔ x ∈ M.taps f r z ∨
      ∃ i, (Signal.X (r i), M.loc f i) = x := by
  simp only [allTaps,sides,taps,bank,List.mem_append,List.mem_flatMap,Finset.mem_toList,
    Finset.mem_univ,true_and, Clause.pairs,List.map_cons,List.mem_cons,loc,exists_or]
  simp only [eq_comm]
  tauto

lemma all_read (z : Signal R K Λ) (hs : M.allTaps f r z ⊆ s)
    {q h} (hq : h ≤ M.profile q) : z ∈ span s f q h := by
  have h1 := bank_read M.test (hq.trans (M.le_test _))
    (fun _ hb => hs (List.mem_append.mpr (.inl hb)))
  rw [← show tested r z - ∑ i, Signal.X (r i) = z from add_sub_cancel_right ..]
  refine AddSubgroup.sub_mem _ h1 (AddSubgroup.sum_mem _ (fun i _ =>
    bank_read (M.row i) (hq.trans (M.le_row _ i)) (fun _ hb =>
      hs (List.mem_append.mpr (.inr (M.side _ _ i hb))))))

end

lemma read_impl
    (M : Mask E I) (f : E → P) (r : I → R) (z : Signal R K Λ)
    (s : Bose P R K Λ) (htaps : M.taps f r z ⊆ s)
    (hrows : ∀ i, (Signal.X (r i), M.loc f i) ∈ s)
    (q : E) {h : ℝ} (hq : h ≤ M.profile q) :
    z ∈ Bose.span s f q h := by
  refine all_read M f r z (fun x hx => ?_) hq
  rcases (all_mem ..).mp hx with h|⟨i,rfl⟩
  · exact htaps h
  exact hrows i

variable [Finite Λ] {p : TF P K} {t : ℝ} {M : Mask E I}
    (A : Factor P K Λ) (ρ : R → Pair P) {r : I → R}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma val_all (hl : ∀ i, ρ (r i) = M.loc f i) (z : Signal R K Λ) :
    val p t ρ A (M.allTaps f r z ++ s) = val p t ρ A (M.taps f r z ++ s) := by
  apply le_antisymm
  · apply Has.bound
    intro x hx
    rw [List.mem_append,all_mem] at hx
    rcases hx with (h|⟨i,rfl⟩)|h
    · exact Has.mem (List.mem_append.mpr (.inl h))
    · rw [←hl]; exact Has.row _
    · exact Has.mem (List.mem_append.mpr (.inr h))
  · apply val_mono
    intro x hx
    rw [List.mem_append,all_mem]
    exact (List.mem_append.mp hx).imp_left Or.inl

variable [MetricSpace P] [Nontrivial E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

-- Reset order below via explicit args where needed.
variable (hp : p.Realizes) (ht : 0 < t) (hf : Isometry f)

section
include hp ht hf

lemma bill {z : Signal R K Λ} (c : Clause E)
    {g} (hg : Integrable g (nu t))
    (hr : ∀ᵐ q ∂nu t, 0 ≤ g q ∧ z ∈ span s f q (c.profile q - g q)) :
    val p t ρ A (bank f z c.pairs ++ s) ≤
      val p t ρ A s + ↑(∫ q, g q ∂nu t) := by
  suffices ∀ l ⊆ c.pairs,
      val p t ρ A (bank f z l ++ s) ≤ val p t ρ A s + ↑(∫ q, g q ∂nu t)
    from this _ (fun _ => id)
  intro l
  induction l using List.reverseRecOn generalizing s g with
  | nil =>
    exact fun _ => le_add_of_nonneg_right (EReal.coe_nonneg.mpr
      (integral_nonneg_of_ae (hr.mono (fun _ h => h.1))))
  | append_singleton l a ih =>
    intro sub
    let w (q) := max 0 (a.eval q - (c.profile q - g q))
    have wa (q) (h : 0 ≤ g q) : w q ≤ g q :=
      max_le h (by
        have : a.eval q ≤ c.profile q := (Clause.le_profile ..).mpr ⟨_,sub (by simp),le_rfl⟩
        linarith)
    have iw : Integrable w (nu t) := by
      refine hg.mono' (aestronglyMeasurable_const.sup
        ((Pair.continuous_eval a).aestronglyMeasurable.sub
        (c.continuous_profile.aestronglyMeasurable.sub hg.aestronglyMeasurable))) ?_
      filter_upwards [hr] with q hq
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ w q from le_max_left ..)]
      exact wa q hq.1
    let u := (z,a.mapX f)::s
    have e : val p t ρ A u ≤ val p t ρ A s + ↑(∫ q, w q ∂nu t) := by
      refine price_read_impl hp ht hf A ρ iw ?_
      filter_upwards [hr] with q hq
      exact ⟨le_max_left .., span_incr (by unfold w; grind) (fun _ => id) hq.2⟩
    have h' : ∀ᵐ q ∂nu t, 0 ≤ g q - w q ∧ z ∈ span u f q (c.profile q - (g q - w q)) := by
      filter_upwards [hr] with q hq
      refine ⟨sub_nonneg.mpr (wa q hq.1),?_⟩
      by_cases hw : w q = 0
      · rw [hw,sub_zero]
        exact span_incr le_rfl (fun _ => List.mem_cons_of_mem _) hq.2
      exact AddSubgroup.subset_closure ⟨a, List.mem_cons_self, by unfold w at *; grind⟩
    rw [bank,List.map_append,List.append_assoc]
    refine (ih (hg.sub iw) h' (fun _ h => sub (List.mem_append.mpr (.inl h)))).trans
      ((add_le_add e le_rfl).trans ?_)
    rw [add_assoc, ← EReal.coe_add, integral_sub' hg iw, add_sub_cancel]

variable (hm : M.Proper) (hi : Function.Injective r)
    (hl : ∀ i, ρ (r i) = M.loc f i) (hs : ∀ i, r i ∉ Bose.vars s)
include hm hi hl hs

omit [Nontrivial E] in
lemma side_bill :
    val p t ρ A (M.sides f r ++ s) + ↑(∫ q, M.loss q ∂nu t) =
      val p t ρ A s + ↑(M.base t) := by
  have e (i) : Bose.star p t (ρ (r i)) ((M.row i).pairs.map (Pair.mapX f)) =
      ↑(∫ q, (M.row i).gap q ∂nu t) := by
    have hp' := pull_realizes hp hf
    rw [hl, loc, star_move,(hm.row i).star_pairs hp' ht,((hm.row i).result hp' ht).2]
  have h := stars_indep p t ρ A _ r hi hs (Finset.nodup_toList Finset.univ)
    (fun i => (M.row i).pairs.map (Pair.mapX f))
  simp only [bundle,List.map_map,Function.comp_def,e] at h
  rw [sides]
  unfold bank
  rw [h,add_assoc,Finset.sum_map_toList,←real_sum,← EReal.coe_add]
  congr 2
  rw [add_comm, ← integral_finsetSum _ (fun i _ => (hm.row i).integrable_gap t),
    ← integral_add (hm.integrable_loss _)
      (integrable_finsetSum _ (fun i _ => (hm.row i).integrable_gap t))]
  rfl

lemma upper {z : Signal R K Λ} {g} (hg : Integrable g (nu t))
    (hr : ∀ᵐ q ∂nu t, 0 ≤ g q ∧ z ∈ span s f q (M.profile q - g q)) :
    val p t ρ A (M.taps f r z ++ s) ≤
      val p t ρ A s + ↑(M.base t) + ↑(∫ q, g q ∂nu t) := by
  rw [←val_all A ρ hl,allTaps,List.append_assoc,
    ← side_bill A ρ hp ht hf hm hi hl hs,
    add_assoc, ← EReal.coe_add, ← integral_add (hm.integrable_loss _) hg]
  refine bill A ρ hp ht hf _ ((hm.integrable_loss _).add hg) ?_
  filter_upwards [hr] with q hq
  have htq := M.le_test q
  simp only [loss,← sub_sub,sub_sub_cancel]
  exact ⟨by linarith [hq.1], AddSubgroup.add_mem _
    (span_incr le_rfl (fun _ h => List.mem_append.mpr (.inr h)) hq.2)
    (AddSubgroup.sum_mem _ (fun i _ => bank_read (M.row i)
      ((sub_le_self _ hq.1).trans (M.le_row q i))
      (fun _ h => List.mem_append.mpr (.inl (M.side _ _ i h)))))⟩

end

def up (M : Mask E I) (i : I) : Mask E I :=
  ⟨M.test,fun j => if j=i then M.promoted i else M.row j⟩

section
omit [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (M) (i : I)
section
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
lemma up_eq : (M.up i).row i = M.promoted i := _root_.ite_eq_left rfl
lemma up_ne {j} (h : j ≠ i) : (M.up i).row j = M.row j := _root_.ite_eq_right h
lemma up_head (j) : ((M.up i).row j).head = (M.row j).head := by
  by_cases h : j=i
  · rw [h,up_eq]; rfl
  rw [up_ne _ _ h]
omit [MetricSpace P] in
lemma up_loc (f : E → P) : (M.up i).loc f = M.loc f := by
  funext; rw [loc,up_head,loc]
lemma up_proper (hm : M.Proper) : (M.up i).Proper := by
  constructor
  · intro j
    by_cases h : j=i
    · rw [h,up_eq]; exact hm.promoted i
    rw [up_ne _ _ h]; exact hm.row j
  · intro j
    rw [up_head]
    exact hm.beats j
end

lemma up_delta (q) :
    (M.up i).beta q - M.beta q =
      max 0 (M.test.profile q - max ((M.row i).profile q) ((M.up i).profile q)) := by
  have e : M.profile q = min ((M.row i).profile q) ((M.up i).profile q) := by
    apply eq_of_forall_le_iff
    intro x
    rw [le_min_iff,le_profile',le_profile']
    constructor
    · rintro ⟨h,g⟩
      refine ⟨g i,h, fun j => ?_⟩
      by_cases w : j=i
      · rw [w,up_eq,promoted_profile]
        exact le_max_of_le_right h
      rw [up_ne _ _ w]; exact g j
    · rintro ⟨h,h',g⟩
      refine ⟨h', fun j => ?_⟩
      by_cases w : j=i
      · rwa [w]
      rw [← up_ne M i w]; exact g j
  have u : (M.up i).profile q ≤ M.test.profile q := (M.up i).le_test q
  rw [beta,beta,show (M.up i).test = M.test from rfl,e,add_sub_add_comm,
    ← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [up_head,up_eq,promoted_profile]
    grind
  · intro j _ h
    rw [up_ne _ _ h,sub_self]
  · simp
end

omit [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Finite Λ] [MetricSpace P] in
lemma up_subset (M : Mask E I) (i) (z : Signal R K Λ) :
    (M.up i).allTaps f r z ⊆ bank f (Signal.X (r i)) M.test.pairs ++ M.allTaps f r z := by
  intro x hx
  simp only [allTaps,sides,List.mem_append,List.mem_flatMap, Finset.mem_toList,
    Finset.mem_univ,true_and] at hx ⊢
  rcases hx with h|⟨j,h⟩
  · exact .inr (.inl h)
  by_cases w : j = i
  · subst j
    rw [up_eq] at h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    have e : a ∈ M.test.pairs ∨ a ∈ (M.row i).pairs := by
      simp only [promoted,Clause.pairs,List.mem_cons,List.mem_append] at ha ⊢
      tauto
    exact e.imp (fun h => List.mem_map.mpr ⟨a,h,rfl⟩)
      (fun h => .inr ⟨i,List.mem_map.mpr ⟨a,h,rfl⟩⟩)
  rw [up_ne _ _ w] at h
  exact .inr (.inr ⟨j,h⟩)

section
include hp ht hf
variable (hm : M.Proper) (r : I → R)
include hm

lemma up_cost (i : I) :
    val p t ρ A ((M.up i).allTaps f r 0 ++ s) ≤
      val p t ρ A (M.allTaps f r 0 ++ s) + ↑((M.up i).base t - M.base t) := by
  have ih := (M.up_proper i hm).integrable_beta_impl ht
  have ig := hm.integrable_beta_impl ht
  rw [base,base,← integral_sub ih ig]
  refine le_trans ?_ (bill A ρ hp ht hf (z:=Signal.X (r i)) M.test (ih.sub ig)
    (ae_of_all _ (fun q => ?_)))
  · rw [← List.append_assoc]
    apply val_mono
    intro x hx
    rw [List.mem_append] at hx ⊢
    exact hx.imp_left (fun h => M.up_subset i 0 h)
  rw [up_delta]
  refine ⟨le_max_left ..,?_⟩
  generalize hw : M.test.profile q - _ = w
  have wle : w ≤ max ((M.row i).profile q) ((M.up i).profile q) := by grind
  let G := span (M.allTaps f r 0 ++ s) f q w
  have row (j) (h : w ≤ (M.row j).profile q) : Signal.X (r j) ∈ G :=
    bank_read _ h (fun _ hi => List.mem_append.mpr
      (.inl (List.mem_append.mpr (.inr (M.side _ _ j hi)))))
  rcases le_max_iff.mp wle with h|h
  · exact row _ h
  have hz : tested r 0 ∈ G :=
    bank_read M.test (h.trans ((M.up i).le_test _))
      (fun _ hi => List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hi))))
  rw [tested,zero_add,← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hz
  exact (G.add_mem_cancel_right (G.sum_mem (fun j hj => row j (by
    rw [← M.up_ne i (Finset.mem_erase.mp hj).1]
    exact h.trans ((M.up i).le_row q j))))).mp hz

variable (hi : Function.Injective r)
    (hl : ∀ i, ρ (r i) = M.loc f i) (hs : ∀ i, r i ∉ Bose.vars s)
include hi hl hs

lemma lower_zero :
    val p t ρ A s + ↑(M.base t) ≤ val p t ρ A (M.allTaps f r 0 ++ s) := by
  suffices ∀ d : Finset I, (∀ i ∉ d, ∀ q, M.test.profile q ≤ (M.row i).profile q) →
      val p t ρ A s + ↑(M.base t) ≤ val p t ρ A (M.allTaps f r 0 ++ s)
    from this Finset.univ (by simp)
  intro d
  induction d using Finset.induction_on generalizing M with
  | empty =>
    intro h
    have el (q) : M.loss q = 0 :=
      sub_eq_zero.mpr (le_antisymm
        ((le_profile' ..).mpr ⟨le_rfl,fun i => h i (by simp) q⟩)
        (M.le_test q))
    rw [← side_bill A ρ hp ht hf hm hi hl hs]
    simp only [el,integral_zero,EReal.coe_zero,add_zero, allTaps,List.append_assoc]
    exact val_mono _ _ _ _ (fun _ h => List.mem_append.mpr (.inr h))
  | @insert i d _ ih =>
    intro h
    apply (EReal.addLECancellable_coe ((M.up i).base t - M.base t)).add_le_add_iff_right.mp
    rw [add_assoc,← EReal.coe_add,add_sub_cancel]
    refine le_trans (ih (M.up_proper i hm) (by rw [up_loc]; exact hl) ?_)
      (up_cost A ρ hp ht hf hm r i)
    intro j hj q
    change M.test.profile q ≤ _
    by_cases w : j=i
    · rw [w,up_eq,promoted_profile]
      exact le_max_right ..
    rw [up_ne _ _ w]
    exact h j (by simp [w,hj]) q

lemma lower (z : Signal R K Λ) (hz : ∀ i, r i ∉ z.vars) :
    val p t ρ A s + ↑(M.base t) ≤ val p t ρ A (M.taps f r z ++ s) := by
  rw [←val_all A ρ hl]
  refine (lower_zero A ρ hp ht hf hm r hi hl hs).trans ?_
  let d : R → ℤ := fun x => if x ∈ Set.range r then 1 else 0
  have hz' : High d 1 z 0 :=
    (High.vars_zero (fun x h => _root_.ite_eq_right (by rintro ⟨i,rfl⟩; exact hz i h))).drop (by decide)
  have hx (i) : High d 1 (Signal.X (r i) : Signal R K Λ) (Signal.X (r i)) := by
    rw [← show d (r i) = 1 by simp [d]]
    exact High.X _
  have ht' : High d 1 (tested r z) (tested r 0) := by
    refine hz'.add ?_
    generalize (Finset.univ : Finset I) = u
    induction u using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact High.zero
    | @insert _ _ h ih => rw [Finset.sum_insert h]; exact (hx _).add ih
  apply val_face (d:=d)
  refine Face.append (Face.append (Face.of_map (fun _ _ => ⟨rfl,_,ht'⟩))
    (Face.self ?_)) (Face.zero ?_)
  · intro x hw
    obtain ⟨i,-,h⟩ := List.mem_flatMap.mp hw
    obtain ⟨a,-,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,_,hx i⟩
  · intro x h
    exact _root_.ite_eq_right (by rintro ⟨i,rfl⟩; exact hs i h)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mask
