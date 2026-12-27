module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency.Nu

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open Flat Filter MeasureTheory
open scoped RealInnerProductSpace

variable {E F I K P Q R Λ : Type}

namespace Mask

/-! ### Raw identities -/
section
variable [Field K] [Fintype I] (t : ℝ) (M : Mask E I) (f : E → P) (z : Λ → K)

variable (r : I → R) (w : Signal R K Λ)

lemma mem_mtap (x) :
    x ∈ M.taps f r w ↔
      (∃ a ∈ M.test.pairs, x = (tested r w,a.mapX f)) ∨
      ∃ i, ∃ a ∈ (M.row i).tail, x = (Signal.X (r i),a.mapX f) := by
  simp only [taps,List.mem_append,List.mem_map,List.mem_flatMap,Finset.mem_toList,
    Finset.mem_univ,true_and]
  simp only [eq_comm]

lemma pull_taps_impl {Γ : Type} (g : Γ → Λ) :
    Bose.pull g (M.taps f r w) = M.taps f r (Signal.pull g w) := by
  simp [Bose.pull,taps,List.map_flatMap,Function.comp_def,tested]

lemma rename_taps_impl {S : Type} (g : R → S) :
    Bose.rename g (M.taps f r w) = M.taps f (fun i => g (r i)) (Signal.rename g w) := by
  simp [Bose.rename,taps,List.map_flatMap,Function.comp_def,tested]

lemma move_taps_impl (g : P → Q) :
    Bose.move (Pair.mapX g) (M.taps f r w) = M.taps (fun x => g (f x)) r w := by
  simp [Bose.move,taps,List.map_flatMap,Function.comp_def,Pair.mapX]

lemma map_raw_impl (g : P → Q) :
    Factor.map g (M.raw t f z) = M.raw t (fun x => g (f x)) z := by
  unfold raw
  rw [←Bose.fac_move_impl,move_taps_impl]
  rfl

lemma raw_mapX_impl (g : E → F) (v : F → P) :
    (M.map (Pair.mapX g)).raw t v z = M.raw t (fun x => v (g x)) z := by
  unfold raw
  have e : (M.map (Pair.mapX g)).loc v = M.loc (fun x => v (g x)) := rfl
  simp [e,taps,Pair.mapX,Function.comp_def]

lemma taps_const_impl (ρ : R → Pair P) {r}
    (hi : Function.Injective r) (hr : ∀ i, ρ (r i) = M.loc f i) :
    Bose.fac t ρ (M.taps f r (Signal.C z)) = M.raw t f z := by
  unfold raw
  rw [←Bose.fac_rename_impl t (M.loc f) hi.injOn (fun i _ => hr i),
    rename_taps_impl,Signal.rename_C]
  rfl

open Bose in
lemma raw_tent_impl (a b : Pair E) :
    (tent a b).raw t f z = Factor.of
      ((Layout.leg (f a.1) (fun m : ℕ => a.2 / t * m)).prod
       (Layout.leg (f b.1) (fun n : ℕ => -b.2 / t * n)))
      (fun l i => ((Polynomial.X + Polynomial.C (z l)) ^ i.1).coeff i.2) := by
  have e : (tent a b).taps f id (Signal.C z) =
      [(Signal.C z + Signal.X (),a.mapX f)] := by simp [taps,tested]
  rw [raw,e,fac_pf,pf_cons,pf_nil,mul_one,tap,pack_of]
  symm
  apply Factor.of_equiv (Equiv.prodCongr (Equiv.refl ℕ) (Finsupp.uniqueEquiv ()).symm)
  · simp [loc,leg]
  · simp [loc,leg]
  · rintro l ⟨m,n⟩
    simp
    rw [← MvPolynomial.coeff_uniqueAlgEquiv]
    simp [MvPolynomial.uniqueAlgEquiv_apply,add_comm]

lemma vars_taps_impl :
    Bose.vars (M.taps f r w) ⊆ Set.range r ∪ w.vars := by
  have hv (i) : (Signal.X (r i) : Signal R K Λ).vars ⊆ Set.range r ∪ w.vars :=
    (Signal.vars_X _).trans (Set.singleton_subset_iff.mpr (.inl ⟨i,rfl⟩))
  rintro x ⟨y,hy,hx⟩
  rcases (mem_mtap ..).mp hy with ⟨a,-,rfl⟩|⟨i,a,-,rfl⟩
  · exact ((Signal.vars_add w _).trans
      (Set.union_subset Set.subset_union_right (Signal.vars_sum (fun i _ => hv i)))) hx
  · exact hv i hx

private lemma raw_interp_id [PseudoMetricSpace P] {u : ℝ}
    {M N L : Mask P I} (hi : Interp u M N L) :
    Factor.Interp u (M.raw t id z) (N.raw t id z) (L.raw t id z) := by
  have aux (x : Signal I K Λ) {l m n} (h : Zip3 (Pair.Interp (P:=P) u) l m n) :
      Zip3 (Tap.Interp u) (l.map (x,·)) (m.map (x,·)) (n.map (x,·)) := by
    induction h with
    | nil => exact .nil
    | cons h _ ih => exact .cons ⟨rfl,rfl,h⟩ ih
  refine Bose.fac_interp_impl t (Zip3.append (aux _ (.cons hi.1.1 hi.1.2)) ?_)
    (fun i _ => (hi.2 i).1)
  generalize (Finset.univ.toList : List I) = l
  induction l with
  | nil => exact .nil
  | cons i l ih => exact Zip3.append (aux _ (hi.2 i).2) ih

lemma raw_interp_impl [PseudoMetricSpace P] {u : ℝ}
    {M N L : Mask E I} {f g h : E → P}
    (hi : Interp u (M.map (Pair.mapX f)) (N.map (Pair.mapX g)) (L.map (Pair.mapX h))) :
    Factor.Interp u (M.raw t f z) (N.raw t g z) (L.raw t h z) := by
  simpa only [raw_mapX_impl,id_eq] using raw_interp_id t z hi

end

lemma Proper.mapX_impl {M : Mask E I} (h : M.Proper) (g : E → F) :
    (M.map (Pair.mapX g)).Proper := by
  have aux {a b : Pair E} (h : b.Beats a) : (b.mapX g).Beats (a.mapX g) :=
    h.imp id (congrArg _)
  constructor
  · intro i a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact aux (h.row i _ hb)
  · intro i a ha
    rw [map_test,Clause.map_pairs] at ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact aux (h.beats i _ hb)

end Mask

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

namespace Mask

/-! ### Normalized identities -/

section
variable [Fintype I] (t : ℝ) (M : Mask E I)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private lemma transform (k : Pair E → Pair F) (q : E) (r : F) (c : ℝ)
    (h : ∀ a, (k a).eval r = a.eval q + c) :
    (M.map k).profile r = M.profile q + c ∧
    (M.map k).beta r = M.beta q := by
  have hp (u : Clause E) : (u.map k).profile r = u.profile q + c := by
    apply eq_of_forall_le_iff
    intro x
    rw [←sub_le_iff_le_add,Clause.le_profile,Clause.map_pairs,Clause.le_profile]
    simp only [List.mem_map,exists_exists_and_eq_and, h,sub_le_iff_le_add]
  have hm : (M.map k).profile r = M.profile q + c :=
    eq_of_forall_le_iff (fun x => by simp only
      [le_profile,map_clause,hp,←sub_le_iff_le_add])
  exact ⟨hm,by simp [beta,hp,hm,h]⟩

section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
private lemma shift_v (d q) :
    (M.shift d).profile q = M.profile q + ⟪d,q⟫ ∧
      (M.shift d).beta q = M.beta q :=
  transform M _ _ _ _ (by simp [Pair.eval,inner_add_left,add_right_comm])

lemma profile_shift_impl (d q) :
    (M.shift d).profile q = M.profile q + ⟪d,q⟫ := by
  exact (shift_v M d q).1

end

lemma base_shift_impl (d) : (M.shift d).base t = M.base t := by
  simp only [base,(shift_v M d _).2]

section
omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
private lemma map_v (g : E →ₗᵢ[ℝ] F) (q) :
    (M.map (Pair.mapX g)).profile q = M.profile (adj g q) ∧
      (M.map (Pair.mapX g)).beta q = M.beta (adj g q) := by
  simpa using transform M (Pair.mapX g) (adj g q) q 0 (by simp [Pair.eval_adj])

lemma profile_mapX_impl (g : E →ₗᵢ[ℝ] F) (q) :
    (M.map (Pair.mapX g)).profile q = M.profile (adj g q) := by
  exact (map_v M g q).1

end

lemma base_mapX_impl (g : E →ₗᵢ[ℝ] F) (hp : M.Proper) (_ht : 0 < t) :
    (M.map (Pair.mapX g)).base t = M.base t := by
  simp only [base,(map_v M g _).2]
  cases subsingleton_or_nontrivial E
  · have hz : M.beta 0 = 0 := by
      simp [beta,hp.profile_zero, fun i => (hp.row i).profile_zero]
    have h (x : E) : M.beta x = 0 := Subsingleton.elim x 0 ▸ hz
    simp [h]
  rw [← (Frequency.mp_nu_impl g t).map_eq, integral_map (by fun_prop)
    M.continuous_beta.aestronglyMeasurable]

/-- Upgrade a row by appending the test pairs -/
def promoted (i : I) : Clause E :=
  ⟨(M.row i).head, M.test.pairs ++ (M.row i).tail⟩

section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype I]
lemma promoted_profile (i) (q) :
    (M.promoted i).profile q = max ((M.row i).profile q) (M.test.profile q) :=
  eq_of_forall_ge_iff (fun x => by rw [max_le_iff]; simp only
    [Clause.profile_le,promoted,Clause.pairs,List.forall_mem_cons,List.forall_mem_append]; tauto)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma Proper.promoted {M : Mask E I} (hp : M.Proper) (i) : (M.promoted i).Proper := by
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · exact hp.beats i a h
  exact hp.row i a h
end

def loss (q : E) : ℝ := M.test.profile q - M.profile q

lemma Proper.integrable_loss {M : Mask E I} (hp : M.Proper) :
    Integrable M.loss (nu t) := by
  have h : Integrable (fun q => ∑ i, (M.promoted i).gap q) (nu t) :=
    integrable_finsetSum _ (fun i _ => (hp.promoted i).integrable_gap _)
  refine h.mono' (M.test.continuous_profile.sub M.continuous_profile).aestronglyMeasurable
    (ae_of_all _ fun q => ?_)
  rw [loss,Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (M.le_test q))]
  obtain ⟨_|i,hi⟩ := (M.profile_le q _).mp le_rfl
  · exact (sub_nonpos.mpr hi).trans (Finset.sum_nonneg (fun i _ => Clause.gap_nonneg _))
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => Clause.gap_nonneg _) (Finset.mem_univ i))
  rw [Clause.gap,promoted_profile]
  exact sub_le_sub (le_max_right ..) (((M.row i).head_le q).trans hi)

lemma Proper.integrable_beta_impl {t} {M : Mask E I} (hp : M.Proper) (_ht : 0 < t) :
    Integrable M.beta (nu t) := by
  exact (hp.integrable_loss _).add
    (integrable_finsetSum _ (fun i _ => (hp.row i).integrable_gap _))

variable [Field K] (f : E → P) (z : Λ → K)

lemma map_fac_impl (g : P → Q) :
    Factor.map g (M.fac t f z) = M.fac t (fun x => g (f x)) z := by
  simp [fac,map_raw_impl]

lemma pull_fac_impl {Γ : Type} (g : Γ → Λ) :
    Factor.pull g (M.fac t f z) = M.fac t f (fun l => z (g l)) := by
  simp [fac,raw,← Bose.fac_pull_impl,pull_taps_impl]

lemma mapCoeff_fac_impl {L : Type} [Field L] (g : K →+* L) :
    Factor.mapCoeff g (M.fac t f z) = M.fac t f (fun l => g (z l)) := by
  simp [fac,raw,← Bose.fac_mapCoeff_impl,taps,tested,Bose.mapCoeff,List.map_flatMap,
    Function.comp_def]

lemma fac_shift_impl (d : E) :
    (M.shift d).fac t f z = M.fac t (fun x => f (x + d)) z := by
  rw [fac,base_shift_impl,shift,raw_mapX_impl,fac]

lemma fac_mapX_impl (g : E →ₗᵢ[ℝ] F) (v : F → P) (hp : M.Proper) (ht : 0 < t) :
    (M.map (Pair.mapX g)).fac t v z = M.fac t (fun x => v (g x)) z := by
  rw [fac,base_mapX_impl _ _ g hp ht,raw_mapX_impl,fac]

lemma fac_interp_impl [PseudoMetricSpace P] {u : ℝ}
    {M N L : Mask E I} {f g h : E → P}
    (hi : Interp u (M.map (Pair.mapX f)) (N.map (Pair.mapX g)) (L.map (Pair.mapX h)))
    (hb : L.base t = (1-u) * M.base t + u * N.base t) :
    Factor.Interp u (M.fac t f z) (N.fac t g z) (L.fac t h z) := by
  exact (raw_interp_impl _ _ hi).mul (Factor.Interp.cash (by rw [hb]; ring))

lemma fac_on_impl {U : Set P}
    (h : ∀ i, ∀ a ∈ (M.clause i).pairs, f a.1 ∈ U) :
    (M.fac t f z).On U := by
  refine Factor.On.mul (Bose.fac_on_impl _ _
    (fun i _ => h (some i) (M.row i).head (by simp)) ?_) (Factor.on_cash _)
  intro x hx
  rcases (mem_mtap ..).mp hx with ⟨a,ha,rfl⟩|⟨i,a,ha,rfl⟩
  · exact h none a ha
  exact h (some i) a (by simp [ha])

open scoped Topology in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma vanish {x : Pair E} (h : ∀ᶠ q in 𝓝 0, x.eval q = 0)
    (q) : x.eval q = 0 := by
  have hz := h.self_of_nhds
  rw [Pair.eval_zero] at hz
  have ht : Tendsto (fun s : ℝ => s • q) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using
      (tendsto_id (α:=ℝ) (x:=𝓝 0)).smul_const q)
  obtain ⟨s,e,hs⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  have hs : 0 < s := hs
  simpa [Pair.eval,real_inner_smul_right,hz,hs.ne'] using e

lemma interp_base_impl {u : ℝ} {M N L : Mask E I}
    (hm : M.Proper) (hn : N.Proper) (hl : L.Proper) (ht : 0 < t)
    (hc : ∀ i q, (L.clause i).profile q =
      (1-u) * (M.clause i).profile q + u * (N.clause i).profile q)
    (hp : ∀ q, L.profile q = (1-u) * M.profile q + u * N.profile q) :
    L.base t = (1-u) * M.base t + u * N.base t := by
  unfold base
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((hm.integrable_beta_impl ht).const_mul _) ((hn.integrable_beta_impl ht).const_mul _)]
  refine integral_congr_ae (ae_of_all _ (fun q => ?_))
  have gap (i) : (L.row i).profile q - (L.row i).head.eval q =
      (1-u)*((M.row i).profile q - (M.row i).head.eval q) +
      u*((N.row i).profile q - (N.row i).head.eval q) := by
    have hai := hc (some i)
    simp only [clause_some] at hai
    have e : Pair.eval ((L.row i).head -
        ((1-u) • (M.row i).head + u • (N.row i).head)) q = 0 := by
      apply vanish
      filter_upwards [(hm.row i).near,(hn.row i).near,(hl.row i).near] with x a b c
      simp [←a,←b,←c,hai]
    simp only [Pair.sub_eval,Pair.add_eval,Pair.smul_eval,sub_eq_zero] at e
    rw [hai,e]
    ring
  have test := hc none
  simp only [clause_none] at test
  simp only [beta,test,hp,gap,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

end
end Mask
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
