module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Diagonal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose

open MvPolynomial hiding vars rename
open scoped Classical

variable {P Q K R S Λ Γ I J : Type} [Field K]

/-!
One-row systems at arbitrary placements. Price of a single connection
(wire) via diagonal evaluation. Universal increment inequality
specialized to one row.
-/

open Flat

variable (p : TF P K)

section Diagonal

variable (s : Finset P) (L : Layout P I)

lemma eval_point [Finite I] [DecidableEq I] (i : I) :
    p.eval L (fun j => if j = i then 1 else 0) = ↑(L.score i) := by
  rw [←wbIncl.injective.eq_iff,←p.price_eq_eval,wbIncl_coe]
  have hf : (Format.tiny P Unit).Morph L.fmt (fun _ => i) := Format.morph_const _
  rw [←p.price_pad _ _ hf (fun _ _ _ => rfl) (by simp)]
  change p.price (Layout.tiny P Unit (L.score i)) _ = _
  rw [p.price_tiny _ _ ()]
  simp

lemma price_geo (hs : s.Nonempty) (hL : L.fmt.On s) (f : ℕ → I)
    (hf : ∀ x ∈ s, ∀ i j, L.fmt.agrees x (f i) (f j) → i = j)
    {c : ℝ} (hc : c < 0) (he : ∀ i, L.score (f i) = c*i) :
    p.price L ((Set.range f).indicator (fun _ => 1)) =
      ↑(-p.width s * Real.log (1 - Real.exp (c / p.width s))) := by
  let a : I → K := (Set.range f).indicator (fun _ => 1)
  have hi : Function.Injective f := fun i j e => hf _ hs.choose_spec _ _
    (by rw [e]; exact L.fmt.refl ..)
  have cut (d : Set I) [Finite d] (hd : L.fmt.Rect d) :
      ∃ u : Finset ℕ, (∀ i, f i ∈ d → i ∈ u) ∧
      p.eval (L.sub hd) (fun i => a i) =
        lse (p.width s) (fun j : u => ↑(c*(j.val : ℝ))) := by
    let u := ((Set.toFinite d).preimage hi.injOn).toFinset
    have hu i : i ∈ u ↔ f i ∈ d := by simp [u]
    let v (j : u) : d := ⟨f j,(hu _).mp j.property⟩
    let b (j : u) (i : d) : K := if i = v j then 1 else 0
    have e : (fun i : d => a i) = fun i => ∑ j, b j i := by
      funext i
      by_cases h : i.val ∈ Set.range f
      · rw [show a i = 1 by exact Set.indicator_of_mem h _]
        obtain ⟨j,hj⟩ := h
        let k : u := ⟨j,(hu _).mpr (hj.symm ▸ i.property)⟩
        rw [show i = v k from Subtype.ext hj.symm, Finset.sum_eq_single k]
        · simp [b]
        · intro l _ g
          exact _root_.ite_eq_right (fun e => g (Subtype.ext (hi (congrArg Subtype.val e.symm))))
        · simp
      · rw [show a i = 0 by exact Set.indicator_of_notMem h _]
        symm
        refine Finset.sum_eq_zero (fun j _ => _root_.ite_eq_right ?_)
        rintro rfl; exact h ⟨_,rfl⟩
    refine ⟨u,fun i => (hu i).mpr, ?_⟩
    rw [e, p.eval_sum (L := L.sub hd) s hs (fun _ h _ _ => hL _ h _ _)]
    · simp [b,eval_point,v,he]
    · intro x hx i j g m n h h'
      simp [b] at h h'
      subst i; subst j
      exact Subtype.ext (hf _ hx _ _ g)
  rcases (p.width_nonneg s).eq_or_lt with hw|hw
  · rw [←hw,neg_zero,zero_mul]
    refine le_antisymm (TF.price_le fun d _ hd => ?_) ?_
    · obtain ⟨u,_,e⟩ := cut d hd
      change wbIncl (p.eval (L.sub hd) (fun i => a i)) ≤ _
      rw [wbIncl_le_coe, e, ←hw,lse_zero_le]
      exact fun i => WithBot.coe_le_coe.mpr (mul_nonpos_of_nonpos_of_nonneg hc.le (by positivity))
    · simpa [he,a] using p.entry_le_price L a (f 0)
  let w := p.width s
  let r := Real.exp (c/w)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hc hw)
  have hr0 : 0 < r := Real.exp_pos _
  have cap (u : Finset ℕ) (x : ℝ) :
      lse w (fun j : u => ↑(c*(j.val : ℝ))) ≤ ↑x ↔
      ∑ j ∈ u, r^j ≤ Real.exp (w⁻¹*x) := by
    rw [← (wbExpScaled w hw).le_iff_le, wbExpScaled_lse, ← NNReal.coe_le_coe,
        finsum_eq_sum_of_fintype, NNReal.coe_sum]
    change ∑ j : u, Real.exp (w⁻¹*(c*(j.val : ℝ))) ≤ Real.exp (w⁻¹*x) ↔ _
    rw [←Finset.sum_attach u]
    refine iff_of_eq (congrArg (· ≤ _) ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [r]
    rw [←Real.exp_nat_mul]
    congr 1; ring
  have sum := hasSum_geometric_of_lt_one hr0.le hr
  let y := -w * Real.log (1-r)
  have ey : Real.exp (w⁻¹*y) = (1-r)⁻¹ := by
    dsimp only [y]
    rw [neg_mul,mul_neg,inv_mul_cancel_left₀ hw.ne',Real.exp_neg,Real.exp_log (by linarith)]
  change p.price L a = ↑y
  refine le_antisymm (TF.price_le fun d _ hd => ?_) ?_
  · obtain ⟨u,_,e⟩ := cut d hd
    rw [wbIncl_le_coe,e,cap,ey]
    rw [←sum.tsum_eq]
    exact sum.summable.sum_le_tsum _ (fun _ _ => by positivity)
  by_contra! h
  obtain ⟨x,hx,hxy⟩ := EReal.exists_between_coe_real h
  have lt : Real.exp (w⁻¹*x) < (1-r)⁻¹ := by
    rw [←ey,Real.exp_lt_exp]
    exact mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp hxy) (inv_pos.mpr hw)
  refine lt.not_ge (le_of_tendsto' sum fun u => ?_)
  have := (L.fmt.finite_hull (u.finite_toSet.image f)).to_subtype
  obtain ⟨v,hv,e⟩ := cut _ (L.fmt.rect_hull (f '' (u : Set ℕ)))
  have g := (p.eval_sub_le_price L a (L.fmt.rect_hull (f '' (u : Set ℕ)))).trans hx.le
  rw [wbIncl_le_coe,e,cap] at g
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)) g
  exact fun i hi => hv _ (L.fmt.subset_hull _ ⟨i,hi,rfl⟩)
end Diagonal

variable (t : ℝ)

def bundle (z : Signal R K Λ) (l : List (Pair P)) : Bose P R K Λ :=
  l.map (fun b => (z,b))

/-- One-row fee. Row pair followed by a list of taps. -/
def star (a : Pair P) (l : List (Pair P)) :=
  fee p t (fun _ => a) (bundle (Signal.X ()) l)

lemma linear_bundle (l : List (Pair P)) (r : R) :
    Linear (K:=K) (bundle (Signal.X r) l) := by
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact forms_X (Set.mem_univ _)

lemma run_bundle (z : S → Signal R K Λ) (i) (l : List (Pair P)) :
    run z (bundle (Signal.X i) l) = bundle (z i) l := by
  simp [bundle,run,Function.comp_def,feed_X]

lemma fee_nil (ρ : R → Pair P) : fee p t ρ [] = 0 := by
  rw [fee,val_nil,Factor.price_one]
  simp

lemma fee_nonneg (ρ : R → Pair P) (m) : 0 ≤ fee p t ρ m := by
  rw [←fee_nil p t ρ]
  exact val_mono p t ρ 1 (by simp)

lemma star_nil (a : Pair P) : star p t a [] = 0 := fee_nil ..

/-- Explicit array. -/
lemma star_array (a : Pair P) (L : Layout P I) (N : I → ℕ) (l)
    (h : pf t (bundle (Signal.X ()) l) =
      Factor.of L (fun (_ : Unit) i => (X () : MvPolynomial Unit K) ^ N i)) :
    star p t a l =
      p.price (L.prod (rows t (fun _ => a)))
        (fun i => if Finsupp.single () (N i.1) = i.2 then 1 else 0) := by
  rw [star,fee_eq,fac_pf,h,pack_of,Factor.price_of]
  simp [finsum_eq_sum_of_fintype,X_pow_eq_monomial,coeff_monomial]

lemma star_all [Fintype I] (a : Pair P) (b : I → Pair P) :
    star p t a (Finset.univ.toList.map b) =
      p.price ((taps t b).prod (rows t (fun _ => a)))
        (fun i => if Finsupp.single () (∑ j, i.1 j) = i.2 then 1 else 0) := by
  apply star_array
  rw [bundle,List.map_map,pf_all]
  refine Factor.of_congr rfl ?_
  simp [Finset.prod_pow_eq_pow_sum]

lemma star_single {a b : Pair P} (ht : 0 < t) (h : b.2 < a.2) :
    star p t a [b] = ↑(-p.dist b.1 a.1 *
      Real.log (1 - Real.exp ((b.2 - a.2) / (t * p.dist b.1 a.1)))) := by
  let f (n : ℕ) := (n,Finsupp.single () n)
  rw [star_array p t a (leg t b) id]
  · rw [show (fun i => if Finsupp.single () (id i.1) = i.2 then (1:K) else 0) =
          (Set.range f).indicator (fun _ => 1) by
        funext ⟨m,n⟩; simp [Set.indicator,f]]
    rw [price_geo p {b.1,a.1} (c := (b.2 - a.2)/t),p.width_pair,div_mul_eq_div_div]
    · simp
    · intro x hx i j
      constructor
      · rintro rfl; simp at hx
      · rintro _ rfl; simp at hx
    · intro x hx i j g
      simp at hx
      rcases hx with rfl | rfl
      · exact g.1 rfl
      · simpa [f] using g.2 () rfl
    · exact div_neg_of_neg_of_pos (by linarith) ht
    · intro i
      simp [leg,f]
      ring
  · simp [bundle,pf,tap]

lemma vars_bundle (l : List (Pair P)) (z : Signal R K Λ) :
    vars (bundle z l) ⊆ z.vars := by
  rintro _ ⟨a,ha,h⟩
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact h

variable [Finite Λ] (ρ : R → Pair P) (A : Factor P K Λ)
variable {s : Bose P R K Λ} {z : Signal R K Λ} {a : Pair P}

lemma star_cmp (ha : Has p t ρ A s z a) {l}
    (hl : ∀ b ∈ l, Has p t ρ A s z b) (k) :
    val p t ρ A (bundle z k ++ s) + star p t a l ≤
      val p t ρ A s + star p t a (k ++ l) := by
  rw [← run_bundle (fun _ => z) () k, star,star,
      show bundle (Signal.X (K:=K) (Λ:=Unit) ()) (k ++ l) = _ from List.map_append]
  refine compare_model p t ρ A _ _ (linear_bundle _ _) (linear_bundle _ _) (fun _ => ha) ?_
  intro a g
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp g
  simpa [feed_X] using hl b hb

lemma star_le (ha : Has p t ρ A s z a) (k) :
    val p t ρ A (bundle z k ++ s) ≤ val p t ρ A s + star p t a k := by
  simpa [star_nil] using star_cmp p t ρ A ha (l := []) (by simp) k

lemma star_indep {r} (hr : r ∉ vars s) (l : List (Pair P)) :
    val p t ρ A (bundle (Signal.X r) l ++ s) =
      val p t ρ A s + star p t (ρ r) l := by
  have e : fac (K:=K) t ρ (bundle (Signal.X r) l) =
      Factor.pull (fun _ : Λ => ()) (fac t (fun _ => ρ r) (bundle (Signal.X ()) l)) := by
    rw [← run_bundle (fun _ => Signal.X r) () l, run_X_map, fac_rename_impl t (fun _ => ρ r),
        fac_pull_impl]
    · exact fun _ _ _ _ _ => rfl
    · exact fun _ _ => rfl
  rw [val,val,fac_append_impl,mul_comm _ (fac _ _ s),←mul_assoc,e,Factor.price_mul_const,
      star,fee_eq]
  exact Set.disjoint_left.mpr fun _ g h => hr (((vars_bundle ..).trans
    (Signal.vars_X _) g : _ = r) ▸ h)

omit [Finite Λ] in
lemma vars_bundles (d : List I) (r : I → R) (l : I → List (Pair P)) :
    vars (d.flatMap (fun i => bundle (Signal.X (K:=K) (Λ:=Λ) (r i)) (l i))) ⊆
      r '' {i | i ∈ d} := by
  rintro x ⟨a,ha,h⟩
  obtain ⟨i,hi,ha⟩ := List.mem_flatMap.mp ha
  have g := Signal.vars_X _ (vars_bundle _ _ ⟨a,ha,h⟩)
  exact ⟨_,hi,g.symm⟩

lemma stars_indep (d : List I) (r : I → R) (hi : Function.Injective r)
    (hr : ∀ i, r i ∉ vars s) (hd : d.Nodup) (l : I → List (Pair P)) :
    val p t ρ A (d.flatMap (fun i => bundle (Signal.X (r i)) (l i)) ++ s) =
      val p t ρ A s + (d.map fun i => star p t (ρ (r i)) (l i)).sum := by
  induction d with
  | nil => simp
  | cons i d ih =>
    obtain ⟨g,hd⟩ := List.nodup_cons.mp hd
    rw [List.flatMap_cons,List.append_assoc,star_indep,ih hd,List.map_cons,
        List.sum_cons,add_assoc,add_comm _ (star ..)]
    rw [vars_append]
    rintro (h|h)
    · obtain ⟨_,h,e⟩ := vars_bundles _ _ _ h
      exact g (hi e ▸ h)
    · exact hr i h

lemma fee_wires [Fintype R] (σ : R → Pair P) :
    fee p t ρ (wires σ Signal.X) =
      ∑ i, star p t (ρ i) [σ i] := by
  have h := stars_indep p t ρ (1 : Factor P K Unit) (s := []) Finset.univ.toList
    id Function.injective_id (by simp) (Finset.nodup_toList _) (fun i => [σ i])
  change _ = fee p t ρ [] + _ at h
  rw [fee_nil,zero_add,Finset.sum_map_toList] at h
  have f {X : Type} (d : List R) (g : R → X) :
      d.flatMap (fun i => [g i]) = d.map g := by induction d <;> simp_all
  simpa [fee,wires,bundle,f] using h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose
