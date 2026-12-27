module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose

open MvPolynomial hiding vars rename
open scoped Classical

variable {P Q K R S Λ Γ I J : Type} [Field K]

/-!
Exact identities and bookkeeping of active variables. Introduce polynomial
factors (`Factor` with polynomial entries, for tap information before
splitting out coefficients/rows); `pack` converts to ordinary factor.
-/

variable (t : ℝ) (ρ : R → Pair P)

def pack : Factor P (MvPolynomial R K) Λ → Factor P K Λ :=
  Factor.lift (fun L a => Factor.of (L.prod (rows t ρ))
      (fun l i => AddMonoidAlgebra.coeff (a l i.1) i.2)) (by
    intro I J L a M b r h
    refine Factor.of_eq.mpr ⟨fun i j => r i.1 j.1 ∧ i.2 = j.2, ?_,?_,?_,?_,?_⟩
    · rintro l ⟨i,n⟩ e
      obtain ⟨j,g⟩ := h.left (l := l) (i := i) (by intro f; apply e; simp [f])
      exact ⟨(j,n),g,rfl⟩
    · rintro l ⟨j,n⟩ e
      obtain ⟨i,g⟩ := h.right (l := l) (j := j) (by intro f; apply e; simp [f])
      exact ⟨(i,n),g,rfl⟩
    · intro _ _ _ _ e f _
      simp [e.2,f.2,h.agrees e.1 f.1]
    · intro _ _ e; simp [e.2,h.score e.1]
    · intro _ _ e _; rw [e.2,h.entry e.1])
lemma pack_of (L : Layout P I) (a : Λ → I → MvPolynomial R K) :
    pack t ρ (Factor.of L a) = Factor.of (L.prod (rows t ρ))
      (fun l i => AddMonoidAlgebra.coeff (a l i.1) i.2) := rfl

def leg (τ : Pair P) := Layout.leg τ.1 (fun m : ℕ => τ.2 / t * m)

def tap (a : Tap P R K Λ) : Factor P (MvPolynomial R K) Λ :=
  Factor.of (leg t a.2) (fun l m => a.1 l ^ m)

/-- Polynomial tap factor -/
def pf (s : Bose P R K Λ) := (s.map (tap t)).prod

variable {s s' : Bose P R K Λ}

lemma pf_nil : pf t ([] : Bose P R K Λ) = 1 := rfl
lemma pf_cons (a) : pf t (a :: s) = tap t a * pf t s := rfl
lemma pf_append : pf t (s ++ s') = pf t s * pf t s' := by simp [pf]

lemma pf_all [Fintype I] (a : I → Tap P R K Λ) :
    pf t (Finset.univ.toList.map a) =
      Factor.of (taps t (fun i => (a i).2)) (fun l m => ∏ i, (a i).1 l ^ m i) := by
  rw [pf,List.map_map,Finset.prod_map_toList]
  simp only [Function.comp,tap,Factor.prod_of]
  rfl

lemma pf_get (s : Bose P R K Λ) :
    pf t s = Factor.of (taps t (fun i => (s.get i).2))
      (fun l m => ∏ i, (s.get i).1 l ^ m i) := by
  unfold pf
  conv_lhs => rw [← List.ofFn_get s,List.map_ofFn,List.prod_ofFn]
  simp only [Function.comp,tap,Factor.prod_of]
  rfl

lemma fac_pf (s : Bose P R K Λ) :
    fac t ρ s = pack t ρ (pf t s) := by rw [pf_get]; rfl

lemma fac_all [Fintype I] (a : I → Tap P R K Λ) :
    fac t ρ (Finset.univ.toList.map a) =
      family t ρ (fun i => (a i).1) (fun i => (a i).2) := by
  rw [fac_pf,pf_all]; rfl

lemma pack_C (A : Factor P K Λ) :
    pack t ρ (Factor.mapCoeff C A) = A := by
  cases A with | of I L a =>
  rw [Factor.mapCoeff_of,pack_of]
  refine Factor.of_eq.mpr ⟨fun i j => i=(j,0),?_,?_,?_,?_,?_⟩
  · rintro l ⟨i,n⟩ h; simp [coeff_C] at h
    exact ⟨i, by rw [← h.1]⟩
  · intros; exact ⟨_,rfl⟩
  · rintro _ _ _ _ rfl rfl _; simp
  · rintro _ _ rfl; simp
  · rintro _ _ rfl _; simp

lemma pack_one : pack t ρ (1 : Factor P (MvPolynomial R K) Λ) = 1 := by
  simpa using pack_C t ρ (1 : Factor P K Λ)

theorem fac_nil_impl : fac t ρ ([] : Bose P R K Λ) = 1 := by
  rw [fac_pf,pf_nil,pack_one]

theorem fac_perm_impl (h : s.Perm s') : fac t ρ s = fac t ρ s' := by
  rw [fac_pf,fac_pf,pf,pf,(h.map _).prod_eq]
theorem fac_pull_impl (g : Γ → Λ) (s : Bose P R K Λ) :
    fac t ρ (pull g s) = Factor.pull g (fac t ρ s) := by
  have e : pf t (pull g s) = Factor.pull g (pf t s) := by
    simp [pf,pull,map_list_prod,Function.comp_def,tap]
  rw [fac_pf,e,fac_pf]
  cases pf t s; rfl

theorem fac_mapCoeff_impl {L : Type} [Field L] (g : K →+* L) (s : Bose P R K Λ) :
    fac t ρ (mapCoeff g s) = Factor.mapCoeff g (fac t ρ s) := by
  have e : pf t (mapCoeff g s) = Factor.mapCoeff (map g) (pf t s) := by
    simp [pf,mapCoeff,map_list_prod,Function.comp_def,tap]
  rw [fac_pf,e,fac_pf]
  cases pf t s
  simp [pack_of,coeff_map]

theorem fac_move_impl (f : P → Q) (s : Bose P R K Λ) :
    fac t (fun r => (ρ r).mapX f) (move (Pair.mapX f) s) =
      Factor.map f (fac t ρ s) := by
  have e : pf t (move (Pair.mapX f) s) = Factor.map f (pf t s) := by
    simp [pf,move,map_list_prod,Function.comp_def,tap,leg,Pair.mapX]
  rw [fac_pf,e,fac_pf]
  cases pf t s
  rw [Factor.map_of,pack_of,pack_of,Factor.map_of,Layout.map_prod]
  congr 2
  exact Layout.ext (by simp [Pair.mapX]) rfl

lemma pf_rename (f : R → S) (s : Bose P R K Λ) :
    pf t (rename f s) = Factor.mapCoeff (MvPolynomial.rename f) (pf t s) := by
  simp [pf,rename,map_list_prod,Function.comp_def,tap]
lemma pack_rename (A : Factor P (MvPolynomial R K) Λ)
    {ρ' : S → Pair P} {f : R → S} (hi : Function.Injective f)
    (hr : ∀ r, ρ' (f r) = ρ r) :
    pack t ρ' (Factor.mapCoeff (MvPolynomial.rename f) A) = pack t ρ A := by
  cases A with | of I L a =>
  rw [Factor.mapCoeff_of,pack_of,pack_of]
  symm
  refine Factor.of_eq.mpr ⟨fun i j => j = (i.1,i.2.mapDomain f), ?_,?_,?_,?_,?_⟩
  · intros; exact ⟨_,rfl⟩
  · rintro l ⟨i,d⟩ h
    by_contra h'
    apply h
    refine coeff_rename_eq_zero _ _ _ (fun m e => False.elim ?_)
    exact h' ⟨(i,m),Prod.ext rfl e.symm⟩
  · rintro i _ j _ rfl rfl x
    apply and_congr Iff.rfl
    constructor
    · intro h s hs
      by_cases e : s ∈ Set.range f
      · obtain ⟨r,rfl⟩ := e
        simp only [Finsupp.mapDomain_apply_of_injective hi]
        exact h _ (by beta_reduce; rwa [←hr])
      · rw [_root_.Finsupp.mapDomain_of_notMem_range _ _ e,_root_.Finsupp.mapDomain_of_notMem_range _ _ e]
    · intro h r hr'
      simpa [Finsupp.mapDomain_apply_of_injective hi] using h (f r) (by beta_reduce; rwa [hr])
  · rintro _ _ rfl
    simp only [Layout.prod_score,rows_score]
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [mul_add])]
    simp [hr]
  · rintro _ _ rfl l; exact (coeff_rename_mapDomain f hi _ _).symm

lemma pf_vars (s : Bose P R K Λ) (l) (m : Fin s.length → ℕ) :
    ↑(∏ i, (s.get i).1 l ^ m i).vars ⊆ vars s := by
  intro r h
  obtain ⟨i,-,g⟩ := Finset.mem_biUnion.mp (vars_prod _ h)
  exact ⟨_,List.get_mem _ i,l,vars_pow _ _ g⟩

lemma pf_restrict (s : Bose P R K Λ) : ∃ A,
    Factor.mapCoeff (MvPolynomial.rename ((↑) : vars s → R)) A = pf t s := by
  rw [pf_get]
  choose a e using fun l m => exists_rename_eq_of_vars_subset_range _
    ((↑) : vars s → R) Subtype.val_injective
    ((pf_vars s l m).trans (by simp))
  exact ⟨Factor.of _ a,Factor.of_congr rfl e⟩

theorem fac_rename_impl {ρ' : S → Pair P} {f : R → S}
    (hi : Set.InjOn f (vars s)) (hr : ∀ r ∈ vars s, ρ' (f r) = ρ r) :
    fac t ρ' (rename f s) = fac t ρ s := by
  obtain ⟨A,e⟩ := pf_restrict t s
  have h := pack_rename t (fun r : vars s => ρ r) A
    (f := f ∘ Subtype.val) hi.injective (ρ' := ρ') (fun r => hr _ r.property)
  rw [fac_pf,fac_pf,pf_rename,←e,pack_rename t (fun r : vars s => ρ r) A
      Subtype.val_injective (fun _ => rfl),←h]
  cases A; simp [rename_rename]

theorem fac_congr_impl {ρ' : R → Pair P} (hr : ∀ r ∈ vars s, ρ r = ρ' r) :
    fac t ρ s = fac t ρ' s := by
  obtain ⟨A,e⟩ := pf_restrict t s
  rw [fac_pf,fac_pf,←e]
  exact (pack_rename t (ρ' ∘ Subtype.val) _ Subtype.val_injective (ρ' := ρ)
    (fun r => hr _ r.property)).trans
    (pack_rename t _ _ Subtype.val_injective (fun _ => rfl)).symm

def Off (D : Set R) (n : R →₀ ℕ) := ∀ r ∉ D, n r = 0

lemma off_vars {D : Set R} {a : MvPolynomial R K} (ha : ↑a.vars ⊆ D)
    {n} (h : AddMonoidAlgebra.coeff a n ≠ 0) : Off D n :=
  fun r hr => by
    by_contra h'
    exact hr (ha ((mem_vars_iff_mem_support r).mpr
      ⟨n,mem_support_iff.mpr h,Finsupp.mem_support_iff.mpr h'⟩))
lemma rows_add (m n) :
    (rows t ρ).score (m+n) = (rows t ρ).score m + (rows t ρ).score n := by
  simp only [rows_score]
  exact Finsupp.sum_add_index' (by simp) (by simp [mul_add])

lemma Off.split {D F : Set R} (hd : Disjoint D F)
    {m m' n n'} (hm : Off D m) (hn : Off F n) (hm' : Off D m') (hn' : Off F n')
    {r} (e : (m+n) r = (m'+n') r) : m r = m' r ∧ n r = n' r := by
  by_cases h : r ∈ D
  · have g := hd.notMem_of_mem_left h
    simpa [hn _ g,hn' _ g] using e
  · simpa [hm _ h,hm' _ h] using e

lemma pack_mul (L : Layout P I) (M : Layout P J)
    {a : Λ → I → MvPolynomial R K} {b : Λ → J → MvPolynomial R K}
    {D F : Set R} (hd : Disjoint D F)
    (ha : ∀ l i, ↑(a l i).vars ⊆ D) (hb : ∀ l j, ↑(b l j).vars ⊆ F) :
    pack t ρ (Factor.of L a * Factor.of M b) =
      pack t ρ (Factor.of L a) * pack t ρ (Factor.of M b) := by
  simp only [Factor.of_mul,pack_of]
  refine Factor.of_eq.mpr ⟨fun i j =>
    i=((j.1.1,j.2.1),j.1.2+j.2.2) ∧ Off D j.1.2 ∧ Off F j.2.2, ?_,?_,?_,?_,?_⟩
  · rintro l ⟨⟨i,j⟩,k⟩ h
    rw [coeff_mul] at h
    obtain ⟨⟨m,n⟩,e,g⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨x,y⟩ := mul_ne_zero_iff.mp g
    exact ⟨((i,m),(j,n)),Prod.ext rfl (Finset.mem_antidiagonal.mp e).symm,
      off_vars (ha ..) x, off_vars (hb ..) y⟩
  · intro l j h
    obtain ⟨x,y⟩ := mul_ne_zero_iff.mp h
    exact ⟨_,rfl,off_vars (ha ..) x,off_vars (hb ..) y⟩
  · rintro _ _ _ _ ⟨rfl,x,y⟩ ⟨rfl,x',y'⟩ p
    constructor
    · rintro ⟨⟨e,g⟩,h⟩
      exact ⟨⟨e,fun r hr => (x.split hd y x' y' (h r hr)).1⟩,
        g,fun r hr => (x.split hd y x' y' (h r hr)).2⟩
    · rintro ⟨⟨e,h⟩,g,h'⟩
      exact ⟨⟨e,g⟩,fun r hr => congrArg₂ Nat.add (h r hr) (h' r hr)⟩
  · rintro _ _ ⟨rfl,-⟩
    simp only [Layout.prod_score,rows_add]
    exact add_add_add_comm ..
  · rintro _ j ⟨rfl,x,y⟩ l
    rw [coeff_mul]
    refine Finset.sum_eq_single_of_mem (j.1.2,j.2.2) (Finset.mem_antidiagonal.mpr rfl) ?_
    intro k hk e
    by_contra h
    obtain ⟨x',y'⟩ := mul_ne_zero_iff.mp h
    have g r := Off.split hd (off_vars (ha ..) x') (off_vars (hb ..) y') x y
      (DFunLike.congr_fun (Finset.mem_antidiagonal.mp hk) r)
    exact e (Prod.ext (Finsupp.ext fun r => (g r).1) (Finsupp.ext fun r => (g r).2))

theorem fac_append_impl (h : Disjoint (vars s) (vars s')) :
    fac t ρ (s ++ s') = fac t ρ s * fac t ρ s' := by
  rw [fac_pf,fac_pf,fac_pf,pf_append,pf_get,pf_get]
  exact pack_mul t ρ _ _ h (pf_vars s) (pf_vars s')

theorem fac_on_impl {U : Set P} (hr : ∀ r ∈ vars s, (ρ r).1 ∈ U)
    (hs : ∀ a ∈ s, a.2.1 ∈ U) : (fac t ρ s).On U := by
  rw [fac_pf,pf_get,pack_of]
  refine Factor.on_of.mpr ?_
  intro p hp _ _ _ _ hi hj
  constructor
  · rintro i rfl; exact (hp (hs _ (List.get_mem _ i))).elim
  · rintro r rfl
    have e : r ∉ vars s := fun g => hp (hr _ g)
    exact (off_vars (pf_vars ..) hi _ e).trans (off_vars (pf_vars ..) hj _ e).symm
variable [PseudoMetricSpace P] {u : ℝ}
    {ρ₁ ρ₂ ρ₃ : R → Pair P} {a b c : Bose P R K Λ}

lemma rows_interp (h : ∀ r, Pair.Interp u (ρ₁ r) (ρ₂ r) (ρ₃ r)) :
    Layout.Interp u (rows t ρ₁) (rows t ρ₂) (rows t ρ₃) := by
  constructor
  · refine ⟨Format.degrees (fun r => ⟨_,_,_,(h r).1⟩), by simp,by simp,by simp,
      Format.degrees_asep _ _ (rows_add t _), Format.degrees_asep _ _ (rows_add t _),
      Format.degrees_asep _ _ (rows_add t _)⟩
  · intro i
    simp only [rows_score,Finsupp.sum,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [(h r).2]; ring

lemma pf_interp (hs : Zip3 (Tap.Interp u) a b c) :
    Factor.Interp u (pf t a) (pf t b) (pf t c) ∧ vars b = vars a ∧ vars c = vars a := by
  induction hs with
  | nil => exact ⟨.refl ..,rfl,rfl⟩
  | cons h _ ih =>
    obtain ⟨f,g,p,q⟩ := h
    obtain ⟨hi,e,d⟩ := ih
    simp only [pf_cons,vars_cons,e,d,←f,←g]
    refine ⟨Factor.Interp.mul ?_ hi,trivial,trivial⟩
    rw [tap,tap,tap,←f,←g]
    refine Factor.Interp.of ?_ _
    exact Layout.Interp.leg p (by intro i; rw [q]; ring)
theorem fac_interp_impl (hs : Zip3 (Tap.Interp u) a b c)
    (hr : ∀ r ∈ vars a, Pair.Interp u (ρ₁ r) (ρ₂ r) (ρ₃ r)) :
    Factor.Interp u (fac t ρ₁ a) (fac t ρ₂ b) (fac t ρ₃ c) := by
  obtain ⟨⟨_,_,_,_,_,h,e,f,g⟩,x,y⟩ := pf_interp t hs
  rw [fac_congr_impl t ρ₂ (ρ' := (vars a).piecewise ρ₂ ρ₁) (s := b)
        (by rw [x]; intro r hr; simp [hr]),
      fac_congr_impl t ρ₃ (ρ' := (vars a).piecewise ρ₃ ρ₁) (s := c)
        (by rw [y]; intro r hr; simp [hr]),
      fac_pf,fac_pf,fac_pf,e,f,g,pack_of,pack_of,pack_of]
  refine Factor.Interp.of (h.prod (rows_interp t ?_)) _
  intro r
  by_cases hr' : r ∈ vars a
  · simpa [hr'] using hr r hr'
  · simp [hr',Pair.Interp.refl]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose
