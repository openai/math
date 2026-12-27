module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Motion


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology
open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

variable {R : Realization}

abbrev height (m : ℕ) (p : Nat.Primes) : ℕ := m.factorization p.val

lemma factor (m : ℕ) (p : Nat.Primes) : p.val ^ height m p ∣ m := Nat.ordProj_dvd ..

abbrev project {m : ℕ} {I : Type} [Finite I] (p : Nat.Primes)
    (A : Subobject (Power (R.Wmod m) I)) :=
  A.push (powerMap _ (R.trans (factor m p)))

namespace CRT

abbrev part (m : ℕ) (p : Nat.Primes) : ℕ := p.val ^ height m p
variable (m : ℕ) (p : Nat.Primes) {I : Type} [Finite I]

abbrev Panel (R : Realization) (m : ℕ) (I : Type) [Finite I] :=
  Subobject (Power (R.Wmod m) I)

lemma apart (q : Nat.Primes) (ne : p ≠ q) : (part m p).Coprime (part m q) :=
  .pow _ _ ((Nat.coprime_primes p.2 q.2).mpr (fun e => ne (Subtype.ext e)))

lemma coprime_zero {a b : ℕ} (h : a.Coprime b) (x : R.Wmod a ⟶ R.Wmod b) : x = 0 := by
  obtain ⟨u,v,e⟩ := h.isCoprime
  rw [← one_smul ℤ x, ← e, add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
  have ha : a • x = 0 := by
    simpa [Preadditive.nsmul_comp] using
      congrArg (· ≫ x) (R.Wmod_char a)
  have hb : b • x = 0 := by
    simpa [Preadditive.comp_nsmul] using
      congrArg (x ≫ ·) (R.Wmod_char b)
  simp [ha,hb]

lemma lifts_aux {a b m : ℕ} (h : a.Coprime b) (e : m = b * a) (d : a ∣ m) :
    ∃ i : R.Wmod a ⟶ R.Wmod m, i ≫ R.trans d = 𝟙 _ ∧
      ∃ z : ℤ, R.trans d ≫ i = z • 𝟙 _ := by
  subst m
  obtain ⟨u,v,r⟩ := h.isCoprime
  refine ⟨v • R.times b a, ?_, v*b, ?_⟩
  · rw [Preadditive.zsmul_comp, times_trans]
    simpa [add_smul,mul_smul,R.Wmod_char] using
      congrArg (· • 𝟙 (R.Wmod a)) r
  · rw [Preadditive.comp_zsmul, trans_times,mul_smul,natCast_zsmul]

variable (R) [NeZero m]

lemma lifts :
    ∃ i : R.Wmod (part m p) ⟶ R.Wmod m, i ≫ R.trans (factor m p) = 𝟙 _ ∧
      ∃ z : ℤ, R.trans (factor m p) ≫ i = z • 𝟙 _ :=
  lifts_aux ((Nat.coprime_ordCompl p.2 (NeZero.ne m)).pow_left _)
    (Nat.div_mul_cancel (factor m p)).symm _

def back := (lifts R m p).choose

lemma back_trans : back R m p ≫ R.trans (factor m p) = 𝟙 _ :=
  (lifts R m p).choose_spec.1

lemma scalar : ∃ z : ℤ, R.trans (factor m p) ≫ back R m p = z • 𝟙 _ :=
  (lifts R m p).choose_spec.2

variable {R m}

def insertAt (m : ℕ) [NeZero m] (p : Nat.Primes) (B : Panel R (part m p) I) : Panel R m I :=
  B.push (powerMap _ (back R m p))

lemma project_insertAt (B : Panel R (part m p) I) :
    project p (insertAt m p B) = B := by
  rw [project, insertAt, ← Subobject.push_comp, ← powerMap_comp, back_trans,
    powerMap_id, Subobject.push_id]

lemma cross (q : Nat.Primes) (ne : p ≠ q) (B : Panel R (part m p) I) :
    project q (insertAt m p B) = ⊥ := by
  rw [project, insertAt, ← Subobject.push_comp, ← powerMap_comp,
    coprime_zero (apart m p q ne) (_ ≫ _), powerMap_zero, Subobject.push_zero]

lemma drop (A : Panel R m I) : insertAt m p (project p A) ≤ A := by
  obtain ⟨z,h⟩ := scalar R m p
  have u : powerMap I (z • 𝟙 (R.Wmod m)) = z • 𝟙 _ := by
    ext
    simp
  rw [insertAt, project, ← Subobject.push_comp, ← powerMap_comp, h, u]
  have e : A.arrow ≫ (z • 𝟙 _) = (z • 𝟙 _) ≫ A.arrow := by
    simp
  rw [← Subobject.push_arrow_top A, ← Subobject.push_comp, e, Subobject.push_comp]
  exact Subobject.push_mono _ le_top

lemma project_eq (A : Panel R m I) : project p A = A.pull (powerMap _ (back R m p)) := by
  apply le_antisymm (Subobject.push_le_iff_le_pull.mp (drop p A))
  rw [← project_insertAt p (A.pull _)]
  exact Subobject.push_mono _ (Subobject.push_pull_le _ _)

def checks (m : ℕ) [NeZero m] (p : Nat.Primes) (P : PPSystem (R.Wmod (part m p))) :
    PPSystem (R.Wmod m) :=
  PPSystem.ofWiring (fun A => P.Good (project p A))
    (by
      intro I _ S h
      rw [sSup_eq_iSup', project, Subobject.push_iSup]
      exact PPSystem.good_iSup fun i => h _ i.2)
    (by
      intro I _ S h
      rw [sInf_eq_iInf', project_eq, Subobject.pull_iInf]
      exact PPSystem.good_iInf fun i => by rw [← project_eq]; exact h _ i.2)
    (by
      intro I J _ _ a ha A h
      obtain ⟨w,rfl⟩ := ha.exists_wiring
      rw [project, ← Subobject.push_comp, ← w.nat, Subobject.push_comp]
      exact PPSystem.Good.push h _ (P.wired_entries (w.wired _)))

def index (m : ℕ) : Finset Nat.Primes := m.factorization.support.subtype Nat.Prime

lemma prod_part : ∏ q ∈ index m, part m q = m := by
  refine Eq.trans ?_ (Nat.prod_factorization_pow_eq_self (NeZero.ne m))
  rw [Finsupp.prod]
  apply Finset.prod_bij (fun q _ => q.val)
  · exact fun _ => Finset.mem_subtype.mp
  · exact fun _ _ _ _ => Subtype.ext
  · intro b hb
    have hb' := Nat.prime_of_mem_primeFactors
      (show b ∈ m.primeFactors by simpa using hb)
    exact ⟨⟨b,hb'⟩, Finset.mem_subtype.mpr hb,rfl⟩
  · intros; rfl

lemma weight_prod (s : Finset Nat.Primes) (n : ℕ) :
    weight (∏ q ∈ s, part n q) = ∑ q ∈ s, weight (part n q) := by
  rw [weight, Nat.cast_prod, Real.log_prod (by intros; exact_mod_cast (NeZero.ne (part n _))),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.log_natCast_nonneg _)]
  rfl

lemma sum_weight : ∑ q ∈ index m, weight (part m q) = weight m := by
  rw [← weight_prod, prod_part]

lemma defect_partial (s : Finset Nat.Primes) (A B : Panel R m I) :
    ∑ q ∈ s, edefect (project q A) (project q B) ≤ edefect A B := by
  induction s using Finset.induction_on generalizing B with
  | empty => simp
  | @insert q s h ih =>
    let X := insertAt m q (project q A)
    have e := edefect_sup A X B
    rw [sup_of_le_left (drop q A)] at e
    rw [e, Finset.sum_insert h]
    apply add_le_add
    · unfold X
      rw [insertAt, edefect_push _ _ B, ← project_eq]
    · apply le_trans _ (ih _)
      apply Finset.sum_le_sum
      intro j hj
      have eq : project j (B ⊔ X) = project j B := by
        have c : project j X = ⊥ := cross q j (by rintro rfl; exact h hj) _
        unfold project at c ⊢
        rw [Subobject.push_sup, c, sup_bot_eq]
      rw [eq]

omit [NeZero m] in
lemma project_sup (A B : Panel R m I) : project p (A ⊔ B) = project p A ⊔ project p B :=
  Subobject.push_sup _ _ _

lemma project_top : project p (⊤ : Panel R m I) = ⊤ := by rw [project_eq, Subobject.pull_top]

lemma total : edefect (⊤ : Panel R m I) ⊥ = Nat.card I * weight m := by
  let := Fintype.ofFinite I
  rw [edefect_bot, esize_top, Power, elen_biproduct]
  simp [elen_eq]

lemma defect (A B : Panel R m I) :
    edefect A B = ∑ q ∈ index m, edefect (project q A) (project q B) := by
  apply le_antisymm _ (defect_partial _ A B)
  by_contra! h
  have hs {n : ℕ} [NeZero n] (U V : Panel R n I) :
      edefect U V + (edefect ⊤ (U ⊔ V) + edefect V ⊥) = Nat.card I * weight n := by
    rw [← total (R:=R), ← edefect_sup_of_le U (le_refl V), add_left_comm,
      edefect_add_edefect le_sup_right bot_le,
      edefect_add_edefect le_top bot_le]
  have h1 := defect_partial (index m) ⊤ (A ⊔ B)
  have h2 := defect_partial (index m) B ⊥
  have fin : edefect A B + (edefect ⊤ (A ⊔ B) + edefect B ⊥) < ∞ := by
    rw [hs]
    exact ENNReal.mul_lt_top (by simp) (weight_ne_top m).lt_top
  have ne := ((add_le_add h1 h2).trans le_add_self).trans_lt fin
  have e := ENNReal.add_lt_add_of_lt_of_le ne.ne h (add_le_add h1 h2)
  have bt (q) : project q (⊥ : Panel R m I) = ⊥ := Subobject.push_bot _
  simp_rw [← Finset.sum_add_distrib, project_sup, project_top, bt, hs] at e
  rw [← Finset.mul_sum, sum_weight] at e
  exact lt_irrefl _ e

lemma gap_split (A B : Panel R m I) :
    edist A B = ∑ q ∈ index m, edist (project q A) (project q B) := by
  simp_rw [edist_eq_edefect_add, Finset.sum_add_distrib]
  rw [defect A B, defect B A]

lemma project_le {A B : Panel R m I} : A ≤ B ↔ ∀ q, project q A ≤ project q B := by
  refine ⟨fun h _ => Subobject.push_mono _ h, fun h => (edefect_eq_zero _ _).mp ?_⟩
  rw [defect]
  exact Finset.sum_eq_zero fun q _ => edefect_of_le (h q)

lemma project_ext {A B : Panel R m I} (h : ∀ q, project q A = project q B) : A = B :=
  le_antisymm (project_le.mpr fun q => (h q).le) (project_le.mpr fun q => (h q).ge)

def paste (m : ℕ) [NeZero m] (B : ∀ q, Panel R (part m q) I) : Panel R m I :=
  ⨆ q, insertAt m q (B q)

lemma project_paste (B : ∀ q, Panel R (part m q) I) : project p (paste m B) = B p := by
  rw [paste, project, Subobject.push_iSup]
  change (⨆ q, project p (insertAt m q (B q))) = _
  apply le_antisymm
  · apply iSup_le
    intro q
    by_cases h : q = p
    · subst q
      exact (project_insertAt p _).le
    rw [cross _ _ h]
    exact bot_le
  · exact le_iSup_of_le p (project_insertAt p _).ge

def projectIso (R : Realization) (m : ℕ) [NeZero m] (I : Type) [Finite I] :
    Panel R m I ≃o (∀ q, Panel R (part m q) I) where
  toFun A q := project q A
  invFun := paste m
  left_inv _ := project_ext fun q => project_paste q _
  right_inv _ := funext fun q => project_paste q _
  map_rel_iff' := project_le.symm

lemma pull_join (A : Panel R m I) :
    (⨅ q, (project q A).pull (powerMap _ (R.trans (factor m q)))) = A := by
  refine le_antisymm (project_le.mpr fun q => ?_) (le_iInf fun _ => Subobject.le_pull_push _ _)
  exact Subobject.push_le_iff_le_pull.mpr (iInf_le _ q)

end CRT

/-! ## Endomorphisms -/

namespace CRT
variable {m : ℕ} (p : Nat.Primes)

lemma project_picture (x : At R m) :
    project p (picture x) = picture (R.red (factor m p) x) :=
  graphRel_naturality _ (R.trans_red' _ x).symm

lemma trivial_image (n : ℕ) (h : n = 1) (x : At R n) : x = 0 :=
  show x.asHom = 0 from coprime_zero (by simp [h]) x.asHom

lemma trivial_relation (n : ℕ) (h : n = 1) {I : Type} [Finite I] (A : Panel R n I) :
    A = ⊥ := by
  rw [← Subobject.push_id A, ← powerMap_id, show 𝟙 (R.Wmod n) = 0 from
    coprime_zero (by simp [h]) _, powerMap_zero, Subobject.push_zero]

variable [NeZero m]

lemma red_ext (x y : At R m)
    (h : ∀ q, R.red (factor m q) x = R.red (factor m q) y) : x = y := by
  have e : picture x = picture y :=
    project_ext fun q => by rw [project_picture, project_picture, h q]
  exact graphRel_injective e

def post (m : ℕ) [NeZero m] (p : Nat.Primes) (x : At R (part m p)) : At R m :=
  End.of (R.trans (factor m p) ≫ x.asHom ≫ back R m p)

lemma red_post (x : At R (part m p)) : R.red (factor m p) (post m p x) = x := by
  rw [red_iff]
  change (_ ≫ _ ≫ _) ≫ _ = _
  rw [Category.assoc,Category.assoc,back_trans,Category.comp_id]
  rfl

lemma red_cross (q : Nat.Primes) (ne : p ≠ q) (x : At R (part m p)) :
    R.red (factor m q) (post m p x) = 0 := by
  rw [red_iff]
  change (_ ≫ _ ≫ _) ≫ _ = _ ≫ 0
  rw [Category.assoc, Category.assoc, coprime_zero (apart m _ _ ne) (_ ≫ _), comp_zero]
  exact comp_zero.symm

def redIso (R : Realization) (m : ℕ) [NeZero m] :
    At R m ≃+* (∀ q, At R (part m q)) :=
  RingEquiv.ofBijective (RingHom.pi (fun q => R.red (factor m q))) (by
    refine ⟨fun x y h => red_ext x y (congrFun h), fun f => ?_⟩
    refine ⟨∑ q ∈ index m, post m q (f q), ?_⟩
    funext q
    change R.red (factor m q) _ = f q
    by_cases h : q ∈ index m
    · rw [map_sum, Finset.sum_eq_single_of_mem q h (fun _ _ ne => red_cross _ _ ne _), red_post]
    · have z : height m q = 0 := by
        exact not_ne_iff.mp fun ne => h (Finset.mem_subtype.mpr (Finsupp.mem_support_iff.mpr ne))
      have e : part m q = 1 := by simp [part,z]
      exact (trivial_image _ e _).trans (trivial_image _ e _).symm)

lemma redIso_apply (x : At R m) : redIso R m x p = R.red (factor m p) x := rfl

lemma post_move (x : At R (part m p)) (g : R.Γ) :
    moveAt g (post m p x) = post m p (moveAt g x) := by
  apply red_ext
  intro q
  rw [moveAt, red_modAction]
  by_cases e : p = q
  · subst q; rw [red_post,red_post]
  rw [red_cross _ _ e, red_cross _ _ e]
  let a := (R.modAction (part m q)).act g
  exact map_zero (a.conj a)

variable {I : Type} [Finite I] {A : Panel R m I}

lemma preserves_iff (x : At R m) : Preserves x.asHom A ↔
    ∀ q, Preserves (R.red (factor m q) x).asHom (project q A) := by
  unfold Preserves
  rw [project_le]
  apply forall_congr'
  intro q
  rw [project, project, ← Subobject.push_comp, ← Subobject.push_comp,
    ← powerMap_comp, ← powerMap_comp, trans_red']

end CRT

/-! ## Selection -/

namespace CRT
variable {m : ℕ}

/-- The weight lost to small primaries is bounded uniformly in the modulus. -/
lemma small (m b : ℕ) :
    (∑ p ∈ index m with part m p ≤ b, weight (part m p)) ≤ weight b.factorial := by
  rw [← weight_prod]
  let s := (index m).filter (part m · ≤ b)
  have e : (∏ p ∈ s, (part m p : ℤ)) ∣ (b.factorial : ℤ) := by
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ ne => (apart m _ _ ne).isCoprime) ?_
    intro p hp
    exact_mod_cast Nat.dvd_factorial (NeZero.pos _) ((Finset.mem_filter.mp hp).2)
  have d : (∏ p ∈ s, part m p) ∣ b.factorial := by exact_mod_cast e
  refine ENNReal.ofReal_le_ofReal (Real.log_le_log ?_ ?_)
  · exact_mod_cast Finset.prod_pos (fun _ _ => NeZero.pos _)
  · exact_mod_cast Nat.le_of_dvd b.factorial_pos d

lemma big {b : ℕ} [NeZero m] (h : weight b.factorial ≤ weight m / 2) :
    weight m / 2 ≤ ∑ p ∈ index m with ¬ part m p ≤ b, weight (part m p) := by
  rw [← ENNReal.add_le_add_iff_left (a := weight m / 2)
      (ne_top_of_le_ne_top (weight_ne_top _) ENNReal.half_le_self), ENNReal.add_halves]
  exact le_trans (by rw [Finset.sum_filter_add_sum_filter_not,sum_weight])
    (add_le_add ((small m b).trans h) le_rfl)

lemma positive (h : 1 < m) : weight m ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (Real.log_pos (by exact_mod_cast h))).ne'

lemma select_up {b : ℕ} (hb : 1 ≤ b) (hm : 1 < m) {A B : Bin R m} {t : ℝ≥0∞}
    (h : weight b.factorial ≤ weight m / 2) (small_loss : loss A B < t / 2) :
    ∃ p, b < part m p ∧ loss (project p A) (project p B) < t := by
  let : NeZero m := ⟨by omega⟩
  rw [loss, ENNReal.div_lt_iff (.inl (positive hm)) (.inl (weight_ne_top _))] at small_loss
  by_contra! fail
  refine small_loss.not_ge ?_
  have e : t / 2 * weight m = t * (weight m / 2) := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [e,gap_split]
  refine (mul_le_mul' le_rfl (big h)).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_)
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  intro p hp
  have hp' := not_le.mp (Finset.mem_filter.mp hp).2
  exact (ENNReal.le_div_iff_mul_le (.inl (positive (hb.trans_lt hp'))) (.inl (weight_ne_top _))).mp
    (fail p hp')

lemma tendsto_weight : Tendsto weight atTop (𝓝 ∞) :=
  ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma project_snap (m : ℕ) (p : Nat.Primes) (f : Word R) :
    project p (snap m f) = snap (part m p) f := push_snap _ _

lemma extract {P : ∀ p : Nat.Primes, ∀ j : ℕ, Bin R (p.val^j) → Prop}
    {f : Word R} {μ : ℕ → ℕ} {A : ∀ i, Bin R (μ i)}
    (good : ∀ i [NeZero (μ i)] p, P p (height (μ i) p) (project p (A i)))
    (u : Tendsto μ atTop atTop) (c : CloseTo μ (fun _ => snap _ f) A) :
    Shadows P f := by
  obtain ⟨t,-,pos,tt⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  have step (n : ℕ) :
      ∃ p : Nat.Primes, ∃ j : ℕ, ∃ a : Bin R (p.val^j),
        P p j a ∧ n ≤ p.val^j ∧ loss (snap _ f) a ≤ t n := by
    have tail : ∀ᶠ i in atTop, weight (n+1).factorial * 2 < weight (μ i) :=
      (tendsto_weight.comp u).eventually (lt_mem_nhds
        (ENNReal.mul_lt_top (weight_ne_top _).lt_top (by simp)))
    obtain ⟨i,⟨big,h⟩,loss⟩ := ((tail.and (u.eventually (eventually_gt_atTop 1))).and
      (c.eventually (gt_mem_nhds (ENNReal.half_pos (pos n).1.ne')))).exists
    obtain ⟨p,hp,low⟩ := select_up (Nat.succ_pos n) h
      ((ENNReal.le_div_iff_mul_le (by simp) (by simp)).mpr big.le) loss
    simp only [project_snap] at low
    let : NeZero (μ i) := ⟨by omega⟩
    exact ⟨p,_,_,good i p,(Nat.le_succ n).trans hp.le,low.le⟩
  choose p j a ha hg hl using step
  exact ⟨p,j,a,ha,tendsto_atTop_mono hg tendsto_id,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tt (fun _ => bot_le) hl⟩

end CRT
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
