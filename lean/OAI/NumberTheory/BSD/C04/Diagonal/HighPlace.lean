module
public import OAI.NumberTheory.BSD.C04.Diagonal.High
public import OAI.NumberTheory.BSD.C04.B.Complete.Contact
public import OAI.NumberTheory.ShaFiniteness.Green.World
import OAI.NumberTheory.ShaFiniteness.Green.Height

/-! High contacts at finite places of one number field.
Place weights here include **every** embedding. -/

noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter Module
open scoped Topology

namespace OAI.NumberTheory.BSD.High

variable {F : Amb} [NumberField F] {E : Geo} {P V : Pt}

public theorem cofinite_contact (hP : P ∈ Algebraic E) {Q : Pt} (hQ : Q ∈ Algebraic E) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, contact E (.fin e) P Q = 0 := by
  filter_upwards [cofinite_green ((Algebraic E).sub_mem hP hQ)] with p hp e
  simp only [contact, hp e, Real.log_one, neg_zero]

private theorem liftWorld_fin {p : Nat.Primes} (v : FinEmb F p) :
    ∃ e : ℂ ≃+* Cp p, liftWorld (.fin ⟨p,v⟩) = .fin e := by
  have h := place_liftWorld (K := F) (.fin ⟨p,v⟩)
  generalize liftWorld (.fin ⟨p,v⟩) = w at h ⊢
  cases w with
  | inf => cases h
  | fin e =>
    cases congrArg Sigma.fst (Place.fin.inj h)
    exact ⟨e,rfl⟩

private theorem psum_contact (hP : P ∈ Defined E F) :
    let f := fun v : Place F => contact E (liftWorld v) P 0
    psum f = height E P ∧ ∀ᶠ v in cofinite, f v = 0 := by
  let g := fun w => contact E w P 0
  have fin : WFinite g := by
    simpa only [g,contact,sub_zero] using (WFinite.log_green (Defined.algebraic F hP)).neg
  have hover : Over F g := by
    intro w w' h
    simp only [g,contact,sub_zero,over_green hP h]
  exact ⟨(asum_lift fin hover).symm.trans (by simp only [g,contact_asum,sub_zero]),
    fin.lift_cofinite hover⟩

private theorem sum_zero {α : Type} (s : Finset α) (f : ℕ → α → ℝ)
    (h : ∀ i, Tendsto (fun n : ℕ => f n i / (n:ℝ)^2) U (𝓝 0)) :
    Tendsto (fun n : ℕ => (∑ i ∈ s, f n i) / (n:ℝ)^2) U (𝓝 0) := by
  simpa only [Finset.sum_const_zero,Finset.sum_div] using tendsto_finsetSum s fun i _ => h i

/-- Finite sets of allowed primes retaining asymptotically all contacts with O. -/
public theorem primes_limit (hP : P ∈ Defined E F) (hV : V ∈ Defined E F)
    (hv : 0 < height E V) (ok : Nat.Primes → Prop) (hok : ∀ᶠ p in cofinite, ok p) :
    ∃ s : ℕ → Finset Nat.Primes, (∀ n, ∀ p ∈ s n, ok p) ∧
      Tendsto (fun n : ℕ => (∑ p ∈ s n, ∑ v : FinEmb F p,
        (finrank ℚ F : ℝ)⁻¹ * contact E (liftWorld (.fin ⟨p,v⟩)) (P+n • V) 0) / (n:ℝ)^2)
        U (𝓝 (height E V)) := by
  classical
  let f (n : ℕ) (v : Place F) := contact E (liftWorld v) (P+n • V) 0
  let g (n : ℕ) (p : Nat.Primes) := ∑ v : FinEmb F p, f n (.fin ⟨p,v⟩)
  let bad := (eventually_cofinite.1 hok).toFinset
  let rest n := ((∑ v, f n (.arch v)) + ∑ p ∈ bad, g n p) / (finrank ℚ F : ℝ)
  have lf (v : Place F) : Tendsto (fun n : ℕ => f n v / (n:ℝ)^2) U (𝓝 0) := by
    simpa only [f,contact,sub_zero] using green_limit P (Defined.algebraic F hV) hv (liftWorld v)
  have lr : Tendsto (fun n : ℕ => rest n / (n:ℝ)^2) U (𝓝 0) := by
    have la := sum_zero Finset.univ (fun n v => f n (.arch v)) fun _ => lf _
    have lb := sum_zero bad g fun p =>
      sum_zero Finset.univ (fun n v => f n (.fin ⟨p,v⟩)) fun _ => lf _
    have h := (la.add lb).div_const (finrank ℚ F : ℝ)
    rw [zero_add,zero_div] at h
    refine h.congr fun n => ?_
    rw [← add_div, div_right_comm]
  have aux (n : ℕ) : ∃ s : Finset Nat.Primes, (∀ p ∈ s, ok p) ∧
      height E (P+n • V) - rest n = (finrank ℚ F : ℝ)⁻¹ * ∑ p ∈ s, g n p := by
    obtain ⟨eq,fin⟩ : psum (f n) = _ ∧ _ :=
      psum_contact ((Defined E F).add_mem hP ((Defined E F).nsmul_mem hV n))
    rw [cofinite_place,cofinite_finPlace,eventually_cofinite] at fin
    let s := fin.toFinset \ bad
    refine ⟨s, fun p hp => ?_, ?_⟩
    · simpa [bad] using (Finset.mem_sdiff.mp hp).2
    · have hp : psum (f n) =
          ((∑ v, f n (.arch v)) + ∑ p ∈ bad ∪ s, g n p) / (finrank ℚ F : ℝ) := by
        apply psum_finite
        intro p h
        by_contra hn
        apply h
        rw [Finset.mem_union]
        exact or_iff_not_imp_left.mpr fun h' =>
          Finset.mem_sdiff.mpr ⟨fin.mem_toFinset.mpr hn, h'⟩
      rw [← eq, hp, Finset.sum_union Finset.disjoint_sdiff]
      unfold rest
      ring
  choose s ok eq using aux
  have h := (height_limit (Defined.algebraic F hP) (Defined.algebraic F hV)).sub lr
  rw [sub_zero] at h
  refine ⟨s,ok,h.congr fun n => ?_⟩
  simp only [← Finset.mul_sum, ← sub_div, eq, g, f]

/-- For a fixed finite set, at almost all primes contact with one label
precludes contact with another. -/
public theorem cofinite_separated (S : Finset Pt) (hS : ∀ P ∈ S, P ∈ Algebraic E) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p,
      ∀ X P, P ∈ S → 0 < contact E (.fin e) X P →
        ∀ Q ∈ S, Q ≠ P → contact E (.fin e) X Q = 0 := by
  have h : ∀ᶠ p : Nat.Primes in cofinite, ∀ Q ∈ S, ∀ P ∈ S, ∀ e : ℂ ≃+* Cp p,
      contact E (.fin e) Q P = 0 := by
    refine (eventually_all_finset _).mpr fun Q hQ => (eventually_all_finset _).mpr fun P hP => ?_
    exact cofinite_contact (hS Q hQ) (hS P hP)
  filter_upwards [h,cofinite_good E] with p hp good e X P hP h Q hQ hne
  have ht := contact_triangle e good hne X
  rw [hp Q hQ P hP, min_le_iff, contact_comm _ _ Q] at ht
  exact (ht.resolve_right h.not_ge).antisymm (contact_nonneg e good _ _)

private theorem many_contacts (hV : V ∈ Defined E F) (hv : 0 < height E V)
    (hP : P ∈ Defined E F)
    (ok : FinPlace F → Prop) (hok : ∀ᶠ v in cofinite, ok v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in U, n • V ≠ P ∧
      ∃ s : Finset (FinPlace F),
        (∀ v ∈ s, ok v ∧ 0 < contact E (liftWorld (.fin v)) (n • V) P) ∧
        (1-ε)*height E (n • V) ≤ ∑ v ∈ s,
          (finrank ℚ F : ℝ)⁻¹ * contact E (liftWorld (.fin v)) (n • V) P := by
  classical
  have hp := (Defined E F).neg_mem hP
  obtain ⟨s,hs,ls⟩ := primes_limit hp hV hv _ ((cofinite_finPlace _).mp hok)
  have lv : Tendsto (fun n : ℕ => (1-ε)*height E (n • V)/(n:ℝ)^2) U
      (𝓝 ((1-ε)*height E V)) := by
    simp_rw [mul_div_assoc]
    refine Tendsto.const_mul _ ?_
    simpa only [zero_add] using height_limit ((Algebraic E).zero_mem) (Defined.algebraic F hV)
  have ne := eventually_ne (Defined.algebraic F hp) (Defined.algebraic F hV) hv
  have lt := lv.eventually_lt ls (by linarith only [mul_pos hε hv])
  filter_upwards [ne,lt,eventually_pos] with n hn lt hpos
  refine ⟨fun he => hn (by rw [he,neg_add_cancel]), ?_⟩
  refine ⟨{v ∈ (s n).sigma (fun p => (Finset.univ : Finset (FinEmb F p))) |
    0 < contact E (liftWorld (.fin v)) (n • V) P}, ?_, ?_⟩
  · rintro ⟨p,v⟩ h
    obtain ⟨h,ht⟩ := Finset.mem_filter.mp h
    exact ⟨hs n p (Finset.mem_sigma.mp h).1 v, ht⟩
  · rw [Finset.sum_filter]
    rw [div_lt_div_iff_of_pos_right (pow_pos hpos _), Finset.sum_sigma'] at lt
    refine lt.le.trans (Finset.sum_le_sum fun v _ => ?_)
    have he (w : World) : contact E w (-P+n • V) 0 = contact E w (n • V) P := by
      rw [contact,contact,sub_zero,add_comm,sub_eq_add_neg]
    rw [he]
    split
    · exact le_rfl
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt ‹_›)

/-- Arbitrarily high points with full contact against each of finitely many fixed labels.
The selected sets of places can be taken disjoint via the exclusion clause. -/
public theorem exists_large (hV : V ∈ Defined E F) (hv : 0 < height E V)
    (S : Finset Pt) (hS : ∀ P ∈ S, P ∈ Defined E F)
    (ok : FinPlace F → Prop) (hok : ∀ᶠ v in cofinite, ok v)
    {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ X ∈ Defined E F, M < height E X ∧ ∀ P ∈ S, X ≠ P ∧
      ∃ s : Finset (FinPlace F),
        (∀ v ∈ s, ok v ∧ 0 < contact E (liftWorld (.fin v)) X P ∧
          ∀ Q ∈ S, Q ≠ P → contact E (liftWorld (.fin v)) X Q = 0) ∧
        (1-ε)*height E X ≤ ∑ v ∈ s, (finrank ℚ F : ℝ)⁻¹ * contact E (liftWorld (.fin v)) X P := by
  have hok' : ∀ᶠ v : FinPlace F in cofinite, ok v ∧
      ∀ X P, P ∈ S → 0 < contact E (liftWorld (.fin v)) X P →
        ∀ Q ∈ S, Q ≠ P → contact E (liftWorld (.fin v)) X Q = 0 := by
    apply hok.and
    rw [cofinite_finPlace]
    filter_upwards [cofinite_separated S (fun P hP => Defined.algebraic F (hS P hP))] with p hp v
    obtain ⟨e,he⟩ := liftWorld_fin v
    rw [he]
    exact hp e
  have many := (eventually_all_finset S).mpr fun P hP =>
    many_contacts hV hv (hS P hP) _ hok' hε
  have high : ∀ᶠ n : ℕ in U, M < height E (n • V) := by
    filter_upwards [sq_top.eventually (eventually_gt_atTop (M / height E V))] with n hn
    rw [height_nsmul n (Defined.algebraic F hV)]
    exact (div_lt_iff₀ hv).mp hn
  obtain ⟨n,hn,h⟩ := (high.and many).exists
  refine ⟨n • V,(Defined E F).nsmul_mem hV n, hn, fun P hP => ?_⟩
  obtain ⟨hne,s,hs,hs'⟩ := h P hP
  refine ⟨hne,s,fun v hv => ?_,hs'⟩
  obtain ⟨⟨ok,sep⟩,pos⟩ := hs v hv
  exact ⟨ok,pos,sep _ P hP pos⟩

end OAI.NumberTheory.BSD.High
