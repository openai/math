module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Rig

/-! # Meromorphic labels

We produce sections whose readouts resemble the identity matrix on target
disks (and zero on source disks), tightly enough that the finite Toeplitz
coefficient matrices are uniformly invertible.

Use the rational model 1/(1−(z/r)^n): exponentially close to 1 inside,
exponentially small on the seam. Then jump bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]

open Laurent Note
open Real (exp)
open Sum (inl inr)

variable {p : Gauge X} {x y : X} {f g : X → ℂ} {z w : ℂ}
variable {S : Type} {H : Config X (S ⊕ S)} {L M : ℕ}


namespace Labels
variable {t r s R ε : ℝ}

private lemma cut (ht : 0 < t) (hs : t < s) (R : ℝ) (he : 0 < ε) :
    ∃ m : ℂ → ℂ, (∀ z, Mer z m) ∧ Collar R s m ε ∧ Soft t (m-1) ε := by
  obtain ⟨r,htr,hrs⟩ := exists_between hs
  have hr := ht.trans htr
  obtain ⟨n,hn,hn',hn''⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    ((one_lt_div hr).mpr hrs) |>.eventually (eventually_ge_atTop (1+ε⁻¹))).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hr).mpr htr)).eventually
      ((ge_mem_nhds (show (0:ℝ)<1/2 by norm_num)).and (ge_mem_nhds (half_pos he))))).exists
  let u (z : ℂ) := (z/r)^n
  let v (z : ℂ) := 1-u z
  have hv z : AnalyticAt ℂ v z :=
    analyticAt_const.sub ((analyticAt_id.div analyticAt_const (by exact_mod_cast hr.ne')).pow n)
  have nu z : ‖u z‖ = (‖z‖/r)^n := by simp [u,abs_of_pos hr]
  have high z (hz : s ≤ ‖z‖) : ε⁻¹ ≤ ‖v z‖ := by
    have h : (s/r)^n ≤ ‖u z‖ := by rw [nu]; have := ht.trans hs; gcongr
    have h' := norm_le_norm_sub_add (u z) 1
    rw [norm_sub_rev,norm_one] at h'
    unfold v; linarith
  refine ⟨v⁻¹, fun z => (holAt_complex.mpr (hv z)).mer.inv, ⟨he.le, fun z hz =>
    (hv z).inv (norm_pos_iff.mp ((inv_pos.mpr he).trans_le (high z hz.1))), ?_⟩,
    soft_analytic fun z hz => ?_⟩
  · intro z hz
    rw [Pi.inv_apply,norm_inv]
    simpa using one_div_le_one_div_of_le (inv_pos.mpr he) (high z hz.1)
  have h : ‖u z‖ ≤ (t/r)^n := by rw [nu]; gcongr
  have h' : 1/2 ≤ ‖v z‖ := by
    have := norm_le_norm_sub_add 1 (u z)
    rw [norm_one] at this
    unfold v; linarith
  have hn : 0 < ‖v z‖ := by linarith
  have hd := norm_pos_iff.mp hn
  refine ⟨((hv z).inv hd).sub analyticAt_const, ?_⟩
  change ‖(v z)⁻¹ - 1‖ ≤ ε
  rw [show (v z)⁻¹ - 1 = u z / v z by field_simp; dsimp [v]; ring,
    norm_div,div_le_iff₀ hn]
  nlinarith

lemma one [Fintype S] [CompactSpace X] (a : Rig p H) (ht : 0 < t) (ht' : t < a.R) (he : 0 < ε)
    (j : S ⊕ S) :
    ∃ f : X → ℂ, (∀ x, Mer x f) ∧
      ∀ i, Soft t ((a.v i).read f - if i = j then 1 else 0) ε := by
  obtain ⟨s,hs,hs'⟩ := exists_between ht'
  obtain ⟨C,hC,hb⟩ := (ample_pos.and (jump_all a.v a.sep hs')).exists
  let d := ε / (C+1)
  have hd : 0 < d := by unfold d; positivity
  have e : C*d+d = ε := by unfold d; field_simp
  obtain ⟨m,hm,hc,hs⟩ := cut ht hs a.R hd
  obtain ⟨f,hf,hg⟩ := (a.v j).fits_exists (fun z _ => hm z)
  refine ⟨f,hg,fun i => ?_⟩
  have h := (hb j i _ _ _ hf hc).shrink ht'.le
  by_cases hh : i=j
  · simp only [_root_.ite_eq_left hh] at h ⊢
    simpa [e] using h.add hs
  · simp only [_root_.ite_eq_right hh] at h ⊢
    exact h.mono (by linarith)

def sorter (a : Rig p H) (v : S → X → ℂ) (δ : S ⊕ S → ℂ)
    (emb : S → S ⊕ S) (M : ℕ) : Sorter S M :=
  fun i u n k => (a.v (emb i)).tap (δ (emb i)) ((n:ℤ)-k) (v u)

private lemma row {m : ℂ → ℂ} (hr : 1 < r) (h : Soft r m ε) (n : Fin M) :
    ∑ k : Fin M, ‖coeff ((n:ℤ)-k) m‖ ≤ (1-r⁻¹)⁻¹ * ε := by
  have hr0 := zero_lt_one.trans hr
  let I := Finset.univ.filter (fun k : Fin M => k ≤ n)
  rw [← Finset.sum_subset (s₁:=I) (Finset.subset_univ _)
    (by
      intro k _ hk
      have h0 := depth_complex.mp (h 0 (by simpa using hr0.le)).1
      have : n < k := by simpa [I] using hk
      rw [h0.coeff_eq_zero (by omega),norm_zero])]
  let d (k : Fin M) := n.val-k.val
  have hd k (hk : k ∈ I) : ((n:ℤ)-k) = d k := by
    have := (Finset.mem_filter.mp hk).2
    unfold d; omega
  have inj : Set.InjOn d I := by
    intro i hi j hj e; have := hd i hi; have := hd j hj; omega
  calc
    _ ≤ ∑ j ∈ I.image d, r⁻¹^j * ε := by
      rw [Finset.sum_image inj]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [hd k hk]
      exact h.cauchy hr0 _
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (h.nonneg hr0.le)
      have he := hasSum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr)
      rw [← he.tsum_eq]
      exact he.summable.sum_le_tsum _ fun _ _ => by positivity

private lemma inverse {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → ι → ℂ)
    (h : ∀ i, ∑ j, ‖b i j - if i=j then 1 else 0‖ ≤ 1/2) :
    ∃ r : ι → ι → ℂ, Sotto 2 r ∧ ∀ i j, ∑ k, r i k * b k j = if i=j then 1 else 0 := by
  let F := (Matrix.of b).mulVecLin
  have est (x : ι → ℂ) : ‖x‖ ≤ 2 * ‖F x‖ := by
    suffices ‖F x - x‖ ≤ 1/2 * ‖x‖ by
      rw [norm_sub_rev] at this
      linarith [norm_le_norm_sub_add x (F x)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have e : (F x-x) i = ∑ j, (b i j - if i=j then 1 else 0) * x j := by
      change (∑ j, b i j * x j)-x i = _
      simp [sub_mul,Finset.sum_sub_distrib]
    rw [e]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) (norm_nonneg x))
    rw [Finset.sum_mul]
    exact norm_sum_le_of_le _ fun j _ => by rw [norm_mul]; gcongr; exact norm_le_pi_norm x j
  have inj : Function.Injective F := by
    intro x y e
    have h := est (x-y)
    rwa [map_sub,e,sub_self,norm_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at h
  let E := LinearEquiv.ofInjectiveEndo F inj
  let v (i : ι) : ι → ℂ := Pi.single i 1
  refine ⟨fun i j => E.symm (v j) i, fun i j => ?_,fun i j => ?_⟩
  · refine (norm_le_pi_norm _ _).trans ((est _).trans ?_)
    change 2*‖E (E.symm (v j))‖ ≤ _
    rw [E.apply_symm_apply,Pi.norm_single,norm_one,mul_one]
  · have e : E (v j) = ∑ k, b k j • v k := by
      ext i; change ∑ k, b i k * v j k = _
      simp [v,Pi.single_apply]
    have h := congrFun (E.symm_apply_apply (v j)) i
    rw [e,map_sum] at h
    simpa [v,Pi.single_apply,mul_comm] using h

variable [Fintype S]

private lemma sep {C : ℝ} (hC : 2 ≤ C) (b : Sorter S M)
    (h : ∀ i n, ∑ u, ∑ k, ‖b i u n k - if i=u ∧ n=k then 1 else 0‖ ≤ 1/2) :
    Separates b C := by
  obtain ⟨r,hr,e⟩ := inverse (fun (i j : S × Fin M) => b i.1 j.1 i.2 j.2)
    (by rintro ⟨i,n⟩; simpa [Fintype.sum_prod_type] using h i n)
  exact ⟨fun t i n m => r (t,n) (i,m),fun t i n m => (hr (t,n) (i,m)).trans hC,
    fun t n u k => by simpa [Fintype.sum_prod_type] using e (t,n) (u,k)⟩

structure Good (a : Rig p H) (v : S → X → ℂ) (δ : S ⊕ S → ℂ) : Prop where
  small (i) : ‖δ i‖ ≤ a.R
  regular (i u) : Starts 0 ((a.v i).look (δ i) (v u))
  bound (emb M i u) : Sotto 2 (sorter a v δ emb M i u)
  separates (M : ℕ) (C : ℝ) : 2 ≤ C → Separates (sorter a v δ inr M) C

lemma exists_good [CompactSpace X] (a : Rig p H) :
    ∃ v : S → X → ℂ, (∀ u x, Mer x (v u)) ∧ ∀ᶠ δ in 𝓝 0, Good a v δ := by
  obtain ⟨t,ht,ht'⟩ := exists_between a.gt
  obtain ⟨r,hr,hrt⟩ := exists_between ht
  let d : ℝ := Fintype.card S
  let B := (1/2)/(d+1)
  have hd : 0 ≤ d := by positivity
  have hB : 0 < B := by unfold B; positivity
  have eB : (d+1)*B = 1/2 := by unfold B; field_simp
  have hsmall : B ≤ 1 := by nlinarith
  have hp : 0 < 1-r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
  choose v hv ha using fun u => one a (by linarith) ht' (mul_pos hp hB) (inr u)
  refine ⟨v,hv,?_⟩
  filter_upwards [(continuousAt_id (x:=0)).norm.eventually
    (ge_mem_nhds (by simpa using sub_pos.mpr hrt : ‖(0:S⊕S → ℂ)‖ < t-r))]
    with δ hδ
  have hh i := (norm_le_pi_norm δ i).trans hδ
  have hh' i : ‖δ i‖ + r ≤ t := by linarith [hh i]
  have soft i u : Soft r ((a.v i).look (δ i) (v u) - if i=inr u then 1 else 0) ((1-r⁻¹)*B) := by
    have h := (ha u i).shift (hh' i)
    rw [map_sub] at h
    split at h
    · rw [_root_.ite_eq_left ‹_›]; exact h
    · rw [_root_.ite_eq_right ‹_›]; exact h
  have rows i u {M} (n : Fin M) :
      ∑ k : Fin M, ‖(a.v i).tap (δ i) ((n:ℤ)-k) (v u) -
        if i=inr u ∧ n=k then 1 else 0‖ ≤ B := by
    have h := row hr (soft i u) n
    rw [inv_mul_cancel_left₀ hp.ne'] at h
    have e (j : ℤ) : coeff j 1 = if j=0 then 1 else 0 := coeff_const _ _
    by_cases hh : i=inr u
    · simpa [Vessel.tap_coeff,hh,e,sub_eq_zero,Fin.val_inj] using h
    · simpa [Vessel.tap_coeff,hh] using h
  refine ⟨fun i => by linarith [hh' i],fun i u => ?_,fun emb M i u n k => ?_,
    fun M C hC => sep hC _ (fun i n => ?_)⟩
  · refine depth_complex.mp (((soft i u) 0 (by rw [norm_zero]; linarith)).1.of_sub ?_)
    split
    · exact depth_const 1
    · exact depth_zero
  · have h := (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans
      ((rows (emb i) u n).trans hsmall)
    unfold sorter
    refine (norm_le_norm_sub_add _ _).trans (le_trans (add_le_add_left h _) ?_)
    split <;> norm_num
  · refine le_trans (Finset.sum_le_sum (g:=fun _ => B)
      (fun u _ => by simpa [sorter] using rows (inr i) u n)) ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change d*B ≤ _
    nlinarith

end Labels
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
