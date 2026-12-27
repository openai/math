module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Open
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Block
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.AInfTop

/-!
# Precision at two leg bands

For two finite sets of legs take the ideal of the corresponding
powers, plus any coefficient precision. If a profile covers
the legs (full degrees at the specified heights), then at any
strictly larger profile, late sample products are in this ideal.

* One pair of legs: explicit cyclotomic samples.
* Combine finitely many pairs by comaximality after inverting p;
  descend integrally using regularity of p modulo the pair of bands.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open Common.Hodge Filter

variable {p : Nat.Primes} {h k : EdgeProfile p}

/-- Band power. -/
def band (p : Nat.Primes) (J : Finset ℤ) (a : ℕ) : AInf p :=
  (∏ j ∈ J, AInf.xi p j)^a

lemma band_red (p : Nat.Primes) (J a) : AInf.red (band p J a) ≠ 0 := by
  rw [band,map_pow,map_prod]
  exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun _ _ => AInf.red_xi_ne_zero _ _)

def Partner (u v : AInf p) (n m : ℕ) : Prop :=
  (p : AInf p)^n ∣ AInf.z p ^ m - u*v

lemma partner {u : AInf p} (hu : AInf.red u ≠ 0) (n : ℕ) :
    ∀ᶠ m in atTop, ∃ v, Partner u v n m := by
  let I := plus (Ideal.span {(p : AInf p)^n}) u
  have o := AInf.isOpen_of_red I hu
    (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr dvd_rfl))
    (n := n) (Submodule.mem_sup_left (Ideal.mem_span_singleton.mpr dvd_rfl))
  filter_upwards [AInf.tendsto_z_pow.eventually (o.mem_nhds I.zero_mem)] with m hm
  obtain ⟨v,hv⟩ := mem_plus.mp hm
  exact ⟨v,Ideal.mem_span_singleton.mp hv⟩

/-- Leg rectangle. -/
def legs (u v : AInf p) (n : ℕ) : Ideal (Bi p) :=
  Ideal.span {(amb p).x u, (amb p).y v, (p : Bi p)^n}

lemma legs_le {u v : AInf p} {n : ℕ} {I : Ideal (Bi p)} :
    legs u v n ≤ I ↔ (amb p).x u ∈ I ∧ (amb p).y v ∈ I ∧ (p : Bi p)^n ∈ I := by
  simp [legs,Ideal.span_le,Set.insert_subset_iff]

private lemma leg_cuts {u : AInf p} (hu : AInf.red u ≠ 0) (v : AInf p) (n) :
    ∃ m, Cuts (legs u v n) n m := by
  obtain ⟨m,w,hw⟩ := (partner hu n).exists
  have ⟨x,_,q⟩ := legs_le.mp (le_refl (legs u v n))
  have t := map_dvd (amb p).x hw
  rw [map_pow,map_natCast,map_sub,map_pow,map_mul] at t
  exact ⟨m,q,((legs u v n).sub_mem_iff_left (Ideal.mul_mem_right _ _ x)).mp
    (Ideal.mem_of_dvd _ t q)⟩

private lemma cancel {u v : AInf p} (hu : AInf.red u ≠ 0) (hv : AInf.red v ≠ 0)
    (n d : ℕ) {z : Bi p} (hz : (p:Bi p)^d * z ∈ legs u v (n+d)) :
    z ∈ legs u v n := by
  let F := plus (plus ⊥ ((amb p).x u)) ((amb p).y v)
  have e n : legs u v n = plus F ((p:Bi p)^n) := by
    rw [legs,Ideal.span_insert,Ideal.span_insert]
    simp only [plus,F,bot_sup_eq]
    ac_rfl
  have reg : Safe F (p:Bi p) := by
    refine (safe_p.cross ?_).cross ?_
    · simpa [plus,Safe,Ideal.mem_span_singleton] using Bi.cancel_left hu
    · simp only [plus,bot_sup_eq]
      rw [sup_comm, ← Ideal.span_insert]
      exact Bi.cancel_right hv
  rw [e] at *
  induction d with
  | zero => simpa using hz
  | succ d ih =>
    rw [pow_succ',mul_assoc, ← Nat.add_assoc] at hz
    exact ih (reg.cancel hz)

private lemma pair_p (I : Ideal (AInf p)) {i j : ℤ}
    (ne : i ≠ j) (hi : AInf.xi p i ∈ I) (hj : AInf.xi p j ∈ I) :
    (p : AInf p) ∈ I := by
  -- As in the leg Bézout lemma in OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.LegBezout
  wlog lt : i < j
  · exact this I ne.symm hj hi (by omega)
  refine (I.sub_mem_iff_right hj).mp (I.mem_of_dvd ?_ hi)
  apply dvd_trans ((AInf.xi_dvd_d p i j).mpr lt)
  have : (p : AInf p) = ∑ a ∈ Finset.range p, (1 : AInf p)^a := by simp
  rw [this,AInf.xi, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum (fun _ _ => sub_dvd_pow_sub_pow _ _ _)

private lemma recombine (f : AInf p →+* Bi p) (J : Finset ℤ) (a) :
    ∃ d : ℕ, ∀ (I : Ideal (Bi p)), f (band p J a) ∈ I → ∀ z : Bi p,
      (∀ i ∈ J, f (band p (J.erase i) a) * z ∈ I) →
      (p:Bi p)^d * z ∈ I := by
  let S := Ideal.span (insert (band p J a) ((fun i => band p (J.erase i) a) '' (J : Set ℤ)))
  have h : (p:AInf p) ∈ S.radical := by
    rw [S.radical_eq_sInf,Ideal.mem_sInf]
    rintro I ⟨le,pr⟩
    obtain ⟨i,m,u⟩ := Ideal.IsPrime.prod_mem_iff.mp (pr.mem_of_pow_mem a
      (le (Ideal.subset_span (Set.mem_insert ..))))
    have z : band p (J.erase i) a ∈ I := le (Ideal.subset_span (Or.inr ⟨i,m,rfl⟩))
    obtain ⟨j,n,v⟩ := Ideal.IsPrime.prod_mem_iff.mp (pr.mem_of_pow_mem a z)
    exact pair_p I (Finset.mem_erase.mp n).1 v u
  obtain ⟨d,hd⟩ := h
  refine ⟨d,fun I hi z hz => ?_⟩
  have le : S ≤ (I.colon {z}).comap f := by
    apply Ideal.span_le.mpr
    rintro _ (rfl | ⟨i,m,rfl⟩)
    · exact Ideal.mem_comap.mpr (Submodule.mem_colon_singleton.mpr (I.mul_mem_right _ hi))
    · exact Ideal.mem_comap.mpr (Submodule.mem_colon_singleton.mpr (hz _ m))
  rw [← map_natCast f,← map_pow]
  exact Submodule.mem_colon_singleton.mp (Ideal.mem_comap.mp (le hd))

variable (J F : Finset ℤ) (a b : ℕ)

private lemma erase (i : ℤ) (hi : i ∈ J) :
    AInf.xi p i ^ a * band p (J.erase i) a = band p J a := by
  rw [band,band, ← mul_pow,Finset.mul_prod_erase _ _ hi]

private lemma collect (n : ℕ) : ∃ m : ℕ, ∀ z : Bi p,
    (∀ i ∈ J, ∀ j ∈ F, z ∈ legs (AInf.xi p i ^ a) (AInf.xi p j ^ b) m) →
    z ∈ legs (band p J a) (band p F b) n := by
  obtain ⟨d,h⟩ := recombine (amb p).x J a
  obtain ⟨e,k⟩ := recombine (amb p).y F b
  let m := n+(d+e)
  let I := legs (band p J a) (band p F b) m
  obtain ⟨x,y,q⟩ := legs_le.mp (le_refl I)
  refine ⟨m,fun z hz => cancel (band_red _ _ _) (band_red _ _ _) n (d+e) ?_⟩
  rw [pow_add,mul_assoc]
  refine h I x _ (fun i hi => ?_)
  rw [mul_left_comm]
  refine k I y _ (fun j hj => ?_)
  let g := (amb p).x (band p (J.erase i) a)
  let f := (amb p).y (band p (F.erase j) b)
  rw [← mul_assoc,mul_comm _ z, ← smul_eq_mul, ← Submodule.mem_colon_singleton]
  have le : legs (AInf.xi p i ^ a) (AInf.xi p j ^ b) m ≤ I.colon {f*g} := by
    rw [legs_le]
    simp only [Submodule.mem_colon_singleton,smul_eq_mul,f,g]
    refine ⟨?_,?_,I.mul_mem_right _ q⟩
    · rw [mul_left_comm, ← map_mul,erase _ _ _ hi]
      exact I.mul_mem_left _ x
    · rw [← mul_assoc, ← map_mul,erase _ _ _ hj]
      exact I.mul_mem_right _ y
  exact le (hz i hi j hj)

private lemma leg_power {R : Type*} [CommRing R] (I : Ideal R)
    (x y : R) (r : ℕ) (le : a+b ≤ r+1)
    (hx : x^a ∈ I) (hy : y^b ∈ I) :
    (y+x)^r ∈ I := by
  rw [add_pow]
  refine I.sum_mem (fun m hm => I.mul_mem_right _ ?_)
  by_cases h : b ≤ m
  · exact I.mul_mem_right _ (I.mem_of_dvd (pow_dvd_pow _ h) hy)
  · exact I.mul_mem_left _ (I.mem_of_dvd (pow_dvd_pow _ (show a ≤ r-m by omega)) hx)

variable (r : ℕ)

private lemma two (i j : ℤ) (st : Strict h k) (le : a+b ≤ r+1)
    (cover : ∀ w, w.deg = j-i → (r:ℝ)* (p:ℝ)^i ≤ h w)
    (n) :
    Falls (legs (AInf.xi p i ^ a) (AInf.xi p j ^ b) n) k := by
  obtain ⟨g,e⟩ := WeilGroup.deg_surjective (p := p) (j-i)
  let A := (⊥ : Chart p)
  let D := (baseProf p i).align g
  have sta : (A.translate g⁻¹).Stable (D.scale r) := by
    intro f hf w
    simp only [EdgeProfile.scale_apply _ (Nat.cast_nonneg r)]
    congr 1
    exact stable_align (stable_degree p 0 ((p:ℝ)^i) A) g f hf w
  have sub : D.scale r ≤ h := fun w => by
    rw [EdgeProfile.scale_apply _ (Nat.cast_nonneg r)]
    unfold D baseProf
    rw [EdgeProfile.align_apply,EdgeProfile.constant_apply,WeilGroup.deg_mul,WeilGroup.deg_inv,e,
      max_eq_left (show 0 ≤ (p:ℝ)^i by positivity)]
    split
    · exact cover w (by omega)
    · rw [mul_zero]; exact h.nonneg _
  obtain ⟨_,cuts⟩ := leg_cuts (u := AInf.xi p i ^ a)
    (by rw [map_pow]; exact pow_ne_zero _ (AInf.red_xi_ne_zero _ _) ) (AInf.xi p j ^ b) n
  apply Falls.of_frequent cuts (st.left sub) sta
  apply ((tendsto_copies r _ D).comp ((tendsto_align g).comp (tendsto_block p i))).frequently
  apply Eventually.frequently
  refine .of_forall fun m => ⟨true,?_⟩
  let u := (block p i m).align g
  have eq : (A.translate g⁻¹).P true (copies r u) =
      A.product ((amb p).turn g⁻¹) true (block p i m) ^ r := by
    rw [← A.translate_product _ _ g]
    exact mp_nsmul ..
  obtain ⟨w,eq',-⟩ := block_product i m ((amb p).turn g⁻¹)
  let I := legs (AInf.xi p i ^ a) (AInf.xi p j ^ b) n
  obtain ⟨x,y,_⟩ := legs_le.mp (le_refl I)
  change (A.translate g⁻¹).P true (copies r u) ∈ I
  rw [eq,eq',sub_eq_add_neg, ← mul_neg]
  apply leg_power a b _ _ _ r le
  · rw [mul_pow, ← map_pow]
    exact I.mul_mem_right _ x
  · change (amb p).y (g⁻¹.hat (AInf.xi p i)) ^ b ∈ I
    rw [WeilGroup.hat_xi,WeilGroup.deg_inv,e,show i - -(j-i) = j by omega, ← map_pow]
    exact I.mem_of_dvd (map_dvd _ (((AInf.smul_xi_associated ..).pow_pow).dvd')) y

theorem falls_legs (st : Strict h k) (le : a+b ≤ r+1)
    (cover : ∀ i ∈ J, ∀ j ∈ F, ∀ w, w.deg = j-i → (r:ℝ)*(p:ℝ)^i ≤ h w)
    (n) :
    Falls (legs (band p J a) (band p F b) n) k := by
  intro A sta
  obtain ⟨m,c⟩ := collect (p := p) J F a b n
  have ev : ∀ᶠ u in A.sampling k, ∀ i ∈ J, ∀ j ∈ F, ∀ t,
      A.P t u ∈ legs (AInf.xi p i ^ a) (AInf.xi p j ^ b) m :=
    (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj =>
      two a b r i j st le (cover i hi j hj) m A sta
  exact ev.mono fun _ hu t => c _ (fun i hi j hj => hu i hi j hj t)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
