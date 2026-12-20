module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Division

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Curve
open AG

variable {E : Curve} {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
  {κ : Type*} (M : Submodule A (κ → A)) (a : A) (P : E.Proj A)

namespace Interp

def row (s : κ → (E.X A).Fn) (j : ℕ) : κ → A :=
  fun k => a ^ j * E.jet P j (s k)

lemma rowMul (t : (E.X A).Fn) (s : κ → (E.X A).Fn) (j : ℕ) :
    row a P (fun k => t * s k) j =
    ∑ p ∈ Finset.antidiagonal j, (a ^ p.1 * E.jet P p.1 t) • row a P s p.2 := by
  funext k
  rw [row, jet_def, map_mul, PowerSeries.coeff_mul, Finset.mul_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [←Finset.mem_antidiagonal.mp hp, pow_add, coeff_taylor, coeff_taylor,
    mul_mul_mul_comm]
  rfl

/-- Multiplication by a section of value d (associate),
when d divides the scale, scales prefix spans by d. -/
lemma mul_iff (t : (E.X A).Fn) (s : κ → (E.X A).Fn)
    {d : A} (hd : d ∣ a) (ht : Associated (E.jet P 0 t) d) (n : ℕ) :
    (∀ j < n, row a P (fun k => t * s k) j ∈ M) ↔
      ∀ j < n, d • row a P s j ∈ M := by
  have sm {b c : A} {v : κ → A} (hbc : b ∣ c) (hv : b • v ∈ M) : c • v ∈ M := by
    obtain ⟨e,rfl⟩ := hbc
    rw [mul_comm, mul_smul]
    exact M.smul_mem e hv
  have aux (j : ℕ) (h : ∀ i < j, d • row a P s i ∈ M) :
      row a P (fun k => t * s k) j ∈ M ↔ d • row a P s j ∈ M := by
    have hb : (0,j) ∈ Finset.antidiagonal j := by simp
    rw [rowMul, ←Finset.add_sum_erase _ _ hb, M.add_mem_iff_left]
    · simp only [pow_zero, one_mul]
      exact ⟨fun h => sm ht.dvd h,
             fun h => sm ht.symm.dvd h⟩
    · refine M.sum_mem ?_
      rintro ⟨i,k⟩ hi
      rw [Finset.mem_erase, Finset.mem_antidiagonal] at hi
      simp only [ne_eq, Prod.mk.injEq] at hi
      exact sm
        (dvd_mul_of_dvd_left (hd.trans (dvd_pow_self _ (by change i ≠ 0; omega))) _)
        (h k (by omega))
  constructor
  · intro h j hj
    induction j using Nat.strong_induction_on with
    | h j ih => exact (aux j (fun i hi => ih i hi (hi.trans hj))).mp (h j hj)
  · exact fun h j hj => (aux j (fun _ hi => h _ (hi.trans hj))).mpr (h j hj)

lemma unit_iff (t : (E.X A).Fn) (s : κ → (E.X A).Fn)
    (ht : IsUnit (E.jet P 0 t)) (n : ℕ) :
    (∀ j < n, row a P (fun k => t * s k) j ∈ M) ↔
      ∀ j < n, row a P s j ∈ M := by
  simpa using mul_iff M a P t s (one_dvd _) (associated_one_iff_isUnit.mpr ht) n

lemma z_assoc (T : E.Proj A) (h : Associated (P-T).z a) :
    Associated (E.jet P 0 (E.zAt T)) a :=
  (associated_jet_zero P (E.zAt_mem T)).trans (by rwa [zAt_self_apply])

lemma z_self (s : κ → (E.X A).Fn) (j : ℕ) :
    a • row a P s j = row a P (fun k => E.zAt P * s k) (j+1) := by
  funext k
  rw [row, Pi.smul_apply, row, pow_succ', mul_assoc,
    ←pow_one (E.zAt P), jet_zAt_pow_mul]
  rfl

lemma sub_mem_iff (s : κ → (E.X A).Fn) (t : (E.X A).Fn)
    (b : κ → A) (hb : b ∈ M) (j : ℕ) :
    row a P (fun k => s k - b k • t) j ∈ M ↔ row a P s j ∈ M := by
  have e : row a P (fun k => s k - b k • t) j =
      row a P s j - (a^j * E.jet P j t) • b := by
    funext k
    simp [row, mul_sub, ←mul_assoc, mul_right_comm]
  rw [e]
  exact M.sub_mem_iff_left (M.smul_mem _ hb)


lemma divide_family [JetDivision] {L : Line (E.X A)} (s : κ → (E.X A).Fn)
    (h : ∃ t ∈ L.sects, IsUnit (E.jet P 0 t)) (hs : ∀ k, s k ∈ L.sects)
    (h0 : row a P s 0 ∈ M) :
    ∃ s' : κ → (E.X A).Fn, (∀ k, s' k ∈ (L-E.thetaAt P).sects) ∧
      ∀ (Q : E.Proj A) j, row a Q (fun k => E.zAt P * s' k) j ∈ M ↔ row a Q s j ∈ M := by
  obtain ⟨t,ht,u,hu⟩ := h
  let b := (↑u⁻¹ : A) • row a P s 0
  have aux (k) : ∃ r ∈ (L-E.thetaAt P).sects, s k - b k • t = E.zAt P * r := by
    have hm : s k - b k • t ∈ L.sects :=
      L.sects.sub_mem (hs k) ((L.sects.restrictScalars A).smul_mem _ ht)
    refine JetDivision.divide P hm ?_
    rw [←van_one_iff_eval P hm, van_one, map_sub, map_smul, ←hu]
    simp [b, row, mul_right_comm]
  choose s' hs' es' using aux
  exact ⟨s', hs', fun Q j => by
    simp_rw [←es']
    exact sub_mem_iff _ _ _ _ _ _ (M.smul_mem _ h0) j⟩

lemma xy (T : E.Proj A) :
    ∃ x ∈ (2 • E.thetaAt T).sects, ∃ y ∈ (3 • E.thetaAt T).sects,
      ∀ P : E.Proj A, ¬ IsUnit (P-T).z →
      IsUnit (E.jet P 0 x) ∧ IsUnit (E.jet P 0 y) := by
  have hx : (E.minusProj T).comap (E.sx A) ∈ (2 • E.thetaAt T).sects := by
    rw [thetaAt, ←Line.pull_nsmul]
    exact Line.comap_mem _ _ (E.sx_mem A)
  have hy : (E.minusProj T).comap (E.sy A) ∈ (3 • E.thetaAt T).sects := by
    rw [thetaAt, ←Line.pull_nsmul]
    exact Line.comap_mem _ _ (E.sy_mem A)
  refine ⟨_,hx,_,hy,fun P h => ?_⟩
  rw [(associated_jet_zero P hx).isUnit_iff, (associated_jet_zero P hy).isUnit_iff]
  change IsUnit ((E.minusProj T (R := LR.self A) P).x) ∧
    IsUnit ((E.minusProj T (R := LR.self A) P).y)
  rw [minusProj_apply]
  change IsUnit (P - T.map (RingHom.id A)).x ∧ IsUnit (P - T.map (RingHom.id A)).y
  rw [Proj.map_id, ((P-T).near h).2]
  exact ⟨((P-T).near h).1, ((P-T).near h).1⟩

end Interp


open Interp in
public theorem interp_jets [JetDivision] {ι : Type*} [Fintype ι]
    (P : ι → E.Proj A) (Q : E.Proj A)
    (ha : ¬ IsUnit a)
    (hP : ∀ i j, i ≠ j → Associated (P i - P j).z a)
    (hQ : ∀ i, Associated (Q-P i).z a)
    (m : ℕ) (l : ι → ℕ) (hm : ∑ i, l i = m)
    (L : Line (E.X A))
    (hL : ∀ i, ∃ t ∈ L.sects, IsUnit (E.jet (P i) 0 t))
    (s : κ → (E.X A).Fn) (hs : ∀ k, s k ∈ L.sects)
    (hM : ∀ v : κ → A, (a ^ m) • v ∈ M)
    (h : ∀ i j, j < l i → (fun k => a^j * E.jet (P i) j (s k)) ∈ M) :
    ∀ j, (fun k => a^j * E.jet Q j (s k)) ∈ M := by
  classical
  change ∀ j, row a Q s j ∈ M
  induction m generalizing l L s M with
  | zero =>
    intro j
    simpa using hM (row a Q s j)
  | succ m ih =>
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hm ▸ Nat.succ_ne_zero m :
      ∑ i, l i ≠ 0)
    let l' (i : ι) := if i = w then l i - 1 else l i
    have hh (i) : l i = l' i + (if i = w then 1 else 0) := by
      unfold l'; split <;> subst_vars <;> omega
    have hm' : ∑ i, l' i = m := by simpa [hh, Finset.sum_add_distrib] using hm
    let T := P w
    have hne (i) : ¬ IsUnit (P i - T).z := by
      by_cases h : i = w
      · simp [h, T]
      · exact mt (hP i w h).isUnit_iff.mp ha
    let M' := M.comap (a • LinearMap.id)
    have hM' (v : κ → A) : (a^m) • v ∈ M' := by
      change a • (a^m) • v ∈ M
      rw [← mul_smul, ←pow_succ']
      exact hM v
    obtain ⟨s',hs',e⟩ := divide_family M a T s (hL w) hs (h w 0 (by omega))
    have hp' (i : ι) : ∀ j < l' i, row a (P i) s' j ∈ M' := by
      change ∀ j < l' i, a • row a (P i) s' j ∈ M
      by_cases hi : i = w
      · subst i
        intro j hj
        rw [z_self]
        exact (e _ _).mpr (h w _ (by rwa [hh w, ite_eq_left rfl, Nat.succ_lt_succ_iff]))
      · apply (mul_iff _ _ _ _ _ (dvd_refl a) (z_assoc a _ T (hP i w hi)) _).mp
        intro j hj
        exact (e _ _).mpr (h i _ (by rwa [hh i, ite_eq_right hi, add_zero]))
    obtain ⟨x,hx,y,hy,hxy⟩ := xy T
    let L' := L + 2 • E.thetaAt T
    have hL' (i) : ∃ t ∈ L'.sects, IsUnit (E.jet (P i) 0 t) := by
      obtain ⟨t,ht,hu⟩ := hL i
      refine ⟨_,Line.mul_mem ht hx,?_⟩
      rw [van_zero_order.jet_mul_left]
      exact hu.mul (hxy _ (hne i)).1
    have hy' (k) : y * s' k ∈ L'.sects := by
      rw [show L' = 3 • E.thetaAt T + (L-E.thetaAt T) from by unfold L'; abel]
      exact Line.mul_mem hy (hs' k)
    have hi := ih M' l' hm' L' hL' (fun k => y * s' k) hy' hM' (fun i =>
      (unit_iff M' a _ y s' (hxy _ (hne i)).2 _).mpr (hp' i))
    intro j
    have uy := (hxy Q (mt (hQ w).isUnit_iff.mp ha)).2
    apply (e Q j).mp
    exact (mul_iff M a Q _ s' (dvd_refl a) (z_assoc a Q T (hQ w)) (j+1)).mpr
      ((unit_iff M' a Q y s' uy (j+1)).mp (fun k _ => hi k)) j (by omega)

end OAI.NumberTheory.BSD.RADCOM.Curve
