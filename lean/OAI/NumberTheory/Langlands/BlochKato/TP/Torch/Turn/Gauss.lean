module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Weight

/-!
# Finite-place Gauss log
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial

variable {μ : Type} {f g : Poly μ} {x : PinPoint}

open Classical in
def cloud (f : Poly μ) : Pin :=
  if hf : f.support.Nonempty then f.support.sup' hf (fun e => Pin.log (f.coeff e)) else 0

lemma cloud_zero : cloud (0 : Poly μ) = 0 := by simp [cloud]

lemma coeff_cloud (f : Poly μ) (x : PinPoint) (e : μ →₀ ℕ) :
    x.abv (f.coeff e) ≤ Real.exp (cloud f x) := by
  by_cases he : e ∈ f.support
  · have h : Pin.log (f.coeff e) ≤ cloud f := by
      rw [cloud,dite_eq_left (show f.support.Nonempty from ⟨e,he⟩)]
      exact Finset.le_sup' (fun e => Pin.log (f.coeff e)) he
    have hv := h x
    rw [Pin.log_apply] at hv
    exact (Real.log_le_iff_le_exp (x.abv.pos (mem_support_iff.mp he))).mp hv
  · rw [notMem_support_iff.mp he,map_zero]
    exact (Real.exp_pos _).le

lemma peak_cloud (hf : f ≠ 0) (x : PinPoint) :
    ∃ e ∈ f.support, x.abv (f.coeff e) = Real.exp (cloud f x) := by
  have h := support_nonempty.mpr hf
  have he : cloud f x = f.support.sup' h (fun e => Real.log (x.abv (f.coeff e))) := by
    rw [cloud,dite_eq_left h]
    exact Finset.apply_sup'_eq_sup'_comp (f := fun e => Pin.log (f.coeff e))
      h (fun p : Pin => p x) (fun _ _ => rfl)
  obtain ⟨e,he',eq⟩ := Finset.exists_mem_eq_sup' h (fun i => Real.log (x.abv (f.coeff i)))
  exact ⟨e,he',by rw [he, eq, Real.exp_log (x.abv.pos (mem_support_iff.mp he'))]⟩

lemma cloud_le (hf : f ≠ 0) {c : ℝ} :
    cloud f x ≤ c ↔ ∀ e, x.abv (f.coeff e) ≤ Real.exp c := by
  obtain ⟨e,_,he⟩ := peak_cloud hf x
  rw [← Real.exp_le_exp]
  exact ⟨fun h _ => (coeff_cloud ..).trans h, fun h => he.ge.trans (h e)⟩

lemma cloud_integral (hx : x.rational ≠ noon) (hf : Integral f) :
    cloud f x ≤ 0 := by
  rcases eq_or_ne f 0 with rfl|hn
  · rw [cloud_zero]; exact le_rfl
  refine (cloud_le hn).mpr fun e => ?_
  rw [Real.exp_zero]
  exact finite_le_one hx (hf e)

lemma finite_sum_peak (hx : x.rational ≠ noon) {ι : Type*} {s : Finset ι}
    (u : ι → K) {i : ι} (hi : i ∈ s) (hp : 0 < x.abv (u i))
    (h : ∀ j ∈ s, j ≠ i → x.abv (u j) < x.abv (u i)) :
    x.abv (∑ j ∈ s, u j) = x.abv (u i) := by
  classical
  have lt : x.abv (∑ j ∈ s.erase i, u j) < x.abv (u i) := by
    rcases (s.erase i).eq_empty_or_nonempty with e|hn
    · simpa [e] using hp
    obtain ⟨j,hj,hm⟩ := (s.erase i).exists_max_image (fun k => x.abv (u k)) hn
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    exact (finite_sum_le hx _ u (x.abv.nonneg _) hm).trans_lt (h j hj hne)
  rw [← Finset.sum_erase_add _ _ hi,(finite_nonarch hx).add_eq_max_of_ne (by simp) lt.ne,
    max_eq_right lt.le]

open Classical in
def peaks (f : Poly μ) (x : PinPoint) : Finset (μ →₀ ℕ) :=
  f.support.filter fun e => x.abv (f.coeff e) = Real.exp (cloud f x)

lemma mem_peaks {e : μ →₀ ℕ} : e ∈ peaks f x ↔ x.abv (f.coeff e) = Real.exp (cloud f x) := by
  rw [peaks,Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  intro h
  refine mem_support_iff.mpr fun hz => ?_
  rw [hz,map_zero] at h
  exact (Real.exp_pos _).ne h

lemma peaks_nonempty (hf : f ≠ 0) (x : PinPoint) : (peaks f x).Nonempty := by
  obtain ⟨e,_,h⟩ := peak_cloud hf x
  exact ⟨e,mem_peaks.mpr h⟩

lemma cloud_mul (hx : x.rational ≠ noon) (hf : f ≠ 0) (hg : g ≠ 0) :
    cloud (f*g) x = cloud f x + cloud g x := by
  classical
  apply le_antisymm
  · refine (cloud_le (mul_ne_zero hf hg)).mpr fun e => ?_
    rw [coeff_mul]
    apply finite_sum_le hx _ _ (Real.exp_pos _).le
    intro ab _
    rw [map_mul,Real.exp_add]
    exact mul_le_mul (coeff_cloud ..) (coeff_cloud ..) (x.abv.nonneg _) (Real.exp_pos _).le
  obtain ⟨a,ha,b,hb,h⟩ := UniqueSums.uniqueAdd_of_nonempty (peaks_nonempty hf x) (peaks_nonempty hg x)
  rw [← Real.exp_le_exp]
  refine le_trans ?_ (coeff_cloud _ _ (a+b))
  rw [coeff_mul]
  have eq : x.abv (f.coeff a * g.coeff b) = Real.exp (cloud f x + cloud g x) := by
    rw [map_mul,mem_peaks.mp ha,mem_peaks.mp hb,Real.exp_add]
  rw [← eq]
  refine (finite_sum_peak hx (fun ij => f.coeff ij.1 * g.coeff ij.2) (i := (a,b)) (Finset.mem_antidiagonal.mpr rfl)
    (by simpa only [eq] using Real.exp_pos _) ?_).ge
  rintro ⟨i,j⟩ hij hn
  rw [eq,map_mul,Real.exp_add]
  rcases (coeff_cloud f x i).lt_or_eq with h'|h'
  · exact (mul_le_mul_of_nonneg_left (coeff_cloud ..) (x.abv.nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right h' (Real.exp_pos _))
  rw [h']
  refine mul_lt_mul_of_pos_left ((coeff_cloud ..).lt_of_ne fun he => ?_) (Real.exp_pos _)
  obtain ⟨rfl,rfl⟩ := h (mem_peaks.mpr h') (mem_peaks.mpr he) (Finset.mem_antidiagonal.mp hij)
  exact hn rfl

/-- A finite-level place cell. -/
structure Cell where
  F : LField
  v : Place F

namespace Cell

variable (z : Cell)

def region := {x : PinPoint | x.place z.F = z.v}
def face : PinPoint := Pin.over z.F z.v
def stud : Pin := Pin.stud z.F z.v

lemma face_mem : z.face ∈ z.region := Pin.place_over ..

lemma stud_mem (hx : x ∈ z.region) : z.stud x = 1 := by
  rw [stud,Pin.stud_apply,ite_eq_left (show x.place z.F = z.v from hx)]

lemma stud_not (hx : x ∉ z.region) : z.stud x = 0 := by
  rw [stud,Pin.stud_apply,ite_eq_right (show x.place z.F ≠ z.v from hx)]

lemma stud_pos : 0 < z.stud := by
  refine (Pin.stud_nonneg _ _).lt_of_ne ?_
  intro h
  have := z.stud_mem z.face_mem
  rw [show z.stud = 0 from h.symm] at this
  exact zero_ne_one this

lemma agree (hx : x ∈ z.region) {p : Pin} (hp : p.Through z.F) :
    p x = p z.face :=
  hp ((show _ = z.v from hx).trans (Pin.place_over ..).symm)

lemma rat (hx : x ∈ z.region) : x.rational = z.face.rational := by
  rw [← x.rational_place z.F,← z.face.rational_place z.F,
    show _ = z.v from hx,show z.face.place z.F = z.v from z.face_mem]

def peak (p : Pin) : ℝ := sSup (p '' z.region)

lemma realizes (p : Pin) : ∃ x ∈ z.region, p x = z.peak p :=
  Set.Nonempty.csSup_mem ⟨_,Set.mem_image_of_mem _ z.face_mem⟩
    (p.finite_range.subset (Set.image_subset_range _ z.region))

lemma le_peak (p : Pin) (hx : x ∈ z.region) : p x ≤ z.peak p :=
  le_csSup ((p.finite_range.subset (Set.image_subset_range _ _)).bddAbove)
    (Set.mem_image_of_mem _ hx)

lemma peak_le {p : Pin} {b : ℝ} (h : ∀ x ∈ z.region, p x ≤ b) :
    z.peak p ≤ b := by
  obtain ⟨x,hx,e⟩ := z.realizes p
  exact e.ge.trans (h _ hx)

lemma peak_eq (hx : x ∈ z.region) {p : Pin} (hp : p.Through z.F) :
    z.peak p = p x := by
  obtain ⟨y,hy,e⟩ := z.realizes p
  rw [← e,z.agree hx hp,z.agree hy hp]

lemma peak_shift {p q : Pin} {b : ℝ} (h : ∀ x ∈ z.region, p x = q x + b) :
    z.peak p = z.peak q + b := by
  refine le_antisymm (z.peak_le fun x hx => ?_) ?_
  · rw [h x hx]; exact add_le_add (z.le_peak _ hx) le_rfl
  · obtain ⟨x,hx,e⟩ := z.realizes q
    rw [← e,← h x hx]
    exact z.le_peak _ hx

end Cell

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
