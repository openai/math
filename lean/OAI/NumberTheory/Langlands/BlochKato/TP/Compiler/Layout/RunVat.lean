module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Vat

/-!
# Producing Vat
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Layout
open MPoly Binomial MvPolynomial
noncomputable section

variable {n : ℕ}

def trim (n : ℕ) : Film →ₐ[K] Poly (Fin n) :=
  killCompl Fin.val_injective

lemma trim_integral {f : Film} (hf : Integral f) : Integral (trim n f) := by
  intro i
  rw [trim, coeff_killCompl]
  exact hf _

lemma trim_width (f : Film) (j : Fin n) :
    width (trim n f) j ≤ width f j := by
  rw [width,width,Nat.cast_le,degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, trim, coeff_killCompl] at hm
  simpa only [Finsupp.mapDomain_apply_of_injective Fin.val_injective] using
    degreeOf_le_iff.mp (le_refl (degreeOf j.val f)) _ (mem_support_iff.mpr hm)

lemma trim_h (n : ℕ) (f : Film) : h (trim n f) ≤ h f := by
  rw [← Real.exp_le_exp, exp_h, exp_h]
  apply maxMass_le (one_le_maxMass _)
  intro σ
  apply le_trans _ (mass_le f σ)
  simp only [mass, trim, coeff_killCompl]
  let e : (Fin n →₀ ℕ) ↪ (ℕ →₀ ℕ) :=
    ⟨_, Finsupp.mapDomain_injective Fin.val_injective⟩
  have h : (trim n f).support.map e ⊆ f.support := by
    intro i hi
    obtain ⟨m,hm,rfl⟩ := Finset.mem_map.mp hi
    rw [mem_support_iff, trim, coeff_killCompl] at hm
    exact mem_support_iff.mpr hm
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => norm_nonneg _))
  rw [Finset.sum_map]
  exact le_rfl

lemma trim_X (j : Fin n) : trim n (X j.val) = X j := by
  rw [← rename_X Fin.val j, trim, killCompl_rename_app]

lemma trim_X' (j : ℕ) (hj : ¬j < n) : trim n (X j) = 0 := by
  simpa [trim,killCompl] using hj

lemma envelope_zero {ι μ : Type} (read : ι → Axis μ) :
    envelope read 0 0 = 0 := by
  funext i
  simp only [envelope]
  cases read i <;> rfl

variable {ι R T σ : Type} [CommRing R] [Nonempty ι]
    {p : Layout ι T σ n} {B : T → Box ι} {E : Set (Spec.Word T)}
    {N : ℕ} {D : ℝ} {r : Reactor ι R N} {s : T → Stencil ι R}

public theorem vat (r : Reactor ι R N)
    (hp : p.Valid B) (hs : p.Stage r.shift s B E N D) (k : σ) :
    ∃ v : Vat r D (wide (p.read k)),
      (∀ c : K, IsIntegral ℤ c → c ≠ 0 → ∀ a : ℚ, 0 ≤ a →
        r.Twin (v.write (C c) a) (s ((p.contact k).scalar c a)).total) ∧
      (∀ j : Fin n, ∀ a : ℚ, 0 ≤ a →
        r.Twin (v.write (X j.val) a) (s ((p.contact k).marker j a)).total) := by
  obtain ⟨ink, hr, ho, hanc⟩ := hs.ink k
  have twin {x y} (h : ink.Twin x y) : r.Twin x y := by
    obtain ⟨a,b,ha,hb,he,h⟩ := h
    refine ⟨a,b,?_,?_,he,h⟩
    · simpa only [envelope_zero] using ho _ _ _ ha
    · simpa only [envelope_zero] using ho _ _ _ hb
  let write (f : Film) := ink.write (trim n f)
  have scalar (c : K) (hc : IsIntegral ℤ c) (hn : c ≠ 0) (a : ℚ) (ha : 0 ≤ a) :
      r.Twin (write (C c) a) (s ((p.contact k).scalar c a)).total := by
    unfold write; rw [trim, killCompl_C]
    exact twin (hanc.scalar c hc hn a ha)
  have marker (j : Fin n) (a : ℚ) (ha : 0 ≤ a) :
      r.Twin (write (X j.val) a) (s ((p.contact k).marker j a)).total := by
    unfold write; rw [trim_X]
    exact twin (hanc.marker j a ha)
  refine ⟨⟨write, ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, scalar, marker⟩
  · exact fun _ hf => hr.write_at_zero _ (trim_integral hf)
  · intro a ha; unfold write; rw [map_zero]; exact hr.write_zero _ ha
  · intro a ha; unfold write; rw [map_one]; exact twin (hr.write_one _ ha)
  · intro f g hf hg a ha
    unfold write; rw [map_mul]
    exact twin (hr.write_mul _ _ (trim_integral hf) (trim_integral hg) _ ha)
  · exact fun _ hf a b ha hb => twin (hr.write_both _ (trim_integral hf) a b ha hb)
  · intro f hf a ha
    apply r.laws.mono (ho _ _ _ (hr.limit _ (trim_integral hf) _ ha))
    rw [env_wide]
    have ha' : 0 ≤ (a:ℝ) := Rat.cast_nonneg.mpr ha
    exact envelope_mono _ (mul_le_mul_of_nonneg_left (trim_h ..) ha')
      (fun j => mul_le_mul_of_nonneg_left (trim_width f j) ha')
  · intro c hc a ha
    by_cases hn : c = 0
    · unfold write; rw [hn, map_zero, map_zero, hr.write_zero _ ha]
      exact Reactor.Particle.zero ..
    obtain ⟨hd,hb⟩ := hp.scalar k c hc hn a ha.le
    apply (scalar c hc hn a ha.le).particle
    refine ⟨_,rfl,hs.scalar k c hc hn a ha.le,
      (hs.fits _ hd).mono hs.laws le_rfl (hb.trans ?_)⟩
    rw [env_wide]
    simp [rawCost,width_C,smul_eq_mul]
    exact le_rfl
  · intro j a ha
    by_cases hj : j < n
    · let i : Fin n := ⟨j,hj⟩
      obtain ⟨hd,hb⟩ := hp.marker k i a ha.le
      apply (marker i a ha.le).particle
      refine ⟨_,rfl,hs.marker k i a ha.le,
        (hs.fits _ hd).mono hs.laws le_rfl (hb.trans ?_)⟩
      rw [env_wide]
      apply envelope_mono
      · simp [rawCost,h_X]
      · intro l
        change (if l = i then (a:ℝ) else 0) ≤ (a:ℝ) * width (X i.val) l.val
        rw [width_X]
        by_cases hl : l = i
        · simp [hl]
        · simp [hl, Fin.val_injective.ne hl]
    · unfold write; rw [trim_X' j hj, hr.write_zero _ ha]
      exact Reactor.Particle.zero ..
  · intro f g hf hg a ha d hd
    obtain ⟨t,ht,eq⟩ := hr.split _ _ (trim_integral hf) (trim_integral hg) _ ha _ hd
    refine ⟨t, fun i => r.laws.mono (ho _ _ _ (ht i)) ?_, by unfold write; rw [map_add]; exact eq⟩
    rw [env_wide]
    have ha' : 0 ≤ (a:ℝ) := Rat.cast_nonneg.mpr ha.le
    have hg' : 0 ≤ (gap d : ℝ) := Rat.cast_nonneg.mpr (gap_pos _).le
    apply envelope_mono
    · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (max_le_max (trim_h n f) (trim_h n g)) hg')) ha'
    · exact fun j => mul_le_mul_of_nonneg_left
        (max_le_max (trim_width f j) (trim_width g j)) (mul_nonneg ha' hg')

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Layout
