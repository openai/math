module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskExpand

/-!
# Flatness defects of wild Kummer classes

Local disk Kummer classes admit a defect filtration: Flat d means represented by
a series 1+O(t^d) with coefficients integral (we additionally require the representative fixed
over a given local Galois subgroup). The t^d coefficient a is the defect, additive,
well-defined mod p. It vanishes mod p iff one can make d advance while retaining
the rationality condition.

We state the lemmas with a as an exact coefficient; no quotient ring needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace GK
open Geo Common
open Disk

variable {p : Nat.Primes} {d : ℕ} {u v : Disk p}

/-- Integral series of the form 1 + O(X^d). -/
structure Gap (d : ℕ) (u : Disk p) : Prop where
  norm : ‖u‖ ≤ 1
  coeff_zero : coeff 0 u = 1
  vanish : ∀ i, 0 < i → i < d → coeff i u = 0

namespace Gap

lemma one : Gap d (1 : Disk p) :=
  ⟨norm_one.le, by simp [coeff_one], fun _ hi _ => by simp [coeff_one, hi.ne']⟩

private lemma c0 (u v : Disk p) :
    coeff 0 (u * v) = coeff 0 u * coeff 0 v := by simp [coeff_mul]

lemma mono (hu : Gap d u) {i : ℕ} (hi : i ≤ d) : Gap i u :=
  { hu with vanish j j0 ji := hu.vanish j j0 (ji.trans_le hi) }

lemma step (hu : Gap d u) (e : coeff d u = 0) : Gap (d+1) u :=
  { hu with
    vanish j j0 ji := (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ji)).elim
      (hu.vanish j j0) (fun h => h ▸ e) }

lemma lead (hu : Gap d u) (hd : 0 < d) (hv : coeff 0 v = 1) :
    coeff d (u * v) = coeff d u + coeff d v := by
  rw [coeff_mul]
  symm
  calc
    _ = ∑ ij ∈ {(d,0), (0,d)}, coeff ij.1 u * coeff ij.2 v := by
      simp [hd.ne', hv, hu.coeff_zero]
    _ = _ := by
      apply Finset.sum_subset (by simp [Finset.insert_subset_iff])
      rintro ⟨i,j⟩ h hn
      simp only [Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hn
      have : i+j=d := by simpa using h
      dsimp
      rw [hu.vanish i (by omega) (by omega), zero_mul]

lemma mul (hu : Gap d u) (hv : Gap d v) : Gap d (u * v) := by
  constructor
  · rw [norm_mul]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) hu.norm) hv.norm
  · rw [c0, hu.coeff_zero, hv.coeff_zero, one_mul]
  intro i i0 id
  rw [(hu.mono id.le).lead i0 hv.coeff_zero, hu.vanish i i0 id, hv.vanish i i0 id, add_zero]

lemma pow (hu : Gap d u) (n : ℕ) : Gap d (u^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hu

lemma lead_pow (hu : Gap d u) (hd : 0 < d) (n : ℕ) :
    coeff d (u^n) = n * coeff d u := by
  induction n with
  | zero => simp [coeff_one, hd.ne']
  | succ n ih => rw [pow_succ, (hu.pow _).lead hd hu.coeff_zero, ih]; push_cast; ring

lemma inverse (hu : Gap d u) : ∃ v, Gap d v ∧ u*v = 1 := by
  obtain ⟨w, rfl⟩ := DiskPos.range.mpr hu.norm
  have hw : DiskPos.coeff 0 w = 1 := Subtype.ext <| by
    rw [← DiskPos.coeff_toDisk, hu.coeff_zero]; rfl
  have huW : IsUnit w :=
    DiskPos.center_ne.mp (by rw [DiskPos.center_eq, hw, map_one]; exact one_ne_zero)
  obtain ⟨v, e⟩ := huW.exists_right_inv
  have h : algebraMap _ (Disk p) w * algebraMap _ _ v = 1 := by rw [← map_mul, e, map_one]
  have v0 : coeff 0 (algebraMap _ (Disk p) v) = 1 := by
    simpa only [c0, hu.coeff_zero, one_mul, coeff_one, ↓reduceIte] using congrArg (coeff 0) h
  refine ⟨_, ⟨v.norm_le_one, v0, fun i i0 hi => ?_⟩, h⟩
  simpa only [(hu.mono hi.le).lead i0 v0, hu.vanish i i0 hi, zero_add, coeff_one, _root_.ite_eq_right i0.ne']
    using congrArg (coeff i) h

private lemma of_pow_zero (hu : Gap d (u^p.val)) (h : coeff 0 u = 1)
    (hn : ‖u‖ ≤ 1) : Gap d u := by
  induction d with
  | zero => exact ⟨hn, h, by omega⟩
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with hd | hd
    · exact ⟨hn, h, by intro i i0 hi; omega⟩
    have g := ih (hu.mono d.le_succ)
    apply g.step
    have := hu.vanish d hd d.lt_succ_self
    rwa [g.lead_pow hd, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.mpr p.property.ne_zero)] at this

lemma defect_of_pow (hu : Gap d (u^p.val)) (hd : 0 < d) :
    ‖coeff d (u^p.val)‖ ≤ ‖(p.val : Cp p)‖ := by
  have h (n : ℕ) : (coeff 0 u)^n = coeff 0 (u^n) := by
    induction n with
    | zero => simp [coeff_one]
    | succ n ih => rw [pow_succ, pow_succ, c0, ih]
  have he : (coeff 0 u)^p.val = 1 := (h _).trans hu.coeff_zero
  have h0 : coeff 0 u ≠ 0 := fun hc => by
    rw [hc, zero_pow p.property.ne_zero] at he
    exact zero_ne_one he
  let v := (coeff 0 u)⁻¹ • u
  have e : v ^ p.val = u ^ p.val := by
    simp [v, smul_pow, he]
  have g : Gap d v := by
    refine of_pow_zero (by rwa [e]) ?_ ?_
    · dsimp only [v]
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h0]
    apply (pow_le_one_iff_of_nonneg (norm_nonneg _) p.property.ne_zero).mp
    rw [← norm_pow, e]
    exact hu.norm
  rw [← e, g.lead_pow hd, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((norm_coeff_le _ _).trans g.norm)

end Gap

lemma exists_disk_root {n : ℕ} [IsIntegrallyClosed (Disk p)]
    (h : (0 : Kum n (DiskFrac p)).Rep (algebraMap _ _ u))
    (hn : 0 < n) : ∃ v, v^n = u := by
  obtain ⟨v, hv⟩ := h.zero_iff.mp rfl
  have : IsIntegral (Disk p) v := .of_pow hn (hv.symm ▸ isIntegral_algebraMap)
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  exact ⟨w, DiskFrac.injective ((map_pow _ _ _).trans hv)⟩

abbrev Wild (p : Nat.Primes) := Kum p.val (DiskFrac p)

variable {H : Subgroup (Gq p)} {x y : Wild p} {a b : Cp p}

/-- Exact representative of a defect. We use d positive. -/
def Defect (H : Subgroup (Gq p)) (d : ℕ) (x : Wild p) (a : Cp p) : Prop :=
  ∃ u : Disk p, Gap d u ∧ coeff d u = a ∧ x.Rep (algebraMap _ _ u) ∧ ∀ σ ∈ H, σ • u = u

def Flat (H : Subgroup (Gq p)) (d : ℕ) (x : Wild p) : Prop := ∃ a, Defect H d x a

namespace Defect

lemma flat (h : Defect H d x a) : Flat H d x := ⟨_,h⟩

lemma norm (h : Defect H d x a) : ‖a‖ ≤ 1 := by
  obtain ⟨u,hu,rfl,_⟩ := h
  exact (norm_coeff_le _ _).trans hu.norm

lemma fixed (h : Defect H d x a) {σ : Gq p} (hσ : σ ∈ H) : σ • a = a := by
  obtain ⟨u,_,rfl,_,fix⟩ := h
  rw [← coeff_gq, fix _ hσ]

lemma zero (hd : 0 < d) : Defect H d 0 0 :=
  ⟨1, .one, by simp [coeff_one, hd.ne'], by rw [map_one]; exact .zero, fun _ _ => smul_one _⟩

lemma add (h : Defect H d x a) (k : Defect H d y b) (hd : 0 < d) :
    Defect H d (x+y) (a+b) := by
  obtain ⟨u,hu,rfl,ru,fu⟩ := h
  obtain ⟨v,hv,rfl,rv,fv⟩ := k
  exact ⟨u*v, hu.mul hv, hu.lead hd hv.coeff_zero, by rw [map_mul]; exact ru.add rv,
    fun σ hσ => by rw [smul_mul', fu _ hσ, fv _ hσ]⟩

lemma neg (h : Defect H d x a) (hd : 0 < d) :
    Defect H d (-x) (-a) := by
  obtain ⟨u,hu,rfl,ru,fu⟩ := h
  obtain ⟨v,hv,e⟩ := hu.inverse
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · rw [eq_neg_iff_add_eq_zero, add_comm, ← hu.lead hd hv.coeff_zero, e, coeff_one, _root_.ite_eq_right hd.ne']
  · rw [← inv_eq_of_mul_eq_one_right
      (show algebraMap _ _ u * algebraMap _ _ v = 1 by rw [← map_mul, e, map_one])]
    exact ru.neg
  · intro σ hσ
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e)
    rw [← fu _ hσ, ← smul_mul', e, smul_one, fu _ hσ, e]

lemma sub (h : Defect H d x a) (k : Defect H d y b) (hd : 0 < d) :
    Defect H d (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add (k.neg hd) hd

lemma sum {ι : Type*} (s : Finset ι) (f : ι → Wild p) (g : ι → Cp p)
    (hd : 0 < d) (h : ∀ i ∈ s, Defect H d (f i) (g i)) :
    Defect H d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero hd
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hd

lemma small [IsIntegrallyClosed (Disk p)] (h : Defect H d 0 a) (hd : 0 < d) :
    ‖a‖ ≤ ‖(p.val : Cp p)‖ := by
  obtain ⟨u,hu,rfl,ru,_⟩ := h
  obtain ⟨v, rfl⟩ := exists_disk_root ru p.property.pos
  exact hu.defect_of_pow hd

lemma near [IsIntegrallyClosed (Disk p)]
    (h : Defect H d x a) (k : Defect H d x b) (hd : 0 < d) :
    ‖a-b‖ ≤ ‖(p.val : Cp p)‖ :=
  small (H := H) (by simpa using h.sub k hd) hd

private lemma adjust (hd : 0 < d) (hn : ‖a‖ ≤ ‖(p.val : Cp p)‖)
    (ha : ∀ σ ∈ H, σ • a = a) : Defect H d 0 a := by
  let b := a / p.val
  let u := 1 + algebraMap _ (Disk p) b * X ^ d
  have p0 : (p.val : Cp p) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have eq (i : ℕ) : coeff i u = coeff i (1 : Disk p) + if i = d then b else 0 := by
    dsimp [u]
    rw [map_add, ← Algebra.smul_def, map_smul, smul_eq_mul]
    simp only [← coeff_series, map_pow, series_X, PowerSeries.coeff_X_pow]
    split <;> simp
  have hu : Gap d u := by
    constructor
    · apply NA.add norm_one.le
      rw [norm_mul, norm_algebraMap', norm_pow, norm_X, one_pow, mul_one,
        norm_div, div_le_one (norm_pos_iff.mpr p0)]
      exact hn
    · simp [eq, hd.ne, coeff_one]
    · intro i hi hd
      simp [eq, hi.ne', hd.ne, coeff_one]
  refine ⟨u^p.val, hu.pow _, ?_, ?_, ?_⟩
  · rw [hu.lead_pow hd, eq, coeff_one, _root_.ite_eq_right hd.ne', _root_.ite_eq_left rfl, zero_add]
    exact mul_div_cancel₀ _ p0
  · rw [map_pow]
    obtain ⟨v, _, hv⟩ := hu.inverse
    have unit := (IsUnit.of_mul_eq_one _ hv).map (algebraMap _ (DiskFrac p))
    simpa [Kum.kill] using (Kum.rep_unit p.val unit.unit).pow p.val
  · intro σ hσ
    have hb : σ • b = b := by
      have : σ • (p.val : Cp p) = p.val := map_natCast (MulSemiringAction.toRingHom _ _ σ) _
      simp only [b, this, div_eq_mul_inv, smul_mul', ha _ hσ, smul_inv'']
    simp only [u, smul_pow', smul_add, smul_one, smul_mul', gq_algebraMap, hb, gq_X]

lemma step (h : Defect H d x a) (hd : 0 < d) (hn : ‖a‖ ≤ ‖(p.val : Cp p)‖) :
    Flat H (d+1) x := by
  have l : Defect H d x 0 := by
    simpa only [sub_zero, sub_self] using h.sub (adjust hd hn fun _ => h.fixed) hd
  obtain ⟨u,hu,e,r,f⟩ := l
  exact ⟨_,u,hu.step e,rfl,r,f⟩

end Defect

namespace Flat

lemma zero (hd : 0 < d) : Flat H d 0 := (Defect.zero hd).flat

lemma add (h : Flat H d x) (k : Flat H d y) (hd : 0 < d) :
    Flat H d (x+y) :=
  (h.choose_spec.add k.choose_spec hd).flat

lemma neg (h : Flat H d x) (hd : 0 < d) : Flat H d (-x) :=
  (h.choose_spec.neg hd).flat

lemma sub (h : Flat H d x) (k : Flat H d y) (hd : 0 < d) :
    Flat H d (x-y) :=
  (h.choose_spec.sub k.choose_spec hd).flat

lemma mono (h : Flat H d x) {m : ℕ} (hm : m ≤ d) : Flat H m x := by
  obtain ⟨_,u,g,_,r,f⟩ := h
  exact ⟨_,u,g.mono hm,rfl,r,f⟩

lemma defect_zero (h : Flat H (d+1) x) (hd : 0 < d) : Defect H d x 0 := by
  obtain ⟨_,u,g,_,r,f⟩ := h
  exact ⟨u,g.mono d.le_succ,g.vanish d hd d.lt_succ_self,r,f⟩

lemma nsmul (h : Flat H d x) (hd : 0 < d) (n : ℕ) : Flat H d (n • x) := by
  induction n with
  | zero => rw [zero_smul]; exact zero hd
  | succ n ih => rw [succ_nsmul]; exact ih.add h hd

end Flat

end GK
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
