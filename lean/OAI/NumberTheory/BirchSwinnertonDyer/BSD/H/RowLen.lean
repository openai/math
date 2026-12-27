module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.WittFormat

/-!
# Colength formulas for rows and digit groups
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open Ink Font

variable {p : Nat.Primes}

namespace DRow

variable {D : Type*} [AddCommGroup D]
  (r : DRow p D) {a b : ℝ}

lemma target_thin (b : ℝ) : Thin (r.target b) := by
  rw [← thin_comap_surj (Submodule.mkQ_surjective r.holes), comap_target]
  exact thin_panel _ _ _

@[simp] lemma ker_thin (b : ℝ) : Thin (r.ker b) :=
  (r.target_thin b).comap r.clip

lemma len_ker_ker_le (a b : ℝ) :
    len (r.ker a) (r.ker b) ≤ r.k * (b⁺ - a⁺)⁺ := by
  apply le_trans (len_comap_le r.clip (r.target a) (r.target_thin b))
  rw [← len_comap_surj (Submodule.mkQ_surjective r.holes),
    comap_target, comap_target, len_panel_panel]

lemma len_ker_le (b : ℝ) : len ⊤ (r.ker b) ≤ r.k * b⁺ := by
  simpa using r.len_ker_ker_le 0 b

lemma len_ker_ker_le' (a b : ℝ) :
    len (r.ker a) (r.ker b) ≤ r.k * (b-a)⁺ := by
  apply le_trans (r.len_ker_ker_le a b)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp only [posPart_def]
  grind

lemma pow_mem (x : Bits p D) : (p : Ink p)^r.k • x ∈ r.ker b :=
  ((r.fits_lift x).smul _).mem_ker.mpr (Depth.of_pow_dvd (dvd_mul_right ..))

lemma le_ker_sub_len (U : Submodule (Ink p) (Bits p D)) (b : ℝ) :
    U ≤ r.ker (b - len U (r.ker b)) := by
  intro x hx
  rw [mem_ker]
  apply Depth.of_forall_lt
  intro a ha
  rw [lt_sub_comm] at ha
  have hn := (len_nonneg ..).trans ha.le
  rw [← mem_ker, ← r.shift hn, sub_add_cancel]
  exact shade_mem_of_col_lt (((r.ker_thin b).lt_ofReal U).mpr ha) hx (r.pow_mem x)

lemma ker_of_len_zero {U : Submodule (Ink p) (Bits p D)}
    (h : len U (r.ker b) = 0) : U ≤ r.ker b := by
  simpa [h] using r.le_ker_sub_len U b

lemma len_cast (p : Nat.Primes) (k : ℕ) (b : ℝ) :
    len ⊤ ((cast p k).ker b) = k * b⁺ := by
  rw [← len_top_comap_surj (Bits.cycle_surjective _ _), comap_cast_ker_cycle, len_panel]

end DRow

namespace Bits

variable {D : Type} [AddCommGroup D] [Finite D]
  (h : Dies p D) {a b : ℝ} {U V : Submodule (Ink p) (Bits p D)}

include h

lemma thin_slide (b : ℝ) :
    Thin (slide b (⊤ : Submodule (Ink p) (Bits p D))) := by
  rw [← (format h).iInf_ker]
  exact Thin.iInf fun _ => DRow.ker_thin _ _

lemma len_slide_top (b : ℝ) :
    len ⊤ (slide b (⊤ : Submodule (Ink p) (Bits p D))) =
      Real.log (Nat.card D) / Real.log p * b⁺ := by
  let F := format h
  let V (i : F.ι) := (DRow.cast p (F.k i)).ker b
  have hv (i) : Thin (V i) := DRow.ker_thin _ _
  have he : slide b ⊤ =
      (Submodule.pi Set.univ V).comap (F.split : Bits p D →ₗ[Ink p] _) := by
    ext
    rw [← F.iInf_ker, Submodule.mem_iInf, Submodule.mem_comap]
    simp [F.mem_ker, Submodule.mem_pi, V, DRow.cast_ker]
  rw [he, len_top_comap_equiv, len_top_pi hv]
  simp only [V, DRow.len_cast, ← Finset.sum_mul, F.sum_k]

lemma thin_slide_iff : Thin (slide b V) ↔ Thin V := by
  rw [Thin, col_top_slide (regular h _), ENNReal.add_ne_top]
  exact and_iff_right (thin_slide h b)

lemma len_top_slide (hv : Thin V) (b : ℝ) :
    len ⊤ (slide b V) = Real.log (Nat.card D) / Real.log p * b⁺ + len ⊤ V := by
  rw [← len_slide_top h]
  unfold len
  rw [col_top_slide (regular h _), ENNReal.toReal_add (thin_slide h b) hv]

lemma len_slide_slide (hv : Thin V) (a b : ℝ) :
    len (slide a V) (slide b V) =
      Real.log (Nat.card D) / Real.log p * (b⁺ - a⁺)⁺ := by
  rcases le_total a b with hab|hab
  · have he := len_top_add ((thin_slide_iff h).mpr hv) (slide_anti hab V)
    rw [len_top_slide h hv, len_top_slide h hv] at he
    rw [posPart_of_nonneg (sub_nonneg.mpr (posPart_mono hab)), mul_sub]
    linarith
  · rw [posPart_of_nonpos (sub_nonpos.mpr (posPart_mono hab)), mul_zero]
    exact len_zero (slide_anti hab V)

end Bits


namespace Font

variable {A : Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]

namespace Elim

variable {L : Type} [Fintype L] {x : L → Font p A}

/-- A tuple is in the span over Font of an Ink-submodule. -/
def Generates (x : L → Font p A) (U : Submodule (Ink p) (L → Ink p)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (v : J → L → Ink p) (y : J → Font p A),
    (∀ l, x l = ∑ j, v j l • y j) ∧ ∀ j, v j ∈ U

lemma generates_top (x : L → Font p A) : Generates x ⊤ := by
  classical
  exact ⟨L, inferInstance, fun i l => if i = l then 1 else 0, x,
    fun l => by simp, fun _ => trivial⟩

def dot (r : L → Ink p) : (L → Ink p) →ₗ[Ink p] Ink p where
  toFun u := ∑ l, r l * u l
  map_add' _ _ := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c u := by simp [mul_left_comm _ c,Finset.mul_sum]

lemma dot_eq {J : Type} [Fintype J] {v : J → L → Ink p} {y : J → Font p A}
    (h : ∀ l, x l = ∑ j, v j l • y j) (r : L → Ink p) :
    ∑ l, r l • x l = ∑ j, dot r (v j) • y j := by
  simp only [h, dot, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

def solution (r : L → Ink p) (k : ℕ) : Submodule (Ink p) (L → Ink p) :=
  Submodule.comap (dot r) (Ideal.span {(p : Ink p)^k})

lemma mem {r : L → Ink p} {k : ℕ} {v : L → Ink p} :
    v ∈ solution r k ↔ (p : Ink p)^k ∣ dot r v :=
  Ideal.mem_span_singleton

lemma Generates.impose {U} (h : Generates x U)
    (r : L → Ink p) (k : ℕ) (hx : (p : Font p A)^k ∣ ∑ l, r l • x l) :
    Generates x (U ⊓ solution r k) := by
  induction k with
  | zero => simpa [solution]
  | succ k ih =>
    obtain ⟨J,_,v,y,hxy,hv⟩ := ih (dvd_trans (pow_dvd_pow _ k.le_succ) hx)
    choose a ha using fun j => mem.mp (hv j).2
    by_cases hh : ∀ j, lead (a j) = 0
    · refine ⟨J, inferInstance, v, y, hxy, fun j => ⟨(hv j).1,mem.mpr ?_⟩⟩
      rw [ha,pow_succ]
      exact mul_dvd_mul dvd_rfl ((lead_zero _).mp (hh j))
    push Not at hh
    obtain ⟨j,hj⟩ := hh
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => ‖lead (a j)‖) ⟨j,Finset.mem_univ _⟩
    have hn : 0 < ‖lead (a i)‖ := (norm_pos_iff.mpr hj).trans_le (hi _ (Finset.mem_univ _))
    have hb (j : J) : ∃ b, lead (a j) = lead (a i) * lead b := by
      obtain ⟨b,hb⟩ := (Tilt.dvd_iff ..).mpr (hi j (Finset.mem_univ _))
      obtain ⟨b,rfl⟩ := lead_surjective b
      exact ⟨b,hb⟩
    choose b hb using hb
    have hz : (p : Font p A) ∣ ∑ j, b j • y j := by
      have hz' : (p : Font p A) ∣ ∑ j, a j • y j := by
        obtain ⟨z,hz⟩ := hx
        rw [dot_eq hxy, pow_succ, mul_assoc] at hz
        simp only [ha, mul_smul, ← Finset.smul_sum] at hz
        rw [Algebra.smul_def, map_pow, map_natCast] at hz
        exact ⟨z,(p_regular.pow k).1 hz⟩
      rw [← lead_zero, ← norm_eq_zero]
      apply (mul_eq_zero.mp (show ‖lead (a i)‖ * _ = 0 from ?_)).resolve_left hn.ne'
      rw [← Tilt.norm_smul_tilt, norm_eq_zero, ← (lead_zero _).mpr hz']
      rw [map_sum, Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lead_smul, lead_smul, ← mul_smul, ← hb]
    obtain ⟨z,hz⟩ := hz
    refine ⟨Option J, inferInstance,
      fun o => o.elim ((p : Ink p) • v i) fun j => v j - b j • v i,
      fun o => o.elim z y, ?_, ?_⟩
    · intro l
      rw [hxy, Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_comm _ (v i l)]
      simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hz]
      rw [show (p : Ink p) • z = (p : Font p A)*z by rw [Algebra.smul_def,map_natCast]]
      abel
    · rintro (_|j)
      · refine ⟨U.smul_mem _ (hv i).1, mem.mpr ?_⟩
        beta_reduce
        rw [Option.elim_none, map_smul, smul_eq_mul, ha, ← mul_assoc, ← pow_succ']
        exact dvd_mul_right ..
      · refine ⟨U.sub_mem (hv j).1 (U.smul_mem _ (hv i).1), mem.mpr ?_⟩
        beta_reduce
        rw [Option.elim_some, map_sub, map_smul, smul_eq_mul, ha, ha, mul_left_comm (b j),
          ← mul_sub, pow_succ]
        apply mul_dvd_mul dvd_rfl
        rw [← lead_zero, map_sub, map_mul, hb j, mul_comm, sub_self]

lemma generates_iInf {I : Type} [Finite I] (r : I → L → Ink p) (k : I → ℕ)
    (hx : ∀ i, (p : Font p A)^k i ∣ ∑ l, r i l • x l) :
    Generates x (⨅ i, solution (r i) (k i)) := by
  cases nonempty_fintype I
  suffices ∀ s : Finset I, Generates x (⨅ i ∈ s, solution (r i) (k i)) by
    simpa using this Finset.univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using generates_top x
  | insert i s _ ih =>
    rw [Finset.iInf_insert, inf_comm]
    exact ih.impose _ _ (hx i)
end Elim

lemma depth_generate {I L : Type} [Finite I] [Fintype L]
    (r : I → L → Ink p) (k : I → ℕ) (b : I → ℝ) (x : L → Font p A)
    (hx : ∀ i, Depth (k i) (b i) (∑ l, r i l • x l)) :
    ∃ (J : Type) (_ : Fintype J) (v : J → L → Ink p) (y : J → Font p A),
      (∀ l, x l = ∑ j, v j l • y j) ∧
      (∀ j i, Depth (k i) (b i) (∑ l, r i l * v j l)) := by
  classical
  cases nonempty_fintype I
  choose w hw using fun i => Depth.iff_exists.mp (hx i)
  let s (i : I) : L ⊕ I → Ink p :=
    Sum.elim (r i) (fun t => if i = t then -shade p (b i) else 0)
  have h (i) : (p : Font p A)^k i ∣ ∑ l, s i l • Sum.elim x w l := by
    simpa [s,Fintype.sum_sum_type,sub_eq_add_neg] using hw i
  obtain ⟨J,_,v,y,hvy,hv⟩ := Elim.generates_iInf _ _ h
  refine ⟨J, inferInstance, fun j l => v j (.inl l), y, fun l => hvy (.inl l), ?_⟩
  intro j i
  have h' := Elim.mem.mp ((Submodule.mem_iInf _).mp (hv j) i)
  apply Depth.iff_exists.mpr
  refine ⟨v j (.inr i), ?_⟩
  simpa [Elim.dot,s,Fintype.sum_sum_type, sub_eq_add_neg] using h'

lemma depth_imp {I L : Type} [Finite I] [Fintype L]
    (r : I → L → Ink p) (k : I → ℕ) (b : I → ℝ) {s : L → Ink p} {m : ℕ} {c : ℝ}
    (h : ∀ v : L → Ink p, (∀ i, Depth (k i) (b i) (∑ l, r i l * v l)) →
      Depth m c (∑ l, s l * v l))
    (x : L → Font p A) (hx : ∀ i, Depth (k i) (b i) (∑ l, r i l • x l)) :
    Depth m c (∑ l, s l • x l) := by
  obtain ⟨J,_,v,y,hxy,hv⟩ := depth_generate _ _ _ _ hx
  rw [Elim.dot_eq hxy]
  apply Depth.sum
  intro j _
  rw [Algebra.smul_def]
  exact (Depth.algebraMap_iff.mpr (h _ (hv j))).mul_right _

end Font

namespace DRow

variable {I L : Type} [Finite I] [Fintype L]
  {D : Type} [AddCommGroup D] {A : Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
  (r : I → DRow p D) (b : I → ℝ)

lemma mem_ker_sum (s : DRow p D) (c : ℝ) (d : L → D) (v : L → Ink p) :
    (∑ l, v l • Bits.inc p (d l)) ∈ s.ker c ↔ Depth s.k c (∑ l, s.read (d l) * v l) := by
  apply Fits.mem_ker
  apply Fits.sum
  intro l _
  rw [mul_comm]; exact (s.fits_inc _).smul _

lemma transfer {s : DRow p D} {c : ℝ}
    (h : ⨅ i, (r i).ker (b i) ≤ s.ker c) (d : L → D)
    (x : L → Font p A) (hx : ∀ i, Depth (r i).k (b i) (∑ l, (r i).read (d l) • x l)) :
    Depth s.k c (∑ l, s.read (d l) • x l) :=
  Font.depth_imp _ _ _ (fun v hv => (mem_ker_sum s c d v).mp (h ((Submodule.mem_iInf _).mpr
    fun i => (mem_ker_sum ..).mpr (hv i)))) x hx

omit [Finite I] in
/-- A robust form of model implication, paying at most δ in precision
when relaxing all thresholds by δ. -/
lemma lower {s : DRow p D} {c : ℝ}
    (h : ⨅ i, (r i).ker (b i) ≤ s.ker c) {δ : ℝ} (hδ : 0 ≤ δ) :
    ⨅ i, (r i).ker (b i-δ) ≤ s.ker (c-δ) := by
  intro x hx
  rw [← s.shift hδ, add_sub_cancel]
  apply h
  apply (Submodule.mem_iInf _).mpr
  intro i
  simpa using ((r i).shift hδ).mpr ((Submodule.mem_iInf _).mp hx i)

end DRow
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
