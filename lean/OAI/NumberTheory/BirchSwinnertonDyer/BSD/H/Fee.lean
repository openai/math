module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.RowLen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Germ

/-!
# Row implication and fee rule for germ depths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

namespace Ink

open Font
open scoped ENNReal

variable {p : Nat.Primes}
  {M : Type*} [AddCommGroup M] [Module (Ink p) M]
  {N : Type*} [AddCommGroup N] [Module (Ink p) N]

/-- Any family in a finite length p-primary module can be generated
up to arbitrary ε by finitely many samples. -/
lemma sample {D : Type*} (x : D → M) {U : Submodule (Ink p) M} (hU : Thin U)
    {k : ℕ} (hp : ∀ d, (p : Ink p)^k • x d ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset D, ∀ d, ∃ c : S → Ink p,
      shade p ε • x d - ∑ i : S, c i • x i ∈ U := by
  classical
  let V (S : Finset D) := U ⊔ Submodule.span (Ink p) (Set.range (fun i : S => x i))
  obtain ⟨S,hS⟩ := exists_lt_of_ciInf_lt
    (lt_add_of_pos_right (⨅ S, len ⊤ (V S)) hε)
  refine ⟨S, fun d => ?_⟩
  let T := insert d S
  have hm : V S ≤ V T := sup_le_sup le_rfl (Submodule.span_mono (by
    rintro _ ⟨i,rfl⟩; exact ⟨⟨i,Finset.mem_insert_of_mem i.2⟩,rfl⟩))
  have hd : x d ∈ V T := Submodule.mem_sup_right
    (Submodule.subset_span ⟨⟨d, Finset.mem_insert_self ..⟩, rfl⟩)
  have hv : Thin (V S) := hU.sup _
  have ht : (⨅ S, len ⊤ (V S)) ≤ len ⊤ (V T) :=
    ciInf_le ⟨0, by rintro _ ⟨_,rfl⟩; exact len_nonneg ..⟩ T
  have hl : col (V T) (V S) < ENNReal.ofReal ε := by
    rw [hv.lt_ofReal]
    linarith [len_top_add hv hm]
  obtain ⟨u,hu,y,hy,e⟩ := Submodule.mem_sup.mp (shade_mem_of_col_lt hl hd
    (Submodule.mem_sup_left (hp d)))
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy
  exact ⟨c, by rw [← e, add_sub_cancel_right]; exact hu⟩
end Ink

open Ink Font

variable {p : Nat.Primes} {D : Type} [AddCommGroup D]

namespace Font.Depth

variable {A : Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]

omit [AddCommGroup D] in
lemma apply_family (f : (D → Ink p) →ₗ[Ink p] Font p A)
    {k : ℕ} {b : ℝ} {x : D → Ink p} (hx : ∀ d, Depth k b (x d)) : Depth k b (f x) := by
  choose y z h using fun d => iff_exists.mp (hx d)
  refine iff_exists.mpr ⟨f y, f z, ?_⟩
  have h' : x - shade p b • y = (p : Ink p)^k • z := funext h
  rw [← map_smul, ← map_sub, h', map_smul, Algebra.smul_def, map_pow, map_natCast]

end Font.Depth

namespace DRow

variable {A : Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]

private lemma sample_iff {S : Finset D} (c : S → D → Ink p) {ε : ℝ}
    (r : DRow p D) (b : ℝ)
    (h : ∀ d, shade p ε • Bits.inc p d - ∑ i : S, c i d • Bits.inc p (i : D) ∈ r.ker b)
    (f : (D → Ink p) →ₗ[Ink p] Font p A) :
    Depth r.k b (shade p ε • f r.read) ↔
    Depth r.k b (∑ i : S, r.read i • f (c i)) := by
  apply Depth.iff_of_sub
  simp only [← map_smul, ← map_sum, ← map_sub]
  apply Depth.apply_family
  intro d
  refine (Fits.mem_ker ?_).mp (h d)
  rw [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
  apply Fits.sub ((r.fits_inc _).smul _)
  apply Fits.sum
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  exact (r.fits_inc _).smul _

lemma transfer_linear {I : Type} [Finite I] (r : I → DRow p D) (b : I → ℝ)
    {s : DRow p D} {t : ℝ}
    (h : ⨅ i, (r i).ker (b i) ≤ s.ker t)
    (f : (D → Ink p) →ₗ[Ink p] Font p A)
    (hr : ∀ i, Depth (r i).k (b i) (f (r i).read)) :
    Depth s.k t (f s.read) := by
  apply Depth.of_forall_lt
  intro a ha
  let U := ⨅ i, (r i).ker (b i)
  obtain ⟨k,hk⟩ := (Set.finite_range fun i => (r i).k).bddAbove
  have hp (d : D) : (p : Ink p)^k • Bits.inc p d ∈ U := by
    apply (Submodule.mem_iInf _).mpr; intro i
    rw [← Nat.sub_add_cancel (hk (Set.mem_range_self i)), pow_add, mul_smul]
    exact Submodule.smul_mem _ _ ((r i).pow_mem _)
  have hε := sub_pos.mpr ha
  obtain ⟨S,hS⟩ := Ink.sample _ (Thin.iInf fun i => (r i).ker_thin (b i)) hp hε
  choose c hc using hS
  rw [← Depth.shift hε.le, sub_add_cancel,
    sample_iff (fun i d => c d i) s t (fun d => h (hc d)) f]
  apply transfer r b h
  intro i
  rw [← sample_iff (fun j d => c d j) (r i) (b i)
    (fun d => (Submodule.mem_iInf _).mp (hc d) i) f]
  exact (hr i).smul _

end DRow

namespace Listener

variable {A : BandAlg (CPlus p)} (l : Listener D A) {P : Page} {U : Cell} {q : Plane}
  {I : Type} [Finite I] (r : I → DRow p D) (b : I → ℝ) {s : DRow p D} {t : ℝ}

lemma force_depth (h : ⨅ i, (r i).ker (b i) ≤ s.ker t)
    (hr : ∀ i, Depth (r i).k (b i) (A.fontProj P U (l.font (r i).read))) :
    Depth s.k t (A.fontProj P U (l.font s.read)) :=
  DRow.transfer_linear _ _ h ((A.fontProj P U).comp l.font.toLinearMap) hr

open Filter in
lemma force_gdepth (h : ⨅ i, (r i).ker (b i) ≤ s.ker t)
    (hr : ∀ i, A.GDepth P q (r i).k (b i) (l.font (r i).read)) :
    A.GDepth P q s.k t (l.font s.read) := by
  intro a ha
  apply cells_exists
  have hε := sub_pos.mpr ha
  have hev : ∀ᶠ U in cells q, ∀ i,
      Depth (r i).k (b i-(t-a)) (A.fontProj P U (l.font (r i).read)) :=
    eventually_all.mpr fun i => (hr i).cells (sub_lt_self _ hε)
  refine hev.mono fun U hU => ?_
  simpa using force_depth l _ _ (DRow.lower _ _ h hε.le) hU

lemma force_fee (hr : ∀ i, A.GDepth P q (r i).k (b i) (l.font (r i).read))
    (s : DRow p D) (t : ℝ) :
    A.GDepth P q s.k (t - len (⨅ i, (r i).ker (b i)) (s.ker t)) (l.font s.read) :=
  force_gdepth l _ _ (s.le_ker_sub_len _ _) hr

end Listener
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
