module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Dieudonne
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionScheme
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Length

/-!
# Base change and finiteness

We consider the D-module over a complete unramified DVR. Two main results
on base change:

* D over this ring detects length after residue extension.
* For groups divisible on tests, with finite-length D on p-torsion, D is
  finite free of rank bounded by the length on p-torsion. Base change to
  any complete test generates its D-module.

The key to both is coefficient extraction via tensor products of tests
(`D.coeff`). For the second we extract coefficients in a topological basis,
obtain finite agreement on p-torsion by DCC, and lift adically.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.Crystal

variable {p : Nat.Primes} {A B : Test p}

namespace D
variable {G H K : GS A.S}

lemma exact_of_short {i : G ⟶ H} {f : H ⟶ K} [Mono i]
    (hf : Surj f) (hex : ∀ {S : Type} [CommRing S] (a),
      Function.Exact (i.app (S := S) a) (f.app a)) :
    Function.Exact (pull f) (pull i) := by
  apply exact_of hf
  intro X a x
  constructor
  · intro e
    obtain ⟨y,hy⟩ := (hex a.s x.val).mp (congrArg Subtype.val e)
    obtain ⟨n,h⟩ := x.property
    exact ⟨⟨y,n,(GS.mono_iff_app i).mp inferInstance a.s
      (by rw [map_nsmul,map_zero,hy,h])⟩,Subtype.ext hy⟩
  · rintro ⟨y,rfl⟩
    exact Subtype.ext ((hex a.s _).mpr ⟨y.val,rfl⟩)

lemma exact_of_fpqc {i : G ⟶ H} {f : H ⟶ K}
    (hf : Surj f) (hex : GS.FpqcExact i f) :
    Function.Exact (pull f) (pull i) :=
  have := hex.mono
  exact_of_short hf hex.exact

lemma exact_ker {f : H ⟶ K} (hf : Surj f) :
    Function.Exact (pull f) (pull (GS.kerι f)) := by
  apply exact_of_short hf
  intro S _ a x
  exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩

lemma length_bc (G : GS A.S) {j : A.Hom B} (hj : Test.Cover j) :
    Module.length A.R (D A G) ≤ Module.length B.R (D B (G.bc j.s)) := by
  obtain ⟨l,hl,h1⟩ := hj.split
  let P (M : Submodule A.R (D A G)) :=
    Submodule.span B.R (bc j '' (M : Set (D A G)))
  have down (M) (e : D A G) (he : bc j e ∈ P M) : e ∈ M := by
    have h (d : D B (G.bc j.s)) (hd : d ∈ P M) :
        ∀ b : B.R, coeff hj.flat hl (b • d) ∈ M := by
      induction hd using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨_,hx,rfl⟩ := h
        intro b
        rw [coeff_smul_bc]
        exact M.smul_mem _ hx
      | zero => simp
      | add _ _ _ _ x y => intro; rw [smul_add,map_add]; exact M.add_mem (x _) (y _)
      | smul _ _ _ x => intro; rw [← mul_smul]; exact x _
    specialize h _ he 1
    rwa [coeff_smul_bc,h1,one_smul] at h
  rw [← WithBot.coe_le_coe, Module.coe_length,Module.coe_length]
  refine Order.krullDim_le_of_strictMono P fun M N h => lt_of_le_not_ge
    (Submodule.span_mono (Set.image_mono h.le)) fun k => h.not_ge fun e he =>
      down M e (k (Submodule.subset_span ⟨e,he,rfl⟩))

section

variable {j : A.Hom B} (hj : Test.Flat j) (c : Coeffs j)
variable (d : D B (G.bc j.s))

lemma coeff_finite [IsArtinian A.R (D A G)] :
    ∃ s : Finset c.I, ∀ i ∉ s, coeff hj (c.linear i) d = 0 := by
  classical
  let s := {M : Submodule A.R (D A G) | ∃ t : Finset c.I, ∀ i ∉ t, coeff hj (c.linear i) d ∈ M}
  have hn : s.Nonempty := ⟨⊤,∅,by simp⟩
  let M := wellFounded_lt.min s hn
  obtain ⟨t,h⟩ : M ∈ s := wellFounded_lt.min_mem s hn
  refine ⟨t, fun i hi => ?_⟩
  ext X a x
  let k := LinearMap.ker (eval a x)
  obtain ⟨u, hu⟩ := c.support (Test.square a j hj) (d.along _ x)
  have h' : M ⊓ k ∈ s :=
    ⟨t ∪ u, fun i hi => ⟨h i (fun e => hi (Finset.mem_union_left _ e)),
      hu i (fun e => hi (Finset.mem_union_right _ e))⟩⟩
  have he : M ⊓ k = M :=
    inf_le_left.eq_or_lt.resolve_right (wellFounded_lt.not_lt_min s h')
  exact (inf_eq_left.mp he) (h i hi)

lemma coeff_sum [IsArtinian A.R (D A G)] :
    ∃ s : Finset c.I, d = ∑ i ∈ s, c.b i • bc j (coeff hj (c.linear i) d) := by
  classical
  obtain ⟨s,hs⟩ := coeff_finite hj c d
  refine ⟨s, ?_⟩
  rw [← sub_eq_zero]
  ext X b y
  apply along_ext hj
  let q := Test.square (j.trans b) j hj
  apply c.detect q
  intro i
  change (coeff hj (c.linear i) (d - ∑ k ∈ s, _)).app (j.trans b) y = 0
  rw [map_sub,map_sum]
  suffices ∑ k ∈ s, coeff hj (c.linear i) (c.b k • bc j (coeff hj (c.linear k) d))
      = coeff hj (c.linear i) d by rw [this,sub_self,zero_app]
  rw [Finset.sum_eq_single i,coeff_smul_bc,c.same,one_smul]
  · intro k _ e
    rw [coeff_smul_bc,c.diff (Ne.symm e),zero_smul]
  · intro h
    rw [hs i h,map_zero,smul_zero,map_zero]

lemma coeff_pull {l : B.R →+ A.R} (hl : Test.Linear j l) (f : H ⟶ G) :
    coeff hj hl (pull (f.bc j.s) d) = pull f (coeff hj hl d) := by
  ext X a x
  let q := Test.square a j hj
  change Val.map p (q.π hl) (d.app q.right
      (ap f _ (pt H q.left q.comm x))) =
    Val.map p (q.π hl) (d.app q.right (pt G q.left q.comm (ap f _ x)))
  rw [ap_pt]

end

end D

section Algebra

variable {R : Type} [CommRing R]

lemma selectors {M : Type*} [AddCommGroup M] [Module R M] {Z : Type*}
    {n : ℕ} (hlen : Module.length R M ≤ n) (z : Z → M) :
    ∃ (k : ℕ), k ≤ n ∧ ∃ f : Fin k → Z, ∀ x, z x ∈ Submodule.span R (Set.range (z ∘ f)) := by
  rw [Module.length_eq_height] at hlen
  by_contra! h
  have hb (S : Submodule R M) : Order.height S ≤ n :=
    (Order.height_mono le_top).trans hlen
  let S (k : ℕ) (f : Fin k → Z) := Submodule.span R (Set.range (z ∘ f))
  have bad (k) (hk : k ≤ n+1) : ∃ f, (k:ℕ∞) ≤ Order.height (S k f) := by
    induction k with
    | zero => exact ⟨Fin.elim0,by simp⟩
    | succ k ih =>
      obtain ⟨f,hf⟩ := ih (by omega)
      obtain ⟨x,hx⟩ := h k (by omega) f
      refine ⟨Fin.cons x f, ?_⟩
      rw [Nat.cast_succ, ENat.add_one_le_iff (by simp)]
      apply lt_of_le_of_lt hf
      refine Order.height_strictMono (lt_of_le_not_ge (Submodule.span_mono ?_) ?_)
        ((hb _).trans_lt (by simp))
      · rintro _ ⟨i,rfl⟩; exact ⟨i.succ,by simp⟩
      · exact fun e => hx (e (Submodule.subset_span ⟨0,by simp⟩))
  obtain ⟨_,hf⟩ := bad (n+1) le_rfl
  exact (by exact_mod_cast Nat.lt_succ_self n : (n:ℕ∞) < ↑(n+1 : ℕ)).not_ge (hf.trans (hb _))

private lemma smod_pi {ι : Type*} (x y : ι → R) (n : ℕ) (p : Nat.Primes) :
    x ≡ y [SMOD pIdeal p R ^ n • (⊤ : Submodule R (ι → R))] ↔
      ∀ i, (p:R)^n ∣ x i - y i := by
  rw [SModEq.sub_mem,pIdeal,Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul,Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨fun ⟨z,_,e⟩ i => ⟨z i,congrFun e.symm i⟩,fun h => ?_⟩
  choose z hz using h
  exact ⟨z,trivial,funext fun i => (hz i).symm⟩

lemma precomplete_pi (p : Nat.Primes) [Complete p R] (ι : Type*) :
    IsPrecomplete (pIdeal p R) (ι → R) where
  prec' x hx := by
    simp only [smod_pi] at *
    choose y hy using fun i => limit p (fun n => x n i) (fun _ _ h => hx h i)
    exact ⟨y,fun n i => hy i n⟩

end Algebra

namespace D
variable {G : GS A.S}

/-- Nakayama using restriction to p-torsion instead of reduction mod p. -/
lemma generate_of_restrict [Complete p A.R] (hf : Surj (p.val • 𝟙 G))
    {ι : Type*} [Fintype ι] (z : ι → D A G)
    (hz : ∀ d, pull (G.torsι p.val) d ∈
      Submodule.span A.R (Set.range (pull (G.torsι p.val) ∘ z))) :
    Function.Surjective (Fintype.linearCombination A.R z) := by
  let f := Fintype.linearCombination A.R z
  let N : Submodule A.R (D A G) := pIdeal p A.R • ⊤
  have := precomplete_pi p (R := A.R) ι
  apply surjective_of_mkQ_comp_surjective (I := pIdeal p A.R)
  intro x
  obtain ⟨d,rfl⟩ := N.mkQ_surjective x
  have hd := hz d
  rw [← Fintype.range_linearCombination] at hd
  obtain ⟨v,e⟩ := hd
  have he : pull (G.torsι p.val) (f v - d) = 0 := by
    rw [map_sub, ← e]
    simp [f,Fintype.linearCombination_apply]
  obtain ⟨w,hw⟩ := (exact_ker hf _).mp he
  refine ⟨v,(Submodule.Quotient.eq _).mpr ?_⟩
  change f v - d ∈ pIdeal p A.R • (⊤ : Submodule A.R (D A G))
  rw [← hw,pull_nsmul,pull_id, ← Nat.cast_smul_eq_nsmul A.R]
  exact Submodule.smul_mem_smul (Ideal.subset_span (by simp)) trivial

lemma finite_bound [Complete p A.R] [Nontrivial A.R] (hf : Surj (p.val • 𝟙 G))
    {n : ℕ} (hlen : Module.length A.R (D A (G.tors p.val)) ≤ n) :
    Module.Finite A.R (D A G) ∧ Module.finrank A.R (D A G) ≤ n := by
  obtain ⟨k,hk,z,hz⟩ := selectors hlen (pull (G.torsι p.val))
  have h := generate_of_restrict hf z hz
  exact ⟨.of_surjective _ h, (LinearMap.finrank_le_finrank_of_surjective h).trans
    (by simpa using hk)⟩

lemma regular (hf : Surj (p.val • 𝟙 G)) : IsSMulRegular (D A G) (p:A.R) := by
  intro d e h
  apply injective hf
  rwa [pull_nsmul,pull_nsmul,pull_id,pull_id,
    ← Nat.cast_smul_eq_nsmul A.R,← Nat.cast_smul_eq_nsmul A.R]

end D
namespace Frame
open D

variable {k : Type} [Field k] {F : Frame p k} {G : GS k}

instance : Module F.W (D F.test G) := D.instModuleR (A := F.test)

lemma finite_free
    (hf : Surj (A := F.test) (p.val • 𝟙 G))
    {n : ℕ} (hlen : Module.length F.W (D F.test (G.tors p.val)) ≤ n) :
    Module.Finite F.W (D F.test G) ∧ Module.Free F.W (D F.test G) ∧
      Module.finrank F.W (D F.test G) ≤ n := by
  have hh : Module.IsTorsionFree F.W (D F.test G) := F.torsionFree (D.regular (A := F.test) hf)
  obtain ⟨h₁,h₂⟩ := finite_bound hf hlen
  exact ⟨h₁,Module.free_of_finite_type_torsion_free',h₂⟩

lemma basis_bc
    (hf : Surj (A := F.test) (p.val • 𝟙 G))
    (hlen : Module.length F.W (D F.test (G.tors p.val)) ≠ ⊤)
    {ι : Type*} [Fintype ι] (e : Module.Basis ι F.W (D F.test G))
    [Complete p B.R] (j : F.test.Hom B) (d : D B (G.bc j.s)) :
    ∃ z : ι → B.R, ∑ i, z i • bc j (e i) = d := by
  have hf' : Surj (p.val • 𝟙 (G.bc j.s)) := hf.bc j
  let v := fun i => bc j (e i)
  suffices Function.Surjective (Fintype.linearCombination B.R v) by
    simpa [Fintype.linearCombination_apply,v] using this d
  apply generate_of_restrict hf'
  obtain ⟨c⟩ := coeffs j
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp
    (Module.length_ne_top_iff.mp hlen)).2
  let t := G.torsι p.val
  let g := pull (t.bc j.s)
  intro d
  change g d ∈ Submodule.span B.R (Set.range (g ∘ v))
  have h (w : D F.test G) :
      bc j (pull t w) ∈ Submodule.span B.R (Set.range (g ∘ v)) := by
    change g (bc j w) ∈ _
    rw [← e.sum_repr w,map_sum,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [LinearMap.map_smulₛₗ,map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  obtain ⟨s,hs⟩ := coeff_sum (F.flat j) c (pull (t.bc j.s) d)
  rw [show g d = _ from hs]
  apply Submodule.sum_mem
  intro i _
  rw [coeff_pull]
  exact Submodule.smul_mem _ _ (h _)

end Frame

end BSD.Common.Crystal

end OAI.NumberTheory.BirchSwinnertonDyer
