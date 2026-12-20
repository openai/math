module
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Unary.MarkDefs
public import OAI.NumberTheory.BSD.AG.Unary.Shorten

/-!
# Consequences of the unary dictionary

* Work in parallel with sections on both sides of the comparison.
* Monomial spans.
* A left inverse with estimates to one-sided shortening by sigma.
-/

noncomputable section
set_option autoImplicit false
-- Avoid expensive failed scalar restriction searches on MarkVal.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem

namespace OAI.NumberTheory.BSD.AG
open RankCircuits RankCircuits.EC ShaFiniteness

public section

variable (E : Geo) (i : Axis)

/-- A unary section in two representations. -/
structure MatchS (n : ℕ) (s : MarkVal) (f : Pt → ℂ) : Prop where
  mem : s ∈ sections E false (n • i.sq)
  eq : toS E i n s = f

variable {E i} {n m : ℕ} {s t : MarkVal} {f g : Pt → ℂ}

theorem match_toS (hs : s ∈ sections E false (n • i.sq)) : MatchS E i n s (toS E i n s) :=
  ⟨hs, rfl⟩

namespace MatchS

theorem add (hs : MatchS E i n s f) (ht : MatchS E i n t g) :
    MatchS E i n (s+t) (f+g) :=
  ⟨Submodule.add_mem _ hs.mem ht.mem, by rw [map_add, hs.eq, ht.eq]⟩

theorem unique [ToSAPI] (hs : MatchS E i n s f) (ht : MatchS E i n t g) :
    s = t ↔ f = g := by
  rw [← hs.eq, ← ht.eq]
  exact ⟨congrArg _, toS_inj hs.mem ht.mem⟩

theorem sup [ToSSupAPI] (hs : MatchS E i n s f) (w : World) :
    supOrd E (n • i.sq) w s = supS (i.color.geo E) n w f := by
  rw [← hs.eq, supS_toS]

variable [MarkAPI] [ToSAPI]

theorem mul (hs : MatchS E i n s f) (ht : MatchS E i m t g) :
    MatchS E i (n+m) (s*t) (f*g) where
  mem := by rw [add_smul]; exact mul_mem_sections hs.mem ht.mem
  eq := by rw [toS_mul hs.mem ht.mem, hs.eq, ht.eq]

theorem pow (hs : MatchS E i n s f) (k : ℕ) :
    MatchS E i (k*n) (s^k) (f^k) where
  mem := by rw [mul_smul]; exact pow_mem_sections hs.mem k
  eq := by rw [toS_pow hs.mem, hs.eq]

end MatchS

theorem match_ofS [ToSAPI] (hf : f ∈ Sects (i.color.geo E) 1 n)
    (hc : Covariant (fun g => (i.color.geo E).auto g) alg f) :
    MatchS E i n (ofS E i n f) f :=
  ⟨ofS_mem .., toS_ofS hf hc⟩

section Coordinates

variable [MarkAPI] [ToSAPI] (E i)

theorem match_markZ : MatchS E i 1 (markZ E i) sigmaS :=
  ⟨by rw [one_smul]; exact markZ_mem .., toS_markZ ..⟩

theorem match_markX : MatchS E i 2 (markX E i) (xS (i.color.geo E)) :=
  ⟨markX_mem .., toS_markX ..⟩

theorem match_markY : MatchS E i 3 (markY E i) (yS (i.color.geo E)) :=
  ⟨markY_mem .., toS_markY ..⟩

theorem match_markZ_pow (k : ℕ) : MatchS E i k (markZ E i ^ k) (sigmaS ^ k) := by
  simpa using (match_markZ E i).pow k

theorem exists_monomial_basis (n : ℕ) :
    ∃ b : Module.Basis (Weight n) Kalg (sections E false (n • i.sq)),
      ∀ j, (b j).val =
        markZ E i ^ (n-j.val) * markX E i ^ xpow j * markY E i ^ ypow j := by
  obtain ⟨b,hb⟩ := ToSAPI.basis (basisS (i.color.geo E) n) (basisS_covariant _ n alg)
  refine ⟨b, fun j => ?_⟩
  have h := ((match_markZ_pow E i (n-j.val)).mul ((match_markX E i).pow (xpow j))).mul
    ((match_markY E i).pow (ypow j))
  obtain ⟨hle,hne⟩ := mem_weights.mp j.property
  have hw := weight_eq hne
  rw [show n-j.val + xpow j * 2 + ypow j * 3 = n by omega] at h
  exact ((match_toS (b j).property).unique h).mpr ((hb j).trans (basisS_apply ..))

theorem mem_span_monomials {E : Geo} {i : Axis}
    (hs : s ∈ sections E false (n • i.sq)) :
    s ∈ Submodule.span Kalg {u | ∃ a b c : ℕ, a+2*b+3*c = n ∧ c ≤ 1 ∧
      u = markZ E i ^ a * markX E i ^ b * markY E i ^ c} := by
  obtain ⟨b,hb⟩ := exists_monomial_basis E i n
  lift s to sections E false (n • i.sq) using hs
  rw [← b.sum_repr s, Submodule.coe_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [Submodule.coe_smul_of_tower]
  obtain ⟨hle,hne⟩ := mem_weights.mp j.property
  have hw := weight_eq hne
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,_,_, ?_, ?_, hb j⟩)
  · omega
  · unfold ypow; omega

end Coordinates

/-! ## Truncation -/

variable (E i n) (k : ℕ)

/-- Left inverse for multiplication by markZ^k on degree n sections. -/
def splitσ : MarkVal →ₗ[Kalg] MarkVal :=
  ofS E i n ∘ₗ
    (shortenS (i.color.geo E) n k).restrictScalars Kalg ∘ₗ
    toS E i (n+k)

theorem splitσ_mem (s : MarkVal) :
    splitσ E i n k s ∈ sections E false (n • i.sq) :=
  ofS_mem ..

variable [ToSAPI]

theorem toS_splitσ (s : MarkVal) :
    toS E i n (splitσ E i n k s) =
      shortenS (i.color.geo E) n k (toS E i (n+k) s) :=
  toS_ofS (shortenS_mem (toS_mem ..)) (shortenS_covariant (toS_mem ..) (toS_cov _ _ _ _))

theorem supOrd_splitσ [ToSSupAPI] (w : World) (s : MarkVal) :
    supOrd E (n • i.sq) w (splitσ E i n k s) ≤
      (i.color.geo E).slack w ^ (10 * (n+k)) *
        supOrd E ((n+k) • i.sq) w s := by
  rw [← supS_toS, toS_splitσ, ← supS_toS]
  exact supS_shortenS w (toS_mem ..)

variable {E i n}

theorem splitσ_mul [MarkAPI] (hs : s ∈ sections E false (n • i.sq)) :
    splitσ E i n k (markZ E i ^ k * s) = s := by
  have h := (match_markZ_pow E i k).mul (match_toS hs)
  rw [Nat.add_comm k n] at h
  apply toS_inj (splitσ_mem ..) hs
  rw [toS_splitσ, h.eq, shortenS_mul k (toS_mem ..)]

end
end OAI.NumberTheory.BSD.AG
