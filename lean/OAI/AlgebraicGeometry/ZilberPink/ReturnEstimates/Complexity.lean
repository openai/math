module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Rank
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ChartExtension
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Scale
import OAI.AlgebraicGeometry.ZilberPink.AG.Avoidance
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsDim

/-!
# Complexity via root charts

Attainment for closed irreducible sets defined over algebraic numbers.
Use a generic point and dimension via the parameters.
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence Arith AG Set Filter

variable {ι : Type}

open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights in
theorem eventually_intSize (p : MvPolynomial ι ℤ) :
    ∀ᶠ d : ℝ in atTop, IntMvSize d d p := by
  filter_upwards [eventually_ge_atTop _, eventually_ge_atTop (coeffMax p)]
    with d hd hc using
    ⟨hd,fun _ => (le_coeffMax ..).trans (hc.trans <|
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))⟩

private theorem eventually_not_avoids {x : ι → ℂ} (h : ¬ AlgebraicIndependent ℤ x) :
    ∀ᶠ d in atTop, ¬ Avoids d d x := by
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨p,hv,hp⟩ := h
  filter_upwards [eventually_intSize p] with d hd hx using hp (hx p hd hv)

variable [Fintype ι]

/-- Unrestricted root for any tuple. -/
private theorem any_root (x : ι → ℂ) :
    ∃ r : Root ι, x ∈ r.base ∧ AlgebraicIndependent ℤ (r.param x) := by
  let s : Set ℕ := {n | ∃ (k : Groups.FI) (idx : k → ι),
    AlgebraicIndependent ℤ (x ∘ idx) ∧ Fintype.card k = n}
  have hb : BddAbove s := by
    refine ⟨Fintype.card ι, ?_⟩
    rintro _ ⟨k,idx,hi,rfl⟩
    exact Fintype.card_le_of_injective idx hi.injective.of_comp
  have hn : s.Nonempty := by
    refine ⟨_,.of Empty,Empty.elim,?_,rfl⟩
    change AlgebraicIndependent ℤ (_ : Empty → ℂ)
    exact algebraicIndependent_empty_type_iff.mpr Int.cast_injective
  obtain ⟨k,idx,hi,hk⟩ := Nat.sSup_mem hn hb
  have ev : ∀ᶠ d in atTop, ∀ i,
      ¬ Avoids d d (fun j => Option.elim j (x i) (x ∘ idx)) := by
    refine eventually_all.mpr (fun i => eventually_not_avoids fun h => ?_)
    have hmem : Fintype.card (Option k) ∈ s := by
      refine ⟨.of (Option k),fun j => Option.elim j i idx,?_,rfl⟩
      change AlgebraicIndependent ℤ (x ∘ (fun j : Option k => Option.elim j i idx))
      convert h using 1
      funext j
      cases j <;> rfl
    simpa only [Fintype.card_option, hk, Nat.not_succ_le_self] using le_csSup hb hmem
  obtain ⟨d,lacks,hd,hm⟩ :=
    (ev.and ((eventually_ge_atTop 10).and (eventually_ge_atTop (Fintype.card ι : ℝ)))).exists
  obtain ⟨e,hf,hx,-⟩ := grow k idx hi.injective.of_comp hd le_rfl hm
    (fun p _ => algebraicIndependent_iff.mp hi p) (fun i _ => lacks i)
  exact ⟨_,hx,hi⟩

theorem Root.exists_size (r : Root ι) : ∃ n : ℕ, r.Size n n := by
  obtain ⟨d,h⟩ := (eventually_all.mpr fun i => eventually_intSize (r.e.P i)).exists
  exact ⟨_,fun i => (h i).mono (Nat.le_ceil d) (Nat.le_ceil d)⟩

private theorem independent_dense {s : Set (ι → ℂ)} (hd : Defined s) {x} (hx : x ∈ s)
    (hi : AlgebraicIndependent ℤ x) : zcl s = univ := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic _ (nonZeroDivisors ℤ)
  have hi' := hi.extendScalars ℚ
  have hi'' := hi'.extendScalars qbar
  apply eq_univ_of_forall
  intro y
  by_contra hy
  obtain ⟨p,ne,zero⟩ := Imm.id.sep_poly_q QMorph.id zc_zcl hd.zcl hy
  have hp := algebraicIndependent_iff.mp hi'' p (zero _ (subset_zcl hx))
  rw [hp,map_zero] at ne
  contradiction

theorem exists_represents {Z : Set (ι → ℂ)} (hc : ZC Z) (hi : ZI Z) (hd : Defined Z) :
    ∃ r : Root ι, r.Represents Z ∧ r.Size (complexity Z) (complexity Z) := by
  let bad := {s | ZC s ∧ Defined s ∧ ¬ Z ⊆ s}
  have hc' : bad.Countable := by
    refine countable_defined_zk.mono ?_
    exact fun _ h => ⟨h.1.zk,h.2.1⟩
  have : Countable bad := hc'
  obtain ⟨x,hx,avoid⟩ := hi.exists_avoid hc.zk (fun s : bad => s.2.1) (fun s => s.2.2.2)
  obtain ⟨r,hr,ind⟩ := any_root x
  have sub : Z ⊆ r.hull x := by
    by_contra hn
    exact avoid ⟨_,r.zc_hull hr,r.defined_hull hr,hn⟩ (r.mem_hull hr)
  have dim := dimZ_image_le r.qmorph_param.morph Z
  rw [← dimZ_zcl,
    independent_dense (hd.image r.qmorph_param) (mem_image_of_mem _ hx) ind,
    dimZ_univ_pi_complex, Nat.card_eq_fintype_card, ← r.dimZ_hull hr] at dim
  have eq := (r.zi_hull hr).eq_of_dimZ hi.nonempty hc sub dim
  obtain ⟨n,hn⟩ := r.exists_size
  exact Nat.sInf_mem (s := {m : ℕ | ∃ p : Root ι, p.Represents Z ∧ p.Size m m})
    ⟨n,r,⟨x,hr,eq.symm⟩,hn⟩

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
