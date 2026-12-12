module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.Realization
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Differential-finite core; TS is faithful there

We also give closure lemmas to feed data into this core:
e.g. a fundamental solution of a system of ODEs over it
is itself over it.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Function PowerSeries

variable {K R L : Type*} [Field K] [CommRing R] [Algebra K R] [Field L]

namespace Loop

variable (d : Loop K R L)

structure Core (S : Subalgebra K R) : Prop where
  fg : S.FG
  deriv {x} : x ∈ S → d.D x ∈ S

lemma adjoin {s : Set R} (hfg : (Algebra.adjoin K s).FG)
    (hd : ∀ x ∈ s, d.D x ∈ Algebra.adjoin K s) : d.Core (Algebra.adjoin K s) where
  fg := hfg
  deriv hx := by
    let S := Algebra.adjoin K s
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hd x hx
    | algebraMap => simp
    | add _ _ _ _ ih jh => rw [map_add]; exact S.add_mem ih jh
    | mul _ _ hx hy ih jh =>
      rw [Derivation.leibniz]
      exact S.add_mem (S.mul_mem hx jh) (S.mul_mem hy ih)

lemma core_bot : d.Core ⊥ := by
  rw [← Algebra.adjoin_empty]
  exact d.adjoin (Subalgebra.fg_def.mpr ⟨_, Set.finite_empty, rfl⟩) (by simp)

lemma core_s : d.Core (Algebra.adjoin K {d.s}) :=
  d.adjoin (Subalgebra.fg_def.mpr ⟨_, Set.finite_singleton _, rfl⟩) (by simp)

variable {d} {S T : Subalgebra K R}

lemma Core.adjoin_more (h : d.Core S) {t : Set R} (ht : (Algebra.adjoin K t).FG)
    (hD : ∀ x ∈ t, d.D x ∈ S ⊔ Algebra.adjoin K t) :
    d.Core (S ⊔ Algebra.adjoin K t) := by
  have e : Algebra.adjoin K (↑S ∪ t) = S ⊔ Algebra.adjoin K t := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  rw [← e]
  apply d.adjoin
  · rw [e]; exact h.fg.sup ht
  · rw [e]
    rintro x (hx | hx)
    · exact (le_sup_left : S ≤ S ⊔ Algebra.adjoin K t) (h.deriv hx)
    · exact hD _ hx

lemma Core.sup (h : d.Core S) (j : d.Core T) : d.Core (S ⊔ T) := by
  rw [← Algebra.adjoin_eq T]
  apply h.adjoin_more
  · rw [Algebra.adjoin_eq]; exact j.fg
  · rw [Algebra.adjoin_eq]
    intro x hx
    exact (le_sup_right : T ≤ S ⊔ T) (j.deriv hx)

lemma Core.faithful [CharZero L] (h : d.Core S) {x : R} (hx : x ∈ S) (e : d.ts x = 0) :
    x = 0 := by
  have : IsNoetherianRing S := isNoetherianRing_of_fg h.fg
  let I (x : R) := Ideal.comap S.val (d.rank x)
  induction x using (InvImage.wf I (wellFounded_gt (α := Ideal S))).induction with
  | h x ih =>
    by_contra hn
    have hp : d.ev x = 0 := by rw [← const_ts, e, map_zero]

    obtain ⟨hle,hne⟩ := d.rank_step hn hp
    have hm := h.deriv hx
    have lt : I x < I (d.D x) := by
      refine lt_of_le_not_ge (Ideal.comap_mono hle) (fun he => hne ?_)
      exact he (show (⟨d.D x, hm⟩ : S) ∈ I (d.D x) from d.mem_rank _)
    rw [ih _ lt hm (by rw [ts_D, e, map_zero])] at hne
    exact hne (Ideal.zero_mem _)

variable (d)

def spin : Subalgebra K R where
  carrier := {x | ∃ S, d.Core S ∧ x ∈ S}
  add_mem' := by
    rintro _ _ ⟨S,h,hx⟩ ⟨T,j,hy⟩
    exact ⟨_, h.sup j, (S ⊔ T).add_mem ((show S ≤ _ from le_sup_left) hx)
      ((show T ≤ _ from le_sup_right) hy)⟩
  mul_mem' := by
    rintro _ _ ⟨S,h,hx⟩ ⟨T,j,hy⟩
    exact ⟨_, h.sup j, (S ⊔ T).mul_mem ((show S ≤ _ from le_sup_left) hx)
      ((show T ≤ _ from le_sup_right) hy)⟩
  algebraMap_mem' := fun x => ⟨_, d.core_bot, Subalgebra.algebraMap_mem _ _⟩

lemma spin_s : d.s ∈ d.spin := ⟨_, d.core_s, Algebra.subset_adjoin (Set.mem_singleton _)⟩

lemma spin_D {x} (h : x ∈ d.spin) : d.D x ∈ d.spin := by
  obtain ⟨S,h,hx⟩ := h
  exact ⟨_, h, h.deriv hx⟩

lemma spin_faithful [CharZero L] {x} (h : x ∈ d.spin) (e : d.ts x = 0) : x = 0 := by
  obtain ⟨S,h,hx⟩ := h
  exact h.faithful hx e

lemma spin_finite {s : Set R} (h : s.Finite) (hs : s ⊆ d.spin) :
    ∃ S, d.Core S ∧ s ⊆ S := by
  induction s, h using Set.Finite.induction_on with
  | empty => exact ⟨_, d.core_bot, Set.empty_subset _⟩
  | @insert x s _ _ ih =>
    obtain ⟨hx,hs⟩ := Set.insert_subset_iff.mp hs
    obtain ⟨S,h,m⟩ := hx
    obtain ⟨T,j,n⟩ := ih hs
    exact ⟨_, h.sup j, Set.insert_subset_iff.mpr
      ⟨(show S ≤ S ⊔ T from le_sup_left) m,
        fun _ ha => (show T ≤ S ⊔ T from le_sup_right) (n ha)⟩⟩

lemma spin_mul_eq_one {x y : R} (h : x ∈ d.spin) (e : x*y = 1) : y ∈ d.spin := by
  obtain ⟨S,h,hx⟩ := h
  let T := S ⊔ Algebra.adjoin K ({y} : Set R)
  have hy : y ∈ T := (show Algebra.adjoin K {y} ≤ T from le_sup_right)
    (Algebra.subset_adjoin (Set.mem_singleton _))

  refine ⟨T, h.adjoin_more (Subalgebra.fg_def.mpr ⟨_, Set.finite_singleton _, rfl⟩) ?_, hy⟩
  intro z hz; rw [Set.mem_singleton_iff.mp hz]
  have v := congrArg d.D e
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at v
  have eq : d.D y = -(y * (y * d.D x)) := by linear_combination y * v - d.D y * e
  rw [eq]
  exact T.neg_mem (T.mul_mem hy (T.mul_mem hy
    ((show S ≤ T from le_sup_left) (h.deriv hx))))

lemma spin_ode {ι : Type*} [Fintype ι] (B Y : Matrix ι ι R)
    (h : ∀ i j, B i j ∈ d.spin) (eq : ∀ i j, d.D (Y i j) = (Y * B) i j)
    (i j : ι) : Y i j ∈ d.spin := by
  obtain ⟨S,hS,m⟩ := d.spin_finite
    (Set.finite_range fun p : ι × ι => B p.1 p.2)
    (by rintro _ ⟨p,rfl⟩; exact h _ _)
  let t := Set.range fun p : ι × ι => Y p.1 p.2
  let T := S ⊔ Algebra.adjoin K t
  have mem (k l) : Y k l ∈ T := (show Algebra.adjoin K t ≤ T from le_sup_right)
    (Algebra.subset_adjoin (show Y k l ∈ t from ⟨⟨k,l⟩, rfl⟩))

  refine ⟨T, hS.adjoin_more (Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, rfl⟩) ?_, mem i j⟩
  rintro _ ⟨⟨k,l⟩,rfl⟩
  rw [eq, Matrix.mul_apply]
  exact T.sum_mem (fun j _ => T.mul_mem (mem _ _)
    ((show S ≤ T from le_sup_left) (m ⟨⟨j,l⟩,rfl⟩)))

end Loop

end OAI.AlgebraicGeometry.ZilberPink.Availability
