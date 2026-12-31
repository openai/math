module

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent.Log

/-! # Empty chart: affine base relative to origin -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

namespace Forms

public lemma box_zero {R A ι : Type} [CommRing R] [CommRing A]
    {f : R →+* A} (x : ι → A) (G : AddSubgroup A) (a : A) :
    C f a ∈ box f x 0 G ↔ a ∈ G := by
  constructor
  · intro h
    rw [← coeff_C f a]
    refine box_induction _ h ?_ ?_ ?_
    · intro b hb l hl
      rw [List.length_eq_zero_iff.mp hl, List.map_nil, sym_nil, coeff_C]
      exact hb
    · simp
    · intros; rw [map_add]; exact add_mem ‹_› ‹_›
  · intro h; exact mem_box h [] rfl

public lemma vanish_surj {R A : Type} [CommRing R] [CommRing A]
    {f : R →+* A} (h : Function.Surjective f)
    {ω n} (hω : ω ∈ grade f (n+1)) : ω = 0 := by
  induction ω, hω using grade_induction with
  | sym a l hl =>
    rcases l with _ | ⟨b,l⟩
    · simp at hl
    obtain ⟨r,rfl⟩ := h b
    exact (good f).const a [] r l
  | add _ _ _ _ ih jh => rw [ih,jh,add_zero]

end Forms

namespace Laurent

open Forms AddMonoidAlgebra

variable {K ι : Type} [CommRing K] [Fintype ι]

lemma coeff_zero {p : Laurent K ι} (hp : p ∈ chart K ∅) :
    p ∈ pouch K ∅ 1 ↔ p.coeff 0 = 0 := by
  rw [mem_pouch]
  refine ⟨fun h => h _ (by simp [In]), fun h e he => ?_⟩
  by_cases g : In ∅ 0 e
  · have lt : ∑ i, e i < 1 := lt_of_not_ge fun hg => he ⟨g.1,hg⟩
    have eq : ∑ i, e i = 0 := le_antisymm (by omega) g.2
    have nz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => g.1 i (by simp))).mp eq
    rwa [show e = 0 from funext fun i => nz i (Finset.mem_univ i)]
  · exact hp _ g

variable [DecidableEq ι] {A B : Type} [CommRing A] [CommRing B]
    {f : K →+* A} {g : K →+* B}

public structure Origin (f : K →+* A) (g : K →+* B) (ι : Type) [Fintype ι]
    [DecidableEq ι] where
  ρ : A →+* Laurent K ι
  reads : Reads f ρ ∅
  inject : Function.Injective (map ρ reads.allows)
  q : A →+* B
  comm (z) : q (f z) = g z
  bij : Function.Bijective g
  vanishes (i : ι) : ∃ a, ρ a = x K i ∧ q a = 0

namespace Origin

variable (O : Origin f g ι)

public lemma allows : Allows f g O.q :=
  .of_comm (RingHom.id _) _ O.comm

lemma inj : Function.Injective O.ρ := by
  intro a b h
  apply C_injective f
  apply O.inject
  rw [map_C,map_C,h]

lemma kill {a} (h : O.ρ a ∈ pouch K ∅ 1) : O.q a = 0 := by
  let G := (O.q.toAddMonoidHom.ker).map O.ρ.toAddMonoidHom
  have incl : pouch K (∅ : Set ι) 1 ≤ G := by
    apply pouch_one_le
    intro i p hp
    obtain ⟨x,hx,hq⟩ := O.vanishes i
    obtain ⟨y,rfl⟩ := O.reads.lifts _ hp
    exact ⟨x*y,show O.q (x*y) = 0 by rw [map_mul,hq,zero_mul],
      (map_mul O.ρ x y).trans (by rw [hx])⟩
  obtain ⟨b,hb,e⟩ := incl h
  rwa [← O.inj e]

lemma kill_iff (a) : O.ρ a ∈ pouch K ∅ 1 ↔ O.q a = 0 := by
  refine ⟨O.kill, fun h => ?_⟩
  let c := (O.ρ a).coeff 0
  have hz : O.q (a - f c) = 0 := by
    apply O.kill
    rw [coeff_zero (O.reads.lands _), map_sub, O.reads.comm]
    change (_ - single 0 c : Laurent K ι).coeff 0 = _
    simp [c]
  rw [map_sub,h,O.comm,sub_eq_zero] at hz
  rw [coeff_zero (O.reads.lands _)]
  exact O.bij.1 (hz.symm.trans (map_zero g).symm)

public lemma rel_iff {ω n} (hω : ω ∈ grade f n) :
    map _ O.reads.allows ω ∈ rel K ∅ n ↔ map _ O.allows ω = 0 := by
  cases n with
  | zero =>
    obtain ⟨a,rfl⟩ := range_C hω
    rw [map_C,map_C,rel,boxWeight,box_zero,Nat.cast_zero,sub_zero,O.kill_iff,
      ← map_zero (C g), (C_injective g).eq_iff]
  | succ =>
    rw [Reads.rel_empty_succ]
    exact iff_of_true (O.reads.lands_log hω) (vanish_surj O.bij.2 (map_mem _ _ hω))

end Origin
end Laurent
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
