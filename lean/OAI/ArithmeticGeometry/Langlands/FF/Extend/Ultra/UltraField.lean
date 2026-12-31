module

import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Norm-ultrapower as a field

Preparation of a homogeneous extension.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.Extend.Ultra

open Filter Topology
open Filter Topology

variable {K : Type} [NormedField K]

abbrev U : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))


def Bnd (x : ℕ → K) : Prop := ∃ r : ℝ, ∀ᶠ n in U, ‖x n‖ ≤ r

lemma const_bnd (x : K) : Bnd (fun _ => x) := ⟨_, Eventually.of_forall (fun _ => le_rfl)⟩

variable (K) in
def raw : Subring (ℕ → K) where
  carrier := {x | Bnd x}
  zero_mem' := const_bnd 0
  one_mem' := const_bnd 1
  add_mem' := by
    rintro x y ⟨r,hr⟩ ⟨s,hs⟩
    refine ⟨r+s, ?_⟩
    filter_upwards [hr, hs] with n hn hm using (norm_add_le ..).trans (add_le_add hn hm)
  neg_mem' := by
    rintro x ⟨r,hr⟩
    exact ⟨r, by simpa⟩
  mul_mem' := by
    rintro x y ⟨r,hr⟩ ⟨s,hs⟩
    refine ⟨r*s, ?_⟩
    filter_upwards [hr, hs] with n hn hm using
      (norm_mul ..).trans_le (mul_le_mul hn hm (norm_nonneg _) ((norm_nonneg _).trans hn))

variable (K) in
def Raw := ↥(raw K)

instance : CommRing (Raw K) := inferInstanceAs (CommRing (raw K))

def ev (n : ℕ) : Raw K →+* K :=
  (Pi.evalRingHom _ n).comp (raw K).subtype

lemma bnd (x : Raw K) : Bnd (fun n => ev n x) := x.prop

lemma Raw.ext {x y : Raw K} (h : ∀ n, ev n x = ev n y) : x = y :=
  Subtype.ext (funext h)


def size (x : Raw K) : ℝ := limUnder U (fun n => ‖ev n x‖)

lemma tends (x : Raw K) : Tendsto (fun n => ‖ev n x‖) U (𝓝 (size x)) := by
  obtain ⟨r,hr⟩ := bnd x
  obtain ⟨z, -, hz⟩ := (isCompact_Icc (a := 0) (b := r)).ultrafilter_le_nhds
    ((Ultrafilter.of atTop).map (fun n => ‖ev n x‖))
    (le_principal_iff.mpr (show ∀ᶠ n in U, ‖ev n x‖ ∈ Set.Icc 0 r from hr.mono fun n hn => ⟨norm_nonneg _,hn⟩))
  change Tendsto _ _ _ at hz
  rwa [size, hz.limUnder_eq]

def seminorm : AddGroupSeminorm (Raw K) where
  toFun := size
  map_zero' := tendsto_nhds_unique (tends _) (by simp)
  add_le' x y := le_of_tendsto_of_tendsto' (tends (x+y)) ((tends x).add (tends y))
    (fun n => by rw [map_add]; exact norm_add_le ..)
  neg' x := tendsto_nhds_unique (tends (-x)) (by simpa using tends x)

lemma size_mul (x y : Raw K) : size (x*y) = size x * size y :=
  tendsto_nhds_unique (tends (x*y)) (by simpa [norm_mul] using (tends x).mul (tends y))

instance : SeminormedCommRing (Raw K) where
  __ := (seminorm (K := K)).toSeminormedAddCommGroup
  __ := (inferInstance : CommRing (Raw K))
  norm_mul_le x y := (size_mul x y).le

variable (K) in
def FieldOver := SeparationQuotient (Raw K)

instance : NormedCommRing (FieldOver K) :=
  inferInstanceAs (NormedCommRing (SeparationQuotient (Raw K)))


def q : Raw K →+* FieldOver K := SeparationQuotient.mkRingHom

lemma surj : Function.Surjective (q (K := K)) := SeparationQuotient.surjective_mk

lemma lim_norm (x : Raw K) : Tendsto (fun n => ‖ev n x‖) U (𝓝 ‖q x‖) := tends x

lemma lim_dist (x y : Raw K) :
    Tendsto (fun n => dist (ev n x) (ev n y)) U (𝓝 (dist (q x) (q y))) := by
  simpa only [dist_eq_norm, map_sub] using lim_norm (x-y)

lemma eq_of_eventually {x y : Raw K} (h : ∀ᶠ n in U, ev n x = ev n y) : q x = q y :=
  dist_eq_zero.mp <| tendsto_nhds_unique (lim_dist x y)
    (tendsto_const_nhds.congr' (h.mono fun _ hn => (dist_eq_zero.mpr hn).symm))

lemma field : IsField (FieldOver K) := by
  refine ⟨⟨1,0,?_⟩, mul_comm, ?_⟩
  · intro h
    have := lim_norm (1 : Raw K)
    rw [map_one, h, norm_zero] at this
    exact one_ne_zero (tendsto_nhds_unique (by simp) this)
  · intro x hx
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨c,hc,hc'⟩ := exists_between (norm_pos_iff.mpr hx)
    have h := (lim_norm x).eventually (lt_mem_nhds hc')
    let y : Raw K := ⟨fun n => (ev n x)⁻¹, show Bnd _ from
      ⟨c⁻¹, h.mono fun n hn => (norm_inv _).trans_le (inv_anti₀ hc hn.le)⟩⟩

    refine ⟨q y, ?_⟩
    rw [← map_mul, ← map_one q]
    refine eq_of_eventually (h.mono fun n hn => ?_)
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (norm_pos_iff.mp (hc.trans hn))

instance : NormedField (FieldOver K) where
  __ := (field (K := K)).toField
  __ := (inferInstance : NormedCommRing (FieldOver K))
  norm_mul x y := by
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    rw [← map_mul]
    exact size_mul x y

instance [IsUltrametricDist K] : IsUltrametricDist (FieldOver K) where
  dist_triangle_max x y z := by
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    obtain ⟨z,rfl⟩ := surj z
    exact le_of_tendsto_of_tendsto' (lim_dist _ _)
      ((lim_dist _ _).max (lim_dist _ _)) (fun _ => IsUltrametricDist.dist_triangle_max ..)

def const : K →+* Raw K where
  toFun x := ⟨fun _ => x, const_bnd x⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance : NormedAlgebra K (FieldOver K) where
  __ := (q.comp const).toAlgebra
  norm_smul_le x y := by
    change ‖q (const x) * y‖ ≤ _
    rw [norm_mul, tendsto_nhds_unique (lim_norm (const x))
      (show Tendsto _ _ (𝓝 ‖x‖) from tendsto_const_nhds)]

open Polynomial

private lemma small_root [IsAlgClosed K] (p : K[X]) (hp : p.Monic)
    (h : 0 < p.natDegree) :
    ∃ x, p.eval x = 0 ∧ ‖x‖ ≤ max 1 ‖p.coeff 0‖ := by
  have e := congrArg norm ((IsAlgClosed.splits p).coeff_zero_eq_prod_roots_of_monic hp)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at e
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.mp h).ne'
  obtain ⟨m,hm⟩ := Multiset.exists_cons_of_mem ((mem_roots hp.ne_zero).mpr hx)
  by_contra! h'
  have one (l : Multiset K) (hl : l ⊆ p.roots) : 1 ≤ ‖l.prod‖ := by
    induction l using Multiset.induction with
    | empty => simp
    | cons y l ih =>
      rw [Multiset.prod_cons, norm_mul]
      have hy := (mem_roots hp.ne_zero).mp (hl (Multiset.mem_cons_self y l))

      exact one_le_mul_of_one_le_of_one_le ((le_max_left ..).trans (h' y hy).le)
        (ih (fun z hz => hl (Multiset.mem_cons_of_mem hz)))
  have lt := (le_max_right ..).trans_lt (h' x hx)
  rw [e, hm, Multiset.prod_cons, norm_mul] at lt
  exact lt.not_ge (le_mul_of_one_le_right (norm_nonneg _) (one m (by
    rw [hm]
    exact fun z hz => Multiset.mem_cons_of_mem hz)))

instance [IsAlgClosed K] : IsAlgClosed (FieldOver K) := by
  apply IsAlgClosed.of_exists_root
  intro p hp h
  have hl : p ∈ lifts q := by
    rw [lifts_iff_coeff_lifts]
    exact fun _ => surj _
  obtain ⟨P,rfl,-,hP⟩ := lifts_and_degree_eq_and_monic hl hp
  choose x hx hx' using fun n => small_root (P.map (ev n)) (hP.map _) (by
    rw [hP.natDegree_map, ← hP.natDegree_map q]
    exact natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible h))
  have hb : Bnd x := by
    obtain ⟨r,hr⟩ := bnd (P.coeff 0)
    simp only [coeff_map] at hx'
    exact ⟨max 1 r, hr.mono fun n hn => (hx' n).trans (max_le_max le_rfl hn)⟩
  let y : Raw K := ⟨x,hb⟩
  have he : P.eval y = 0 := by
    refine Raw.ext fun n => ?_
    rw [map_zero, ← eval_map_apply]
    exact hx n
  exact ⟨q y, by rw [eval_map_apply, he, map_zero]⟩

end OAI.ArithmeticGeometry.Langlands.FF.Extend.Ultra
