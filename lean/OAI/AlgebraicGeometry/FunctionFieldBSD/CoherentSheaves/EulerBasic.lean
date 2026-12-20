module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Grothendieck
public import OAI.NumberTheory.Transcendence.Geo.QC.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Finiteness

/-!
# Euler characteristics: basic lemmas
-/

public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}}

section Proper

variable {R : Type} [CommRing R] [IsNoetherianRing R] {M : X.Mod}

lemma FP.finite_H (h : M.FP) (f : X ⟶ Sp R) [IsProper f] (i : ℤ) :
    letI := M.scalar f.spSections
    Module.Finite R (M.H i) :=
  QC.FiniteFor.finite_H (OAI.NumberTheory.Transcendence.PeriodRelations.Proper.finite_proper f) h i

lemma FP.finite_sections (h : M.FP) (f : X ⟶ Sp R) [IsProper f] :
    letI := Module.compHom M.Sections f.spSections
    Module.Finite R M.Sections :=
  QC.FiniteFor.sections (OAI.NumberTheory.Transcendence.PeriodRelations.Proper.finite_proper f) h

end Proper

lemma H_vanish [NoetherianSpace X] (M : X.Mod) {d : ℕ} (hd : Order.krullDim X ≤ d)
    {i : ℤ} (hi : d < i) : Subsingleton (M.H i) :=
  M.ab.vanishing_of_dim hd hi

lemma H_vanish_of_support [NoetherianSpace X] (M : X.Mod) (n : ℕ)
    (hs : ∀ x : X, n ≤ Order.height x → Subsingleton (M x))
    {i : ℤ} (hi : n ≤ i) : Subsingleton (M.H i) :=
  M.ab.vanishing_of_support n hs i hi

lemma _root_.AlgebraicGeometry.Scheme.Hom.noetherian_dom {Y : Scheme.{0}}
    (f : X ⟶ Y) [AlgebraicGeometry.IsNoetherian Y]
    [LocallyOfFiniteType f] [QuasiCompact f] : AlgebraicGeometry.IsNoetherian X :=
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  ⟨⟩

variable {k : Type} [Field k] {M N : X.Mod} (f : X ⟶ Sp k)

lemma _root_.AlgebraicGeometry.Scheme.Hom.exists_krullDim_le
    [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ d : ℕ, Order.krullDim X ≤ d := by
  have := f.noetherian_dom
  have h := f.topologicalKrullDim_lt_top
  rw [Scheme.topologicalKrullDim_eq] at h
  generalize Order.krullDim X = d at *
  induction d with
  | bot => exact ⟨0,bot_le⟩
  | coe n =>
    induction n with
    | top => exact (lt_irrefl _ h).elim
    | coe n => exact ⟨n,le_rfl⟩

lemma Equiv.h_eq (e : M.Equiv N) (i : ℤ) : M.h f i = N.h f i := by
  let := M.scalar f.spSections
  let := N.scalar f.spSections
  exact (LinearEquiv.ofBijective (e.toHom.HLinear f.spSections i)
    (e.toHom.bijective_H (fun x => (e x).bijective) i)).finrank_eq

lemma Equiv.euler_eq (e : M.Equiv N) : M.euler f = N.euler f := by
  simp only [euler, e.h_eq]

lemma finrank_sections (M : X.Mod) :
    letI := Module.compHom M.Sections f.spSections
    Module.finrank k M.Sections = M.h f 0 := by
  let := Module.compHom M.Sections f.spSections
  let := M.scalar f.spSections
  exact (M.hZeroLinear f.spSections).finrank_eq

lemma h_eq_zero {i : ℤ} (hh : Subsingleton (M.H i)) : M.h f i = 0 :=
  letI := M.scalar f.spSections
  Module.finrank_zero_of_subsingleton

lemma FP.h_eq_zero_iff (hM : M.FP) [IsProper f] (i : ℤ) :
    M.h f i = 0 ↔ Subsingleton (M.H i) :=
  letI := M.scalar f.spSections
  have := hM.finite_H f i
  Module.finrank_zero_iff

lemma FP.h_zero_eq_zero_iff (hM : M.FP) [IsProper f] :
    M.h f 0 = 0 ↔ Subsingleton M.Sections := by
  rw [hM.h_eq_zero_iff f]
  exact ⟨fun _ => M.hZero.injective.subsingleton, fun _ => M.hZero.surjective.subsingleton⟩

lemma h_neg (M : X.Mod) {i : ℤ} (hi : i < 0) : M.h f i = 0 :=
  h_eq_zero f (M.H_neg hi)

lemma h_vanish (M : X.Mod) [NoetherianSpace X]
    {d : ℕ} (hd : Order.krullDim X ≤ d) {i : ℤ} (hi : d < i) : M.h f i = 0 :=
  h_eq_zero f (M.H_vanish hd hi)

lemma euler_eq_sum_of_vanish (d : ℕ) (hd : ∀ i : ℕ, d ≤ i → M.h f i = 0) :
    M.euler f = ∑ i ∈ Finset.range d, (-1)^i * (M.h f i : ℤ) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  simp only [Finset.mem_coe, Finset.mem_range]
  exact lt_of_not_ge fun h => hi (by simp [hd i h])

lemma euler_eq_sum [NoetherianSpace X] (M : X.Mod)
    {d : ℕ} (hd : Order.krullDim X ≤ d) :
    M.euler f = ∑ i ∈ Finset.range (d+1), (-1)^i * (M.h f i : ℤ) :=
  euler_eq_sum_of_vanish f _ (fun _ hi => M.h_vanish f hd (by omega))

lemma euler_of_acyclic (ha : M.Acyclic) : M.euler f = M.h f 0 := by
  rw [euler_eq_sum_of_vanish f 1 (fun _ hi => h_eq_zero f (ha _ (by omega)))]
  simp

lemma euler_dim_zero [NoetherianSpace X] (M : X.Mod)
    (hd : Order.krullDim X ≤ 0) : M.euler f = M.h f 0 := by
  simpa using M.euler_eq_sum f (d := 0) hd

lemma euler_dim_one [NoetherianSpace X] (M : X.Mod)
    (hd : Order.krullDim X ≤ 1) : M.euler f = M.h f 0 - (M.h f 1 : ℤ) := by
  simpa [Finset.sum_range_succ,sub_eq_add_neg] using M.euler_eq_sum f (d := 1) hd

lemma euler_dim_two [NoetherianSpace X] (M : X.Mod)
    (hd : Order.krullDim X ≤ 2) :
    M.euler f = M.h f 0 - (M.h f 1 : ℤ) + M.h f 2 := by
  simpa [Finset.sum_range_succ,sub_eq_add_neg] using M.euler_eq_sum f (d := 2) hd

variable [IsProper f]

lemma h_pi {ι : Type} [Fintype ι] {D : ι → X.Mod} (hD : ∀ j, (D j).FP) (i : ℤ) :
    (pi D).h f i = ∑ j, (D j).h f i := by
  let := (pi D).scalar f.spSections
  let := fun j => (D j).scalar f.spSections
  have := fun j => (hD j).finite_H f i
  exact (piHLinear D f.spSections i).finrank_eq.trans (Module.finrank_pi_fintype k)

lemma euler_pi {ι : Type} [Fintype ι] {D : ι → X.Mod} (hD : ∀ j, (D j).FP) :
    (pi D).euler f = ∑ j, (D j).euler f := by
  have := f.noetherian_dom
  obtain ⟨d,hd⟩ := f.exists_krullDim_le
  simp only [euler_eq_sum f _ hd, h_pi f hD, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_comm

namespace ShortExact

variable {L : X.Mod} {u : L.Hom M} {v : M.Hom N}

open Module (finrank)

private lemma dim {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module k A] [Module k B] [Module k C] [Module.Finite k B]
    (a : A →ₗ[k] B) (b : B →ₗ[k] C) (h : Exact a b) :
    finrank k B = finrank k a.range + finrank k b.range := by
  rw [← h.linearMap_ker_eq, add_comm, b.finrank_range_add_finrank_ker]

variable (s : ShortExact u v) (hL : L.FP) (hN : N.FP)
include s hL hN

/-- Dimensions of images in the long exact sequence. -/
lemma h_split :
    ∃ a b c : ℤ → ℕ, ∀ i, L.h f i = c (i-1) + a i ∧
      M.h f i = a i + b i ∧ N.h f i = b i + c i := by
  let α := f.spSections
  let := L.scalar α
  let := M.scalar α
  let := N.scalar α
  have fl := hL.finite_H f
  have fn := hN.finite_H f
  let c (i : ℤ) := finrank k (s.connLinear (i := i) α rfl).range
  refine ⟨fun i => finrank k (u.HLinear α i).range,
    fun i => finrank k (v.HLinear α i).range, c, fun i => ?_⟩
  have := Cx.finite_middle (u.HLinear α i) (v.HLinear α i) (s.les.mid i) (fl i) (fn i)
  refine ⟨?_, dim _ _ (s.les.mid i),
    dim (v.HLinear α i) (s.connLinear α rfl) (s.les.right rfl)⟩
  have left (j : ℤ) : L.h f (j+1) = c j + finrank k (u.HLinear α (j+1)).range :=
    dim (s.connLinear (i := j) α rfl) _ (s.les.left rfl)
  have t := left (i-1)
  rw [sub_add_cancel] at t
  exact t

lemma h_le (i : ℤ) : M.h f i ≤ L.h f i + N.h f i := by
  obtain ⟨a,b,c,g⟩ := s.h_split f hL hN
  have := g i
  omega

lemma h_left_le (i : ℤ) : L.h f i ≤ N.h f (i-1) + M.h f i := by
  obtain ⟨a,b,c,g⟩ := s.h_split f hL hN
  have := g i; have := g (i-1)
  omega

lemma h_right_le (i : ℤ) : N.h f i ≤ M.h f i + L.h f (i+1) := by
  obtain ⟨a,b,c,g⟩ := s.h_split f hL hN
  have := g i
  have e := (g (i+1)).1; rw [add_sub_cancel_right] at e
  omega

lemma h_zero_eq (hz : L.h f 1 = 0) :
    M.h f 0 = L.h f 0 + N.h f 0 := by
  obtain ⟨a,b,c,g⟩ := s.h_split f hL hN
  have e := g 0; rw [zero_sub] at e
  have e' := (g 1).1; rw [sub_self] at e'
  have := g (-1)
  have := N.h_neg f (i := -1) (by decide)
  omega

lemma euler_add : M.euler f = L.euler f + N.euler f := by
  have := f.noetherian_dom
  obtain ⟨d,hd⟩ := f.exists_krullDim_le
  obtain ⟨a,b,c,g⟩ := s.h_split f hL hN
  let t (i : ℕ) := (-1)^i * (c (i-1) : ℤ)
  have hz : t 0 = 0 := by
    have e := (g (-1)).2.2
    rw [N.h_neg f (by decide)] at e
    simp [t, show c (-1) = 0 by omega]
  have hd' : t (d+1) = 0 := by
    have e := (g (d+1)).1
    rw [L.h_vanish f hd (by omega), add_sub_cancel_right] at e
    simp [t, show c d = 0 by omega]
  rw [M.euler_eq_sum f hd,L.euler_eq_sum f hd,N.euler_eq_sum f hd,eq_comm,
    ← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl ?_)
    ((Finset.sum_range_sub' t (d+1)).trans (by rw [hz,hd',sub_self]))
  intro i _
  rw [(g i).1,(g i).2.1,(g i).2.2]
  simp only [t,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,pow_succ]
  ring

end ShortExact

end OAI.NumberTheory.Transcendence.ModSh
