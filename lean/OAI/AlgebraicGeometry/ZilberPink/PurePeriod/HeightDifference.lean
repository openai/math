module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveHeightPoint

/-!
# Totems: pricing a formal difference
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Arith
open Analytic AG Set _root_.AlgebraicGeometry.PSpace

variable {ι κ : Type}

structure HeightDifference (ι κ : Type) where
  A : ι → ℂ
  B : κ → ℂ
  na : A ≠ 0
  nb : B ≠ 0

namespace HeightDifference
variable (T : HeightDifference ι κ) (U : HeightDifference ι κ)

def heightDiff := alt T.B - alt T.A

def turn (c : ℂ) (n : c ≠ 0) : HeightDifference ι κ :=
  ⟨c • T.A,T.B,smul_ne_zero n T.na,T.nb⟩

def crossCoordinates : ((ι × κ) ⊕ (ι × κ)) → ℂ :=
  Sum.elim (tie T.A U.B) (tie U.A T.B)

lemma crossCoordinates_ne : T.crossCoordinates U ≠ 0 :=
  fun h => tie_ne T.na U.nb (funext fun i => congrFun h (Sum.inl i))

abbrev front (u a : ℂ) := a • u • T.A
abbrev back (a : ℂ) := a • T.B

lemma crossCoordinates_scale (u a b : ℂ) :
    (a*b*u) • T.crossCoordinates U =
      Sum.elim (tie (T.front u a) (U.back b)) (tie (U.front u b) (T.back a)) := by
  ext (i|i) <;> simp [crossCoordinates,tie,front,back] <;> ring

variable [Finite ι] [Finite κ]

def Clear (u : ℂ) : Prop :=
  u ≠ 0 ∧ ∃ a, a ≠ 0 ∧ QPt (T.front u a) ∧ QPt (T.back a)

variable {T U} {u : ℂ}

lemma Clear.seen (h : T.Clear u) : Seen T.A ∧ Seen T.B := by
  obtain ⟨n,a,m,r,s⟩ := h
  exact ⟨seen_qpt (mul_ne_zero m n) (by rw [mul_smul]; exact r),seen_qpt m s⟩

lemma Clear.crossCoordinates (h : T.Clear u) (k : U.Clear u) : Seen (T.crossCoordinates U) := by
  obtain ⟨n,a,na,p,q⟩ := h
  obtain ⟨_,b,nb,r,s⟩ := k
  apply seen_qpt (mul_ne_zero (mul_ne_zero na nb) n)
  rw [crossCoordinates_scale]
  rw [qpt_pi_iff] at p q r s ⊢
  rintro (i|i)
  · exact qpt_complex.mpr (mul_mem (qpt_complex.mp (p i.1)) (qpt_complex.mp (s i.2)))
  · exact qpt_complex.mpr (mul_mem (qpt_complex.mp (r i.1)) (qpt_complex.mp (q i.2)))

lemma Clear.turn (h : T.Clear u) {c} (n : c ≠ 0) :
    (T.turn c⁻¹ (inv_ne_zero n)).Clear (u * c) := by
  obtain ⟨m,a,na,p,q⟩ := h
  refine ⟨mul_ne_zero m n,a,na,?_,q⟩
  change QPt (a • (u * c) • c⁻¹ • T.A)
  rwa [mul_smul,smul_inv_smul₀ n]

lemma Clear.turn_heightDiff (h : T.Clear u) {c} (n : c ≠ 0) :
    (T.turn c n).heightDiff = T.heightDiff :=
  congrArg (alt T.B - ·) (alt_smul h.seen.1 n)

lemma Clear.adjust (h : T.Clear u) {c : ℂ} (n : c ≠ 0) (q : QPt c) :
    T.Clear (c * u) := by
  obtain ⟨m,a,na,p,r⟩ := h
  refine ⟨mul_ne_zero n m,a,na,?_,r⟩
  rw [front,mul_smul,smul_comm a c,qpt_pi_iff]
  exact fun i => qpt_complex.mpr
    (mul_mem (qpt_complex.mp q) (qpt_complex.mp (qpt_pi_iff.mp p i)))

lemma floor (h : T.Clear u) {μ : Type} [Finite μ] {p : CP μ} (q : QPt p)
    {v} (r : Rep p v) (f : μ × ι → κ)
    (e : T.B ∘ f = tie v T.A) :
    elev p ≤ T.heightDiff := by
  have t := alt_proj h.seen.2 f
  rw [e, alt_tie (seen_rep r q) h.seen.1 (CP.rep_ne_zero r) T.na] at t
  rw [elev_eq r q,heightDiff]
  exact le_sub_iff_add_le.mpr t

open Filter

variable {X : Type} [Var X]

def RegularScale (P : X → HeightDifference ι κ) (v : X → ℂ) (x : X) : Prop :=
  v x ≠ 0 ∧ ∃ a : X → ℂ, a x ≠ 0 ∧
    MorphAt (fun y => (P y).front (v y) (a y)) x ∧
    MorphAt (fun y => (P y).back (a y)) x

lemma crossCoordinates_local {P Q : X → HeightDifference ι κ} {v : X → ℂ} {x : X}
    (h : RegularScale P v x) (k : RegularScale Q v x) :
    ∃ c : X → ℂ, c x ≠ 0 ∧ MorphAt (fun y => c y • (P y).crossCoordinates (Q y)) x := by
  obtain ⟨n,a,na,p,q⟩ := h
  obtain ⟨_,b,nb,r,s⟩ := k
  refine ⟨fun y => a y * b y * v y,mul_ne_zero (mul_ne_zero na nb) n,?_⟩
  simp_rw [crossCoordinates_scale]
  apply MorphAt.pi
  rintro (i|i)
  · exact (p.apply i.1).mul (s.apply i.2)
  · exact (r.apply i.1).mul (q.apply i.2)

end HeightDifference
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
