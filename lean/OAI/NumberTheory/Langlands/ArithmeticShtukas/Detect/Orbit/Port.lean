module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.Screen
public import OAI.NumberTheory.Langlands.Price.MassDef
public import OAI.NumberTheory.Langlands.IsCharge
import OAI.NumberTheory.Langlands.TriCat.TriShift
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Screen of priced slots

Starting point for sweeps: root reading, near-full signal at unit mass
and arbitrarily narrow phase band, in some slot. Can shift into a band of
our choice of length one. Since root permutes to its negative (cube
symmetry), can arrange *positive* signal; no auxiliary signs needed when
tracking.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit

abbrev Ports {ι : Type} (C : ι → TriCat.{0}) :=
  Σ i, (C i).Obj

/-- Interval on each slot. -/
def phase {ι : Type} {C : ι → TriCat.{0}} (P : ∀ i, Price (C i))
    (X : Ports C) (a b : ℝ) : Prop :=
  (P X.1).Icc a b X.2

variable {E G ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : ι → TriCat.{0}}

structure Instrument (P : ∀ i, Price (C i)) (S : Screen E (Ports C)) : Prop where
  mass (i X) : S.m ⟨i,X⟩ = (P i).mass X
  charge (σ w i) : IsCharge (fun X => S.pin σ w ⟨i,X⟩)
  phase_perm (X σ a b) : phase P X a b → phase P (S.perm σ X) a b
  rescale (X a b) : phase P X a b → ∀ t : ℝ, 0 < t →
    ∃ Y, phase P Y a b ∧ S.m Y = t * S.m X ∧
      ∀ σ w, S.pin σ w Y = t * S.pin σ w X


variable {P : ∀ i, Price (C i)} {S : Screen E (Ports C)}
  {r : Reading E (Ports C)}

lemma Instrument.span_charge (I : Instrument P S) (h : r ∈ S.span) (w i) :
    IsCharge (fun X => r w ⟨i,X⟩) := by
  induction h using Submodule.span_induction with
  | mem _ hr => obtain ⟨_,rfl⟩ := hr; exact I.charge ..
  | zero => intro _ _ _ _; simp
  | add _ _ _ _ u v =>
    intro _ _ _ t
    simp [u t,v t]
    ring
  | smul _ _ _ u =>
    intro _ _ _ t
    simp [u t,mul_add]

lemma Instrument.scale (I : Instrument P S) (X a b) (h : phase P X a b) {t : ℝ} (ht : 0 < t) :
    ∃ Y, phase P Y a b ∧ S.m Y = t * S.m X ∧
      ∀ r ∈ S.span, ∀ w, r w Y = t * r w X := by
  obtain ⟨Y,y,m,s⟩ := I.rescale X a b h t ht
  refine ⟨Y,y,m,fun r hr w => ?_⟩
  induction hr using Submodule.span_induction with
  | mem _ hr => obtain ⟨_,rfl⟩ := hr; exact s ..
  | zero => simp
  | add _ _ _ _ u v => simp [u,v,mul_add]
  | smul _ _ _ u => simp [u]; ring

private lemma from_centered {C : TriCat.{0}} (P : Price C) {f : C → ℝ}
    (hc : IsCharge f) {δ K : ℝ} (hd : 0 < δ)
    (h : ∀ φ, |φ| ≤ 1/2 → ∀ Y, P.Icc (φ-δ) (φ+δ) Y → |f Y| ≤ K * P.mass Y)
    (X : C) : |f X| ≤ K * P.mass X := by
  refine P.induction_centered (motive := fun X => |f X| ≤ K * P.mass X) hd ?_ ?_ X
  · intro p Y y
    have along (n : ℤ) :
        P.Ioc (p+n-δ) (p+n+δ) (C.shift Y n) ∧
        |f (C.shift Y n)| = |f Y| ∧ P.mass (C.shift Y n) = P.mass Y := by
      revert n
      apply TriCat.shift_ind
      · simpa using y
      · intro n
        have s := C.susp_shift Y n
        unfold Cuts.Ioc
        rw [Int.cast_add,Int.cast_one,
          show p+(n+1)-δ = p+n-δ+1 by ring, show p+(n+1)+δ = p+n+δ+1 by ring,
          P.high_susp s,P.low_susp s,hc.susp s,P.mass_susp s,abs_neg]
    let n := -⌊p+1/2⌋
    have w : |p+n| ≤ 1/2 := by
      unfold n
      rw [abs_le,Int.cast_neg]
      constructor
      · linarith [Int.floor_le (p+1/2)]
      · linarith [Int.lt_floor_add_one (p+1/2)]
    obtain ⟨⟨g,l⟩,u,v⟩ := along n
    rw [← u,← v]
    exact h _ w _ ⟨P.high_ge g,l⟩
  · intro _ _ _ _ t x y
    rw [P.mass_split t,hc t.ext,mul_add]
    exact (abs_add_le ..).trans (add_le_add x y)

lemma Instrument.extremize (I : Instrument P S) (hr : r ∈ S.span)
    {w : E} (hw : S.size (r w) = 1)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ φ, |φ| ≤ 1/2 ∧ ∃ X, phase P X (φ-δ) (φ+δ) ∧ S.m X = 1 ∧ 1-ε < |r w X| := by
  by_contra! h
  have k : S.size (r w) ≤ 1-ε := by
    refine Screen.size_le (by linarith) ?_
    rintro ⟨i,X⟩
    rw [I.mass]
    apply from_centered _ (I.span_charge hr w i) hd
    intro φ hp Y y
    rw [← I.mass]
    rcases (S.nonneg ⟨i,Y⟩).eq_or_lt with z|p
    · simpa [← z] using (S.finite hr w).abs_le ⟨i,Y⟩
    obtain ⟨Z,q,m,s⟩ := I.scale ⟨i,Y⟩ _ _ y (inv_pos.mpr p)
    have u := h φ hp Z q (m.trans (inv_mul_cancel₀ p.ne'))
    rw [s r hr,abs_mul,abs_of_pos (inv_pos.mpr p)] at u
    rwa [mul_comm, ← inv_mul_le_iff₀ p]
  linarith

namespace Screen.Cube

open Equiv

variable {T : G → E → E} {l : G → ℝ} {W : Set E} {D n : ℕ}

section
variable {O : Type} {S : Screen E O} (Q : S.Cube T l W D n)

lemma run (b : Q.J → Bool) :
    ∃ σ, ∀ w X, ∑ j, Extract.sign (b j) * Q.axis j w (S.perm σ X) = Q.root w X := by
  obtain ⟨τ,h⟩ := Q.permute b
  exact ⟨τ⁻¹,fun w X =>
    (h w _).trans (S.paired Q.mem τ _ (mul_inv_cancel _) w X)⟩

lemma negate :
    ∃ σ τ, ∀ w X, Q.root w (S.perm τ (S.perm σ X)) = -Q.root w X := by
  obtain ⟨σ,h⟩ := Q.run (fun _ => true)
  obtain ⟨τ,k⟩ := Q.permute (fun _ => false)
  exact ⟨σ,τ,fun w X => by rw [← k,← h w X]; simp [Extract.sign]⟩

lemma bound (X) : |Q.root Q.w X| ≤ S.m X := by
  simpa [Q.size_eq] using (S.finite Q.mem Q.w).abs_le X
end

theorem witness (Q : S.Cube T l W D n) (I : Instrument P S)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ φ, |φ| ≤ 1/2 ∧ ∃ i X,
      (P i).Icc (φ-δ) (φ+δ) X ∧ (P i).mass X = 1 ∧ 1-ε < Q.root Q.w ⟨i,X⟩ := by
  obtain ⟨φ,h,X,x,m,f⟩ := I.extremize Q.mem Q.size_eq hd he he'
  refine ⟨φ,h,?_⟩

  rcases lt_abs.mp f with k|k
  · exact ⟨X.1,X.2,x,(I.mass ..).symm.trans m,k⟩
  · obtain ⟨σ,τ,s⟩ := Q.negate
    let Y := S.perm τ (S.perm σ X)
    have m' : S.m Y = 1 := by simp only [Y,S.m_perm,m]
    exact ⟨Y.1,Y.2,I.phase_perm _ _ _ _ (I.phase_perm _ _ _ _ x),
      (I.mass ..).symm.trans m',k.trans_eq (s _ _).symm⟩

end Screen.Cube
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit
