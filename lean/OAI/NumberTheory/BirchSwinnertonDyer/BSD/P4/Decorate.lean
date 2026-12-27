module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Flag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lucid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Combo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.North
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HighOn.Activation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeightAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo

/-!
# More on stamps, using the Polaris arch theorem

All designations with Gaussian Artin quotient are stamped.

When pulling a stamped sequence back along a Gaussian Artin sub-coefficient
of the quotient, *both* shorter sequences in the resulting flag are stamped.
Includes pulling direct sums back along a diagonal and the induction diagonal.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Common TruncPath
open scoped Analytic _root_.Matrix

section
variable {A B : Coeff}

/-- A low coefficient gives tickets with constant projection under **any**
arrow to a Gaussian Artin coefficient. -/
lemma IsLow.ticket (h : A.IsLow) (f : A ⟶ B) (k : B.KTrivial) (y : A.ι → ℤ) :
    Ticket A.archFil f (f.matrix *ᵥ y) := by
  obtain ⟨Y,s,M,hY,⟨e⟩⟩ := h.geometric
  -- Display the low via a 1-motive; transporting f, the semiabelian part
  -- dies by the local test.
  have hz : (f.matrix * e.matrix.inv) * M.ι.matrix = 0 :=
    (Lucid.cof Y).to_trivial Y.cof_primary.sound k
      ((f.isEquivariant.isKEquivariant.mul e.inv).mul M.ι.isEquivariant.isKEquivariant)
  have g := Stamp.of_oneMotive M
  obtain ⟨c⟩ := vouch_iff.mp g.vouch
  let x := e.matrix.val *ᵥ y
  have hx : e.matrix.inv *ᵥ x = y := by simp [x]
  apply (c.ticket (M.π.matrix *ᵥ x)).push e.inv
  · have le : c.F ≤ M.cof.archFil :=
      (Primary.arch_coupon ⟨_,Y.cof_primary⟩ ⟨_,M.cof_primary⟩ ⟨_,g.kTrivial.isPrimary⟩
        M.ι M.π g.split g.kTrivial c).ge.trans' le_sup_left
    exact fun _ h' => e.inv.archFil M.cof_primary h.isPrimary (le h')
  · intro z he
    obtain ⟨a, ha⟩ := (M.splitting.exact_iff (z-x)).mp (by rw [Matrix.mulVec_sub, he, sub_self])
    rw [← hx, ← sub_eq_zero, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub, ← ha,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hz, Matrix.zero_mulVec]

/-- For a Gaussian Artin quotient, designation and stamping are equivalent. -/
theorem Designated.stamp {C : Coeff} {i : A ⟶ B} {q : B ⟶ C}
    (h : Designated i q) (k : C.KTrivial) : Stamp i q := by
  rcases h.tag with ⟨a,b,c⟩|s
  · refine ⟨HighOn.enabled, h.split, b.sound, k,
      Vouch.from_tickets B.archFil (fun _ => Primary.arch_real ⟨_,b.isPrimary⟩) ?_ ?_⟩
    · exact fun _ hx => (Primary.arch_strict_left
        (A:=⟨_,a.isPrimary⟩) (B:=⟨_,b.isPrimary⟩) (Q:=⟨_,c.isPrimary⟩)
        ⟨i⟩ ⟨q⟩ h).le hx
    · intro j
      obtain ⟨y,e⟩ := h.split.some.surjective (Pi.single j 1)
      rw [← e]
      exact b.ticket q k y
  · exact s
end

variable {A B C D : Coeff} {i : A ⟶ B} {p : B ⟶ C}

private lemma Stamp.arch_left (h : Stamp i p) (ha : A.IsPrimary)
    {x} (hx : i.matrix.castInt ℂ *ᵥ x ∈ B.archFil) : x ∈ A.archFil :=
  (Primary.arch_strict_left (A:=⟨_,ha⟩) (B:=⟨_,h.isPrimary ha⟩)
    (Q:=⟨_,h.isPrimary_right⟩) ⟨i⟩ ⟨p⟩ h.designated).le hx

private lemma Stamp.arch_right (h : Stamp i p) (ha : A.IsPrimary)
    (x) : ∃ y ∈ B.archFil, p.matrix.castInt ℂ *ᵥ y = x := by
  have hc : x ∈ C.archFil := by
    rw [show C.archFil = ⊤ from Primary.arch_top ⟨_,h.isPrimary_right⟩ h.kTrivial.drWeights]
    trivial
  exact (Primary.arch_strict_right (A:=⟨_,ha⟩) (B:=⟨_,h.isPrimary ha⟩)
    (Q:=⟨_,h.isPrimary_right⟩) ⟨i⟩ ⟨p⟩ h.designated).ge hc

variable {B' C' : Coeff} {i' : A ⟶ B'} {p' : B' ⟶ C'}

private lemma stamp_strict (h : Stamp i p) (k : Stamp i' p') (ha : A.IsPrimary)
    {b : B' ⟶ B} (hi : i' ≫ b = i) {x}
    (hx : b.matrix.castInt ℂ *ᵥ x ∈ B.archFil) : x ∈ B'.archFil := by
  -- Remove the contribution of the Artin quotient.
  obtain ⟨y,hy,he⟩ := k.arch_right ha (p'.matrix.castInt ℂ *ᵥ x)
  let s : Matrix.Splitting (i'.matrix.castInt ℂ) (p'.matrix.castInt ℂ) :=
    k.split.some.map (Int.castRingHom ℂ)
  obtain ⟨z,hz⟩ := (s.exact_iff (x-y)).mp (by rw [Matrix.mulVec_sub, he, sub_self])
  have hz' := sub_mem hx (b.isEquivariant.isKEquivariant.archFil (k.isPrimary ha)
    (h.isPrimary ha) hy)
  rw [← Matrix.mulVec_sub, ← hz, Matrix.mulVec_mulVec, ← Matrix.castInt_mul,
    ← comp_matrix, hi] at hz'
  rw [← sub_add_cancel x y, ← hz]
  exact add_mem (i'.isEquivariant.isKEquivariant.archFil ha (k.isPrimary ha) (h.arch_left ha hz')) hy

lemma Stamp.across (h : Stamp i p) (k : Stamp i' p') (ha : A.IsPrimary)
    {u : C' ⟶ C} {v : C ⟶ D} (s : Matrix.Splitting u.matrix v.matrix)
    {b : B' ⟶ B} (hi : i' ≫ b = i) (hp : b ≫ p = p' ≫ u)
    (hd : D.KTrivial) : Stamp b (p ≫ v) := by
  refine ⟨h.on, flag_split h.split.some k.split.some s hi hp, h.sound, hd, ?_⟩
  obtain ⟨c⟩ := vouch_iff.mp h.vouch
  have le : c.F ≤ B.archFil :=
    (Primary.arch_coupon ⟨_,ha⟩ ⟨_,h.isPrimary ha⟩ ⟨_,h.isPrimary_right⟩
      i p h.split h.kTrivial c).ge.trans' le_sup_left
  refine Vouch.from_tickets c.F (fun _ => c.real)
    (fun _ hx => stamp_strict h k ha hi (le hx)) (fun j => ?_)
  obtain ⟨x,hx⟩ := s.surjective (Pi.single j 1)
  obtain ⟨w,hw,t⟩ := c.ticket x
  exact ⟨w, hw, fun _ => by rw [comp_matrix, ← Matrix.mulVec_mulVec, t, hx]⟩

/-- Given a sub-coefficient of the quotient (short exact), pass to a
flag with both shorter sequences stamped. -/
lemma Stamp.flag (h : Stamp i p) (ha : A.IsPrimary)
    {u : C' ⟶ C} {v : C ⟶ D} (s : Matrix.Splitting u.matrix v.matrix)
    (hc : C'.KTrivial) (hd : D.KTrivial) :
    ∃ (B' : Coeff) (i' : A ⟶ B') (p' : B' ⟶ C') (b : B' ⟶ B),
      Stamp i' p' ∧ Stamp b (p ≫ v) ∧ i' ≫ b = i ∧ b ≫ p = p' ≫ u := by
  obtain ⟨B',i',p',b,e,hi,hp⟩ := exists_pull_ses h.split u
  have k := h.pull b e u hi hp hc
  exact ⟨_,_,_,_,k, h.across k ha s hi hp hd, hi,hp⟩

namespace Induction

/-- Pull the induced extension back along the diagonal in the quotient.
The result is also the pushout along the diagonal in the kernel. -/
lemma diag_flag (h : Stamp i p) (ha : A.IsPrimary) :
    ∃ (B' : Coeff) (i' : induced A ⟶ B') (p' : B' ⟶ C)
      (b : B' ⟶ induced B) (d : B ⟶ B'),
      Stamp i' p' ∧ Stamp b (map p ≫ diff C) ∧
      i' ≫ b = map i ∧ b ≫ map p = p' ≫ diag C ∧
      d ≫ b = diag B ∧ i ≫ d = diag A ≫ i' ∧ d ≫ p' = p := by
  have hd : C.gauss.KTrivial :=
    fun ℓ g hg => by rw [gauss_act_mem _ _ hg, h.kTrivial ℓ g hg]
  obtain ⟨_,_,_,_,_,k,u,v,w,i,j⟩ := diag_pull (stamp h ha) h.kTrivial
  exact ⟨_,_,_,_,_,k,(stamp h ha).across k (primary ha) (diagSplit C) u v hd,u,v,w,i,j⟩

end Induction

variable (A)

/-- The simpler diagonal for a direct sum. -/
def sumDiagSplit :
    Matrix.Splitting (inl A A + inr A A).matrix (fst A A - snd A A).matrix where
  r := (snd A A).matrix
  s := (inl A A).matrix
  zero := by
    rw [← comp_matrix]
    simp [Preadditive.add_comp, Preadditive.comp_sub]
  ri := by rw [← comp_matrix]; simp [Preadditive.add_comp]
  ps := by rw [← comp_matrix]; simp [Preadditive.comp_sub]
  id := by
    rw [← comp_matrix, ← comp_matrix, ← add_matrix, ← id_matrix,
      ← fst_inl_add_snd_inr, Preadditive.comp_add, Preadditive.sub_comp]
    congr 1
    abel

open Induction

/-- Induction of restriction on primaries. -/
@[expose, instance_reducible] def _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.induced (Y : Primary) : Primary :=
  ⟨Induction.induced Y.obj, primary Y.property⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
