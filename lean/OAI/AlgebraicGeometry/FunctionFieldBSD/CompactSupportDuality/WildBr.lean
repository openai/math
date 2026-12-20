module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Scalar
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Trace
import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Witt

/-!
# Geometric p-primary vanishing

The map Cartier minus identity is onto Laurent polynomials:
Cartier decreases the radius of a symmetric exponent interval
until reaching constants, and we solve there by Lang. Thus the
étale cokernel of multiplication by p on units has vanishing H¹,
so geometric H²(Gm) has no p-torsion.
-/

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel LaurentPolynomial

variable (p : ℕ) [Fact p.Prime]

private lemma coker (c : k p) :
    ∃ y, (seed_geo p).C₁ y = C c := by
  obtain ⟨b,rfl⟩ := lang_ak p 1 one_pos c
  refine ⟨(C b)^p, ?_⟩
  change _ = C (b - b^p)
  rw [Syn.PB.C₁_apply, Syn.PB.π_pow,map_sub,map_pow]

private lemma coeff_geo (x : Gg p) (i : ℤ) :
    ((seed_geo p).π x).coeff i ^ p = x.coeff (p * i) := by
  have h : (seed_geo p).π x = (pbGg p).π x :=
    (pbGg p).π_map (.id _) (seed_geo p) (by simp [cG,Gmap_T]) x
  rw [h]
  exact coeff_π_laurent p x i

private lemma onto : Surjective (seed_geo p).C₁ := by
  intro x
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ∀ i : ℤ, n < i.natAbs → x.coeff i = 0 :=
    ⟨x.coeff.support.sup Int.natAbs, fun _ hi => by
      by_contra h; exact hi.not_ge (Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.mpr h))⟩
  induction n generalizing x with
  | zero =>
    have : x = C (x.coeff 0) := by
      ext i
      by_cases h : i = 0
      · simp [h]
      · simp [hn i (by omega), h]
    rw [this]
    exact coker ..
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih ((seed_geo p).π x) (by
      intro i hi
      apply (pow_eq_zero_iff (NeZero.ne p)).mp
      rw [coeff_geo, hn]
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      have : 2 * i.natAbs ≤ p * i.natAbs :=
        Nat.mul_le_mul_right _ (Fact.out : p.Prime).two_le
      omega)
    exact ⟨y - x, by rw [map_sub, hy, Syn.PB.C₁_apply, sub_sub_cancel]⟩

private lemma detect {S : Site} {A B D E : AbSh S}
    {f : A.Hom B} {g : B.Hom D} {k : D.Hom E}
    (h : AbSh.ExactFour f g k)
    (v : Subsingleton (D.H 1))
    (w : Surjective k.arrow.onGlobal)
    (x : A.H 2) (hx : f.H 2 x = 0) :
    x = 0 := by
  obtain ⟨x,rfl⟩ := (h.fst.les.left (i := 1) (j := 2) rfl x).mp hx
  obtain ⟨x,rfl⟩ := (h.snd.les.left (i := 0) (j := 1) rfl x).mp (Subsingleton.elim ..)
  obtain ⟨x,rfl⟩ := E.hZero.surjective x
  obtain ⟨x,rfl⟩ := w x
  have : E.hZero (k.arrow.onGlobal x) = k.H 0 (D.hZero x) := (k.H_hZero x).symm
  rw [this,(h.snd.les.right _).apply_apply_eq_zero,map_zero]

private lemma section_surj {R : Type} [CommRing R] {s : G p →+* R}
    (h : Seed s) (hs : Surjective h.C₁)
    (e : Locus (Sp.pt s).hom) :
    Surjective ((wild p).et e).arrow.onGlobal := by
  intro x
  obtain ⟨x,rfl⟩ := (Law.sections (scalar p) s).surjective x
  obtain ⟨y,rfl⟩ := hs x
  exact ⟨_,wild_sections h e y⟩

public lemma wild_br [QCEt] [Syn.Cartier] : WildBr p := by
  intro x hx
  apply detect (Law.Four.et locusG (wild_four p)) (ga_vanish _ (by decide))
    (section_surj p (seed_geo p) (onto p) locusG) x
  rw [power_et,H_nsmul]
  exact hx

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
