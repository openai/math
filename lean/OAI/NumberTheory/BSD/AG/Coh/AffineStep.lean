module

public import OAI.NumberTheory.BSD.AG.Coh.Basic
public import OAI.NumberTheory.BSD.AG.QC.Defs
public import OAI.NumberTheory.BSD.AG.Space.Affine
import OAI.NumberTheory.BSD.AG.Coh.Restrict
import OAI.NumberTheory.BSD.AG.Space.Prime
import Mathlib.Tactic.Ring

/-!
# From section localization to affine vanishing

This is the induction argument for affine vanishing. We isolate the
one input from affine QC theory as `AffineΓ`: the base change lemma for
sections. (Only needed along principal localizations.) That input will
be supplied separately.

For a positive degree cohomology class, the scalars f such that the
class dies on D(f) form an ideal. Closure under addition comes from
Mayer–Vietoris, by induction in degree. In degree one we need the fact
that sections on D(fg) come from D(f) and D(g), for coprime f,g;
this follows immediately from the base change lemma and elementary
algebra. Then the ideal is the unit ideal since every class dies locally.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.AG.Sh

/-- Section base change on affines, input to the induction. -/
@[expose]
public def AffineΓ : Prop :=
  ∀ {X Y : Space} [Affine X] [Affine Y] {M : Sh X} {N : Sh Y} {f : Hom Y X}
    {a : Map f M N}, M.QC → a.IsPull → BC a.Γ

open Function

section Algebra
variable {R A B S : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing S]

private theorem fractions [Algebra R S] {f g : R} (h : IsCoprime f g)
    [IsLocalization.Away (f*g) S]
    (a : R →+* A) (b : R →+* B) (i : A →+* S) (j : B →+* S)
    (hf : IsUnit (a f)) (hg : IsUnit (b g))
    (hi : ∀ r, i (a r) = algebraMap R S r) (hj : ∀ r, j (b r) = algebraMap R S r)
    (s : S) : ∃ u v, s = i u + j v := by
  obtain ⟨n,x,hx⟩ := IsLocalization.Away.surj (f*g) s
  obtain ⟨c,d,e⟩ : IsCoprime (f^n) (g^n) := h.pow
  obtain ⟨u,hu⟩ := (hf.pow n).dvd (a := a (x*d))
  obtain ⟨v,hv⟩ := (hg.pow n).dvd (a := b (x*c))
  refine ⟨u,v,((IsLocalization.Away.algebraMap_isUnit (S := S) (f*g)).pow n).mul_right_cancel ?_⟩
  have eu := congrArg i hu
  have ev := congrArg j hv
  rw [hi, map_mul i, map_pow, hi] at eu
  rw [hj, map_mul j, map_pow, hj] at ev
  have ex : x = x*c * f^n + x*d * g^n := by rw [mul_assoc,mul_assoc, ← mul_add, e, mul_one]
  rw [hx, ex, map_add, map_mul _ (x*c), map_mul _ (x*d), ev, eu, map_pow, map_pow,
    map_mul, mul_pow]
  ring

end Algebra

section Split
variable {R A B S M N P Q : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing S]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
  [Module R M] [Module A N] [Module B P] [Module S Q]
  {a : R →+* S} {i : A →+* S} {j : B →+* S}

private theorem split_sections
    (e : M →ₛₗ[a] Q) (c : N →ₛₗ[i] Q) (d : P →ₛₗ[j] Q) (he : BC e)
    (hc : ∀ x, ∃ y, c y = e x) (hd : ∀ x, ∃ z, d z = e x)
    (h : ∀ s, ∃ u v, s = i u + j v) :
    Surjective (fun x : N × P ↦ c x.1 - d x.2) := by
  suffices ∀ q : Q, ∀ s : S, ∃ y z, c y - d z = s • q by
    intro q
    obtain ⟨y,z,e⟩ := this q 1
    exact ⟨(y,z),e.trans (one_smul _ _)⟩
  intro q
  induction q using he.inductionOn with
  | image x =>
    intro s
    obtain ⟨y,hy⟩ := hc x
    obtain ⟨z,hz⟩ := hd x
    obtain ⟨u,v,rfl⟩ := h s
    exact ⟨u • y,-(v • z),by simp [hy,hz,add_smul]⟩
  | smul a q ih => intro s; rw [← mul_smul]; exact ih _
  | add _ _ ih₁ ih₂ =>
    intro s
    obtain ⟨y,z,e⟩ := ih₁ s
    obtain ⟨y',z',e'⟩ := ih₂ s
    exact ⟨y+y',z+z',by rw [map_add, map_add, smul_add, ← e, ← e', add_sub_add_comm]⟩

end Split

variable {X : Space} [Affine X] {M : Sh X}

private def Vanishes (n : ℕ) : Prop :=
  ∀ {X : Space} [Affine X] {M : Sh X}, M.QC → Subsingleton (M.H (n+1))

private theorem inj (input : AffineΓ) (n : ℕ) (ih : ∀ m < n, Vanishes m)
    (hm : M.QC) (f g : O X) (h : IsUnit (f+g)) :
    Injective (MV.pairH (M.toPull (basicOpen f).incl) (M.toPull (basicOpen g).incl) (n+1)) := by
  let U := basicOpen f
  let V := basicOpen g
  have mv := M.mv (U := U) (V := V) (fun p ↦ IsLocalRing.isUnit_or_isUnit_of_isUnit_add
    (by simpa [map_add] using h.map (O.eval p.x)))
  have : Affine (U ⊓ V).space := basicOpen_mul f g ▸ inferInstanceAs (Affine (basicOpen (f*g)).space)
  cases n with
  | succ n => exact mv.inj_of_van (ih n (Nat.lt_succ_self n) (hm.pull (M.isPull _)))
  | zero =>
    rw [mv.inj_iff]
    refine split_sections (M.toPull (U ⊓ V).incl).Γ
      (M.cres (inf_le_left (a := U) (b := V))).Γ
      (M.cres (inf_le_right (a := U) (b := V))).Γ (input hm (M.isPull _))
      (fun x ↦ ⟨_,M.cres_H _ 0 x⟩) (fun x ↦ ⟨_,M.cres_H _ 0 x⟩) ?_
    have hp : IsCoprime f g :=
      ⟨Ring.inverse (f+g),Ring.inverse (f+g),by rw [← mul_add]; exact Ring.inverse_mul_cancel _ h⟩
    have : IsLocalization.Away (f*g) (O (U ⊓ V).space) := by
      unfold U V
      rw [← basicOpen_mul]
      infer_instance
    exact fractions hp U.incl.reg V.incl.reg _ _
      (unit_basicOpen f) (unit_basicOpen g) (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem step (input : AffineΓ) (n : ℕ) (ih : ∀ m < n, Vanishes m) : Vanishes n := by
  intro X _ M hm
  suffices ∀ x : M.H (n+1), x = 0 from ⟨fun x y ↦ (this x).trans (this y).symm⟩
  intro x
  let S : Set (O X) := {f | (M.toPull (basicOpen f).incl).H _ x = 0}
  have hspan : Ideal.span S = ⊤ := by
    refine Affine.span_top (fun p ↦ ?_)
    obtain ⟨U,hU,h⟩ := locally_zero x p
    obtain ⟨f,hf,hsub⟩ := Affine.mem_nhds_iff.mp hU
    exact ⟨f,h _ (fun y ↦ hsub y.x.property),hf⟩
  have hsub : (Ideal.span S : Set (O X)) ⊆ S := by
    intro r hr
    change r ∈ Submodule.span (O X) S at hr
    induction hr using Submodule.span_induction with
    | mem _ h => exact h
    | zero =>
      apply (H_of_empty _ _).elim
      intro p
      exact not_isUnit_zero p.x.property
    | smul a f _ hf =>
      change (M.toPull (basicOpen (a*f)).incl).H _ x = 0
      exact zero_of_lands (U := basicOpen f) hf _ fun p ↦ (IsUnit.mul_iff.mp p.x.property).2
    | add f g _ _ hf hg =>
      let k := (basicOpen (f+g)).incl
      change (M.toPull k).H _ x = 0
      apply inj input n ih (hm.pull (M.isPull k)) (k.reg f) (k.reg g)
        (by rw [← map_add]; exact unit_basicOpen _)
      rw [map_zero]
      have van (t) (ht : t ∈ S) :
          ((M.pull k).toPull (basicOpen (k.reg t)).incl).H _ ((M.toPull k).H _ x) = 0 := by
        rw [← Map.comp_H]
        exact zero_of_lands (U := basicOpen t) ht _ (fun p ↦ p.x.property)
      exact Prod.ext (van f hf) (van g hg)
  have h1 : (M.toPull (basicOpen 1).incl).H _ x = 0 :=
    hsub (show (1 : O X) ∈ Ideal.span S by simp [hspan])
  exact (Map.id_H x).symm.trans (zero_of_lands h1 _ (fun _ ↦ isUnit_one))

public theorem AffineΓ.acyclic (input : AffineΓ) (hm : M.QC) : M.Acyclic := by
  have h : ∀ n, Vanishes n := fun n ↦ @Nat.strong_induction_on Vanishes n (step input)
  exact fun n ↦ h n hm

end OAI.NumberTheory.BSD.AG.Sh
