module

public import OAI.NumberTheory.Langlands.AG.PerfectionLocal
public import OAI.NumberTheory.Langlands.AG.SpaceRed
import OAI.NumberTheory.Langlands.AG.SheafBasic
import Mathlib.RingTheory.LocalProperties.Reduced

/-!
# Reduced subspace on a closed set

On a locally perfect space (not assumed a sheaf), reduced restriction
to any closed subset again is locally perfect. The key argument is that
a radical ideal of the core can be tested for vanishing just by projecting
all its elements.
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p]
  [PerfectRing k p] {A B : CommAlgCat.{0} k} {X : Space k}

omit [ZeroCast k p] [PerfectRing k p] in
lemma isReduced_of_pfrob_bij (A : Type*) [CommRing A] [PerfectRing A p] : IsReduced A := by
  constructor
  rintro x ⟨n, hn⟩
  have h : x ^ p ^ n = 0 := pow_eq_zero_of_le
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le hn
  clear hn
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, pow_mul] at h
    exact ih ((PerfectRing.bijective_frobenius (R := A) (p := p)).injective
      (h.trans (zero_pow (Fact.out : p.Prime).ne_zero).symm))

lemma PerfectLocal.reduced [PerfectLocal p X] : Reduced X := by
  intro A x
  rw [mem_red]
  refine (PerfectLocal.zarEquiv (p := p) |>.surj x).fpqc.mono ?_
  rintro B φ ⟨y, hy⟩
  exact ⟨core p B, isReduced_of_pfrob_bij p _, y, fun _ ↦ trivial, _, hy⟩

lemma core.radical_eq_bot {I : Ideal (core p A)} (h : I.IsRadical)
    (hs : ∀ r ∈ I, core.proj p A r = 0) : I = ⊥ := by
  let B := CommAlgCat.of k ((core p A) ⧸ I)
  let f : core p A ⟶ B := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
  let g : B ⟶ A := CommAlgCat.ofHom (Ideal.Quotient.liftₐ I (proj p A).hom hs)
  have : PerfectRing B p := by
    cases subsingleton_or_nontrivial B
    · exact ⟨fun _ _ _ ↦ Subsingleton.elim .., fun _ ↦ ⟨0, Subsingleton.elim ..⟩⟩
    · have : IsReduced B := (I.isRadical_iff_quotient_reduced).mp h
      have : ZeroCast B p := commAlg_zeroCast p B
      have := ZeroCast.charP (R := B) p
      apply PerfectRing.ofSurjective
      rintro x
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y,hy⟩ := (pfrobEquiv _ p).surjective x
      exact ⟨f y, (map_pow f.hom ..).symm.trans (congrArg f hy)⟩
  have he : f ≫ lift p g = 𝟙 _ := ext p (by rw [Category.assoc, lift_proj]; rfl)
  apply bot_unique
  intro x hx
  change x = 0
  have hx' : f x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  exact (ConcreteCategory.congr_hom he x).symm.trans
    ((congrArg (lift p g) hx').trans (map_zero _))

variable {T : Set X.Pt}

open PrimeSpectrum

omit [ZeroCast k p] [PerfectRing k p] in
private lemma power_zero [IsReduced B] (x : X A) (f : A ⟶ B)
    (hx : (X.onSet T).mem (X.map f x)) (r) (hr : r ∈ vanishingIdeal (point x ⁻¹' T)) :
    f r = 0 := by
  have : f r ∈ vanishingIdeal Set.univ := by
    refine (mem_vanishingIdeal ..).mpr fun q _ ↦ (mem_vanishingIdeal ..).mp hr (primeMap f q) ?_
    rw [Set.mem_preimage, ← point_map]
    exact hx q
  simpa [vanishingIdeal_univ] using this

private lemma via_proj (ht : IsClosed T) (x : X (core p A))
    (h : ∀ r ∈ vanishingIdeal (point x ⁻¹' T), core.proj p A r = 0) : (X.onSet T).mem x := by
  have := zeroLocus_vanishingIdeal_eq_closure (point x ⁻¹' T)
  rw [core.radical_eq_bot p (isRadical_vanishingIdeal _) h, zeroLocus_bot,
    (ht.preimage (continuous_point _)).closure_eq] at this
  exact Set.eq_univ_iff_forall.mp this.symm

private lemma via_fpqc (ht : IsClosed T) (x : X (core p A))
    (h : FLocal A fun f ↦ (X.onSet T).mem (X.map (core.map p f) x)) : (X.onSet T).mem x := by
  apply via_proj p ht x
  intro r hr
  apply FLocal.ring_eq (h.mono ?_)
  intro B f hf
  exact (ConcreteCategory.congr_hom (core.map_proj p f).symm r).trans (by
    have := isReduced_of_pfrob_bij p (core p B)
    change core.proj p B (core.map p f r) = _
    rw [power_zero x _ hf r hr, map_zero, map_zero])

variable [PerfectLocal p X]

private lemma via_equal (ht : IsClosed T) {x y : X (core p A)}
    (he : X.map (core.proj p A) x = X.map (core.proj p A) y)
    (hy : (X.onSet T).mem y) : (X.onSet T).mem x := by
  refine via_fpqc p ht x ((PerfectLocal.back_eq p he).fpqc.mono ?_)
  intro B f hf
  rw [hf]
  exact (X.onSet T).map _ hy

private lemma via_factor [IsReduced B] (ht : IsClosed T)
    (x : X (core p A)) (y : X B) (f : B ⟶ A)
    (he : X.map f y = X.map (core.proj p A) x) (hy : (X.onSet T).mem y) :
    (X.onSet T).mem x := by
  refine via_fpqc p ht x (ZLocal.fpqc ?_)
  intro q
  obtain ⟨s, hs, hb⟩ := (PerfectLocal.zarEquiv (p := p)).surj y (primeMap f q)
  obtain ⟨z, hz⟩ := hb (toAway s) (isUnit_toAway _)
  change X.map (core.proj p (AwayAlg s)) z = _ at hz
  have : IsReduced (AwayAlg s) := inferInstanceAs (IsReduced (Localization.Away s))
  have hz' : (X.onSet T).mem z :=
    via_proj p ht z (power_zero _ _ (by rw [hz]; exact (X.onSet T).map _ hy))
  refine ⟨f s, hs, ?_⟩
  intro C g hg
  obtain ⟨e, ee⟩ := exists_liftAway s (f ≫ g) hg
  apply via_equal p ht _ ((X.onSet T).map (core.map p e) hz')
  erw [← X.map_comp, ← X.map_comp, core.map_proj, core.map_proj, X.map_comp,
    X.map_comp, hz, ← X.map_comp (toAway s), ee, X.map_comp, he]

/-- Test membership in a closed reduced subspace by the projected point. -/
lemma red_of_coreProj (ht : IsClosed T) (x : X (core p A))
    (hx : (X.red T).mem (X.map (core.proj p A) x)) : (X.red T).mem x := by
  have := isReduced_of_pfrob_bij p (core p A)
  rw [mem_red_iff]
  rw [mem_red] at hx
  refine via_fpqc p ht x (hx.mono ?_)
  rintro B f ⟨C, _, y, hy, g, he⟩
  exact via_factor p ht _ y g (by rw [← X.map_comp, core.map_proj, X.map_comp, he]) hy

lemma PerfectLocal.red (ht : IsClosed T) : PerfectLocal p (X.red T).space := by
  apply Subsp.perfectLocal
  intro A x hx q
  exact ⟨1, q.isPrime.one_notMem, fun _ _ _ ↦
    (X.red T).map _ (red_of_coreProj p ht x hx)⟩

end OAI.NumberTheory.Langlands.AG
