module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.WC

/-!
# Small complete pieces inside weakly complete rings

Finitely many p-scaled elements belong to an adically complete subring.
The subring need not have the induced p-adic topology.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

open Function MvPolynomial Weak DaggerRing

variable {A B : Type} [CommRing A] [CommRing B] {p : ℕ}

private lemma bound_p_mul {s : Set A} {a : A} (ha : a ∈ s) :
    Bound s 0 (unit p A (p*a)) := by
  let x (i : ℕ) := if i = 1 then a else 0
  refine ⟨x,fun i => ?_,fun n => ?_⟩
  · by_cases hi : i = 1
    · subst i; simp only [x, ite_true]; exact Deg.var ha
    simp only [x, ite_eq_right hi]
    exact .zero
  · have tail : (fun i => x (1+i)) = Digits.pure a := by ext; simp [x,Digits.pure]
    rw [Digits.read_split p _ 1,tail,Digits.read_pure,unit,reduce_inWeak]
    simp [Digits.cut,x]

/-- The map evaluating finitely many variables on p-scaled elements extends
even to the full completion of the polynomial ring. -/
lemma WC.exists_small_extension (h : WC p A)
    {ι : Type} [Finite ι] (f : MvPolynomial ι ℤ →+* A)
    (a : ι → A) (ha : ∀ i, f (X i) = p * a i) :
    ∃ g : Weak p (⊤ : Subring (MvPolynomial ι ℤ)) →+* A,
      g.comp (inWeak p ⊤) = f := by
  have bx (x) : Bound (Set.range a) 0 (unit p A (f x)) := by
    induction x using MvPolynomial.induction_on with
    | C n =>
        have e : f (C n) = n := by simp
        rw [e]
        exact Bound.of_deg (Deg.intCast _)
    | add _ _ hx hy =>
        rw [map_add,map_add]
        exact hx.add hy
    | mul_X _ i hx =>
        rw [map_mul,map_mul,ha]
        exact hx.mul (bound_p_mul (Set.mem_range_self i))
  have sum (x : ℕ → MvPolynomial ι ℤ) : ∃ b, HasDigits p (fun n => f (x n)) b := by
    obtain ⟨w,-,hw⟩ := Bound.exists_sum (Set.finite_range a) (d := 0)
      (fun n => (bx (x n)).mono (Nat.zero_le _))
    have ht := hw.map (h.lift (.id A))
    simp only [WC.lift_unit,RingHom.id_apply] at ht
    exact ⟨_,ht⟩
  have := h.hausdorff
  obtain ⟨g,hg⟩ := Weak.exists_ring_extension (S := ⊤) f (fun x _ => sum x)
  exact ⟨g,RingHom.ext hg⟩

lemma complete_range [IsAdicComplete (powerIdeal p A) A]
    [IsHausdorff (powerIdeal p B) B] (f : A →+* B) :
    IsAdicComplete (powerIdeal p f.range) f.range := by
  apply WeaklyComplete.adicComplete
  refine ⟨WC.hausdorff_of_injective f.range.subtype Subtype.val_injective inferInstance,
    fun {x} _ => ?_⟩
  choose y hy using fun n => f.rangeRestrict_surjective (x n)
  obtain ⟨a,ha⟩ := (WeaklyComplete.of_adicComplete p _).exists_sum (Growth.top y)
  have hb := ha.map f.rangeRestrict
  simp only [hy] at hb
  exact ⟨_,hb⟩

lemma WC.exists_complete_subring (h : WC p A) {s : Set A} (hs : s.Finite) :
    ∃ D : Subring A, IsAdicComplete (powerIdeal p D) D ∧ ∀ a ∈ s, p*a ∈ D := by
  have := hs.fintype
  have := h.hausdorff
  obtain ⟨g,hg⟩ := h.exists_small_extension
    (eval₂Hom (algebraMap ℤ A) (fun x : s => p*x.1)) (fun x => x.1) (by simp)
  refine ⟨g.range,complete_range _,fun a ha => ⟨inWeak p ⊤ (X ⟨a,ha⟩),?_⟩⟩
  rw [← RingHom.comp_apply, hg, eval₂Hom_X']

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
