module

import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Defs
public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Integrality

/-!
# Absolute dagger: elementary API
-/

@[expose] public section
noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {p : ℕ}

namespace DaggerRing

variable (p)

/-- Weak completion of a ring. -/
def unit (A : Type) [CommRing A] : A →+* DaggerRing p A := inWeak p ⊥

lemma algebraMap_eq : algebraMap A (DaggerRing p A) = unit p A := rfl

lemma wc (A : Type) [CommRing A] : WC p (DaggerRing p A) :=
  (Weak.weaklyComplete p _).mono bot_le

def map (f : A →+* B) : DaggerRing p A →+* DaggerRing p B := Weak.map p f bot_le

@[simp] lemma map_unit (f : A →+* B) (x : A) :
    map p f (unit p A x) = unit p B (f x) := Weak.map_inWeak ..

lemma map_comp (f : A →+* B) (g : B →+* C) :
    map p (g.comp f) = (map p g).comp (map p f) := Weak.map_comp p f g bot_le bot_le

lemma map_id : map p (.id A) = .id _ := Weak.map_id ..

lemma surjective_map (f : A →+* B) (hf : Surjective f) :
    Surjective (map p f) := Weak.map_surjective p _ _ hf bot_le

end DaggerRing

namespace WC

open DaggerRing

def lift (h : WC p B) (f : A →+* B) : DaggerRing p A →+* B :=
  Weak.lift f (by simpa only [Subring.map_bot])

@[simp] lemma lift_unit (h : WC p B) (f : A →+* B) (x : A) :
    h.lift f (unit p A x) = f x := Weak.lift_inWeak ..

lemma lift_comp_unit (h : WC p B) (f : A →+* B) :
    (h.lift f).comp (unit p A) = f := RingHom.ext (h.lift_unit f)

lemma hom_ext (h : WC p B) {f g : DaggerRing p A →+* B}
    (e : ∀ x, f (unit p A x) = g (unit p A x)) : f = g :=
  have := h.hausdorff
  Weak.hom_ext e

lemma unit_bijective (h : WC p A) : Bijective (unit p A) :=
  Weak.inWeak_bijective h

lemma of_complete (p : ℕ) (A : Type) [CommRing A]
    [IsAdicComplete (powerIdeal p A) A] : WC p A :=
  .of_adicComplete _ _

lemma of_char (h : (p : A) = 0) : WC p A :=
  have : IsAdicComplete (powerIdeal p A) A := by
    rw [powerIdeal,h,Ideal.span_singleton_eq_bot.mpr rfl]
    infer_instance
  of_complete ..

lemma of_integral_hom (h : WC p A) (f : A →+* B) (hf : f.IsIntegral)
    (sep : IsHausdorff (powerIdeal p B) B) : WC p B :=
  (h.of_integral f hf sep).mono bot_le

lemma of_finite_hom (h : WC p A) (f : A →+* B) (hf : f.Finite)
    (sep : IsHausdorff (powerIdeal p B) B) : WC p B :=
  h.of_integral_hom f hf.to_isIntegral sep

lemma of_surjective (h : WC p A) (f : A →+* B) (hf : Surjective f)
    (sep : IsHausdorff (powerIdeal p B) B) : WC p B :=
  h.of_finite_hom f (.of_surjective _ hf) sep

lemma hausdorff_of_injective (f : A →+* B) (hf : Injective f)
    (h : IsHausdorff (powerIdeal p B) B) : IsHausdorff (powerIdeal p A) A :=
  (ModPower.hausdorff_iff p).mpr fun _ _ e =>
    hf (ModPower.ext p fun n => Digits.mk_apply p f (e n))

lemma of_equiv (h : WC p A) (f : A ≃+* B) : WC p B :=
  h.of_surjective f.toRingHom f.surjective
    (hausdorff_of_injective f.symm.toRingHom f.symm.injective h.hausdorff)

end WC

lemma WTest.of_char (h : (p : A) = 0) : WTest p A := ⟨.of_char h,Or.inl h⟩

lemma DaggerRing.test (h : (p : A) = 0 ∨ IsRegular (p : A)) : WTest p (DaggerRing p A) :=
  ⟨wc p A,h.imp (fun h => by rw [← map_natCast (unit p A),h,map_zero]) (Weak.isRegular p _)⟩

namespace DagFinite

lemma of_surjective (h : DagFinite p A) (f : A →+* B) (hf : Surjective f) :
    DagFinite p B := by
  obtain ⟨C,i,ft,g,hg⟩ := h
  exact ⟨C,i,ft,f.comp g,hf.comp hg⟩

lemma of_equiv (h : DagFinite p A) (f : A ≃+* B) : DagFinite p B :=
  h.of_surjective f.toRingHom f.surjective

/-- Basic examples. -/
lemma daggerRing (p : ℕ) (A : Type) [CommRing A] [i : Algebra ℤ A]
    [ft : Algebra.FiniteType ℤ A] :
    DagFinite p (DaggerRing p A) :=
  ⟨A,_,by convert ft using 1; apply Subsingleton.elim,.id _,surjective_id⟩

end DagFinite

lemma exists_digits_mem (s : Set A)
    (hs : ∀ a, ∃ b ∈ s, (p : A) ∣ a - b) (a : A) :
    ∃ x : ℕ → s, HasDigits p (fun i => (x i : A)) a := by
  have recStep (a : A) : ∃ (b : s) (c : A), a = b + p * c := by
    obtain ⟨b,hb,c,hc⟩ := hs a
    exact ⟨⟨b,hb⟩,c,by rw [← hc]; simp⟩
  choose d t h using recStep
  let x (i : ℕ) := d (t^[i] a)
  refine ⟨x,fun n => ?_⟩

  have partialSum : a = Digits.cut p (fun i => (x i : A)) n + p^n * t^[n] a := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      rw [Digits.cut_succ,pow_succ,iterate_succ_apply',add_assoc,mul_assoc,← mul_add]
      exact congrArg (fun z => _ + (p : A)^n * z) (h _)
  exact (congrArg _ partialSum).trans (by
    rw [map_add,Digits.map_pmul,ModPower.pow_eq_zero,zero_mul,add_zero]
    rfl)

lemma DagFinite.of_finite_reps (h : WC p A) {s : Set A} (hs : s.Finite)
    (rep : ∀ a, ∃ b ∈ s, (p : A) ∣ a - b) : DagFinite p A := by
  have := hs.fintype
  have := h.hausdorff
  let f := MvPolynomial.eval₂Hom (algebraMap ℤ A) ((↑) : s → A)
  refine (DagFinite.daggerRing p (MvPolynomial s ℤ)).of_surjective (h.lift f) ?_
  intro a
  obtain ⟨x,hx⟩ := exists_digits_mem s rep a
  have g : Growth ⊥ (fun i => MvPolynomial.X (x i) : ℕ → MvPolynomial s ℤ) :=
    Growth.of_var (Set.finite_range _) (fun _ => ⟨_,rfl⟩)
  refine ⟨Weak.series p g, ?_⟩
  have hy := (Weak.hasDigits_series p g).map (h.lift f)
  rw [← DaggerRing.unit] at hy
  simp only [WC.lift_unit, f, MvPolynomial.eval₂Hom_X'] at hy
  exact hy.unique hx

lemma DagFinite.of_finite_reduction (h : WC p A) [Finite B] (π : A →+* B)
    (hs : Surjective π) (hk : ∀ x, π x = 0 → (p : A) ∣ x) : DagFinite p A := by
  choose r hr using hs
  apply DagFinite.of_finite_reps h (Set.finite_range r)
  intro a
  exact ⟨r (π a),⟨_,rfl⟩,hk _ (by rw [map_sub,hr,sub_self])⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
