module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.FG.Extend
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import OAI.NumberTheory.BirchSwinnertonDyer.Length

/-!
# Testing exactness on prime quotients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Invisible.FG

variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable {M N K : FGModuleCat.{0} R}

abbrev quot (P : Ideal R) := FGModuleCat.of R (R ⧸ P)
abbrev ideal (P : Ideal R) := FGModuleCat.of R P

abbrev incl (P : Ideal R) : ideal P ⟶ reg R := arrow P.subtype
abbrev red (P : Ideal R) : reg R ⟶ quot P := arrow P.mkQ

lemma ses (P : Ideal R) : IsSES (incl P) (red P) :=
  ⟨(ex_iff _ _).mpr (LinearMap.exact_subtype_mkQ P),
   (mono_iff _).mpr P.injective_subtype,
   (epi_iff _).mpr P.mkQ_surjective⟩

/-- Mathlib's prime filtration induction, for the category. -/
lemma filtration (A : FGModuleCat.{0} R → Prop)
    (zero : ∀ (M), IsZero M → A M)
    (prime : ∀ (P : Ideal R), P.IsPrime → A (quot P))
    (step : ∀ {M N K} (i : M ⟶ N) (p : N ⟶ K), IsSES i p → A M → A K → A N)
    (M) : A M := by
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R (M := M)
    inferInstance (motive := fun X _ _ _ => A (FGModuleCat.of R X)) ?_ ?_ ?_
  · intro N _ _ _ h
    exact zero _ ((IsZero.iff_id_eq_zero _).mpr (ext fun x => (show (x : N) = 0 from Subsingleton.elim _ _)))
  · intro N _ _ _ p e
    let f : quot p.asIdeal ⟶ FGModuleCat.of R N := e.toFGModuleCatIso.inv
    have : IsIso f := inferInstanceAs (IsIso e.toFGModuleCatIso.inv)
    exact step _ _ (.cokernel f) (prime _ p.isPrime) (zero _ ((IsSES.cokernel f).isIso_f_iff.mp this))
  · intro _ _ _ _ _ _ _ _ _ _ _ _ f g mf eg ex hM hK
    exact step (FGModuleCat.ofHom f) (FGModuleCat.ofHom g)
      ⟨(ex_iff _ _).mpr ex, (mono_iff _).mpr mf, (epi_iff _).mpr eg⟩ hM hK

variable {C : Type*} [Category* C] [Abelian C]

section
variable {D : Type*} [Category* D] [Abelian D]
variable (F : D ⥤ C) [F.Additive] [PreservesFiniteColimits F]

lemma rex {X Y Z : D} {i : X ⟶ Y} {p : Y ⟶ Z}
    (h : ExactPair i p) [Epi p] : ExactPair (F.map i) (F.map p) :=
  by
    have t := (Functor.preservesFiniteColimits_tfae F).out 4 2
    exact (t.mp inferInstance h.sc ⟨h.exact, inferInstanceAs (Epi p)⟩).1.pair

/-- First Tor vanishes. -/
def Good (Z : D) : Prop :=
  ∀ ⦃X Y : D⦄ {i : X ⟶ Y} {p : Y ⟶ Z}, IsSES i p → Mono (F.map i)

omit [Abelian C] [F.Additive] [PreservesFiniteColimits F] in
private lemma good_ext {U V W : D} {a : U ⟶ V} {b : V ⟶ W}
    (h : IsSES a b) (l : Good F U) (r : Good F W) : Good F V := by
  intro X Y i p hy
  obtain ⟨j, hj, e⟩ := hy.baseChange (IsPullback.of_hasPullback p a)
  have := hy.epi
  have := h.mono
  have := h.epi
  have ses' : IsSES (pullback.fst p a) (p ≫ b) := by
    refine ⟨.of_isKernel (by rw [pullback.condition_assoc, h.zero, comp_zero])
      (KernelFork.IsLimit.ofι' _ _ ?_), inferInstance, inferInstance⟩
    intro S k z
    exact ⟨pullback.lift k (h.lift (k ≫ p) ((Category.assoc ..).trans z)) (by rw [h.lift_f]), pullback.lift_fst ..⟩
  have := l hj
  have := r ses'
  rw [← e, F.map_comp]
  infer_instance

lemma good_quotient {Z A B : D} {a : A ⟶ B} {q : B ⟶ Z}
    (h : IsSES a q) (b : Good F B) (m : Mono (F.map a)) : Good F Z := by
  intro X Y i p hz
  have pb := IsPullback.of_hasPullback p q
  obtain ⟨s, hs, es⟩ := hz.baseChange pb
  obtain ⟨t, ht, et⟩ := h.baseChange pb.flip
  have := b hs
  have : Mono (F.map t) := mono_of_mono_fac (by rw [← F.map_comp, et] : F.map t ≫ F.map (pullback.snd p q) = F.map a)
  have := ht.epi
  rw [← es, F.map_comp]
  refine Preadditive.mono_of_cancel_zero _ (fun k z => ?_)
  rw [← cancel_mono (F.map s), zero_comp]
  have ex := rex F ht.toExactPair
  have lift := ex.lift_f (k ≫ F.map s) ((Category.assoc ..).trans z)
  rw [← lift]
  suffices ex.lift (k ≫ F.map s) ((Category.assoc ..).trans z) = 0 from by rw [this, zero_comp]
  rw [← cancel_mono (F.map a), zero_comp]
  have e : F.map t ≫ F.map (pullback.snd p q) = F.map a := by rw [← F.map_comp, et]
  rw [← e, ← Category.assoc, lift, Category.assoc, ← F.map_comp, hs.zero, F.map_zero, comp_zero]

end

lemma projective_reg : Projective (reg R) := by
  constructor
  intro M N p q e
  obtain ⟨x, hx⟩ := (epi_iff q).mp e (lin p 1)
  refine ⟨slot x, ext fun i => ?_⟩
  change lin q ((i : R) • x) = _
  rw [map_smul, hx, ← map_smul]
  exact congrArg _ (mul_one (i : R))

lemma left_of_prime (F : FGModuleCat.{0} R ⥤ C)
    [F.Additive] [PreservesFiniteColimits F]
    (h : ∀ P : Ideal R, P.IsPrime → Good F (quot P)) : PreservesFiniteLimits F := by
  have all : ∀ Z, Good F Z := by
    refine filtration _ ?_ ?_ (fun _ _ => good_ext F)
    · intro Z hZ X Y i p hs
      have : IsIso i := hs.isIso_f_iff.mpr hZ
      infer_instance
    · exact h
  have t := (Functor.preservesFiniteLimits_tfae F).out 1 4
  apply t.mp
  intro S hs
  have := hs.epi_g
  exact ⟨(rex F hs.exact.pair).exact, all _ hs.ses⟩

namespace Extension

variable {W : C} {a : R →+* End W} (F : Extension a)

section
omit [IsNoetherianRing R]

/-- Splitting free modules. -/
abbrev proj {n : ℕ} (i : Fin n) : free R n ⟶ reg R :=
  arrow (LinearMap.proj i)

abbrev gen {n : ℕ} (i : Fin n) : free R n :=
  Pi.single i 1

lemma split_free (n : ℕ) :
    ∑ i, proj i ≫ slot (gen i) = 𝟙 (free R n) := by
  have h (x) : ∑ i, lin (proj i ≫ slot (gen i)) x = (x : free R n) := by
    change ∑ i, x i • (Pi.single i 1 : Fin n → R) = x
    ext
    simp [Pi.single_apply]
  apply ext
  intro x
  refine Eq.trans ?_ (h x)
  generalize Finset.univ (α := Fin n) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl

end

def edge (I : Ideal R) : F.E.obj (ideal I) ⟶ W :=
  F.E.map (incl I) ≫ F.basis.inv

def π (I : Ideal R) : W ⟶ F.E.obj (quot I) :=
  F.basis.hom ≫ F.E.map (red I)

@[reassoc] lemma send_edge (I : Ideal R) (x : ideal I) :
    F.send x ≫ F.edge I = a x := by
  rw [edge, send_natural_assoc, ← act_basis, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

omit [IsNoetherianRing R] in
lemma π_eq (I : Ideal R) : F.π I = F.send (1 : R ⧸ I) :=
  F.via _

instance (I : Ideal R) : Epi (F.π I) := by
  have := (ses I).epi
  unfold π
  infer_instance

lemma exact (I : Ideal R) : ExactPair (F.edge I) (F.π I) := by
  have := (ses I).epi
  let h := rex F.E (ses I).toExactPair
  exact h.of_iso (.refl _) F.basis.symm (.refl _) (by simp [edge]) (by simp [π])

lemma good {I : Ideal R} (h : Mono (F.edge I)) : Good F.E (quot I) := by
  unfold edge at h
  refine good_quotient F.E (ses I) ?_ (mono_of_mono _ F.basis.inv)
  intro X Y i p hs
  have : Projective hs.sc.X₃ := projective_reg
  exact (hs.shortExact.splittingOfProjective.map F.E).mono_f

/-- Lift from an epic presentation. -/
lemma via_edge {I : Ideal R} {X : C} (j : X ⟶ F.E.obj (ideal I)) [Epi j]
    {f : X ⟶ W} (w : j ≫ F.edge I = f) (m : Mono f) :
    Good F.E (quot I) ∧ IsSES f (F.π I) := by
  have := mono_of_mono_fac w
  have := isIso_of_mono_of_epi j
  have : Mono (F.edge I) := by
    rw [← IsIso.inv_hom_id_assoc j (F.edge I), w]
    infer_instance
  subst f
  exact ⟨F.good this, (exactPair_epi_comp_iff _).mpr (F.exact I), m, inferInstance⟩

/-- Test on a principal generator acting monically. -/
lemma principal {P : Ideal R} (p : R) (g : P = Ideal.span {p}) (m : Mono (a p)) :
    Good F.E (quot P) ∧ IsSES (a p) (F.π P) := by
  have hp : p ∈ P := (P.span_singleton_le_iff_mem).mp g.ge
  let p' : ideal P := ⟨p, hp⟩
  have : Epi (F.send p') := Preadditive.epi_of_cancel_zero _ (fun u hu => F.send_ext fun x => by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (g.le x.property)
    rw [← show r • p' = x from Subtype.ext hr, ← act_send, Category.assoc,
      hu, comp_zero, comp_zero])
  exact F.via_edge _ (F.send_edge P p') m

lemma good_low (m : ∀ p : R, p ≠ 0 → Mono (a p)) (P : Ideal R)
    (h : P.IsPrincipal) : Good F.E (quot P) := by
  obtain ⟨p, g⟩ := h
  obtain rfl | ne := eq_or_ne p 0
  · apply F.good
    have : IsZero (ideal P) := (IsZero.iff_id_eq_zero _).mpr (ext fun x => Subtype.ext
      ((show P ≤ ⊥ by simp [g]) x.property))
    exact ⟨fun _ _ _ => (F.E.map_isZero this).eq_of_tgt _ _⟩
  · exact (F.principal p g (m p ne)).1

variable {S : Type} [CommRing S] [IsNoetherianRing S]
  {b : S →+* End W} (G : Extension b)

/-- Degree-one change of rings: good downstairs → good on
extending the ideal; same quotient object upstairs. -/
lemma bridge (σ : R →+* S) (w : ∀ x, b (σ x) = a x)
    {I : Ideal R} (h : Good F.E (quot I)) :
    Good G.E (quot (I.map σ)) ∧
    ∃ i : F.E.obj (quot I) ≅ G.E.obj (quot (I.map σ)),
      F.π I ≫ i.hom = G.π (I.map σ) := by
  let J := I.map σ
  let t : ideal I →+ ideal J :=
    { toFun := fun x => ⟨σ x, Ideal.mem_map_of_mem _ x.property⟩
      map_add' := fun _ _ => Subtype.ext (map_add σ _ _)
      map_zero' := Subtype.ext (map_zero σ) }
  obtain ⟨j, hj⟩ := F.lift (M := ideal I) ⟨G.send.comp t, fun r x => by
    change G.send (t _) = _ ≫ G.send _
    rw [← w, act_send]
    exact congrArg _ (Subtype.ext (map_mul σ r x))⟩
  change ∀ x, F.send x ≫ j = G.send (t x) at hj
  have wj : j ≫ G.edge J = F.edge I := F.send_ext fun x => by
    rw [← Category.assoc, hj, send_edge, send_edge]; exact w _
  have : Epi j := by
    refine Preadditive.epi_of_cancel_zero _ (fun u hu => G.send_ext ?_)
    rintro ⟨x,hx⟩
    rw [comp_zero]
    change x ∈ Submodule.span S (σ '' (I : Set R)) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      change G.send (M := ideal J) (t ⟨y,hy⟩) ≫ _ = _
      rw [← hj, Category.assoc, hu, comp_zero]
    | zero =>
      change G.send 0 ≫ _ = _
      rw [map_zero, zero_comp]
    | add x y hx hy l r =>
      change G.send (M := ideal J) ((⟨x,hx⟩ : ideal J) + (⟨y,hy⟩ : ideal J)) ≫ _ = _
      rw [map_add, Preadditive.add_comp, l, r, add_zero]
    | smul s x hx z =>
      change G.send (M := ideal J) (s • (⟨x,hx⟩ : ideal J)) ≫ _ = _
      rw [← act_send, Category.assoc, z, comp_zero]
  have := h (ses I)
  obtain ⟨l, r⟩ := G.via_edge _ wj (by unfold edge; infer_instance)
  refine ⟨l, (F.exact I).isCokernel.coconePointUniqueUpToIso r.isCokernel, ?_⟩
  exact (F.exact I).isCokernel.comp_coconePointUniqueUpToIso_hom r.isCokernel WalkingParallelPair.one

end Extension

end BSD.P3.Invisible.FG

end OAI.NumberTheory.BirchSwinnertonDyer
