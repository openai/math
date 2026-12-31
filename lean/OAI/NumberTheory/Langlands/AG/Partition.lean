module

public import OAI.NumberTheory.Langlands.AG.SpaceScheme
public import OAI.NumberTheory.Langlands.AG.Space.Sheafify
import OAI.NumberTheory.Langlands.AG.MorphismsFpqc

/-!
# Open partitions and disjoint unions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k]
variable {ι : Type*} {Z : ι → Space k} {X Y : Space k}
variable {A : CommAlgCat.{0} k}

lemma eq_of_no_prime [ZariskiSep X] (a b : X A) (h : PrimeSpectrum A → False) : a = b :=
  LocEq.eq (fun p => (h p).elim)

lemma nonempty_of_no_prime (X : Space k) [Zariski X] (h : PrimeSpectrum A → False) :
    Nonempty (X A) := by
  obtain ⟨x, -⟩ := Zariski.exists_point (X := X) (A := A) (fun _ _ => False)
    (by simp) (by simp) (fun p => (h p).elim)
  exact ⟨x⟩

lemma openImm_of_no_pt [Zariski X] [ZariskiSep Y] (f : X ⟶ Y) (h : X.Pt → False) :
    OpenImm f where
  mono := (Space.mono_iff_injective _).mpr fun _ x y _ => eq_of_no_prime x y (fun p => h (point x p))
  isOpen := by
    have : IsEmpty X.Pt := ⟨h⟩
    rw [Set.range_eq_empty]; exact isOpen_empty
  exists_lift_point {A} y hy := by
    have h' (p : PrimeSpectrum A) := h (hy p).choose
    obtain ⟨x⟩ := nonempty_of_no_prime X h'
    exact ⟨x, eq_of_no_prime _ _ h'⟩

/-- Partition into open subspaces. -/
structure OpenPartition (f : ∀ i, Z i ⟶ X) : Prop where
  openImm (i) : OpenImm (f i)
  cover (x : X.Pt) : ∃ i, x ∈ Set.range (ptMap (f i))
  uniq {i j} {x y} : ptMap (f i) x = ptMap (f j) y → i = j

namespace OpenPartition

open Langlands

variable {f : ∀ i, Z i ⟶ X}

lemma joint (h : OpenPartition f) : ZarJoint f := .of_open h.openImm h.cover

lemma base (h : OpenPartition f) {g : Y ⟶ X}
    {W : ι → Space k} {a : ∀ i, W i ⟶ Z i} {b : ∀ i, W i ⟶ Y}
    (sq : ∀ i, IsPullback (a i) (b i) (f i) g) :
    OpenPartition b where
  openImm i := (h.openImm i).base (sq i)
  cover := (h.joint.base sq).pt
  uniq {i j x y} e := h.uniq ((sq i).pt_comm x |>.trans <| by rw [e, (sq j).pt_comm y])

lemma exists_desc [Zariski Y] (h : OpenPartition f) (g : ∀ i, Z i ⟶ Y) :
    ∃ t : X ⟶ Y, ∀ i, f i ≫ t = g i := by
  refine h.joint.exists_desc g fun i j A x y he => ?_
  by_cases hij : i = j
  · subst j
    have := (h.openImm i).mono
    rw [app_injective (f i) he]
  exact eq_of_no_prime _ _ fun p => hij (h.uniq (x := point x p) (y := point y p)
    (by rw [ptMap_point, ptMap_point, he]))

lemma iso [Zariski X] [Zariski Y] (h : OpenPartition f)
    {g : ∀ i, Z i ⟶ Y} (h' : OpenPartition g) :
    ∃ e : X ≅ Y, ∀ i, f i ≫ e.hom = g i := by
  obtain ⟨a, ha⟩ := h.exists_desc g
  obtain ⟨b, hb⟩ := h'.exists_desc f
  exact ⟨⟨a, b, h.joint.hom_ext fun i => by rw [← Category.assoc, ha, hb, Category.comp_id],
    h'.joint.hom_ext fun i => by rw [← Category.assoc, hb, ha, Category.comp_id]⟩, ha⟩

lemma of_joint [Zariski X] [∀ i, Zariski (Z i)] (m : ∀ i, Mono (f i)) (h : ZarJoint f)
    (u : ∀ i j ⦃A⦄ (x : Z i A) (y : Z j A), (f i).app x = (f j).app y → ∀ _ : PrimeSpectrum A, i = j)
    : OpenPartition f where
  openImm i := by
    refine TargetLocal.of_joint OpenImm (relZariski (f i)) h fun j => ?_
    by_cases e : i = j
    · subst j
      have : IsIso (pb.snd (f i) (f i)) := by
        rw [Space.isIso_iff_bijective]
        intro A
        refine ⟨fun x y he => Subtype.ext (Prod.ext (app_injective (f i) ?_) he), fun z =>
          ⟨⟨(z, z), rfl⟩, rfl⟩⟩
        change x.val.2 = y.val.2 at he
        rw [x.property, y.property, he]
      exact OpenImm.of_isIso _
    · apply openImm_of_no_pt
      rintro ⟨_, x, p⟩
      exact e (u i j _ _ x.property p)
  cover := h.pt
  uniq {i j x y} e := by
    obtain ⟨t, -⟩ := (pb.isPullback _ _).exists_pt x y e
    cases t with | point _ p q => exact u i j _ _ p.property q

end OpenPartition

namespace Space

variable {I : Type} (U : I → Space k)

def rawSum : Space k where
  obj A := Σ i, U i A
  map φ x := ⟨x.1, (U x.1).map φ x.2⟩
  map_id x := by rw [map_id]
  map_comp _ _ _ := by rw [map_comp]

/-- Disjoint union (in Zariski sheaves). -/
def disj : Space k := (rawSum U).sheafify

instance : Zariski (disj U) := inferInstanceAs (Zariski (rawSum U).sheafify)

def disj.incl (i : I) : U i ⟶ disj U where
  app x := (rawSum U).toSheafify.app ⟨i, x⟩
  naturality _ x := (rawSum U).toSheafify.naturality _ ⟨i, x⟩

lemma disj.partition [∀ i, Zariski (U i)] : OpenPartition (disj.incl U) := by
  have e := (rawSum U).zarEquiv_toSheafify
  have hm (i) : Mono (disj.incl U i) := by
    rw [mono_iff_injective]
    intro A x y h
    exact LocEq.eq ((e.inj (x := ⟨i, x⟩) (y := ⟨i, y⟩) h).mono
      (fun _ h => eq_of_heq (Sigma.mk.inj h).2))
  have hj : ZarJoint (disj.incl U) :=
    fun _ x => (e.surj x).mono (by rintro _ _ ⟨⟨i, y⟩, h⟩; exact ⟨i, y, h⟩)
  refine OpenPartition.of_joint hm hj ?_
  intro i j A x y h p
  obtain ⟨s, -, hs⟩ := e.inj (x := ⟨i, x⟩) (y := ⟨j, y⟩) h p
  exact congrArg Sigma.fst (hs (toAway s) (isUnit_toAway s))

instance [∀ i, IsScheme (U i)] : IsScheme (disj U) :=
  IsScheme.of_cover (disj.partition U).openImm (disj.partition U).cover fun _ => inferInstance

end Space

namespace OpenPartition

variable {I : Type} (B : I → CommAlgCat.{0} k)

abbrev piAlg : CommAlgCat k := CommAlgCat.of k (∀ i, B i)

def eval (i : I) : piAlg B ⟶ B i :=
  CommAlgCat.ofHom (Pi.evalAlgHom k (fun i => B i) i)

lemma eval_surjective (i : I) : Function.Surjective (eval B i) := by
  classical
  exact fun x => ⟨Pi.single i x, Pi.single_eq_same (M := fun i => B i) i x⟩

/-- Spec of a finite product is the disjoint union of the spectra. -/
lemma specPi [Finite I] :
    OpenPartition (fun i => Spec.map (eval B i)) := by
  classical
  let := Fintype.ofFinite I
  let e (i : I) : piAlg B := Pi.single i 1
  refine of_joint ?_ ?_ ?_
  · intro i
    rw [Space.mono_iff_injective]
    intro A x y h
    change eval B i ≫ x = eval B i ≫ y at h
    refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
    obtain ⟨b, rfl⟩ := eval_surjective B i a
    exact congrArg (fun t => (t : piAlg B ⟶ A) b) h
  · intro A x p
    change piAlg B ⟶ A at x
    obtain ⟨i, hi⟩ : ∃ i, x (e i) ∉ p.asIdeal := by
      by_contra! h
      have : ∑ i, x.hom (e i) ∈ p.asIdeal := sum_mem fun i _ => h i
      have he : ∑ i, e i = 1 := Finset.univ_sum_single (1 : ∀ i, B i)
      rw [← map_sum, he, map_one] at this
      exact p.isPrime.one_notMem this
    refine ⟨_, hi, ?_⟩
    intro C φ h
    let g := (x ≫ φ).hom
    have hk : RingHom.ker (eval B i).hom.toRingHom ≤ RingHom.ker g.toRingHom := by
      intro a ha
      change g a = 0
      have hm : e i * a = 0 := by
        change a i = 0 at ha
        funext j
        change e i j * a j = 0
        by_cases hj : j = i
        · subst j; rw [ha, mul_zero]
        · rw [show e i j = 0 from Pi.single_eq_of_ne hj _, zero_mul]
      apply (show IsUnit (g (e i)) from h).mul_left_cancel
      rw [← map_mul, hm, map_zero, mul_zero]
    exact ⟨i, CommAlgCat.ofHom ((eval B i).hom.liftOfSurjective (eval_surjective B i) g hk),
      CommAlgCat.hom_ext (AlgHom.liftOfSurjective_comp ..)⟩
  · intro i j A x y h p
    change B i ⟶ A at x
    change B j ⟶ A at y
    change eval B i ≫ x = eval B j ≫ y at h
    by_contra hij
    have : x.hom (e i i) = y.hom (e i j) :=
      congrArg (fun t => (t : piAlg B ⟶ A) (e i)) h
    rw [show e i i = 1 from Pi.single_eq_same ..,
      show e i j = 0 from Pi.single_eq_of_ne (Ne.symm hij) _, map_one, map_zero] at this
    exact p.isPrime.one_notMem (this.symm ▸ p.asIdeal.zero_mem)

end OpenPartition

end OAI.NumberTheory.Langlands.AG
