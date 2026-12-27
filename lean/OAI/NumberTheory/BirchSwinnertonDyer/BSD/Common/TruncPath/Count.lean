module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.RationalImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Label
import Mathlib.Data.Finsupp.Encodable

/-!
# Countability of label outputs
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Common.TruncPath
open scoped Analytic

variable {X Y : Sch ℚ} {d : ℕ} {a b : X.pts ℚ} {a' b' : Y.pts ℚ}
  {ℓ : ℕ} [Fact ℓ.Prime]

namespace Handle

def act (i : X ⟶ Y) : C(X.pt incQ, Y.pt incQ) := ⟨i.app _, i.continuous_app _⟩

lemma ends (i : X ⟶ Y) (h : i.app _ a = a') :
    act i (cx X a) = cx Y a' :=
  (i.naturality incQ rfl _).trans (congrArg _ h)

def mapΩ (i : X ⟶ Y) : base X ⟶ base Y := i.bc _

lemma endsΩ (i : X ⟶ Y) (h : i.app _ a = a') :
    (mapΩ i).app _ (basept X a) = basept Y a' :=
  (i.naturality (algebraMap ℚ Ω) rfl _).trans (congrArg _ h)

def drive (i : X ⟶ Y) (e : Ω →+* ℂ) :
    C((base X).pt e,(base Y).pt e) :=
  ⟨(mapΩ i).app _,(mapΩ i).continuous_app _⟩

lemma step (i : X ⟶ Y) (h : i.app _ a = a') (e) :
    drive i e ((base X).geometric e (basept X a)) = (base Y).geometric e (basept Y a') :=
  ((mapΩ i).naturality e rfl _).trans (congrArg _ (endsΩ i h))

lemma box (i : X ⟶ Y) (ha : i.app _ a = a') (hb : i.app _ b = b')
    (e : Ω →+* ℂ) (x : RatP X ℚ_[ℓ] d a b) :
    ratSect Y _ d _ _ e (mapTo (act i) (ends i ha) (ends i hb) x) =
      mapTo (drive i e) (step i ha e) (step i hb e) (ratSect X _ d _ _ e x) := by
  induction x using P.inductionOn with
  | cls p =>
    rw [mapTo_cls,ratSect_cls,ratSect_cls,mapTo_cls]
    congr 1
    exact send_square (hp := sect_basept ..) (hq := sect_basept ..)
      (hp' := sect_basept ..) (hq' := sect_basept ..)
      (fun _ => (i.naturality (.id ℂ) (Subsingleton.elim ..) _).symm) _
  | _ => simp_all

variable [X.IsAffineCurve] [Y.IsAffineCurve]

lemma transfer (i : X ⟶ Y) (ha : i.app _ a = a') (hb : i.app _ b = b')
    (g : GalAbs ℚ) (x : RatP X ℚ_[ℓ] d a b) :
    galQ Y d _ _ ℓ g (mapTo (act i) (ends i ha) (ends i hb) x) =
      mapTo (act i) (ends i ha) (ends i hb) (galQ X d a b ℓ g x) := by
  apply (ratSect Y _ d _ _ (emb g)).injective
  rw [galQ.base_sect,box i ha hb,box i ha hb,galQ.base_sect]
  exact gal.map_eq (mapΩ i) (endsΩ i ha) (endsΩ i hb)
    _ (fun _ => rfl) _ (fun _ => rfl) _

/-- Galois transport is natural in rational pointed maps. -/
public theorem map_galQ (i : X ⟶ Y) (ha : i.app _ a = a') (hb : i.app _ b = b')
    (f : C(X.pt incQ, Y.pt incQ)) (hf : ∀ x, f x = i.app _ x)
    (h : f (cx X a) = cx Y a') (k : f (cx X b) = cx Y b')
    (g : GalAbs ℚ) (x : RatP X ℚ_[ℓ] d a b) :
    galQ Y d _ _ ℓ g (mapTo f h k x) = mapTo f h k (galQ X d a b ℓ g x) := by
  have : f = act i := ContinuousMap.ext hf
  subst f
  exact transfer i ha hb g x

variable {V : Type}

omit [X.IsAffineCurve] [Y.IsAffineCurve] in
lemma label (i : X ⟶ Y) (ha : i.app _ a = a') (hb : i.app _ b = b')
    (L : Label d (cx Y a') (cx Y b') V)
    (x : RatP X ℚ_[ℓ] d a b) :
    L.read _ (mapTo (act i) (ends i ha) (ends i hb) x) =
      (Label.mk (L.z.comp (mapTo (act i) (ends i ha) (ends i hb)))).read _ x := by
  induction x using P.inductionOn with
  | cls => ext; rw [mapTo_cls,Label.read_cls,Label.read_cls,← mapTo_cls]; rfl
  | _ => simp_all

abbrev Echo (V : Type) := ∀ ℓ : Nat.Primes, GalAbs ℚ → V → ℚ_[ℓ]

def echoes (X : Sch ℚ) (V : Type) : Set (Echo V) :=
  ⋃ d : ℕ, ⋃ a : X.pts ℚ, ⋃ b : X.pts ℚ,
    ⋃ L : Label d (cx X a) (cx X b) V,
    Set.range (fun x : RatP X ℤ d a b => fun ℓ g =>
      L.read ℚ_[ℓ] (galQ X d a b ℓ g (extend ℚ_[ℓ] x)))

lemma sub (i : X ≅ Y) : echoes Y V ⊆ echoes X V := by
  simp only [echoes, Set.iUnion_subset_iff]
  intro d a' b' L
  obtain ⟨a,ha⟩ := (Sch.isoPt i _).surjective a'
  obtain ⟨b,hb⟩ := (Sch.isoPt i _).surjective b'
  rintro _ ⟨y,rfl⟩
  obtain ⟨x,rfl⟩ := (mapEquiv (Sch.isoPtHomeo i _) (ends i.hom ha) (ends i.hom hb)).surjective y
  exact Set.mem_iUnion.mpr ⟨d,Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨b,
    Set.mem_iUnion.mpr ⟨⟨L.z.comp (mapTo (act i.hom) (ends i.hom ha) (ends i.hom hb))⟩, x, by
      funext ℓ g
      dsimp only
      rw [mapEquiv_apply, extend_mapTo]
      exact ((congrArg (L.read _) (transfer i.hom ha hb _ _)).trans (label i.hom ha hb _ _)).symm
    ⟩⟩⟩⟩

lemma count [Finite V] : (echoes X V).Countable := by
  obtain ⟨c⟩ := Stable.exists_coords X
  have : Countable (X.pts ℚ) :=
    (c.gen.injective_evalCoords.comp (Sch.isoPt c.iso _).injective).countable
  unfold echoes
  refine Set.countable_iUnion fun d => Set.countable_iUnion fun a =>
    Set.countable_iUnion fun b => ?_
  let B := Module.Free.chooseBasis ℤ (RatP X ℤ d a b)
  have : Countable (Label d (cx X a) (cx X b) V) := by
    exact Function.Injective.countable (f := fun L i => L.z (B i))
      (fun _ _ h => Label.ext (B.ext (congrFun h)))
  have : Countable (RatP X ℤ d a b) := B.equivFun.injective.countable
  exact Set.countable_iUnion fun _ => Set.countable_range _

open MvPolynomial

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

lemma small (n : ℕ) : Countable (Ideal (Poly n)) := by
  have : Countable (Poly n) := (basisMonomials _ _).repr.injective.countable
  apply Function.Surjective.countable
    (f := fun s : Finset (Poly n) => Ideal.span (s : Set (Poly n)))
  intro I
  exact Ideal.fg_of_isNoetherianRing I

def specIso {R S : Type} [CommRing R] [CommRing S]
    (a : ℚ →+* R) (b : ℚ →+* S) (e : R ≃+* S) :
    Sch.spec b ≅ Sch.spec a where
  hom := Sch.specMap e (Subsingleton.elim ..)
  inv := Sch.specMap e.symm (Subsingleton.elim ..)
  hom_inv_id := Sch.hom_ext fun _ x => Subtype.ext (RingHom.ext fun r => congrArg x.1 (e.apply_symm_apply r))
  inv_hom_id := Sch.hom_ext fun _ x => Subtype.ext (RingHom.ext fun r => congrArg x.1 (e.symm_apply_apply r))

abbrev model (n : ℕ) (I : Ideal (Poly n)) : Sch ℚ :=
  Sch.spec (algebraMap ℚ (Poly n ⧸ I))

lemma small_model (X : Sch ℚ) [X.IsAffineCurve] : ∃ n I, Nonempty (X ≅ model n I) := by
  obtain ⟨c⟩ := Stable.exists_coords X
  let f := eval₂Hom c.a c.var
  exact ⟨_,RingHom.ker f, ⟨c.iso ≪≫ specIso _ _ (RingHom.quotientKerEquivOfSurjective c.gen)⟩⟩


def pallet (V : Type) (Y : Sch ℚ) : Set (Echo V) :=
  {e | ∃ X : Sch ℚ, X.IsAffineCurve ∧ Nonempty (X ≅ Y) ∧ e ∈ echoes X V}

lemma count_pallet [Finite V] (Y : Sch ℚ) : (pallet V Y).Countable := by
  rcases Set.eq_empty_or_nonempty (pallet V Y) with h | ⟨_,X,_,⟨i⟩,-⟩
  · rw [h]; exact Set.countable_empty
  apply (count (X:=X)).mono
  rintro e ⟨Z,_,⟨j⟩,h⟩
  exact sub (i ≪≫ j.symm) h

end Handle

open Handle

/-- As curve and path vary over ℚ, possible systems of ℓ-adic label outputs
on Galois translates form a countable set. -/
public theorem countable_label_outputs (V : Type) [Finite V] :
    {y : ∀ ℓ : Nat.Primes, GalAbs ℚ → V → ℚ_[ℓ] |
      ∃ (X : Sch ℚ) (_ : X.IsAffineCurve) (d : ℕ) (a b : X.pts ℚ)
        (L : Label d (cx X a) (cx X b) V) (p : RatArc X a b),
        ∀ ℓ g, y ℓ g = L.read _ (galQ X d a b ℓ g (cls _ d p))}.Countable := by
  have := small
  apply (Set.countable_iUnion fun n => Set.countable_iUnion fun I =>
    count_pallet (V:=V) (model n I)).mono
  rintro y ⟨X,_,d,a,b,L,p,h⟩
  obtain ⟨n,I,i⟩ := small_model X
  simp only [Set.mem_iUnion,pallet,echoes,_root_.Set.mem_ofPred]
  exact ⟨n,I,X,‹_›,i,d,a,b,L,cls _ _ p,by ext; simp [h]⟩

end BSD.Common.TruncPath

end OAI.NumberTheory.BirchSwinnertonDyer
