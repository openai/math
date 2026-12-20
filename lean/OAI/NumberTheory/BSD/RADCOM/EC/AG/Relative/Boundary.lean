module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Presentation
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Realizes
public import OAI.NumberTheory.BSD.RADCOM.EC.H.DisjointDiv
import OAI.NumberTheory.BSD.RADCOM.EC.H.Naturality

/-!
# Cohomology operations in families

Restriction and boundary, for fixed divisors in a family of lines.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
variable {X Y T : Space A}
variable {m : Type} [Fintype m] [DecidableEq m]
variable {ι κ : Type}

open Function

variable {X' T' : Space A}

namespace Line

variable {L M : Line T} {z : T.Fn} {g : ι → (X ⟶ T)}

def δ (hz : z ∈ (M-L).sects) (g : ι → (X ⟶ T)) :
    (∀ i, (M.pull (g i)).sects) →ₗ[A] L.H 1 :=
  boundaryFamily hz g 0 ∘ₗ LinearMap.pi (fun i => toH0 _ ∘ₗ LinearMap.proj i)

variable [T.Admissible]

lemma δ_surj [X.Admissible] (hz : z ∈ (M-L).sects) (h : DivisorFamily z g)
    (k : Subsingleton (M.H 1)) : Surjective (δ hz g) := by
  intro y
  obtain ⟨x,hx⟩ := ((lesFamily hz h).exact_a 0 y).mp (k.elim _ _)
  obtain ⟨s,rfl⟩ := Surjective.piMap (fun i => (M.pull (g i)).toH0_bijective.2) x
  exact ⟨s,hx⟩

lemma restrict_inj (hz : z ∈ (M-L).sects) (h : DivisorFamily z g)
    (k : Subsingleton (L.H 1)) :
    Injective (LinearMap.pi fun i => M.Hpull (g i) 1) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨u,rfl⟩ := ((lesFamily hz h).exact_b 1 x).mp hx
  rw [k.elim u 0, map_zero]

variable [X.Admissible]

lemma δ_zero (hz : z ∈ (M-L).sects) (h : DivisorFamily z g)
    (s : ∀ i, (M.pull (g i)).sects)
    (t : M.sects) (e : ∀ i, (s i).val = (g i).comap t.val) :
    δ hz g s = 0 := by
  refine ((lesFamily hz h).exact_c 0 (fun i => toH0 _ (s i))).mpr
    ⟨M.toH0 t, funext fun i => ?_⟩
  exact (M.Hpull_toH0 (g i) t).trans (congrArg _ (Subtype.ext (e i).symm))

lemma Hbase_δ (hz : z ∈ (M-L).sects) (h : DivisorFamily z g) (φ : A →+* R)
    (k : DivisorFamily (T.extend φ z) (fun i => (g i).base φ))
    (s : ∀ i, (M.pull (g i)).sects)
    (t : ∀ i, ((M.base φ).pull ((g i).base φ)).sects)
    (e : ∀ i, (t i).val = X.extend φ (s i).val) :
    L.Hbase φ 1 (δ hz g s) =
      δ (extend_mem_sub φ hz) (fun i => (g i).base φ) t := by
  rw [show t = (fun i => (M.pull (g i)).Γbase φ (s i)) from
    funext fun i => Subtype.ext (e i)]
  refine (Hbase_boundaryFamily hz h φ k (fun i => toH0 _ (s i))).trans ?_
  simp only [Hbase_toH0]
  rfl

lemma δ_natural [X'.Admissible] [T'.Admissible]
    (hz : z ∈ (M-L).sects) (h : DivisorFamily z g)
    (v : T' ⟶ T)
    {M' : Line T'} {z' c : T'.Fn} {g' : κ → (X' ⟶ T')}
    (hz' : z' ∈ (M' - L.pull v).sects) (h' : DivisorFamily z' g')
    (hc : c ∈ (M' - M.pull v).sects) (left : z' = c * v.comap z)
    (s : ∀ i, (M.pull (g i)).sects) (t : ∀ j, (M'.pull (g' j)).sects)
    (right : ∀ j, ((g' j).comap c = 0 ∧ (t j).val = 0) ∨
      ∃ (i : ι) (r : X' ⟶ X), r ≫ g i = g' j ≫ v ∧
        (t j).val = (g' j).comap c * r.comap (s i).val) :
    L.Hpull v 1 (δ hz g s) = δ hz' g' t := by
  refine (Hmap_one _).symm.trans (boundaryFamily_natural hz h hz' h' v _ hc
    ((mul_one _).trans left) (x := fun i => toH0 _ (s i)) (x' := fun j => toH0 _ (t j)) ?_).symm
  intro j
  rcases right j with ⟨hz,ht⟩|⟨i,r,sq,ht⟩
  · exact .inl ⟨hz, by rw [show t j = 0 from Subtype.ext ht, map_zero]⟩
  · refine .inr ⟨i,r,sq,?_⟩
    rw [Hpull_toH0, Hmap_toH0]
    exact congrArg _ (Subtype.ext ht.symm)

end Line

abbrev Line.restrictFam (L : Line (T.prod Y)) (g : X ⟶ T) :=
  L.pull (g.prod (𝟙 _))

/-- Fixed divisor. -/
structure RelDiv (ι : Type) (X T : Space A) where
  Z : Line T
  z : T.Fn
  mem : z ∈ Z.sects
  g : ι → (X ⟶ T)
  div : UniversalDiv z g

namespace RelDiv

variable (d : RelDiv ι X T) (L : Line (T.prod Y))

def plus : Line (T.prod Y) :=
  L + d.Z.pull (fst _ _)

abbrev comp (i : ι) :=
  (d.plus L).restrictFam (d.g i)

abbrev sections :=
  LinFam.pi fun i => (d.comp L i).sectionFam

lemma fiber_plus (q : FiberPt Y R) :
    q.fiber (d.plus L) = q.fiber L + d.Z.base q.φ := rfl

lemma mem_plus (q : FiberPt Y R) :
    T.extend q.φ d.z ∈ (q.fiber (d.plus L) - q.fiber L).sects := by
  rw [fiber_plus, add_sub_cancel_left]
  exact d.Z.extend_mem _ d.mem

variable [T.Admissible] [X.Admissible]

abbrev targets :=
  LinFam.pi fun i => (L.restrictFam (d.g i)).cohomFam 1

def restrict : (L.cohomFam 1).Hom (d.targets L) :=
  LinFam.piHom fun i => L.cohomPull (d.g i) 1

lemma fiberδ (M : Line (T.prod Y)) (q : FiberPt Y R) (f : R →+* S)
    (hz : T.extend q.φ d.z ∈ (q.fiber M - q.fiber L).sects)
    (hz' : T.extend (q.map f).φ d.z ∈ ((q.map f).fiber M - (q.map f).fiber L).sects)
    (s : ∀ i, ((q.fiber M).pull ((d.g i).base q.φ)).sects)
    (t : ∀ i, (((q.map f).fiber M).pull ((d.g i).base (q.map f).φ)).sects)
    (e : ∀ i, (t i).val = (X.base q.φ).extend f (s i).val) :
    (q.fiber L).Hbase f 1 (Line.δ hz (fun i => (d.g i).base q.φ) s) =
      Line.δ hz' (fun i => (d.g i).base (q.map f).φ) t :=
  (Line.Hbase_δ hz (d.div _) f (d.div (q.map f).φ) s t e : _)

def boundary : (d.sections L).Hom (L.cohomFam 1) where
  app q := Line.δ (d.mem_plus L q) (fun i => (d.g i).base q.φ)
  natural q f s := (d.fiberδ L _ q f (d.mem_plus L q) (d.mem_plus L _) s
    ((d.sections L).map q f s) (fun _ => rfl) : _)

lemma boundary_surj (q : FiberPt Y R)
    (h : Subsingleton ((q.fiber (d.plus L)).H 1)) :
    Surjective ((d.boundary L).app q) :=
  (Line.δ_surj (d.mem_plus L q) (d.div _) h : _)

lemma boundary_zero (q : FiberPt Y R)
    (s : d.sections L q) (t : (d.plus L).sectionFam q)
    (e : ∀ i, (s i).val = ((d.g i).base q.φ).comap t.val) :
    (d.boundary L).app q s = 0 :=
  (Line.δ_zero (d.mem_plus L q) (d.div _) s t e : _)

lemma restrict_inj (q : FiberPt Y R)
    (h : Subsingleton ((q.fiber L - d.Z.base q.φ).H 1)) :
    Injective ((d.restrict L).app q) := by
  have hz : T.extend q.φ d.z ∈ (q.fiber L - (q.fiber L - d.Z.base q.φ)).sects := by
    rw [sub_sub_cancel]
    exact d.Z.extend_mem _ d.mem
  exact (Line.restrict_inj hz (d.div _) h : _)

variable (d' : RelDiv κ X' T') (v : T' ⟶ T) {c : T'.Fn}

omit [T.Admissible] in
lemma fiber_restrictFam (q : FiberPt Y R) :
    q.fiber (L.restrictFam v) = (q.fiber L).pull (v.base q.φ) := rfl

omit [T.Admissible] [X.Admissible] in
lemma link_mem (hc : c ∈ (d'.Z - d.Z.pull v).sects) (q : FiberPt Y R) :
    T'.extend q.φ c ∈
      (q.fiber (d'.plus (L.restrictFam v)) - (q.fiber (d.plus L)).pull (v.base q.φ)).sects := by
  rw [fiber_plus, fiber_plus, Line.pull_add, fiber_restrictFam]
  rw [add_sub_add_left_eq_sub]
  exact (Line.extend_mem_sub q.φ hc : _)

/-- Compatibility of relative boundaries. -/
lemma boundary_natural [T'.Admissible] [X'.Admissible]
    (hc : c ∈ (d'.Z - d.Z.pull v).sects) (left : d'.z = c * v.comap d.z)
    (q : FiberPt Y R) (s : d.sections L q) (t : d'.sections (L.restrictFam v) q)
    (right : ∀ j,
      ((d'.g j).comap c = 0 ∧ (t j).val = 0) ∨
      ∃ (i : ι) (r : X' ⟶ X), r ≫ d.g i = d'.g j ≫ v ∧
        (t j).val = X'.extend q.φ ((d'.g j).comap c) * (r.base q.φ).comap (s i).val) :
    (L.cohomPull v 1).app q ((d.boundary L).app q s) =
      (d'.boundary (L.restrictFam v)).app q t := by
  refine (Line.δ_natural (d.mem_plus L q) (d.div _) (v.base q.φ)
    (M' := q.fiber (d'.plus (L.restrictFam v)))
    (d'.mem_plus (L.restrictFam v) q) (d'.div q.φ) (d.link_mem L d' v hc q) ?_ s t ?_ : _)
  · rw [left, map_mul]
    rfl
  · intro j
    rcases right j with ⟨hz,ht⟩|⟨i,r,sq,ht⟩
    · exact .inl ⟨show X'.extend q.φ ((d'.g j).comap c) = 0 by rw [hz, map_zero], ht⟩
    · exact .inr ⟨i,r.base q.φ,congrArg (·.base q.φ) sq,ht⟩

end RelDiv
end OAI.NumberTheory.BSD.RADCOM.AG
