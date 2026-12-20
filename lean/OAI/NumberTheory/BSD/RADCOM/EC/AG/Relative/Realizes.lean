module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Cohom
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Test
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Projection

/-! Transfer of cohomology bundle realizations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
variable {X Y T : Space A}
variable {m : Type} [Fintype m] [DecidableEq m]

variable {L M : Line (T.prod Y)}

lemma FiberPt.spec_mem_sub (q : FiberPt Y R)
    {s} (hs : s ∈ (M-L).sects) :
    q.spec T s ∈ (q.fiber M - q.fiber L).sects :=
  Line.comap_mem_sub _ (Line.extend_mem_sub q.φ hs)

def FiberPt.vary (q : FiberPt Y R) (g : X.prod Y ⟶ T) :
    X.base q.φ ⟶ T.base q.φ :=
  q.slice X ≫ g.base q.φ

variable [T.Admissible]

namespace Line

def cohomMap {s} (hs : s ∈ (M-L).sects) (i : ℕ) :
    (L.cohomFam i).Hom (M.cohomFam i) where
  app q := Hmap (q.spec_mem_sub hs) i
  natural q f x := (Hbase_Hmap f (q.spec_mem_sub hs) x : _)

lemma cohom_iso_pic (h : L.pic = M.pic) (i : ℕ) :
    Nonempty ((L.cohomFam i).Iso (M.cohomFam i)) := by
  obtain ⟨s,hs,hu⟩ := pic_eq.mp h
  exact ⟨(cohomMap hs i).toIso fun q =>
    Hmap_bijective (q.spec_mem_sub hs) (hu.map _) i⟩

def cohomVary [X.Admissible] (L : Line (T.prod Y)) (g : X.prod Y ⟶ T) (i : ℕ) :
    (L.cohomFam i).Hom ((L.pull (g.pair (snd _ _))).cohomFam i) where
  app q := (q.fiber L).Hpull (q.vary g) i
  natural q f x := ((q.fiber L).Hbase_Hpull f (q.vary g) x : _)

def cohomPull [X.Admissible] (L : Line (T.prod Y)) (g : X ⟶ T) (i : ℕ) :
    (L.cohomFam i).Hom ((L.pull (g.prod (𝟙 _))).cohomFam i) :=
  L.cohomVary (fst _ _ ≫ g) i

lemma cohomFam_pull (L : Line (T.prod Y)) (a : X ⟶ Y) (i : ℕ) :
    (L.pull (Hom.prod (𝟙 _) a)).cohomFam i = (L.cohomFam i).pull a := rfl

end Line

namespace Bundle

/-- A realization of relative cohomology by a bundle on parameter space. -/
def Realizes (V : Bundle Y m) (L : Line (T.prod Y)) (i : ℕ) : Prop :=
  Nonempty (V.fam.Iso (L.cohomFam i))

namespace Realizes

variable {V : Bundle Y m} {i : ℕ} (h : Realizes V L i)
include h

lemma pull (a : X ⟶ Y) : Realizes (V.pull a) (L.pull (Hom.prod (𝟙 _) a)) i := by
  rw [Realizes, pull_fam, Line.cohomFam_pull]
  exact ⟨h.some.pull a⟩

lemma of_pic (e : L.pic = M.pic) : Realizes V M i :=
  ⟨h.some.trans (Line.cohom_iso_pic e i).some⟩

lemma twist (P : Line Y) : Realizes (V.twist P) (L+P.pull (snd _ _)) i :=
  realizesTwist h.some P

lemma vary [X.Admissible] (g : X.prod Y ⟶ T)
    (hg : ∀ {R} [CommRing R] (q : FiberPt Y R), IsIso (q.vary g)) :
    Realizes V (L.pull (g.pair (snd _ _))) i :=
  ⟨h.some.trans ((L.cohomVary g i).toIso fun q =>
    let := hg q
    (q.fiber L).Hpull_bijective (asIso (q.vary g)) i)⟩

lemma compare {W : Bundle Y m} (k : Realizes W L i) :
    ∃ f ∈ V.hom W, IsUnit f := by
  let e := h.some.trans k.some.symm
  obtain ⟨f,hf,ef⟩ := famMap_surj e.hom
  refine ⟨f,hf,Mat.SplitEpi.unit (splitEpi_fam hf fun q => ?_)⟩
  rw [ef]
  exact (e.app q).surjective

end Realizes
end Bundle
end OAI.NumberTheory.BSD.RADCOM.AG
