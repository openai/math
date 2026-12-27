module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection.Flag.Formula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio.TrioExact

/-!
# Length specialization for a three-term complex

Long exact sequence for the cut and its consequence for the
height-one length inequality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection

open Function Length

variable {R : Type} [CommRing R]

open LocalEps

def times (x : R) (A : Trio R) : Trio.Hom A A where
  f0 := mul x _
  f1 := mul x _
  f2 := mul x _
  comm0 := map_smul A.d0 x
  comm1 := map_smul A.d1 x

lemma times_h1 (x : R) (A : Trio R) : (times x A).h1 = mul x _ := by
  apply LinearMap.ext; intro y
  obtain ⟨z, rfl⟩ := A.q1_surjective y
  exact A.q1.map_smul x z

lemma times_h2 (x : R) (A : Trio R) : (times x A).h2 = mul x _ := by
  apply LinearMap.ext; intro y
  obtain ⟨z, rfl⟩ := A.q2_surjective y
  exact A.q2.map_smul x z

def Enough (A : Trio R) (p : Ideal R) [p.IsPrime] : Prop :=
  mass p A.H2 ≤ mass p A.H1 ∧ mass p A.H1 ≠ ⊤

namespace Flag

variable (F : Flag R) {A B : Trio R}

lemma spec_h1 {g : Trio.Hom A B} (ses : Trio.Ses (times F.x A) g) :
    mass F.base B.H1 = mass F.base (Upper F.x A.H1) + mass F.base (Lower F.x A.H2) :=
  charges F.x F.base (by rw [← times_h1]; exact ses.exact_h1)
    ses.exact_h1_δ12 (by rw [← times_h2]; exact ses.exact_δ12_h2)

lemma spec_h2 {g : Trio.Hom A B} (ses : Trio.Ses (times F.x A) g) :
    mass F.base B.H2 = mass F.base (Upper F.x A.H2) :=
  (gauge_equiv _ (Cok.equiv (by rw [← times_h2]; exact ses.exact_h2) ses.surj_h2)).symm

variable [IsDomain R] [IsNoetherianRing R]

/-- Discard the kernel term on H¹. -/
theorem spec [Module.Finite R A.H1] [Module.Finite R A.H2]
    {g : Trio.Hom A B} (ses : Trio.Ses (times F.x A) g)
    (h1 : mass F.cut A.H1 = 0) (h2 : mass F.cut A.H2 = 0)
    (h : ∀ t : F.Twig, Enough A t.ideal) :
    Enough B F.base := by
  rw [Enough, F.spec_h1 ses, F.spec_h2 ses]
  exact ⟨le_self_add.trans (F.compare _ _ h1 h2 fun t => (h t).1),
    finite_sum (F.finite_upper _ h1) (F.finite_lower _ h2)⟩

end Flag

section Restrict

variable (R) {S : Type} [CommRing S] [Algebra R S] (A : Trio S)
    [Module R A.X0] [Module R A.X1] [Module R A.X2]
    [IsScalarTower R S A.X0] [IsScalarTower R S A.X1] [IsScalarTower R S A.X2]

abbrev restrict : Trio R where
  X0 := A.X0
  X1 := A.X1
  X2 := A.X2
  d0 := A.d0.restrictScalars R
  d1 := A.d1.restrictScalars R
  sq := A.sq

lemma enough_restrict (h : Surjective (algebraMap R S)) (v : Ideal S) [v.IsPrime] :
    Enough A v ↔ Enough (restrict R A) (v.comap (algebraMap R S)) := by
  rw [Enough, ← change A.H1 h v, ← change A.H2 h v]; rfl

end Restrict

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection
