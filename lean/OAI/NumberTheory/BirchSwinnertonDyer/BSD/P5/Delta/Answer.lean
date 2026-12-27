module
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Local cohomology answer

Lightweight interface. The local-answer format identifies a graded
object H (local cohomology) as zero except in degree two, where the
identification uses a short exact sequence X —d→ X → H².
Compatibility is with a coefficient operation on each cohomology
group, including the given action before quotienting by d.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

variable {C : Type*} [Category* C] {X Y : C}
variable {H H' H'' : ℤ → C}

/-! ### Graded isomorphisms -/

abbrev Acts (H : ℤ → C) := ∀ i, H i ⟶ H i
abbrev Transport (H H' : ℤ → C) := ∀ i, H i ≅ H' i

namespace Transport

abbrev symm (e : Transport H H') : Transport H' H := fun i => (e i).symm

abbrev trans (e : Transport H H') (f : Transport H' H'') : Transport H H'' :=
  fun i => e i ≪≫ f i

def Comm (e : Transport H H') (a : Acts H) (b : Acts H') : Prop :=
  ∀ i, a i ≫ (e i).hom = (e i).hom ≫ b i

variable {e : Transport H H'} {f : Transport H' H''}
  {a : Acts H} {b : Acts H'} {c : Acts H''}

@[reassoc]
lemma Comm.eq (p : e.Comm a b) (i) : a i ≫ (e i).hom = (e i).hom ≫ b i := p i

@[reassoc]
lemma Comm.inv (p : e.Comm a b) (i) : b i ≫ (e i).inv = (e i).inv ≫ a i := by
  rw [← cancel_mono (e i).hom,Category.assoc,Category.assoc,p]
  simp

lemma Comm.symm (p : e.Comm a b) : e.symm.Comm b a := p.inv

lemma Comm.trans (p : e.Comm a b) (q : f.Comm b c) : (e.trans f).Comm a c := by
  intro i
  simp only [Iso.trans_hom,p.eq_assoc,q.eq,Category.assoc]

end Transport

variable [Abelian C]

abbrev Coh (K : CochainComplex C ℤ) (i : ℤ) := K.homology i

variable {K L : CochainComplex C ℤ}

abbrev onH (f : K ⟶ K) : Acts (Coh K) := fun i => homologyMap f i

def Transport.qi (f : K ⟶ L) [QuasiIso f] : Transport (Coh K) (Coh L) :=
  fun i => isoOfQuasiIsoAt f i

lemma Transport.qi_comm (f : K ⟶ L) [QuasiIso f] {a b} (h : a ≫ f = f ≫ b) :
    (Transport.qi f).Comm (onH a) (onH b) :=
  fun i => homologyMap_square h i

/-! ### The local group -/

structure Answer (d : X ⟶ X) (H : ℤ → C) where
  vanish (i : ℤ) : i ≠ 2 → IsZero (H i)
  q : X ⟶ H 2
  ses : IsSES d q

variable {d : X ⟶ X} {d' : Y ⟶ Y}

namespace Answer

variable (A : Answer d H)

instance : Epi A.q := A.ses.epi

def Compatible (f : X ⟶ X) (l : Acts H) : Prop :=
  f ≫ A.q = A.q ≫ l 2

def transport (e : Transport H H') : Answer d H' where
  vanish i h := (A.vanish i h).of_iso (e i).symm
  q := A.q ≫ (e 2).hom
  ses := A.ses.of_iso (Iso.refl _) (Iso.refl _) (e 2) (by simp) (by simp)

def rebase (i : Y ⟶ X) [IsIso i] (h : d' ≫ i = i ≫ d) : Answer d' H where
  vanish := A.vanish
  q := i ≫ A.q
  ses := A.ses.of_iso (asIso i).symm (asIso i).symm (Iso.refl _)
    (by
      rw [← cancel_mono i,Category.assoc,Category.assoc,h]
      simp) (by simp)

variable {A} {f : X ⟶ X} {l l' : Acts H}

lemma Compatible.transport (p : A.Compatible f l) {e : Transport H H'}
    {l' : Acts H'} (h : e.Comm l l') :
    (A.transport e).Compatible f l' := by
  change f ≫ A.q ≫ _ = (_ ≫ _) ≫ _
  rw [← Category.assoc,p,Category.assoc,h,Category.assoc]

lemma Compatible.rebase (p : A.Compatible f l) {i : Y ⟶ X} [IsIso i]
    (h : d' ≫ i = i ≫ d) {g} (e : g ≫ i = i ≫ f) :
    (A.rebase i h).Compatible g l := by
  change g ≫ i ≫ A.q = (i ≫ _) ≫ _
  rw [← Category.assoc,e,Category.assoc,p,Category.assoc]

lemma Compatible.unique (p : A.Compatible f l) (p' : A.Compatible f l') : l = l' := by
  funext i
  by_cases e : i = 2
  · subst i
    rw [← cancel_epi A.q,← p,← p']
  · exact (A.vanish i e).eq_of_src _ _

lemma Compatible.idem (p : A.Compatible f l) (e : f ≫ f = f) (i) : l i ≫ l i = l i := by
  by_cases h : i = 2
  · subst i
    rw [← cancel_epi A.q,← Category.assoc,← p,Category.assoc,← p,← Category.assoc,e]
  · exact (A.vanish i h).eq_of_src _ _

end Answer


end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
