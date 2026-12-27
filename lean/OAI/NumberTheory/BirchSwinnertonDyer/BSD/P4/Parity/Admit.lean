module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Braced
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower.ProZero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.HomologyLimit.Homology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Small
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers

/-!
# Admissibility from reduction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Category Limits Preadditive SharedCat Adic Probe P3.Vol Filter

local notation:max "Q" p:max => Frac.obj (some p)
local notation:max "η" p:max => Frac.ι (some p)

universe u
variable {P : Probe.{u}} {p : ℕ} {X Y : P.RAb}

namespace Admit
open _root_.HomologicalComplex HomologicalComplex Opposite
variable {A : CochainComplex P.RAb ℤ}

def modC (n : ℕ) : CochainComplex P.RAb ℤ ⥤ CochainComplex P.RAb ℤ :=
  (Red.functor n).mapHomologicalComplex _

def π (n : ℕ) (A : CochainComplex P.RAb ℤ) : A ⟶ (modC n).obj A where
  f _ := Adic.mk _ _
  comm' i j _ := Red.mk_map n (A.d i j)

def system (p : ℕ) (A : CochainComplex P.RAb ℤ) : ℕᵒᵖ ⥤ CochainComplex P.RAb ℤ where
  obj n := (modC (p^n.unop)).obj A
  map f :=
    { f := fun _ => Red.restrict (pow_dvd_pow _ (leOfHom f.unop)) _
      comm' := fun _ _ _ => (Red.map_restrict _ _).symm }
  map_id _ := by ext1; exact Red.restrict_refl _ _
  map_comp f g := by
    ext1
    exact (Red.restrict_restrict (pow_dvd_pow _ (leOfHom f.unop))
      (pow_dvd_pow _ (leOfHom g.unop)) _).symm

@[reassoc] lemma π_map (p : ℕ) (A : CochainComplex P.RAb ℤ)
    {m n : ℕᵒᵖ} (f : m ⟶ n) :
    π (p^m.unop) A ≫ (system p A).map f = π (p^n.unop) A := by
  ext1; exact Red.mk_restrict (pow_dvd_pow _ (leOfHom f.unop)) _

variable (h : ∀ i, TF p (A.X i))
include h

lemma ses (n : ℕ) : IsSES (p^n • 𝟙 A) (π (p^n) A) := by
  refine .of_f fun i ↦ ?_
  change IsSES ((eval _ _ i).map (p^n • 𝟙 A)) _
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  have := ((h i).pow n).mono
  exact .cokernel (p^n • 𝟙 (A.X i))

lemma les (n : ℕ) (i : ℤ) :
    ExactPair (p^n • 𝟙 _) (homologyMap (π (p^n) A) i) := by
  have e := (ses h n).exact₂ i
  change ExactPair ((homologyFunctor _ _ i).map _) _ at e
  rwa [Functor.map_nsmul, CategoryTheory.Functor.map_id] at e

def bridge (n : ℕ) (i : ℤ) :
    Red (p^n) (A.homology i) ⟶ ((modC (p^n)).obj A).homology i :=
  cokernel.desc _ _ (les h n i).zero

@[reassoc] lemma mk_bridge (n : ℕ) (i : ℤ) :
    Adic.mk _ _ ≫ bridge h n i = homologyMap (π (p^n) A) i :=
  cokernel.π_desc _ _ _

instance (n : ℕ) (i : ℤ) : Mono (bridge h n i) :=
  (les h n i).exact.mono_cokernelDesc

lemma exact (n : ℕ) (i : ℤ) : ExactPair (bridge h n i) ((ses h n).δ i) := by
  rw [← exactPair_epi_comp_iff (Adic.mk _ _), mk_bridge]
  exact (ses h n).exact₃ i

def knot (i : ℤ) : tower p (A.homology i) ⟶ system p A ⋙ homologyFunctor _ _ i where
  app n := bridge h n.unop i
  naturality m n f := by
    change Red.restrict (pow_dvd_pow _ (leOfHom f.unop)) _ ≫ bridge h _ _ =
      bridge h _ _ ≫ homologyMap _ _
    erw [← cancel_epi (Adic.mk _ _), Red.mk_restrict_assoc, mk_bridge, mk_bridge_assoc,
      ← homologyMap_comp, π_map]

omit h in
private lemma rat_zero (n : ℕ) (f : X ⟶ Y) (z : p^n • f = 0) : f ≫ η p Y = 0 := by
  have := (Frac.isLocal_some_iff _ p).mp (Frac.isLocal_obj (some p) Y)
  have : TF p (Q p Y) := inferInstanceAs (Mono _)
  have := (this.pow n).mono
  rw [← cancel_mono (p^n • 𝟙 _), comp_nsmul, comp_id, ← nsmul_comp, z, zero_comp, zero_comp]

omit h in
private lemma homologyMap_smul_id (A : CochainComplex P.RAb ℤ) (n : ℕ) (i : ℤ) :
    homologyMap (n • 𝟙 A) i = n • 𝟙 _ := by
  change (homologyFunctor _ _ i).map _ = _
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

lemma δ_bound (i : ℤ) (hs : Moored p (A.homology (i+1))) :
    ∃ b : ℕ, ∀ n : ℕ, p^b • (ses h n).δ i = 0 := by
  obtain ⟨b, z⟩ := hs.bound
  refine ⟨b, fun n ↦ z _ (rat_zero n _ ?_)⟩
  have e := ((ses h n).exact₁ i).zero
  rwa [homologyMap_smul_id, comp_nsmul, comp_id] at e

/-- The image argument as a pro-isomorphism: transition kills the connecting map. -/
lemma proIso (i : ℤ) (hs : Moored p (A.homology (i+1))) : (knot h i).IsProIso := by
  obtain ⟨b, z⟩ := δ_bound h i hs
  rintro ⟨n⟩
  let f : op (b+n) ⟶ op n := (homOfLE (Nat.le_add_left _ _)).op
  let u := homologyMap ((system p A).map f) i
  have hz : u ≫ (ses h n).δ i = 0 := by
    erw [(ses h (b+n)).δ_natural (ses h n) (p^b • 𝟙 A) (𝟙 _) _
      (by rw [nsmul_comp, id_comp, comp_id, pow_add, mul_smul])
      (by rw [id_comp]; exact (π_map p A f).symm), homologyMap_smul_id,
      comp_nsmul, comp_id, z]
  refine ⟨_, f, (exact h n i).lift _ hz, ?_, (exact h n i).lift_f ..⟩
  erw [← cancel_mono (bridge h n i), assoc, (exact h n i).lift_f]
  exact ((knot h i).naturality f).symm

def cap (p : ℕ) (A : CochainComplex P.RAb ℤ) : Cone (system p A) where
  pt := A
  π :=
    { app := fun n => π (p^n.unop) A
      naturality := fun _ _ f => (id_comp _).trans (π_map p A f).symm }

private def capLimit (hc : ∀ j, Complete p (A.X j)) : IsLimit (cap p A) := by
  refine isLimitOfEval _ _ fun j => ?_
  change IsLimit (Adic.cone p (A.X j))
  exact (limit.isLimit _).ofPointIso (i := hc j)

variable [P.Saturated]

omit h in
private lemma acyclic (p : ℕ) (X : P.RAb) : Tower.Acyclic (tower p X) :=
  Tower.acyclic_of_epi (fun n =>
    inferInstanceAs (Epi (Red.restrict (pow_dvd_pow p (Nat.le_succ n)) X)))

private def limitH (hc : ∀ j, Complete p (A.X j))
    (i : ℤ) (hs : Moored p (A.homology i)) :
    IsLimit ((homologyFunctor _ _ i).mapCone (cap p A)) := by
  have := HomologyLimit.preserves_of_acyclic i (system p A) (j := i-1) (sub_add_cancel _ _)
    (fun j => acyclic p (A.X j)) ((acyclic p (A.homology (i-1))).of_proIso
      (proIso h (i-1) (by rw [sub_add_cancel]; exact hs)))
  exact isLimitOfPreserves _ (capLimit hc)

/-- Realization via the Milnor isomorphism. -/
lemma complete (hc : ∀ j, Complete p (A.X j))
    (i : ℤ) (hs : Moored p (A.homology i)) (hs' : Moored p (A.homology (i+1))) :
    Complete p (A.homology i) := by
  let c := (homologyFunctor _ _ i).mapCone (cap p A)
  have := (proIso h i hs').isIso_lim
  let L := limit.lift _ (Adic.cone p (A.homology i))
  have : IsIso (L ≫ limMap (knot h i)) := by
    have e : L ≫ limMap (knot h i) = limit.lift _ c := by
      refine limit.hom_ext fun n => ?_
      erw [assoc, limMap_π, limit.lift_π, limit.lift_π_assoc]
      exact mk_bridge h _ _
    erw [e]
    let e := (limitH h hc i hs).conePointUniqueUpToIso (limit.isLimit _)
    exact inferInstanceAs (IsIso e.hom)
  exact IsIso.of_isIso_comp_right L (limMap (knot h i))

/-- Admissibility from reduction and stabilization of torsion. -/
lemma braced (hc : ∀ j, Complete p (A.X j))
    (hr : ∀ i (n : ℕ), LCFinite (((modC (p^n)).obj A).homology i))
    (hs : ∀ i, Moored p (A.homology i)) (i : ℤ) :
    Braced p (A.homology i) :=
  ⟨⟨complete h hc i (hs _) (hs _), fun n => (hr i n).of_mono (bridge h n i)⟩, hs _⟩

end Admit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
