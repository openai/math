module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp
public import OAI.NumberTheory.Langlands.AG.QC.Total

/-!
# Deforming a stamp
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Bend

open Space

variable {k : Type} [Field k]
variable {X Y : Space k} {A B : CommAlgCat.{0} k}

abbrev base (X : Space k) := (QC.unit X).total
abbrev b (X : Space k) := (QC.unit X).totalProj

def atOne (X : Space k) : X ⟶ base X where
  app {A} x := ⟨x, (1 : A)⟩
  naturality φ _ := congrArg (Sigma.mk _) (map_one φ.hom).symm

def atZero (X : Space k) : X ⟶ base X where
  app x := ⟨x, 0⟩
  naturality φ _ := congrArg (Sigma.mk _) (map_zero φ.hom).symm

variable (s : QIdeal.Stamp X)

abbrev dual := s.L.dual.sheaf
abbrev bundle := (QC.pull (b X)).obj (dual s)

def scale : (bundle s).total ⟶ (dual s).total where
  app {A} v := ⟨v.1.1, (show A from v.1.2) • v.2⟩
  naturality {A _} φ v :=
    congrArg (Sigma.mk _) ((dual s).map_smul' φ rfl (show A from v.1.2) v.2).symm

def eqn : Subsp (bundle s).total where
  mem {A} v := (show A from v.1.2) • (show (dual s).obj v.1.1 from v.2) =
    s.sec.eval v.1.1
  map {A _} φ {v} h := ((dual s).map_smul' φ rfl (show A from v.1.2) v.2).symm.trans
    ((congrArg _ h).trans (s.sec.naturality φ rfl))

abbrev D := (eqn s).space

def proj : D s ⟶ base X := (eqn s).ι ≫ (bundle s).totalProj
def root : D s ⟶ X := proj s ≫ b X

abbrev x (v : D s A) := (root s).app v
abbrev t (v : D s A) : A := v.val.1.2
abbrev w (v : D s A) : (dual s).obj (x s v) := v.val.2
abbrev form (v : D s A) : s.L.sheaf.obj (x s v) →ₗ[A] A := w s v
abbrev atForm (x : X A) : s.L.sheaf.obj x →ₗ[A] A := s.sec.eval x

lemma law (v : D s A) : t s v • form s v = atForm s (x s v) := v.property

def mk (x : X A) (t : A) (w : s.L.sheaf.obj x →ₗ[A] A)
    (e : t • w = atForm s x) : D s A := ⟨⟨⟨x, t⟩, w⟩, e⟩

lemma ext {u v : D s A} (e : x s u = x s v) (d : t s u = t s v)
    (p : ∀ a, form s u a = form s v (s.L.sheaf.move e a)) : u = v := by
  rcases u with ⟨⟨⟨x, t⟩, w⟩, _⟩
  rcases v with ⟨⟨⟨y, b⟩, z⟩, _⟩
  change x = y at e
  change t = b at d
  subst y b
  obtain rfl : w = z := LinearMap.ext p
  rfl

def stamp : QIdeal.Stamp (D s) where
  L := s.L.pull (root s)
  e := ⟨fun v => form s v, fun v => map_add (form s v), fun v => map_smul (form s v),
    fun {A B u v} φ h a => by
      subst v
      exact QC.happ_map (E := s.L.bund) (N := QC.unit X) φ rfl (w s u) a⟩

def start : Subsp (D s) where
  mem v := t s v = 0
  map {_ _} φ {_} h := (congrArg φ h).trans (map_zero φ.hom)

abbrev Z := (start s).space

def one : X ⟶ D s where
  app x := mk s x 1 (atForm s x) (one_smul ..)
  naturality φ x := by
    apply Subtype.ext
    change (⟨⟨_, _⟩, _⟩ : (bundle s).total _) = ⟨⟨_, _⟩, _⟩
    exact congrArg₂ (fun t w => (⟨⟨_, t⟩, w⟩ : (bundle s).total _))
      (map_one φ.hom).symm (s.sec.naturality φ rfl).symm

lemma pull_one : (stamp s).pull (one s) = s := rfl

end Bend
end OAI.NumberTheory.Langlands.AG
