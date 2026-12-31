module

public import OAI.NumberTheory.Langlands.Fock.GridTransfer
public import OAI.NumberTheory.Langlands.Fock.Wallpaper
public import OAI.NumberTheory.Langlands.DG.ModalTransfer
public import OAI.NumberTheory.Langlands.DG.Shade

/-! Coefficient operations for assembling a grid. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

set_option backward.isDefEq.lazyProjDelta false

open DG DG.Modal

section

variable {ι : Type} {A : DGCat.{0}}

def Ornaments.Firm {n : GrBin (fun _ : Finset ι => A)} (s : Ornaments n) : Prop :=
  ∀ {K : Finset ι → DG.Shape} {C : Finset ι → DGCat.{0}} [∀ i, Stable (C i)]
    {g : Pattern K} {a : ∀ i, Anchor (C i) (K i) A}
    {m : GrBin C} {t : Ornaments m},
    Extends g a s t → t.sym.Coherent

namespace Ornaments

open _root_.CategoryTheory

theorem Matches.firm [Stable A]
    {E : Ac.{0}} {J : E ⥤ A.Obj} (d : Token.Detects J)
    {μ : GrMul (fun _ : Finset ι => E)}
    {P : Wefts J μ} {s : Ornaments (products P)} {S : GrSym μ}
    (h : Matches P s S) (c : S.Coherent) :
    s.Firm :=
  fun x => x.coherent d h c

end Ornaments
end

variable {Λ : Type} {A B : DGCat.{0}} {R : DG.Shape} (π : Enh B (R ⤇ A))

structure Strand where
  prod : Bia A A A
  act : Bia A B B
  cell : Projection π π act (prod.shade R)

namespace Strand

abbrev ray : Beam := ⟨B, R ⤇ A, π⟩

variable {π}

abbrev role (x : Strand π) : Role A (ray π) (ray π) :=
  ⟨x.act, x.prod.shade R, x.cell⟩

@[instance_reducible]
def scene (p : Bia A A A) (q r s : Strand π) (a : Cell3 A A A A) :
    DG.Modal.Stage A A (ray π) A (ray π) (ray π) where
  p := p
  q := q.role
  r := r.role
  s := s.role
  assoc := a.shade R

theorem valid {p : Bia A A A} {q r s : Strand π} {a}
    (h : AssCell p q.prod r.prod s.prod a) : (scene p q r s a).Valid :=
  h.shade R

variable (f : Λ → Strand π) (L : Labels Λ)

abbrev mult : GrBin (fun _ : Grade => A) :=
  fun p => (f (L.tag p)).prod

abbrev sceneAt (o : Ornaments (mult f L))
    {u v w uv vw uvw} (p : PCut u v uv) (q : PCut uv w uvw)
    (r : PCut v w vw) (s : PCut u vw uvw) :=
  scene (mult f L p) (f (L.tag q)) (f (L.tag r)) (f (L.tag s)) (o.associator p q r s)

def Sturdy : Prop :=
  ∃ o : Ornaments (mult f L), o.Firm ∧
    ∀ {u v w uv vw uvw} (p : PCut u v uv) (q : PCut uv w uvw)
      (r : PCut v w vw) (s : PCut u vw uvw),
      ∃ t, (sceneAt f L o p q r s).Passes t

end Strand
end OAI.NumberTheory.Langlands.Fock
