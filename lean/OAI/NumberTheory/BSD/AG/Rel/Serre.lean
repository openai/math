module
public import OAI.NumberTheory.BSD.AG.Rel.Forms
public import OAI.NumberTheory.BSD.AG.Pos.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}

open Filter

/-- The Serre properties we need of a reference line. -/
structure SerreOK (H : Line X.sp) : Prop where
  ample : H.Ample
  generated (E : VB X.sp) :
    ∀ᶠ n : ℕ in atTop, (E.twist (n • H)).Generated
  embed (E : VB X.sp) : ∀ᶠ n : ℕ in atTop,
    ∃ (r : ℕ) (f : E ⟶ᵥ VB.pi (fun _ : Fin r => (n • H).vb)), f.Inj
  cover (E : VB X.sp) : ∀ᶠ n : ℕ in atTop,
    ∃ (r : ℕ) (f : VB.pi (fun _ : Fin r => (-(n • H)).vb) ⟶ᵥ E), f.Surj
  sections {E F : VB X.sp} {p : E ⟶ᵥ F} (hp : p.Surj) :
    ∀ᶠ n : ℕ in atTop, Function.Surjective (p.twist (n • H)).Γ
  extend {E F : VB X.sp} {i : E ⟶ᵥ F} (hi : i.Inj) (G : VB X.sp) :
    ∀ᶠ n : ℕ in atTop, ∀ f : E ⟶ᵥ G.twist (n • H),
      ∃ g : F ⟶ᵥ G.twist (n • H), g.comp i = f
  lift {E F : VB X.sp} {p : E ⟶ᵥ F} (hp : p.Surj) (G : VB X.sp) :
    ∀ᶠ n : ℕ in atTop, ∀ f : G.twist (-(n • H)) ⟶ᵥ F,
      ∃ g : G.twist (-(n • H)) ⟶ᵥ E, p.comp g = f

class Serre : Prop where
  /-- The reference line may be the sum of coordinate thetas, up to
  isomorphism, positive powers, and automorphisms. -/
  of_mat {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Line (pow ι).sp} {n : ℕ} {f : Map (pow ι) (pow ι)}
    (hn : 0 < n) (h : Pic.cl H = Pic.cl (n • mat 1 f))
    (g : Map (pow ι) (pow ι)) (hf : f.comp g = .id) (hg : g.comp f = .id) :
    SerreOK H
  /-- Variant for basis theta sums. -/
  of_basis {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} (hA : IsUnit A) {n : ℕ} (hn : 0 < n) :
    SerreOK (n • ∑ i, θ (Map.row (A i)))
  /-- Section space of an exterior product spanned by products. -/
  kunneth {ι : Type} [Fintype ι] (L : ι → Line M.sp)
    {s : Val (pow ι).sp} (hs : (∑ i, (L i).pull (Map.proj i).hom).Section s) :
    s ∈ Submodule.span k {p | ∃ t : ι → Val M.sp, (∀ i, (L i).Section (t i)) ∧
      p = ∏ i, (Map.proj i).hom.val (t i)}

theorem Serre.standard [Serre] (ι : Type) [Fintype ι] [DecidableEq ι] :
    SerreOK (mat 1 (Map.id (X := pow ι))) :=
  of_mat (n := 1) (f := .id) (by decide) (by rw [one_smul]) .id rfl rfl

end OAI.NumberTheory.BSD.C11.AuxGeom
