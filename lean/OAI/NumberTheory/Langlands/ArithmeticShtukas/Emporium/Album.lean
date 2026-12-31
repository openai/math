module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneRetake

/-!
# Sampleable invoices

Here we take a Σ-array of years, and above each of those an additional set K
(e.g. cabin years). We have two clippings D and A respectively.
The year sets need to be literal Σs to facilitate assembly.

D nodes x, y in a flat invoice may also be eligible to clip to
rows i at widths α, β respectively. In such a situation we are
interested specifically in invoices whose x', z, y' are also eligible
at widths α, α, β respectively, and which on retaking along each row
satisfy a specified rowwise criterion Ω almost everywhere.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open Filter LatticeModifications PIT Supply Cart

section
variable {I S K : Type} {U : UFrame I}
  {M : Machine (Σ _ : I, S)} {N : Machine (Σ _ : (Σ _ : I, S), K)}

def stack (i : I) (s : Σ _ : S, K) : Σ _ : (Σ _ : I, S), K :=
  ⟨⟨i,s.1⟩,s.2⟩

abbrev select (x : Aglet (Σ _ : I, S)) (i : I) (r : Col → ℚ) : Aglet S :=
  ⟨fun s => x.w ⟨i,s⟩,r⟩

variable (D : Clippings U M (fun i (s : S) => (⟨i,s⟩ : Σ _ : I, S)))
  (A : Clippings U N (stack (S := S) (K := K)))

/-- A condition on row invoices. -/
abbrev Checklist :=
  ∀ i : I, ∀ {x y : Sparse (D.row i)} {f : (sparse (D.row i)).graph.edge x y},
    Invoice Sigma.fst (A.row i) f → Prop

variable {x y : Sparse D.flat} {f : (sparse D.flat).graph.edge x y}

/-- Retaking the invoice along this row is possible.
Does not assert goodness, just that nodes are grown and edges legal. -/
structure Admitted (c : Invoice Sigma.fst A.flat f) (i : I) (r s : Col → ℚ) : Prop where
  gx : Grown (D.row i) (select x.val i r)
  gy : Grown (D.row i) (select y.val i s)
  gx' : Grown (D.row i) (select c.x'.val i r)
  gz : Grown (D.row i) (select c.z.val i r)
  gy' : Grown (D.row i) (select c.y'.val i s)
  lf : (D.row i).Legal (f.shoot.retake (Sigma.mk i) r s)
  lf' : (D.row i).Legal (c.f'.shoot.retake (Sigma.mk i) r s)
  li : (A.row i).Legal (c.i.shoot.retake (stack i) r r)
  la : (A.row i).Legal (c.a.shoot.retake (stack i) r r)
  lb : (A.row i).Legal (c.b.shoot.retake (stack i) r s)
  lj : (A.row i).Legal (c.j.shoot.retake (stack i) s s)

namespace Admitted
variable {D A} {c : Invoice Sigma.fst A.flat f} {i r s} (h : Admitted D A c i r s)

abbrev left : Sparse (D.row i) := ⟨_,h.gx⟩
abbrev right : Sparse (D.row i) := ⟨_,h.gy⟩
abbrev edge : (sparse (D.row i)).graph.edge h.left h.right :=
  ⟨_,h.lf⟩

abbrev invoice : Invoice Sigma.fst (A.row i) h.edge :=
  ⟨⟨_,h.gx'⟩, ⟨_,h.gz⟩, ⟨_,h.gy'⟩,
   ⟨_,h.lf'⟩, ⟨_,h.li⟩, ⟨_,h.la⟩, ⟨_,h.lb⟩, ⟨_,h.lj⟩⟩

end Admitted

def Adapted (Ω : Checklist D A) (c : Invoice Sigma.fst A.flat f) (α β : I → Col → ℚ) : Prop :=
  ∀ᶠ i in U.f, ∃ h : Admitted D A c i (α i) (β i), Ω i h.invoice

def Assembles (B : Bridge M N) (Ω : Checklist D A) : Prop :=
  ∀ {x y : Sparse D.flat} {α β}, D.Eligible (x.val.root M) α → D.Eligible (y.val.root M) β →
  ∀ f : (sparse D.flat).graph.edge x y, ∃ c : Invoice Sigma.fst A.flat f,
    c.Good B ∧ Adapted D A Ω c α β

variable {D A} {Ω : Checklist D A}

namespace Adapted
variable {c : Invoice Sigma.fst A.flat f} {α β} (h : Adapted D A Ω c α β)
include h

theorem x' : D.Eligible (c.x'.val.root M) α :=
  h.mono fun _ v => v.elim fun a _ => a.gx'

theorem z : D.Eligible (c.z.val.root M) α :=
  h.mono fun _ v => v.elim fun a _ => a.gz

theorem y' : D.Eligible (c.y'.val.root M) β :=
  h.mono fun _ v => v.elim fun a _ => a.gy'

end Adapted

theorem Assembles.mono {B} (h : Assembles D A B Ω) {Ψ : Checklist D A}
    (e : ∀ᶠ i in U.f, ∀ {x y} {f : (sparse (D.row i)).graph.edge x y}
      {c : Invoice Sigma.fst (A.row i) f}, Ω i c → Ψ i c) :
    Assembles D A B Ψ := by
  intro x y α β x₁ y₁ f
  obtain ⟨c,g,a⟩ := h x₁ y₁ f
  refine ⟨c,g,?_⟩
  filter_upwards [a,e] with i v w
  obtain ⟨u,v⟩ := v
  exact ⟨u,w v⟩

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
