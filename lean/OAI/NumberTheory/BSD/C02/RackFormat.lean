module
public import OAI.NumberTheory.BSD.C02.Format
public import OAI.NumberTheory.BSD.C02.Rack
/-!
A rack as ordinary box-format at catalog sites.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rack
open Transcendence.Tensor (Layout)

variable {S : Type} {C : Catalog S}

def layout (R : Rack C) : Layout S R :=
  (Layout.pi fun i => Layout.atom (C.site (R.kind i)) (C.alphabet (R.kind i))).comap R.decode

@[implicit_reducible] def format (R : Rack C) : Format S where
  slot := R.slot
  view := R.layout.view
  score := 0
  sep := R.layout.separates_view
  valid := .zero

@[simp] theorem format_isBox (R : Rack C) : R.format.IsBox :=
  R.layout.glue Classical.ofNonempty

@[simp] theorem format_score (R : Rack C) (x) : R.format.score x = 0 := rfl

theorem format_rel (R : Rack C) (s x y) :
    R.format.rel s x y ↔ ∀ i, s = C.site (R.kind i) → R.get x i = R.get y i := by
  simp only [get_eq_get]
  exact Iff.rfl

theorem format_supp (R : Rack C) : R.format.supp ⊆ Set.range (fun i => C.site (R.kind i)) := by
  rintro s ⟨x,y,h⟩
  by_contra hn
  exact h ((R.format_rel s x y).mpr (fun i h => (hn ⟨i,h.symm⟩).elim))

@[simp] theorem one_format_rel (s x y) : (1 : Rack C).format.rel s x y :=
  (format_rel _ _ _ _).mpr (fun i => Empty.elim i)

@[simp] theorem single_format_rel (k : C.kind) (s x y) :
    (single k).format.rel s x y ↔ (s = C.site k → @Eq (C.alphabet k) x y) :=
  Iff.trans (show _ ↔ (∀ _ : Unit, s = C.site k → x = y) from Iff.rfl)
    ⟨fun h => h (), fun h _ => h⟩

@[simp] theorem mul_format_rel (R T : Rack C) (s x y) :
    (R*T).format.rel s x y ↔ R.format.rel s x.1 y.1 ∧ T.format.rel s x.2 y.2 := by
  simp only [format_rel]
  exact Sum.forall

@[simp] theorem pi_format_rel {I : Type} [Fintype I] [DecidableEq I] (R : I → Rack C)
    (s x y) :
    (pi R).format.rel s x y ↔ ∀ i, (R i).format.rel s (x i) (y i) := by
  simp only [format_rel]
  exact Sigma.forall

variable {R T : Rack C}

@[simp] theorem Iso.format_rel_perm (e : R.Iso T) (s x y) :
    T.format.rel s (e.perm x) (e.perm y) ↔ R.format.rel s x y := by
  simp only [format_rel]
  rw [e.pos.surjective.forall]
  simp only [e.kind_eq, e.comm]

theorem Iso.format_emb (e : R.Iso T) : R.format.Emb T.format e.perm :=
  ⟨e.format_rel_perm, fun _ => rfl⟩

end OAI.NumberTheory.BSD.C02.Rack
